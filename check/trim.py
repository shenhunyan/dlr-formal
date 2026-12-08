# -*- coding: utf-8 -*-
"""
削减引理（命题 8 后半所需的那一条）。

命题：若 X ↪ result(π)，则存在 π′，使 X ↪ result(π′)、len(π′) ≤ |X| 的量级、
且 cost(π′) ≤ cost(π)。

做法：把 π 中"不进入 X 的像"的操作全删掉——具体是
  保留项集 = h[cl_X(V_X)]（X 自身沿内部关系的下降闭包在 h 下的像）
  保留边集 = emap[E_X]
  保留 R 的条件：新建的项在保留项集里，且被折的子网络恰是 X 里某个项的内部的像
再从 N₀ 重放保留下来的操作，核：合法、仍含 X、计价不增。
"""
import dlr
import ops


def images_of(X, h, emap):
    """X 的每个项的每个内部子网络，在 h、emap 下的像"""
    out = {}
    for x in X.V:
        out[x] = set()
        for S in X.iota.get(x, ()):
            out[x].add((frozenset(h[y] for y in S[0]),
                        frozenset(emap[e] for e in S[1])))
    return out


def trim(steps, X, h, emap, net=None):
    """返回"只保留造出 X 的像所需成分"的操作子序列。

    保留项集 = 最终网络里、h[cl_X(V_X)] 沿内部关系的下降闭包（传递，不是一步）；
    保留边集 = X 的边的像 ∪ 保留项的全部内部子网络里的边。
    这样保留下来的 R 都能原样重放（其输入子网络完整）。
    """
    if net is None:
        net, _ = replay(steps)
    base = {h[y] for y in dlr.cl(X, X.V)}
    need_terms = dlr.cl(net, base)
    need_edges = set(emap.values())
    for t in need_terms:
        for S in net.iota.get(t, ()):
            need_edges |= set(S[1])
    inv = {h[x]: x for x in X.V}
    imgs = images_of(X, h, emap)
    kept = []
    for st in steps:
        op = st["op"]
        if op[0] == "D1":
            kept.append(st)
        elif op[0] == "D":
            if st["edge"] in need_edges or any(t in need_terms for t in st.get("terms", ())):
                kept.append(st)
        elif op[0] == "L":
            if st["edge"] in need_edges:
                kept.append(st)
        elif op[0] == "Rnew":
            t = st["term"]
            if t in need_terms and op[1] in set(net.iota.get(t, ())):
                kept.append(st)
        else:
            t, S = op[2], op[1]
            if t in need_terms and S in set(net.iota.get(t, ())):
                kept.append(st)
    return kept


def replay(steps, repair=True):
    """重放一个操作子序列，并维护"旧名字 -> 新名字"的映射。

    削减会删掉一些操作，新名字因此与原来不同；所以必须改名重放，而不是照抄名字。
    repair=True 时把"输入项已被删"的 D 改挂到任一已有项上（D 的 par 不进网络）。
    """
    net = dlr.Net()
    tm, em = {}, {}
    out = []
    for st in steps:
        op = st["op"]
        k = op[0]
        if k == "D1":
            r = ops.apply_op(net, ("D1",))
            if not r:
                return None, None
            net, info = r
            for o, n in zip(st.get("terms", ()), info["terms"]):
                tm[o] = n
            em[st["edge"]] = info["edge"]
        elif k == "D":
            x = tm.get(op[1])
            if x is None:
                if not net.V:
                    return None, None
                x = sorted(net.V)[0]
            r = ops.apply_op(net, ("D", x))
            if not r:
                return None, None
            net, info = r
            for o, n in zip(st.get("terms", ()), info["terms"]):
                tm[o] = n
            em[st["edge"]] = info["edge"]
        elif k == "L":
            a, b = tm.get(op[1]), tm.get(op[2])
            if a is None or b is None:
                return None, None
            r = ops.apply_op(net, ("L", a, b))
            if not r:
                return None, None
            net, info = r
            em[st["edge"]] = info["edge"]
        elif k == "Rnew":
            VS, ES = op[1]
            if any(y not in tm for y in VS) or any(e not in em for e in ES):
                return None, None
            S = (frozenset(tm[y] for y in VS), frozenset(em[e] for e in ES))
            r = ops.apply_op(net, ("Rnew", S))
            if not r:
                return None, None
            net, info = r
            tm[st["term"]] = info["term"]
        else:
            VS, ES = op[1]
            t = tm.get(op[2])
            if t is None or any(y not in tm for y in VS) or any(e not in em for e in ES):
                return None, None
            S = (frozenset(tm[y] for y in VS), frozenset(em[e] for e in ES))
            r = ops.apply_op(net, ("Rreuse", S, t))
            if not r:
                return None, None
            net, info = r
        info["op"] = st["op"]        # 计价按原操作的类型与操作数记
        out.append(info)
    return net, out


def check_trim(states, xs, limit=4000):
    """对每个含 X 的推导做削减，核三件事"""
    bad = []
    n = 0
    for X in xs:
        hit = 0
        for net, steps in states:
            w = ops.embed(X, net)
            if not w:
                continue
            h, emap = w
            kept = trim(steps, X, h, emap, net)
            n2, st2 = replay(kept)
            if n2 is None:
                bad.append(("削减后不合法", X, len(steps), len(kept)))
                continue
            if not ops.embed(X, n2):
                bad.append(("削减后丢结构", X, len(steps), len(kept)))
                continue
            c0, c1 = ops.cost_of(steps), ops.cost_of(st2)
            if c1 > c0:
                bad.append(("削减后计价上升", X, c0, c1))
                continue
            hit += 1
            n += 1
            if hit >= limit:
                break
    return n, bad
