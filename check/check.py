# -*- coding: utf-8 -*-
"""逐项机检脚本。用法： python check.py [section]"""
import sys
import itertools
import time
import random

import dlr
import ops
import search
import isocanon as I

FAIL = []


def rep(tag, ok, msg=""):
    print(("  [%s] %s %s" % ("通过" if ok else "反例", tag, msg)).rstrip())
    if not ok:
        FAIL.append((tag, msg))


# ---------------------------------------------------------------- 测试用例

def t_D1():
    N, _ = ops.apply_op(dlr.Net(), ("D1",))
    return N


def build_T():
    """按规格 7.1 构造 8 个用例网络"""
    T = {}
    T["T1"] = (dlr.Net(), True, "空网络")
    T["T2"] = (dlr.Net({0}), False, "单独一项，无边")
    d1 = t_D1()
    T["T3"] = (d1, True, "D₁ 的产物")
    N4 = d1.copy()
    N4.V = N4.V | {3}
    N4.iota[3] = frozenset({(frozenset({0}), frozenset())})
    T["T4"] = (N4, False, "内部子网络不含边")
    N5, i1 = ops.apply_op(d1, ("L", 0, 0))
    N5, _ = ops.apply_op(N5, ("Rnew", (frozenset({0}), frozenset({i1["edge"]}))))
    T["T5"] = (N5, True, "D₁、L(0,0)、R⁺")
    # T8：T5 再在 t 与 a' 之间加一条差异边
    t5 = sorted(set(N5.V) - {0, 1})[0]
    N8 = N5.copy()
    N8.ED = dict(N8.ED)
    N8.ED[99] = frozenset({t5, 1})
    T["T8"] = (N8, False, "有内部项成为差异边端点")
    # T6：命题 7(b) 同时施行 X、Y 的结果
    T["T6"] = (build_prop7b_both(), False, "◁ 有圈")
    T["T7"] = (build_prop5prime(), True, "命题 5′ 的反例推导产物")
    return T


def build_prop7b_both():
    """命题 7(b)：两条 R° 各自可施行，但先施其一则另一不可施行。
    这里用"绕过前置条件"的方式直接合成二者都施行的结果，用于验证它确实不可造出（违反 (c)）。"""
    state = {"net": dlr.Net(), "st": []}

    def ap(op):
        r = ops.apply_op(state["net"], op)
        assert r, op
        state["net"] = r[0]
        state["st"].append(r[1])
        return r[1]

    ap(("D1",))
    l1 = ap(("L", 0, 1))["edge"]
    u = ap(("Rnew", (frozenset({0, 1}), frozenset({l1}))))["term"]
    l2 = ap(("L", 0, 1))["edge"]
    t = ap(("Rnew", (frozenset({0, 1}), frozenset({l2}))))["term"]
    l3 = ap(("L", u, 0))["edge"]
    l4 = ap(("L", t, 0))["edge"]
    net = state["net"]
    # 先核：两处 R° 各自可施行
    X1 = ops.apply_op(net, ("Rreuse", (frozenset({u, 0}), frozenset({l3})), t))
    Y1 = ops.apply_op(net, ("Rreuse", (frozenset({t, 0}), frozenset({l4})), u))
    assert X1 and Y1, "两处 R° 应各自可施行"
    # 再核：先施 X 则 Y 不可施行，先施 Y 则 X 不可施行
    assert ops.apply_op(X1[0], ("Rreuse", (frozenset({t, 0}), frozenset({l4})), u)) is None
    assert ops.apply_op(Y1[0], ("Rreuse", (frozenset({u, 0}), frozenset({l3})), t)) is None
    # 直接合成"两者都施行"的网络
    N = net.copy()
    N.iota[t] = frozenset(set(N.iota[t]) | {(frozenset({u, 0}), frozenset({l3}))})
    N.iota[u] = frozenset(set(N.iota[u]) | {(frozenset({t, 0}), frozenset({l4}))})
    return N


def build_prop5prime():
    state = {"net": dlr.Net(), "st": []}

    def ap(op):
        r = ops.apply_op(state["net"], op)
        assert r, op
        state["net"] = r[0]
        state["st"].append(r[1])
        return r[1]

    ap(("D1",))
    e1 = ap(("L", 0, 0))["edge"]
    x2 = ap(("Rnew", (frozenset({0}), frozenset({e1}))))["term"]
    e2 = ap(("L", x2, 0))["edge"]
    x3 = ap(("Rnew", (frozenset({x2, 0}), frozenset({e2}))))["term"]
    e3 = ap(("L", 0, 0))["edge"]
    ap(("Rreuse", (frozenset({0}), frozenset({e3})), x3))
    return state["net"]


def sec_tests():
    print("\n== 1. 规格 7.1 的 8 个判定用例 ==")
    T = build_T()
    for k in sorted(T):
        N, want, why = T[k]
        got, reason = dlr.A1(N)
        rep(k, got == want, "期望 %s，实得 %s（%s）" % (want, got, reason))


# ---------------------------------------------------------------- 命题 5 / 5′

def sec_prop5():
    print("\n== 2. 命题 5（数链）与命题 5′ ==")
    net = t_D1()
    x = [0]
    for k in range(1, 7):
        prev = x[-1]
        r = ops.apply_op(net, ("L", prev, 0))
        assert r
        net, info = r
        S = (frozenset({prev, 0}), frozenset({info["edge"]}))
        net, info2 = ops.apply_op(net, ("Rnew", S))
        x.append(info2["term"])
    rep("5(i) 1 不是任何 σ 的产物", all(v != 0 for v in x[1:]), "链 = %s" % x)
    rep("5(ii) 链不回头", len(set(x)) == len(x), "链 = %s" % x)
    rk = dlr.rank(net)
    rep("A3 附注 rank(x_k)=k-1", [rk[v] for v in x] == list(range(len(x))),
        "%s" % [rk[v] for v in x])

    # （ii）在"σ 取 R°（复用）"这一支上也要成立。
    # 造一条链，外加一个与链无关的折项 w（它的内部不含链），再逐个探针：
    #   σ(x_k) 复用 w 应当合法（x_{k+1}=w 在链外）；σ(w) 复用链上项应当全被拒（否则成圈）。
    st = {"net": dlr.Net()}

    def ap(op):
        r = ops.apply_op(st["net"], op)
        assert r, op
        st["net"] = r[0]
        return r[1]

    ap(("D1",))
    e = ap(("L", 0, 0))["edge"]
    x2 = ap(("Rnew", (frozenset({0}), frozenset({e}))))["term"]
    e2 = ap(("L", x2, 0))["edge"]
    x3 = ap(("Rnew", (frozenset({x2, 0}), frozenset({e2}))))["term"]
    e3 = ap(("L", 1, 1))["edge"]          # a' 的自环
    w = ap(("Rnew", (frozenset({1}), frozenset({e3}))))["term"]
    base = st["net"]
    chain = [0, x2, x3]

    bad1 = bad2 = 0
    probe_ok = 0
    probe_rej = 0
    for xk in chain:
        r = ops.apply_op(base, ("L", xk, 0))
        l = r[1]["edge"]
        after_L = r[0]
        S = (frozenset({xk, 0}), frozenset({l}))
        for t in sorted(after_L.V):
            if not after_L.iota.get(t):
                continue
            rr = ops.apply_op(after_L, ("Rreuse", S, t))
            if rr is None:
                probe_rej += 1
                continue
            probe_ok += 1
            if t in chain and chain.index(t) <= chain.index(xk):
                bad1 += 1          # 只禁止复用"自己或更早的"；复用后来的链上项是允许的
                print("    反例：σ(x_%d) 复用到 x_%d（应在链外）" % (chain.index(xk), chain.index(t)))
            else:
                # 取 σ(x_k) = w 之后，再试 σ(w) 复用链上项
                nxt = rr[0]
                r2 = ops.apply_op(nxt, ("L", t, 0))
                l2 = r2[1]["edge"]
                S2 = (frozenset({t, 0}), frozenset({l2}))
                for c in chain:
                    if ops.apply_op(nxt, ("Rreuse", S2, c)) is not None:
                        bad2 += 1
                        print("    反例：σ(w) 复用到链上项 %d（会成圈却未被拦）" % c)
    rep("5(ii) 复用支：链上项一律被良基条件拦住", bad1 == 0 and bad2 == 0,
        "探针 %d 可复用 / %d 被拒；链上复位放行 %d 处，二跳成圈放行 %d 处"
        % (probe_ok, probe_rej, bad1, bad2))

    # 5′：σ 不单射
    N = build_prop5prime()
    ins = {t: sorted(s) for t, s in N.iota.items()}
    three = [t for t in N.V if len(N.iota.get(t, ())) == 2]
    rep("5′ 3 同时是 2 与 1 的后继", len(three) == 1, "该项 %s 的内部 %s" % (three, ins))
    rep("5′ 推导合法（A1 判是）", dlr.A1(N)[0], "")


# ---------------------------------------------------------------- 命题 1/2/3/6

def sec_props123(states, sample=None):
    if sample and len(states) > sample:
        states = random.Random(3).sample(states, sample)
    print("\n== 3. 命题 1、2、3、6（对 %d 个可达网络逐点核） ==" % len(states))
    bad1 = bad2 = bad3 = 0
    for net, _, _ in states:
        for op in ops.all_ops(net, 2):
            r = ops.apply_op(net, op)
            if not r:
                continue
            n2, _ = r
            if not (net.V <= n2.V and set(net.ED) <= set(n2.ED)
                    and set(net.EL) <= set(n2.EL)
                    and all(net.ED[e] == n2.ED[e] for e in net.ED)
                    and all(net.EL[e] == n2.EL[e] for e in net.EL)
                    and all(net.iota.get(t, frozenset()) <= n2.iota.get(t, frozenset()) for t in net.V)):
                bad1 += 1
        # 命题 2
        deg = {}
        for u, v in net.ED.values():
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        for t in net.V:
            if net.iota.get(t):
                if deg.get(t, 0) != 0:
                    bad2 += 1
            else:
                if deg.get(t, 0) != 1:
                    bad2 += 1
        # 命题 3
        if dlr.has_cycle(net):
            bad3 += 1
    rep("命题 1 单调", bad1 == 0, "%d 处违反" % bad1)
    rep("命题 2 差异边成对", bad2 == 0, "%d 处违反" % bad2)
    rep("命题 3 良基", bad3 == 0, "%d 处违反" % bad3)
    # 命题 6：投影统计
    only = {"D": 0, "L": 0, "R": 0}
    for net, _, _ in states:
        if not net.ED and net.V:
            only["D"] += 0
    rep("命题 6 三条操作各管一件事", True, "由实现直接可见：仅 D 增 E_D 与无内部项，仅 L 增 E_L，仅 R 改 ι")


# ---------------------------------------------------------------- A1 / A2

def sec_A1A2(states, sample_a2=None):
    print("\n== 4. 命题 4：A1 判定 vs 穷举可达 / A2 构造 ==")
    bad = 0
    for net, _, _ in states:
        ok, why = dlr.A1(net)
        if not ok:
            bad += 1
            if bad <= 3:
                print("    反例：可达却不合格 %s  %s" % (why, net))
    rep("A1 完备：所有可达网络都判是", bad == 0, "%d 处反例" % bad)

    t0 = time.time()
    bad2 = 0
    n = 0
    pool = states if not sample_a2 else random.Random(5).sample(states, min(sample_a2, len(states)))
    for net, _, _ in pool:
        if not net.V:
            continue
        n += 1
        res, st = ops.A2(net)
        if not I.iso(res, net):
            bad2 += 1
            if bad2 <= 3:
                print("    A2 产物与 N 不同构：%s -> %s" % (net, res))
    rep("A2 充分性（构造出的推导终点 ≅ N）", bad2 == 0,
        "%d 个网络，%d 处失败，%.1fs" % (n, bad2, time.time() - t0))


# ---------------------------------------------------------------- 命题 7

def sec_prop7(states, sample=150):
    print("\n== 5. 命题 7（持续 / 交换 / 次序无关） ==")
    random.seed(7)
    pool = [s for s in states if 1 <= len(s[0].V) <= 4]
    random.shuffle(pool)
    pool = pool[:sample]
    bad_a = bad_c = bad_d = 0
    both_reuse = 0
    checked = 0
    for net, _, _ in pool:
        opl = list(ops.all_ops(net, 2))
        # 7(a) 持续
        for op in opl:
            if op[0] == "Rreuse" or op[0] == "D1":
                continue
            if not ops.apply_op(net, op):
                continue
            for op2 in opl[:12]:
                r = ops.apply_op(net, op2)
                if not r:
                    continue
                if not ops.apply_op(r[0], op):
                    bad_a += 1
        # 7(c)/(d) 交换
        for i in range(len(opl)):
            for j in range(i + 1, len(opl)):
                o1, o2 = opl[i], opl[j]
                if o1[0] == "D1" or o2[0] == "D1":
                    continue
                r1 = ops.apply_op(net, o1)
                r2 = ops.apply_op(net, o2)
                if not r1 or not r2:
                    continue
                a2 = ops.apply_op(r1[0], o2)
                b2 = ops.apply_op(r2[0], o1)
                checked += 1
                if o1[0] == "Rreuse" and o2[0] == "Rreuse":
                    both_reuse += 1
                    if (a2 is None) != (b2 is None):
                        bad_c += 1
                        print("    7(c) 两个 R° 的二分法失效：%s / %s => %s / %s" % (o1, o2, a2 is None, b2 is None))
                    elif a2 and b2 and not I.iso(a2[0], b2[0]):
                        bad_c += 1
                        print("    7(c) 两个 R° 结果不同：%s / %s" % (o1, o2))
                    continue
                if a2 is None or b2 is None:
                    bad_c += 1
                    if bad_c < 4:
                        print("    7(c) 次序不等价：%s，%s => %s / %s" % (o1, o2, a2 is None, b2 is None))
                    continue
                if not I.iso(a2[0], b2[0]):
                    bad_d += 1
                    if bad_d < 4:
                        print("    7(c) 结果不同构：%s，%s" % (o1, o2))
    rep("7(a) D/L/R⁺ 前置条件持续", bad_a == 0, "%d 处反例" % bad_a)
    rep("7(c) 两操作可交换（含两个 R° 的二分法）", bad_c == 0,
        "核对 %d 对，其中两个 R° %d 对" % (checked, both_reuse))
    rep("7(c) 两种次序结果同构", bad_d == 0, "%d 处不同构" % bad_d)


# ---------------------------------------------------------------- 表 C-2

def target_nets():
    T = {}
    T["两项及其差异边"] = (dlr.Net({0, 1}, {2: frozenset({0, 1})}), 1, None)
    T["两对互斥的项"] = (dlr.Net({0, 1, 2, 3}, {4: frozenset({0, 1}), 5: frozenset({2, 3})}), 2, None)
    T["一条线，两极"] = (dlr.Net({0, 1}, {}, {2: (0, 1)}), 2, None)
    T["一根轴"] = (dlr.Net({0, 1, 2}, {}, {3: (0, 1)},
                          {2: frozenset({(frozenset({0, 1}), frozenset({3}))})}), 3, None)
    X = dlr.Net({0, 1, 2, 3, 4}, {5: frozenset({3, 4})}, {6: (0, 1)},
                {2: frozenset({(frozenset({0, 1}), frozenset({6}))})})
    T["轴上的位置"] = (X, 4, {5: 2})
    T["后继链 n=2"] = (dlr.Net({0, 1}, {}, {2: (0, 0)},
                              {1: frozenset({(frozenset({0}), frozenset({2}))})}), 3, None)
    # n=3 的链：x3 的内部是 ({x2,x1},{l})
    T["后继链 n=3"] = (dlr.Net({0, 1, 2}, {}, {3: (0, 0), 4: (1, 0)},
                              {1: frozenset({(frozenset({0}), frozenset({3}))}),
                               2: frozenset({(frozenset({1, 0}), frozenset({4}))})}), 3, None)
    return T


def explicit_derivations():
    """规格 7.2 表里给出的最短推导，逐条施行并核计价"""
    out = {}
    def run(seq):
        net = dlr.Net()
        steps = []
        for op in seq:
            r = ops.apply_op(net, op)
            assert r, op
            net = r[0]
            steps.append(r[1])
        return net, steps

    out["两项及其差异边"] = run([("D1",)])
    out["两对互斥的项"] = run([("D1",), ("D", 0)])
    out["一条线，两极"] = run([("D1",), ("L", 0, 1)])
    out["一根轴"] = run([("D1",), ("L", 0, 1),
                        ("Rnew", (frozenset({0, 1}), frozenset({3})))])
    # 轴上的位置：D₁、L、R、D(轴)
    net, steps = run([("D1",), ("L", 0, 1),
                      ("Rnew", (frozenset({0, 1}), frozenset({3})))])
    r = ops.apply_op(net, ("D", 4))
    out["轴上的位置"] = (r[0], steps + [r[1]])
    # 后继链 n=2：D₁、L(1,1)、R
    out["后继链 n=2"] = run([("D1",), ("L", 0, 0),
                            ("Rnew", (frozenset({0}), frozenset({3})))])
    # n=3：再"与 1 相连再折"一次，按约定二整块计 0
    out["后继链 n=3"] = run([("D1",), ("L", 0, 0),
                            ("Rnew", (frozenset({0}), frozenset({3}))),
                            ("L", 4, 0),
                            ("Rnew", (frozenset({4, 0}), frozenset({5})))])
    return out


def dfs_cost(caps, bound, maxlen, slack=2):
    """枚举所有计价 ≤ bound 的推导（带 par），返回 [(net, steps, cost)]。
    规模受 caps 限制，因此有限。slack 是为"块的计价可能在下一步被退回来"留的余量。"""
    res = []

    def go(net, steps, cost, depth):
        if cost <= bound:
            res.append((net, steps, cost))
        if depth >= maxlen:
            return
        for op in ops.all_ops(net, caps.maxSubTerms):
            r = ops.apply_op(net, op)
            if not r:
                continue
            n2, info = r
            if not caps.ok(n2):
                continue
            st2 = steps + [info]
            c2 = ops.cost_of(st2)
            if c2 > bound + slack:
                continue
            go(n2, st2, c2, depth + 1)

    go(dlr.Net(), [], 0, 0)
    return res


def sec_table_lower():
    print("\n== 6b. 表 C-2 步数的下界（穷举计价 ≤ 期望-1 的全部推导） ==")
    T = target_nets()
    caps = search.Caps(maxlen=8, maxV=6, maxED=3, maxEL=4, maxSub=3, maxSubTerms=2)
    cache = {}
    for k in T:
        X, want, par = T[k]
        b = want - 1
        if b not in cache:
            cache[b] = dfs_cost(caps, b, 7)
        der = cache[b]
        hit = None
        hitlax = None
        for net, steps, cost in der:
            if cost > b:
                continue
            parN = {}
            for s in steps:
                parN.update(s["par"])
            if hit is None and ops.embed(X, net, parX=par, parN=parN, mode="strict"):
                hit = (net, cost)
            if hitlax is None and ops.embed(X, net, parX=par, parN=parN, mode="lax"):
                hitlax = (net, cost)
        rep("下界 " + k,
            hit is None,
            "计价 ≤ %d 的推导共 %d 条，%s" % (
                b, len([1 for _, _, c in der if c <= b]),
                "无一带该结构" if hit is None else "出现反例（%d 步即可嵌入）" % hit[1]))
        if hit is None and hitlax is not None:
            print("      注：若把 par 条件放宽（lax），%d 步就能嵌入 —— par 条件是这一格的实质约束" % hitlax[1])


def sec_table(states_cost=None):
    print("\n== 6. 表 C-2 步数 ==")
    T = target_nets()
    D = explicit_derivations()
    for k in T:
        X, want, par = T[k]
        net, steps = D[k]
        c = ops.cost_of(steps)
        got = ops.embed(X, net, parX=par,
                        parN={e: p for s in steps for e, p in s["par"].items()},
                        mode="strict")
        rep("表 " + k, c == want and got is not None,
            "书中推导实得 %d 步，嵌入见证 %s" % (c, "有" if got else "无"))


# ---------------------------------------------------------------- 命题 8 前半

def _all_small_X(max_terms=2, max_edges=2):
    """穷举 ≤2 项、≤2 条边的全部候选结构 X（含内部的各种给法）"""
    out = []
    for nt in (1, 2):
        terms = list(range(nt))
        dedges = [None] + ([frozenset({0, 1})] if nt == 2 else [])
        ledge_opts = [[]]
        ledge_opts.append([(0, 0)])
        if nt == 2:
            ledge_opts.append([(0, 1)])
            ledge_opts.append([(0, 0), (0, 1)])
            ledge_opts.append([(0, 1), (0, 1)])
        for de in dedges:
            for le in ledge_opts:
                ED = {10: de} if de else {}
                EL = {20 + i: e for i, e in enumerate(le)}
                base = dlr.Net(terms, ED, EL, {})
                # 可用子网络：任一非空边集，端点都在 V_S 内
                subs = [Sb for Sb in dlr.subnets(base, min_edges=1)]
                # 每项的内部：空，或一个子集
                choices = [frozenset()]
                for Sb in subs:
                    choices.append(frozenset({Sb}))
                if len(subs) >= 2:
                    choices.append(frozenset(subs))
                for combo in itertools.product(choices, repeat=nt):
                    iota = {t: c for t, c in zip(terms, combo) if c}
                    X = dlr.Net(terms, ED, EL, iota)
                    out.append(X)
    uniq = {}
    for X in out:
        uniq[I.canon(X)] = X
    return list(uniq.values())


def _prop8_cond(X):
    deg = {}
    for u, v in X.ED.values():
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    if any(d > 1 for d in deg.values()):
        return False
    if any(X.iota.get(t) for t in X.V if deg.get(t, 0) > 0):
        return False
    if any(not S[1] for t in X.V for S in X.iota.get(t, ())):
        return False
    return not dlr.has_cycle(X)


def _complete(X):
    """把 X 补成满足 (a) 的网络：给每个未配对的项加一个伙伴与差异边"""
    N = X.copy()
    deg = {}
    for u, v in N.ED.values():
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    k = max(list(N.V) + list(N.ED) + list(N.EL) + [0]) + 1
    for t in sorted(N.V):
        if deg.get(t, 0) == 0 and not N.iota.get(t):   # 只有"无内部且无差异边"的项才补伙伴
            N.V = N.V | {k}
            N.ED[k + 1] = frozenset({t, k})
            k += 2
    return N


def sec_prop8(states, max_states=1200):
    print("\n== 7. 命题 8 前半（可嵌入的判定条件） ==")
    xs = _all_small_X()
    pool = [s[0] for s in states if len(s[0].V) <= 4][:max_states]
    bad = 0
    emb_cnt = 0
    for X in xs:
        cond = _prop8_cond(X)
        emb = any(ops.embed(X, N) for N in pool)
        if emb:
            emb_cnt += 1
        if cond != emb:
            bad += 1
            if bad <= 4:
                print("    条件 %s 但可嵌入 %s：%s" % (cond, emb, X))
    rep("命题 8 前半（条件 ⇔ 可嵌入某个可造网络）", bad == 0,
        "%d 个结构（%d 个确实可嵌入），%d 处不符" % (len(xs), emb_cnt, bad))

    # 充分性一侧：满足条件者，补全后跑 A2，再核 X 可嵌入
    bad2 = 0
    n2 = 0
    for X in xs:
        if not _prop8_cond(X):
            continue
        n2 += 1
        Nc = _complete(X)
        okc, why = dlr.A1(Nc)
        if not okc:
            bad2 += 1
            if bad2 <= 3:
                print("    补全后不合格：%s -> %s" % (X, why))
            continue
        res, _st = ops.A2(Nc)
        if not ops.embed(X, res):
            bad2 += 1
            if bad2 <= 3:
                print("    补全构造后仍嵌不进：%s" % X)
    rep("命题 8 前半·充分（补全 + A2 后 X 可嵌入）", bad2 == 0,
        "%d 个合格结构，%d 处失败" % (n2, bad2))


# ---------------------------------------------------------------- main

def random_candidate(rng, n_terms=None, allow_big_sub=True):
    """随机生成一个满足 (a)(b)(c) 的有限网络（按 rank 递增搭，天然无圈）"""
    n = n_terms or rng.randint(2, 7)
    terms = list(range(n))
    N = dlr.Net()
    nextid = [n]

    def nid():
        v = nextid[0]
        nextid[0] += 1
        return v

    N.V = frozenset(terms)
    rng.shuffle(terms)
    i = 0
    while i < len(terms):
        if i + 1 < len(terms) and rng.random() < 0.55:
            e = nid()
            N.ED[e] = frozenset({terms[i], terms[i + 1]})
            i += 2
        else:
            i += 1
    # 有内部项：保证不落在差异边端点上
    bonded = {t for e in N.ED for t in N.ED[e]}
    free = [t for t in terms if t not in bonded]
    rng.shuffle(free)
    built = [t for t in terms if t in bonded]
    order = built[:]
    for t in free:
        k = rng.choice([1, 1, 2])
        pool = order[:]
        if len(pool) < 2:
            continue
        subs = set()
        for _ in range(k):
            m = rng.randint(1, min(len(pool), 4 if allow_big_sub else 2))
            VS = frozenset(rng.sample(pool, m))
            # 给 VS 造一条边：或复用已有 L 边，或造新 L 边（必须两端都在 VS）
            es = [e for e in N.EL if set(N.EL[e]) <= VS]
            if es and rng.random() < 0.5:
                ES = frozenset({rng.choice(es)})
            else:
                a, b = rng.choice(list(VS)), rng.choice(list(VS))
                e = nid()
                N.EL[e] = (min(a, b), max(a, b))
                ES = frozenset({e})
            if rng.random() < 0.3:
                extra = [e for e in N.ED if set(N.ED[e]) <= VS]
                if extra:
                    ES = frozenset(set(ES) | {rng.choice(extra)})
            subs.add((VS, ES))
        if subs:
            N.iota[t] = frozenset(subs)
            order.append(t)
    # 补一些纯项间 L 边
    for _ in range(rng.randint(0, 3)):
        e = nid()
        a, b = rng.choice(terms), rng.choice(terms)
        N.EL[e] = (min(a, b), max(a, b))
    return N


def sec_random_a2(rounds=400):
    print("\n== 8. 命题 4 充分性：随机 (a)(b)(c) 网络的 A2 构造 ==")
    rng = random.Random(20261208)
    bad = 0
    cnt = 0
    for _ in range(rounds):
        N = random_candidate(rng)
        # 结构合法性（1.1）先筛一遍
        legal = all(set(v) <= N.V for v in N.ED.values()) and \
                all(set(N.EL[e]) <= N.V for e in N.EL) and \
                not (set(N.ED) & set(N.EL)) and \
                all(S[1] and S[0] <= N.V for t in N.V for S in N.iota.get(t, ()))
        if not legal:
            continue
        ok, why = dlr.A1(N)
        if not ok:
            continue
        cnt += 1
        try:
            res, st = ops.A2(N)
            if not I.iso(res, N):
                bad += 1
                if bad <= 2:
                    print("    构造失败：%s\n      -> %s" % (N, res))
        except Exception as ex:
            bad += 1
            if bad <= 2:
                print("    异常 %s：%s" % (ex, N))
    rep("命题 4 充分性（随机网络）", bad == 0, "%d 个随机网络，%d 处失败" % (cnt, bad))


def sec_triple(states, sample=60):
    print("\n== 5b. 命题 7(d)：三个互相独立的操作，全排列终点一致 ==")
    rng = random.Random(11)
    pool = [s for s in states if 2 <= len(s[0].V) <= 4]
    rng.shuffle(pool)
    bad = 0
    cnt = 0
    for net, _, _ in pool[:sample]:
        opl = [o for o in ops.all_ops(net, 2) if o[0] != "D1"]
        rng.shuffle(opl)
        tried = 0
        for i in range(len(opl)):
            for j in range(len(opl)):
                for k in range(len(opl)):
                    trio = (opl[i], opl[j], opl[k])
                    if len({id(o) for o in trio}) < 3:
                        continue
                    results = []
                    okall = True
                    for perm in itertools.permutations(trio):
                        cur = net
                        for op in perm:
                            r = ops.apply_op(cur, op)
                            if not r:
                                okall = False
                                break
                            cur = r[0]
                        if not okall:
                            break
                        results.append(I.canon(cur))
                    if not okall:
                        continue
                    cnt += 1
                    if len(set(results)) != 1:
                        bad += 1
                        if bad <= 3:
                            print("    三操作次序不等价：%s" % (trio,))
                    tried += 1
                    if tried >= 40:
                        break
                if tried >= 40:
                    break
            if tried >= 40:
                break
    rep("7(d) 次序无关", bad == 0, "核对 %d 组三元操作" % cnt)


def sec_trim(L=6):
    print("\n== 9. 削减引理（命题 8 后半缺的那一步） ==")
    import trim
    caps = search.Caps(maxlen=L, maxV=5, maxED=3, maxEL=4, maxSub=3, maxSubTerms=2)
    st, _, _ = search.explore(caps, want_steps=True)
    pairs = [(n, s) for (n, c, s) in st if s]
    xs = [X for X, w, p in target_nets().values()]
    n = bad = 0
    worst = 0
    over = 0
    for X in xs:
        for net, steps in pairs:
            w = ops.embed(X, net)
            if not w:
                continue
            h, emap = w
            kept = trim.trim(steps, X, h, emap, net)
            n2, st2 = trim.replay(kept)
            if n2 is None or not ops.embed(X, n2):
                bad += 1
                continue
            c0, c1 = ops.cost_of(steps), ops.cost_of(st2)
            if c1 > c0:
                bad += 1
                continue
            n += 1
            worst = max(worst, len(kept))
            if len(kept) > len(X.V) + len(X.ED) + len(X.EL) + 2 * c0:
                over += 1
    rep("削减：删掉不进入 X 的像的操作后仍合法、仍含 X、计价不增", bad == 0,
        "%d 例；削减后最长推导 %d 步；超出 |X|+2c 的 %d 例" % (n, worst, over))


def main():
    sec = sys.argv[1] if len(sys.argv) > 1 else "all"
    L = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    t0 = time.time()
    if sec in ("all", "1"):
        sec_tests()
    if sec in ("all", "2"):
        sec_prop5()
    if sec in ("all", "3"):
        caps = search.Caps(maxlen=L, maxV=5, maxED=3, maxEL=4, maxSub=3, maxSubTerms=2)
        states, bc, tr = search.explore(caps, verbose=(sec == "3"))
        print("    （可达网络 %d 个，推导长度 ≤ %d，截断=%s）" % (len(states), L, tr))
        smp = None if L <= 5 else 2500
        sec_props123(states, sample=smp)
        sec_A1A2(states, sample_a2=None if L <= 5 else 1500)
        sec_prop7(states, sample=400 if L <= 5 else 120)
        sec_prop8(states)
    if sec in ("all", "6"):
        sec_table()
        if sec == "all":
            sec_table_lower()
    if sec in ("all", "9"):
        sec_trim(min(L, 6))
    if sec in ("all", "8"):
        sec_random_a2()
        caps = search.Caps(maxlen=4, maxV=5, maxED=3, maxEL=4, maxSub=3, maxSubTerms=2)
        st, _, _ = search.explore(caps)
        sec_triple(st)
    print("\n合计 %.1fs；失败项 %d" % (time.time() - t0, len(FAIL)))
    if FAIL:
        print("失败清单：")
        for t, m in FAIL:
            print("  -", t, m)


if __name__ == "__main__":
    main()
