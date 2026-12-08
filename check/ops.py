# -*- coding: utf-8 -*-
"""操作实例、计价（规格 4.2）、A2 构造（规格 6 节）、嵌入检查（规格 4.1）"""
import dlr
import isocanon as I

# ---------------------------------------------------------------- 操作实例

def apply_op(N, op):
    """返回 (N2, info) 或 None。info 记 par/新边/新项，供计价与嵌入用。"""
    k = op[0]
    if k == "D1":
        r = dlr.op_D1(N)
        if not r:
            return None
        N2, par = r
        return N2, {"op": op, "par": par, "edge": 2, "term": None,
                    "terms": tuple(sorted(N2.V))}
    if k == "D":
        r = dlr.op_D(N, op[1])
        if not r:
            return None
        N2, par = r
        newedge = (set(N2.ED) - set(N.ED)).pop()
        return N2, {"op": op, "par": par, "edge": newedge, "term": None,
                    "terms": tuple(sorted(set(N2.V) - set(N.V)))}
    if k == "L":
        r = dlr.op_L(N, op[1], op[2])
        if not r:
            return None
        N2, _ = r
        newedge = (set(N2.EL) - set(N.EL)).pop()
        return N2, {"op": op, "par": {}, "edge": newedge, "term": None}
    if k == "Rnew":
        r = dlr.op_Rnew(N, op[1])
        if not r:
            return None
        N2, _ = r
        newterm = (set(N2.V) - set(N.V)).pop()
        return N2, {"op": op, "par": {}, "edge": None, "term": newterm}
    if k == "Rreuse":
        r = dlr.op_Rreuse(N, op[1], op[2])
        if not r:
            return None
        N2, _ = r
        return N2, {"op": op, "par": {}, "edge": None, "term": op[2]}
    raise ValueError(op)


def all_ops(N, max_sub_terms=99):
    """枚举当前状态下全部可施行的操作实例（不做前置条件过滤，交给 apply_op）"""
    if not N.V:
        yield ("D1",)
        return
    for x in sorted(N.V):
        yield ("D", x)
    vs = sorted(N.V)
    for i, a in enumerate(vs):
        for b in vs[i:]:
            yield ("L", a, b)
    subs = [S for S in dlr.subnets(N, min_edges=1) if len(S[0]) <= max_sub_terms]
    for S in subs:
        yield ("Rnew", S)
        for t in vs:
            if N.iota.get(t):
                yield ("Rreuse", S, t)


# ---------------------------------------------------------------- 计价

def cost_of(steps):
    """规格 4.2：约定一（同输入 D 连续施行计 1 次）+ 约定二（重复的"先 L 后 R"块计 0）"""
    n = len(steps)
    charged = [1] * n
    lastD = None
    for i, st in enumerate(steps):
        op = st["op"]
        if op[0] == "D":
            if lastD == op[1]:
                charged[i] = 0
            lastD = op[1]
        else:
            lastD = None

    memo = {}

    def blk(i):
        """steps[i] 与其紧前 L 是否成块；成块则给出 (p, c, out, 前一块)"""
        if i in memo:
            return memo[i]
        memo[i] = None
        if i < 1:
            return None
        if steps[i]["op"][0] not in ("Rnew", "Rreuse"):
            return None
        if steps[i - 1]["op"][0] != "L":
            return None
        p, c = steps[i - 1]["op"][1], steps[i - 1]["op"][2]
        l = steps[i - 1]["edge"]
        S = steps[i]["op"][1]
        if S != (frozenset({p, c}), frozenset({l})):
            return None
        prev = blk(i - 2) if i >= 2 else None
        memo[i] = (p, c, steps[i]["term"], prev)
        return memo[i]

    for i in range(n):
        b = blk(i)
        if b and b[3] is not None and b[3][1] == b[1] and b[3][2] == b[0]:
            charged[i] = 0
            charged[i - 1] = 0
    return sum(charged)


# ---------------------------------------------------------------- A2

def A2(N, max_rank=None):
    """规格 6 节 A2：由满足 (a)(b)(c) 的 N 给出一条推导。返回 (net, steps)"""
    ok, why = dlr.A1(N)
    if not ok:
        raise ValueError("A2 输入不满足 (a)(b)(c): " + why)
    if not N.V:
        return dlr.Net(), []

    rk = dlr.rank(N)
    de = sorted(N.ED)
    le = sorted(N.EL)
    net = dlr.Net()
    steps = []
    m = {}          # N 的项 -> 构造出的项
    em = {}         # N 的边 -> 构造出的边

    # 1. 第一对与其余各对
    d0 = de[0]
    a, b = sorted(N.ED[d0])
    net, info = apply_op(net, ("D1",))
    steps.append(info)
    m[a], m[b] = 0, 1
    em[d0] = info["edge"]
    for d in de[1:]:
        base = set(net.V)
        net, info = apply_op(net, ("D", sorted(base)[0]))
        steps.append(info)
        new = sorted(set(net.V) - base)
        p, q = sorted(N.ED[d])
        m[p], m[q] = new[0], new[1]
        em[d] = info["edge"]

    def img(S):
        VS, ES = S
        return (frozenset(m[y] for y in VS), frozenset(em[e] for e in ES))

    # 2. 按层数处理
    for r in range(1, max(rk.values()) + 1):
        # (i) 补足两端层数都 < r 的 L 边
        for l in le:
            if l in em:
                continue
            u, v = N.EL[l]
            if rk[u] < r and rk[v] < r:
                net, info = apply_op(net, ("L", m[u], m[v]))
                steps.append(info)
                em[l] = info["edge"]
        # (ii) 层数为 r 的项
        for t in sorted(N.V):
            if rk[t] != r:
                continue
            for j, S in enumerate(sorted(N.iota.get(t, ()))):
                if j == 0:
                    net, info = apply_op(net, ("Rnew", img(S)))
                    m[t] = info["term"]
                else:
                    net, info = apply_op(net, ("Rreuse", img(S), m[t]))
                steps.append(info)

    # 3. 其余 L 边
    for l in le:
        if l in em:
            continue
        u, v = N.EL[l]
        net, info = apply_op(net, ("L", m[u], m[v]))
        steps.append(info)
        em[l] = info["edge"]

    return net, steps


# ---------------------------------------------------------------- 嵌入

def _edge_cands(X, N, h):
    """在给定项映射 h 下，X 的每条边可映到的 N 边（按类型与端点）"""
    cand = {}
    for e in sorted(X.ED):
        u, v = sorted(X.ED[e])
        tgt = frozenset({h[u], h[v]})
        cand[e] = [f for f in sorted(N.ED) if N.ED[f] == tgt]
    for e in sorted(X.EL):
        u, v = X.EL[e]
        tgt = (min(h[u], h[v]), max(h[u], h[v]))
        cand[e] = [f for f in sorted(N.EL) if N.EL[f] == tgt]
    return cand


def embed(X, N, parX=None, parN=None, mode="strict"):
    """X ↪ N？返回见证 (h, emap) 或 None。规格 4.1。"""
    import itertools
    Xt, Nt = sorted(X.V), sorted(N.V)
    if len(Xt) > len(Nt):
        return None
    if len(X.ED) > len(N.ED) or len(X.EL) > len(N.EL):
        return None
    for perm in itertools.permutations(Nt, len(Xt)):
        h = dict(zip(Xt, perm))
        cand = _edge_cands(X, N, h)
        edges = sorted(X.ED) + sorted(X.EL)
        # 边的单射回溯
        stack = [(0, {})]
        while stack:
            i, emap = stack.pop()
            if i == len(edges):
                # 内部包含关系
                good = True
                for x in Xt:
                    insN = N.iota.get(h[x], frozenset())
                    for S in X.iota.get(x, ()):
                        VS, ES = S
                        img = (frozenset(h[y] for y in VS), frozenset(emap[e] for e in ES))
                        if img not in insN:
                            good = False
                            break
                    if not good:
                        break
                if good and parX is not None:
                    for d in X.ED:
                        want = parX.get(d, "undef")
                        got = parN.get(emap[d], "undef") if parN else "undef"
                        if want == "undef":
                            if mode == "strict" and got != "undef":
                                good = False
                                break
                        else:
                            wv = want if want is None else h[want]
                            if got != wv:
                                good = False
                                break
                if good:
                    return h, emap
                continue
            e = edges[i]
            used = set(emap.values())
            for f in cand[e]:
                if f in used:
                    continue
                emap2 = dict(emap)
                emap2[e] = f
                stack.append((i + 1, emap2))
    return None
