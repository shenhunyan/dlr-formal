# -*- coding: utf-8 -*-
"""
网络同构的规范形（规格 1.4）。

把网络展成一张带标号的"超图"：节点分四类
    T 项 / D 差异边 / L L 边 / S 子网络
关系标号：
    'e'   边—端点（L 自环记重数 2）
    'st'  子网络—项
    'se'  子网络—边
    'h'   项—其内部子网络
再做颜色精化 + 个体化回溯求规范形。规范形相同 ⇔ 同构。
"""
from collections import defaultdict


def _graph(N):
    terms = sorted(N.V)
    ti = {t: i for i, t in enumerate(terms)}
    de = sorted(N.ED)
    le = sorted(N.EL)
    subs = sorted({S for t in N.V for S in N.iota.get(t, ())})
    nT, nD, nL = len(terms), len(de), len(le)
    n = nT + nD + nL + len(subs)
    typ = ["T"] * nT + ["D"] * nD + ["L"] * nL + ["S"] * len(subs)
    adj = [defaultdict(int) for _ in range(n)]

    def add(u, v, rel, m=1):
        adj[u][(rel, v)] += m
        adj[v][(rel, u)] += m

    for i, e in enumerate(de):
        nid = nT + i
        for t in N.ED[e]:
            add(nid, ti[t], "e")
    for i, e in enumerate(le):
        nid = nT + nD + i
        u, v = N.EL[e]
        if u == v:
            add(nid, ti[u], "e", 2)
        else:
            add(nid, ti[u], "e")
            add(nid, ti[v], "e")
    sbase = nT + nD + nL
    sidx = {S: sbase + i for i, S in enumerate(subs)}
    dpos = {e: nT + i for i, e in enumerate(de)}
    lpos = {e: nT + nD + i for i, e in enumerate(le)}
    for S in subs:
        VS, ES = S
        nid = sidx[S]
        for t in sorted(VS):
            add(nid, ti[t], "st")
        for e in sorted(ES):
            add(nid, dpos[e] if e in N.ED else lpos[e], "se")
    for t in terms:
        for S in N.iota.get(t, ()):
            add(ti[t], sidx[S], "h")
    return n, typ, adj


def _compress(sigs):
    order = {s: i for i, s in enumerate(sorted(set(sigs)))}
    return [order[s] for s in sigs]


def _refine(n, adj, col):
    while True:
        sigs = [
            (col[v], tuple(sorted((rel, m, col[u]) for (rel, u), m in adj[v].items())))
            for v in range(n)
        ]
        new = _compress(sigs)
        if len(set(new)) == len(set(col)):
            return new
        col = new


def _initial(n, typ, adj):
    inv = []
    for v in range(n):
        degs = tuple(sorted((rel, m) for (rel, u), m in adj[v].items()))
        inv.append((typ[v], degs))
    return _compress(inv)


def _individualize(col, v):
    m = min(col)
    return [m - 1 if i == v else c for i, c in enumerate(col)]


def _cert(n, typ, adj, col):
    order = sorted(range(n), key=lambda i: (col[i], i))
    pos = {v: i for i, v in enumerate(order)}
    seq = []
    for v in order:
        nb = tuple(sorted((rel, pos[u], m) for (rel, u), m in adj[v].items()))
        seq.append((typ[v], nb))          # 类型必须进证书，否则 D 边与 L 边会混同
    return tuple(seq)


def canon(N):
    n, typ, adj = _graph(N)
    if n == 0:
        return ()
    col = _refine(n, adj, _initial(n, typ, adj))
    return _canon_rec(n, typ, adj, col)


def _canon_rec(n, typ, adj, col):
    col = _refine(n, adj, col)
    cells = defaultdict(list)
    for v in range(n):
        cells[col[v]].append(v)
    multi = sorted((c for c in cells.values() if len(c) > 1), key=lambda c: col[c[0]])
    if not multi:
        return _cert(n, typ, adj, col)
    # 分支单元须按"颜色序"取第一个，颜色本身是同构不变量；不能用原编号破并列
    cell = multi[0]
    best = None
    for v in cell:
        r = _canon_rec(n, typ, adj, _individualize(col, v))
        if best is None or r < best:
            best = r
    return best


def iso(N1, N2):
    return canon(N1) == canon(N2)
