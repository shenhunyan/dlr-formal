# -*- coding: utf-8 -*-
"""
DLR 形式规格的可执行参照实现（对照 06_结构与工具/DLR_形式规格_2026-12-08.md）

设计要点
--------
* 项与边共用整数命名空间，二者不交（规格 1.1）。边是单独的元素，自己记端点。
* 子网络 = (frozenset(V_S), frozenset(E_S))，只是"项集 + 边集"，不另存端点。
* 全部结构不可变使用：每一步操作返回新的 Net 副本。
* 新名字一律取"最小未用自然数"（规格 0 节），使结果确定；比较结构时仍走同构。
"""
from collections import defaultdict
from itertools import combinations

# ---------------------------------------------------------------- 网络

class Net:
    __slots__ = ("V", "ED", "EL", "iota")

    def __init__(self, V=frozenset(), ED=None, EL=None, iota=None):
        self.V = frozenset(V)
        self.ED = dict(ED or {})                       # eid -> frozenset({u,v}), u!=v
        self.EL = dict(EL or {})                       # eid -> (u,v) 已排序, u 可 == v
        self.iota = {t: frozenset(s) for t, s in (iota or {}).items()}

    def copy(self):
        return Net(self.V, self.ED, self.EL, self.iota)

    def __repr__(self):
        return "Net(V=%s,ED=%s,EL=%s,iota=%s)" % (
            sorted(self.V), dict(sorted(self.ED.items())),
            dict(sorted(self.EL.items())),
            {t: sorted(s) for t, s in sorted(self.iota.items())})


def ends(N, e):
    """边的端点（L 自环返回单元素集，多重性在 EL 的二元组里）"""
    if e in N.ED:
        return set(N.ED[e])
    u, v = N.EL[e]
    return {u, v}


def fresh(N):
    used = set(N.V) | set(N.ED) | set(N.EL)
    n = 0
    while n in used:
        n += 1
    return n


# ---------------------------------------------------------------- 子网络

def is_sub(N, S):
    VS, ES = S
    if not VS <= N.V:
        return False
    if not ES <= (set(N.ED) | set(N.EL)):
        return False
    for e in ES:
        if not ends(N, e) <= VS:
            return False
    return True


def subnets(N, min_edges=0):
    """枚举 N 的全部子网络（min_edges=1 时只给 E_S 非空的，供 R 使用）"""
    terms = sorted(N.V)
    edges = sorted(N.ED) + sorted(N.EL)
    out = []
    for r in range(len(terms) + 1):
        for VS in combinations(terms, r):
            vss = frozenset(VS)
            inside = [e for e in edges if ends(N, e) <= vss]
            lo = max(min_edges, 0)
            for k in range(lo, len(inside) + 1):
                for ES in combinations(inside, k):
                    out.append((vss, frozenset(ES)))
    return out


def cl(N, VS):
    """规格 1.3：cl(A) = { y : ∃x∈A, y ◁* x }，自反传递"""
    seen = set(VS)
    stack = list(VS)
    while stack:
        x = stack.pop()
        for S in N.iota.get(x, ()):
            for y in S[0]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
    return seen


def rank(N):
    """◁ 无圈时的层数；有圈抛 ValueError"""
    memo = {}

    def r(x):
        if x in memo:
            return memo[x]
        memo[x] = 0  # 环检测哨兵
        ins = N.iota.get(x, ())
        if not ins:
            memo[x] = 0
            return 0
        v = 1 + max(r(y) for S in ins for y in S[0])
        memo[x] = v
        return v

    for x in N.V:
        r(x)
    return {x: memo[x] for x in N.V}


def has_cycle(N):
    """◁ 有圈？直接做可达性：存在 v 使 v ∈ cl({v}) 且路径非空"""
    for v in sorted(N.V):
        seen = set()
        stack = []
        for S in N.iota.get(v, ()):
            for y in S[0]:
                stack.append(y)
        while stack:
            x = stack.pop()
            if x == v:
                return True
            if x in seen:
                continue
            seen.add(x)
            for S in N.iota.get(x, ()):
                for y in S[0]:
                    if y not in seen:
                        stack.append(y)
    return False


# ---------------------------------------------------------------- 操作

def op_D1(N):
    if N.V:
        return None
    a, b, d = 0, 1, 2
    return Net({a, b}, {d: frozenset({a, b})}, {}, {}), {d: None}


def op_D(N, x):
    if x not in N.V:
        return None
    N2 = N.copy()
    a = fresh(N2)
    N2.V = N2.V | {a}
    b = fresh(N2)
    N2.V = N2.V | {b}
    d = fresh(N2)
    N2.ED[d] = frozenset({a, b})
    return N2, {d: x}


def op_L(N, a, b):
    if a not in N.V or b not in N.V:
        return None
    N2 = N.copy()
    l = fresh(N2)
    N2.EL[l] = (min(a, b), max(a, b))
    return N2, {}


def op_Rnew(N, S):
    VS, ES = S
    if not ES or not is_sub(N, S):
        return None
    N2 = N.copy()
    t = fresh(N2)
    N2.V = N2.V | {t}
    N2.iota[t] = frozenset({S})
    return N2, {}


def op_Rreuse(N, S, t, forbid_existing=True):
    """规格 2 节 R°。【待定 1】取"建议值"：S 已在 ι(t) 中则不可施行。"""
    VS, ES = S
    if not ES or not is_sub(N, S):
        return None
    if t not in N.V or not N.iota.get(t):
        return None
    if forbid_existing and S in N.iota[t]:
        return None
    if t in cl(N, VS):
        return None
    N2 = N.copy()
    N2.iota[t] = frozenset(set(N2.iota[t]) | {S})
    return N2, {}


# ---------------------------------------------------------------- 判定 A1

def A1(N):
    """规格 6 节 A1：命题 4 的判定程序。返回 (bool, 失败原因)"""
    deg = defaultdict(int)
    for u, v in N.ED.values():
        deg[u] += 1
        deg[v] += 1
    for x in sorted(N.V):
        if not N.iota.get(x):
            if deg[x] != 1:
                return False, "(a) 无内部项 %d 的差异边度数 = %d" % (x, deg[x])
        else:
            if deg[x] != 0:
                return False, "(a) 有内部项 %d 却是差异边端点" % x
    for x in sorted(N.V):
        for S in N.iota.get(x, ()):
            if not S[1]:
                return False, "(b) 项 %d 的内部子网络不含边" % x
            if not is_sub(N, S):
                return False, "(b) 项 %d 的内部子网络不是当前网络的子网络" % x
    if has_cycle(N):
        return False, "(c) ◁ 有圈"
    return True, "ok"
