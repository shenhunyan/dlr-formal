# -*- coding: utf-8 -*-
"""核验 R4 的推广闭式：

  对每个可嵌入的 X，  |X| = ceil(k/2) + |E_L| + sum|iota|,
  k = X 中 iota 为空的项数。

可嵌入的判据（(b)(c) 加上差异边是"无内部项上的匹配"）：
  (b) 每个内部子网络都含边；
  (c) ◁ 无圈；
  (a') 差异边两端都是无内部项，且每个项至多是一条差异边的端点。

做法：对每个候选 X，用穷举搜索求"含 X 的最短推导"的真实长度，与闭式比对。
用法： python closed_form.py [样本数]
"""
import sys
import random
import itertools

import dlr
import ops
import search

FAIL = []


def pred(X):
    """可嵌入判据；返回 (ok, 原因)"""
    for x in X.V:
        for S in X.iota.get(x, ()):
            if not S[1]:
                return False, "(b) 内部无边"
            if not dlr.is_sub(X, S):
                return False, "(b) 内部非子网络"
    if dlr.has_cycle(X):
        return False, "(c) 有圈"
    deg = {}
    for u, v in X.ED.values():
        for z in (u, v):
            deg[z] = deg.get(z, 0) + 1
    for z, d in deg.items():
        if d != 1:
            return False, "(a') 差异边度 %d" % d
        if X.iota.get(z):
            return False, "(a') 有内部项成了差异边端点"
    return True, "ok"


def formula(X):
    k = sum(1 for x in X.V if not X.iota.get(x))
    return (k + 1) // 2 + len(X.EL) + sum(len(v) for v in X.iota.values())


def brute(X, cap):
    """穷举长度 <= cap 的全部推导，返回含 X 的最短长度（无则 None）"""
    caps = search.Caps(maxV=len(X.V) + 2, maxED=max(2, len(X.ED) + 2),
                       maxEL=max(3, len(X.EL) + 2), maxSub=4, maxSubTerms=3,
                       maxlen=cap, maxstates=400000)
    states, _, trunc = search.explore(caps, want_steps=True)
    best = None
    for net, _, steps in states:
        if len(steps) > cap:
            continue
        if ops.embed(X, net):
            if best is None or len(steps) < best:
                best = len(steps)
    return best, trunc


def rand_net(rng):
    """随机造一个小网络：项 1..4 个，差异边成匹配，链接边 0..2，内部 0..2"""
    n = rng.randint(1, 4)
    V = list(range(n))
    perm = V[:]
    rng.shuffle(perm)
    ED, eid = {}, 0
    pairs = [(perm[i], perm[i + 1]) for i in range(0, n - 1, 2)]
    for (u, v) in pairs[:rng.randint(0, len(pairs))]:
        ED[eid] = frozenset({u, v})
        eid += 1
    EL = {}
    for _ in range(rng.randint(0, 2)):
        u, v = rng.choice(V), rng.choice(V)
        EL[eid] = (min(u, v), max(u, v))
        eid += 1
    N = dlr.Net(V, ED, EL)
    subs = [S for S in dlr.subnets(N, min_edges=1) if S[0]]
    rng.shuffle(subs)
    iota = {}
    for S in subs[:rng.randint(0, 2)]:
        t = rng.choice(V)
        iota.setdefault(t, set()).add(S)
    return dlr.Net(V, ED, EL, iota)


def fixed_cases():
    out = []
    out.append(("单项无边", dlr.Net({0})))
    d1 = dlr.Net({0, 1}, {2: frozenset({0, 1})})
    out.append(("D1 产物", d1))
    out.append(("两项一链边", dlr.Net({0, 1}, {}, {2: (0, 1)})))
    out.append(("三项孤立", dlr.Net({0, 1, 2})))
    n = dlr.Net({0, 1}, {2: frozenset({0, 1})}, {3: (0, 1)})
    out.append(("两项 差异+链", n))
    # 单项 + 自环内部
    n = dlr.Net({0}, {}, {1: (0, 0)}, {0: frozenset({(frozenset({0}), frozenset({1}))})})
    out.append(("单项自环内部", n))
    # 两项差异边 + 以该边为内部的第三项
    n = dlr.Net({0, 1, 2}, {3: frozenset({0, 1})}, {},
                {2: frozenset({(frozenset({0, 1}), frozenset({3}))})})
    out.append(("差异边折叠成项", n))
    return out


def main():
    want = int(sys.argv[1]) if len(sys.argv) > 1 else 120
    rng = random.Random(20261208)
    tested, skipped = 0, 0
    for name, X in fixed_cases():
        ok, why = pred(X)
        if not ok:
            print("  [跳过] %s：%s" % (name, why))
            continue
        f = formula(X)
        b, trunc = brute(X, f)
        good = (b == f) and not trunc
        print("  [%s] %-14s 闭式=%d 穷举=%s%s" %
              ("通过" if good else "反例", name, f, b, "（截断）" if trunc else ""))
        tested += 1
        if not good:
            FAIL.append((name, f, b))

    seen = set()
    tries = 0
    while tested < want and tries < 4000:
        tries += 1
        X = rand_net(rng)
        key = (tuple(sorted(X.V)), tuple(sorted((k, tuple(sorted(v))) for k, v in X.ED.items())),
               tuple(sorted(X.EL.items())), tuple(sorted((k, tuple(sorted(v))) for k, v in X.iota.items())))
        if key in seen:
            continue
        seen.add(key)
        ok, _ = pred(X)
        if not ok:
            skipped += 1
            continue
        f = formula(X)
        if f > 4:                      # 穷举上限，太长不测
            skipped += 1
            continue
        b, trunc = brute(X, f)
        if trunc:
            skipped += 1
            continue
        tested += 1
        if b != f:
            FAIL.append((X, f, b))
            print("  [反例] 闭式=%d 穷举=%s  %r" % (f, b, X))

    print("\n合计：%d 个可嵌入网络已核，跳过 %d，反例 %d" % (tested, skipped, len(FAIL)))
    if FAIL:
        for f in FAIL[:5]:
            print("   ", f)
    return 0 if not FAIL else 1


if __name__ == "__main__":
    sys.exit(main())
