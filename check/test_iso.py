# -*- coding: utf-8 -*-
"""规范形（同构判定）的自检：与暴力枚举同构交叉验证"""
import itertools
import random

import dlr
import isocanon as I


def brute_iso(A, B):
    """暴力同构：枚举项的双射 + 边的双射，核端点与 ι"""
    if (len(A.V) != len(B.V) or len(A.ED) != len(B.ED)
            or len(A.EL) != len(B.EL)):
        return False
    ta, tb = sorted(A.V), sorted(B.V)
    if len(set(map(frozenset, A.iota.values())) | set()) and False:
        pass
    # 子网络必须也一一对应：全局搜索成本高，这里只用于 <=6 项 <=4 边的小网络
    for perm in itertools.permutations(tb):
        h = dict(zip(ta, perm))
        # 候选边映射
        da, db = sorted(A.ED), sorted(B.ED)
        la, lb = sorted(A.EL), sorted(B.EL)
        # 按端点分组的自由度：逐条回溯
        edges = [("D", e) for e in da] + [("L", e) for e in la]
        target = {e: [] for e in edges}
        for kind, e in edges:
            if kind == "D":
                tgt = frozenset(h[u] for u in A.ED[e])
                cand = [f for f in db if B.ED[f] == tgt]
            else:
                u, v = A.EL[e]
                tgt = (min(h[u], h[v]), max(h[u], h[v]))
                cand = [f for f in lb if B.EL[f] == tgt]
            target[(kind, e)] = cand
        if any(not c for c in target.values()):
            continue
        stack = [(0, {})]
        while stack:
            i, em = stack.pop()
            if i == len(edges):
                good = True
                for x in ta:
                    for S in A.iota.get(x, ()):
                        VS, ES = S
                        img = (frozenset(h[y] for y in VS), frozenset(em[("D", e)] if e in A.ED else em[("L", e)] for e in ES))
                        if img not in B.iota.get(h[x], frozenset()):
                            good = False
                            break
                    if not good:
                        break
                if good and sum(len(A.iota.get(x, ())) for x in ta) == sum(len(B.iota.get(x, ())) for x in tb):
                    return True
                continue
            kind, e = edges[i]
            used = set(em.values())
            for f in target[(kind, e)]:
                if f in used:
                    continue
                em2 = dict(em)
                em2[(kind, e)] = f
                stack.append((i + 1, em2))
    return False


def rename(N, rng):
    new = rng.sample(range(100, 400), len(N.V))
    mp_t = {t: new[i] for i, t in enumerate(sorted(N.V))}
    k = [500]

    def newe():
        v = k[0]
        k[0] += 1
        return v

    em = {e: newe() for e in list(N.ED) + list(N.EL)}
    ED = {em[e]: frozenset(mp_t[u] for u in N.ED[e]) for e in N.ED}
    EL = {}
    for e in N.EL:
        u, v = N.EL[e]
        EL[em[e]] = (min(mp_t[u], mp_t[v]), max(mp_t[u], mp_t[v]))
    iota = {}
    for t, ss in N.iota.items():
        iota[mp_t[t]] = frozenset(
            (frozenset(mp_t[y] for y in S[0]), frozenset(em[e] for e in S[1])) for S in ss)
    return dlr.Net({mp_t[t] for t in N.V}, ED, EL, iota)


def random_net(rng, maxterms=5):
    n = rng.randint(1, maxterms)
    terms = list(range(n))
    ED, EL = {}, {}
    k = [n]

    def newe():
        v = k[0]
        k[0] += 1
        return v

    t2 = terms[:]
    rng.shuffle(t2)
    for i in range(0, len(t2) - 1, 2):
        if rng.random() < 0.75:
            ED[newe()] = frozenset({t2[i], t2[i + 1]})
    for _ in range(rng.randint(0, 3)):
        a, b = rng.choice(terms), rng.choice(terms)
        EL[newe()] = (min(a, b), max(a, b))
    N = dlr.Net(terms, ED, EL, {})
    # 加内部（保持无圈：只允许低项层加入）
    bonded = {t for e in ED for t in ED[e]}
    for t in terms:
        if t in bonded or not ED:
            continue
        if rng.random() < 0.4 and len(ED) + len(EL) > 0:
            VSc = [y for y in terms if y != t and not (y in bonded)]
            if len(VSc) < 1:
                continue
            VS = frozenset(rng.sample(VSc, rng.randint(1, len(VSc))))
            es = [e for e in ED if set(ED[e]) <= VS] + [e for e in EL if set(EL[e]) <= VS]
            if not es:
                continue
            N.iota[t] = frozenset({(VS, frozenset({rng.choice(es)}))})
    return N


def main(rounds=500):
    rng = random.Random(4242)
    bad = 0
    n_iso = 0
    n_neg = 0
    for i in range(rounds):
        A = random_net(rng)
        B = rename(A, rng)
        caeq = I.canon(A) == I.canon(B)
        ba = brute_iso(A, B)
        if caeq != ba:
            bad += 1
            if bad <= 3:
                print("MISMATCH canon=%s brute=%s\n  A=%s\n  B=%s" % (caeq, ba, A, B))
        if ba:
            n_iso += 1
        # 反向：改名后再动一小处，应当不同构（除非动完仍同构，交给暴力判定）
        C = rename(A, rng)
        ts = sorted(C.V)
        if len(ts) > 1 and C.EL:
            e = sorted(C.EL)[0]
            u, v = C.EL[e]
            w = [x for x in ts if x != u] or ts
            C.EL = dict(C.EL)
            C.EL[e] = (min(u, w[0]), max(u, w[0]))
        elif len(ts) > 2 and C.ED:
            e = sorted(C.ED)[0]
            u, v = sorted(C.ED[e])
            w = [x for x in ts if x not in (u, v)][0]
            C.ED = dict(C.ED)
            C.ED[e] = frozenset({u, w})
        cc = I.canon(C) == I.canon(A)
        bb = brute_iso(A, C)
        n_neg += 1
        if cc != bb:
            bad += 1
            if bad <= 3:
                print("MISMATCH(扰动) canon=%s brute=%s\n  A=%s\n  C=%s" % (cc, bb, A, C))
    print("正例 %d 对（%d 对确为同构），扰动 %d 例；不一致 %d 处" % (rounds, n_iso, n_neg, bad))


if __name__ == "__main__":
    main()
