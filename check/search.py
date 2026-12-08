# -*- coding: utf-8 -*-
"""可达状态搜索（广度优先，按同构去重，记录最小计价与操作序列）"""
import dlr
import ops
import isocanon as I


class Caps:
    def __init__(self, maxV=6, maxED=4, maxEL=5, maxSub=3, maxSubTerms=3, maxlen=5, maxstates=200000):
        self.maxV = maxV
        self.maxED = maxED
        self.maxEL = maxEL
        self.maxSub = maxSub
        self.maxSubTerms = maxSubTerms
        self.maxlen = maxlen
        self.maxstates = maxstates

    def ok(self, N):
        if len(N.V) > self.maxV or len(N.ED) > self.maxED or len(N.EL) > self.maxEL:
            return False
        if sum(len(v) for v in N.iota.values()) > self.maxSub:
            return False
        return True


def explore(caps, stop_cost=None, want_steps=False, verbose=False):
    """返回 (states, bycanon)

    states: [(net, cost, steps)]，按层展开；bycanon: canon -> (net, 最小 cost)
    """
    start = (dlr.Net(), 0, [])
    bycanon = {I.canon(start[0]): (start[0], 0)}
    states = [start]
    frontier = [start]
    truncated = False
    for depth in range(caps.maxlen):
        nxt = []
        for net, cost, steps in frontier:
            for op in ops.all_ops(net, caps.maxSubTerms):
                r = ops.apply_op(net, op)
                if not r:
                    continue
                n2, info = r
                if not caps.ok(n2):
                    continue
                if stop_cost is not None and ops.cost_of(steps + [info]) > stop_cost:
                    continue
                st2 = steps + [info] if want_steps else []
                c2 = ops.cost_of(st2) if want_steps else 0
                key = I.canon(n2)
                if key in bycanon:
                    old = bycanon[key]
                    if want_steps and c2 < old[1]:
                        bycanon[key] = (n2, c2, st2)
                    continue
                item = (n2, c2, st2)
                bycanon[key] = item
                states.append(item)
                nxt.append(item)
                if len(bycanon) > caps.maxstates:
                    truncated = True
                    nxt = []
                    break
            if truncated:
                break
        if verbose:
            print("  depth %d: 新增 %d，累计 %d" % (depth + 1, len(nxt), len(bycanon)))
        if not nxt or truncated:
            break
        frontier = nxt
    return states, bycanon, truncated
