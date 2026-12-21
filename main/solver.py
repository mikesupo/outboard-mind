# Claude, Outboard Mind Review 01. Two functions from check_outboard.py
import sys
def feasible(clues, nv, k, X, order):
    """Is there f: V -> [k] with every label used at most X times in every clue?
    Chronological backtracking, labels introduced in order (symmetry breaking)."""
    pos = {v: i for i, v in enumerate(order)}
    inc = [[] for _ in range(nv)]
    for ci, c in enumerate(clues):
        for v in c:
            inc[v].append(ci)
    cnt = [[0] * k for _ in clues]
    lab = [-1] * nv
    nodes = [0]
    sys.setrecursionlimit(10000)
    def rec(i, used):
        nodes[0] += 1
        if i == len(order):
            return True
        v = order[i]
        for j in range(min(k, used + 1)):
            if all(cnt[ci][j] < X for ci in inc[v]):
                for ci in inc[v]: cnt[ci][j] += 1
                lab[v] = j
                if rec(i + 1, max(used, j + 1)):
                    return True
                for ci in inc[v]: cnt[ci][j] -= 1
                lab[v] = -1
        return False
    r = rec(0, 0)
    return r, (list(lab) if r else None), nodes[0]

def exact_xstar(clues, recs, k):
    idx = {r: i for i, r in enumerate(sorted(recs, key=lambda r: (r[1], r[0])))}
    cl = [tuple(idx[r] for r in c) for c in clues]
    nv = len(idx); order = list(range(nv))
    m = len(cl[0]); tot = 0
    best = None
    for X in range(1, m + 1):
        ok, lab, nodes = feasible(cl, nv, k, X, order)
        tot += nodes
        if ok:
            # verify the witness independently
            assert all(max(sum(1 for v in c if lab[v] == j) for j in range(k)) <= X for c in cl)
            best = X; break
    return best, tot

