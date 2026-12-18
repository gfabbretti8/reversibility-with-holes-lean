"""Brute-force check of the thesis filter lemmas (Ch. 5, Lemmas 5.4.1 and 5.5.1) on small reachable graphs.

Resources: ('k', i) keys, ('l', n, lam) location incarnations.
Edge: (head: frozenset, tail: frozenset).
"""
import sys, itertools
from functools import lru_cache

BOT = 0
LOCS = [0, 1, 2]          # ⊥, n, m
MAXE = int(sys.argv[1]) if len(sys.argv) > 1 else 6
# 'net': a message in flight is in the network and counts as alive; default: the
# thesis' loc, which places it at its sender
MSG_ALIVE = len(sys.argv) > 2 and sys.argv[2] == 'net'
I0 = frozenset({('k', 0), ('k', 1), ('l', BOT, 1), ('l', 1, 0), ('l', 2, 0)})

def K(i): return ('k', i)
def L(n, l): return ('l', n, l)
def iskey(r): return r[0] == 'k'

# ---------- generation ----------
# state: graph (frozenset of edges), procs: dict key -> ('at', n, lam) | ('msg', m, home(n,lam)) | ('inert',)
def sigma(G):
    s = {BOT: 1}
    # latest incarnation value written for each loc: follow writes
    vals = {}
    for (h, t) in G:
        for r in t:
            if r[0] == 'l':
                n, l = r[1], r[2]
                # order: create writes gamma+1 > 0, kill writes -lam ; take the "latest" = max |l|, kill after create at same |l|
                key = (abs(l), 1 if l < 0 else 0)
                if n not in vals or key > vals[n][0]:
                    vals[n] = (key, l)
    for n, (_, l) in vals.items(): s[n] = l
    return s

def successors(G, procs, nxt):
    s = sigma(G)
    def alive(n, l): return l > 0 and s.get(n, 0) == l
    out = []
    act = [k for k, p in procs.items() if p[0] != 'inert']
    for k in act:
        p = procs[k]
        if p[0] == 'at':
            n, l = p[1], p[2]
            if not alive(n, l): continue
            # fork
            out.append(((frozenset({K(k), L(n, l)}), frozenset({K(nxt), K(nxt+1)})),
                        {nxt: ('at', n, l), nxt+1: ('at', n, l)}, k, 2))
            # spawn-c to any loc
            for m in LOCS:
                out.append(((frozenset({K(k), L(n, l)}), frozenset({K(nxt)})),
                            {nxt: ('msg', m, n, l)}, k, 1))
            # kill (⊥ cannot be killed)
            if n != BOT: out.append(((frozenset({K(k), L(n, l)}), frozenset({K(nxt), L(n, -l)})),
                        {nxt: ('inert',)}, k, 1))
            # create-s for dead m
            for m in LOCS:
                g = s.get(m, 0)
                if g <= 0:
                    out.append(((frozenset({K(k), L(n, l), L(m, g)}), frozenset({K(nxt), L(m, -g + 1)})),
                                {nxt: ('at', m, -g + 1)}, k, 1))
            # msg with another key on same loc (k < k2 to avoid dup)
            for k2 in act:
                if k2 > k and procs[k2][0] == 'at' and procs[k2][1:] == (n, l):
                    out.append(((frozenset({K(k), K(k2), L(n, l)}), frozenset({K(nxt), K(nxt+1)})),
                                {nxt: ('at', n, l), nxt+1: ('at', n, l)}, (k, k2), 2))
        elif p[0] == 'msg':
            m = p[1]
            g = s.get(m, 0)
            if g > 0:
                out.append(((frozenset({K(k), L(m, g)}), frozenset({K(nxt)})),
                            {nxt: ('at', m, g)}, k, 1))
            out.append(((frozenset({K(k)}), frozenset({K(nxt)})), {nxt: ('inert',)}, k, 1))
    return out

def enumerate_graphs(maxe):
    """Yield every reachable graph of at most `maxe` edges, once.

    Several states can share a graph: a message in flight does not record its
    target in the graph. States are therefore deduplicated on (graph, processes),
    graphs on the graph alone."""
    seen_states = set()
    seen_graphs = {frozenset()}
    procs0 = {0: ('at', BOT, 1), 1: ('at', BOT, 1)}
    frontier = [(frozenset(), procs0, 2)]
    yield frozenset()
    for depth in range(maxe):
        new = []
        for (G, procs, nxt) in frontier:
            for (e, newp, used, cnt) in successors(G, procs, nxt):
                G2 = G | {e}
                p2 = dict(procs)
                for u in (used if isinstance(used, tuple) else (used,)):
                    del p2[u]
                p2.update(newp)
                st = (G2, frozenset(p2.items()))
                if st in seen_states: continue
                seen_states.add(st)
                new.append((G2, p2, nxt + cnt))
                if G2 not in seen_graphs:
                    seen_graphs.add(G2)
                    yield G2
        frontier = new

# ---------- graph notions (mirror the Lean defs) ----------
def heads(G): return {r for (h, t) in G for r in h}
def produced(G): return {r for (h, t) in G for r in t}

def causes_from(G, a):
    """set of b with a ≺_G b"""
    res, todo = set(), [a]
    while todo:
        x = todo.pop()
        for (h, t) in G:
            if x in h:
                for y in t:
                    if y not in res:
                        res.add(y); todo.append(y)
    return res

def pcauses_from(G, a):
    res, todo = set(), [a]
    while todo:
        x = todo.pop()
        for (h, t) in G:
            if x in h:
                for y in t:
                    if iskey(y) and y not in res:
                        res.add(y); todo.append(y)
    return res

def killed(G, n, l):
    return l > 0 and any(L(n, l) in h and L(n, -l) in t for (h, t) in G)

def alive(G, n, l):
    return l > 0 and (L(n, l) in I0 or L(n, l) in produced(G)) and not killed(G, n, l)

def is_kill(e):
    h, t = e
    return any(r[0] == 'l' and r[2] > 0 and L(r[1], -r[2]) in t for r in h)

def read_locs_alive(G, e):
    h, t = e
    for r in h:
        if r[0] == 'l' and r[2] > 0 and not any(x[0] == 'l' and x[1] == r[1] for x in t):
            if not alive(G, r[1], r[2]): return False
    return True

def can_undo(G, e):
    return e in G and read_locs_alive(G, e) and all(not causes_from(G, a) for a in e[1])

def dead_locs(G):
    return {(r[1], r[2]) for (h, t) in G for r in h if r[0] == 'l' and killed(G, r[1], r[2])}

def Cons(G):
    out = set()
    for (n, l) in dead_locs(G):
        c = causes_from(G, L(n, l))
        for e in G:
            if e[1] & c: out.add(e)
    return frozenset(out)

def nc_steps(G):
    res = set()
    for e in G:
        if not is_kill(e) and can_undo(G, e): res.add(G - {e})
    res.add(G - Cons(G))
    return res

# ---------- ξ ----------
def xi_keep(Gidx, e):
    h, t = e
    # case 1: kill edge of n_l with no later incarnation caused by n_{-l}
    for r in h:
        if r[0] == 'l' and r[2] > 0 and L(r[1], -r[2]) in t:
            c = causes_from(Gidx, L(r[1], -r[2]))
            if not any(x[0] == 'l' and x[1] == r[1] for x in c):
                return True
    # case 2: no alive location in e  -> drop
    if not any(r[0] == 'l' and alive(Gidx, r[1], r[2]) for r in h | t):
        return False
    return True

def xi(Gidx, G): return frozenset(e for e in G if xi_keep(Gidx, e))

# ---------- cooperative ----------
def locof(G, k):
    if MSG_ALIVE and is_msg(G, k): return None   # in the network, on no node
    for (h, t) in G:
        if k in t:
            ls = [r for r in t if r[0] == 'l']
            if ls: return (ls[0][1], ls[0][2])
            hs = [r for r in h if r[0] == 'l']
            if hs: return (hs[0][1], hs[0][2])
            return None
    return None   # initial keys: no producer (Lean LocOf also undefined)

def producer(G, k):
    for e in G:
        if k in e[1]: return e
    return None

def is_msg(G, k):
    # produced by spawn-c: one located process in, one key out, one location read
    e = producer(G, k)
    if e is None: return False
    hk = [r for r in e[0] if iskey(r)]
    if len(hk) == 1 and len([r for r in e[0] if r[0] == 'l']) == 1 and len(e[1]) == 1 and iskey(next(iter(e[1]))):
        return not is_msg(G, hk[0])   # an arrival consumes a message
    return False

def remembered(G, k):
    for k2 in pcauses_from(G, k):
        if MSG_ALIVE and is_msg(G, k2): return True
        lc = locof(G, k2)
        if lc and alive(G, *lc): return True
    return False

def keys_on(G, n, l):
    return {r for (h, t) in G for r in t if iskey(r) and locof(G, r) == (n, l)}

def loc_remembered(G, n, l):
    return any(remembered(G, k) for k in keys_on(G, n, l))

def forgotten(G, n, l):
    # the thesis' F: edges mentioning (head or tail) a forgotten key located at n_l
    return frozenset(e for e in G if any(iskey(k) and locof(G, k) == (n, l) and not remembered(G, k) for k in e[0] | e[1]))

def cons_of(G, n, i):
    c = causes_from(G, L(n, i))
    return frozenset(e for e in G if e[1] & c)

def coop_steps(G):
    res = set()
    for e in G:
        if not is_kill(e) and can_undo(G, e): res.add(G - {e})
    for k in G:
        h, t = k
        for r in h:
            if r[0] == 'l' and r[2] > 0 and L(r[1], -r[2]) in t:
                n, l = r[1], r[2]
                lmax = max([x[2] for (hh, tt) in G for x in hh | tt if x[0] == 'l' and x[1] == n] + [l])
                if loc_remembered(G, n, l) and not any(loc_remembered(G, n, l2) for l2 in range(l + 1, lmax + 1)):
                    res.add(((G - forgotten(G, n, l)) - {k}) - cons_of(G, n, -l))
    return res

def phi_keep(Gidx, e, mode):
    h, t = e
    cr = [r for r in t if r[0] == 'l' and r[2] > 0]       # create writes m_{g+1}
    kl = [r for r in h if r[0] == 'l' and r[2] > 0 and L(r[1], -r[2]) in t]
    head_rem = any(iskey(k) and remembered(Gidx, k) for k in h)
    if cr:
        c = loc_remembered(Gidx, cr[0][1], cr[0][2])
        return (c or head_rem) if mode == 'or' else c
    if kl:
        c = loc_remembered(Gidx, kl[0][1], kl[0][2])
        return (c or head_rem) if mode == 'or' else c
    return head_rem

def phi(Gidx, G, mode): return frozenset(e for e in G if phi_keep(Gidx, e, mode))

# ---------- checks ----------
def star(steps, G, target, maxd=8):
    seen, todo = {G}, [G]
    while todo:
        x = todo.pop()
        if x == target: return True
        for y in steps(x):
            if y not in seen and target <= y:
                seen.add(y); todo.append(y)
    return False

def show(G):
    def r(x): return f"κ{x[1]}" if x[0] == 'k' else f"{'⊥nm'[x[1]]}{x[2]}"
    return "  ".join("⟨" + ",".join(sorted(map(r, h))) + " ↠ " + ",".join(sorted(map(r, t))) + "⟩" for (h, t) in sorted(G, key=lambda e: min(x[1] for x in e[1] if x[0]=='k')))

stats = {}
first = {}
def record(name, G, extra=""):
    stats[name] = stats.get(name, 0) + 1
    if name not in first or len(G) < len(first[name][0]):
        first[name] = (G, extra)

n = 0
for G in enumerate_graphs(MAXE):
    n += 1
    xG = xi(G, G)
    # Lemma: C(ξ_G(G)) = ξ_G(C(G))
    if Cons(xG) != xi(G, Cons(G)): record("xi_cons_commute", G)
    for G1 in nc_steps(G):
        xG1 = xi(G1, G1)
        one = xG1 in nc_steps(xG)
        refl = one or xG1 == xG
        st = star(nc_steps, xG, xG1)
        if not one: record("xi_square_1step", G, show(G1))
        if not refl: record("xi_square_refl", G, show(G1))
        if not st: record("xi_square_star", G, show(G1))
        if not (xi(G, G1) == xi(G1, G1)): record("xi_coherence(G1 vs G)", G, show(G1))
    for mode in ('or', 'xor'):
        pG = phi(G, G, mode)
        for G1 in coop_steps(G):
            pG1 = phi(G1, G1, mode)
            one = pG1 in coop_steps(pG)
            refl = one or pG1 == pG
            st = star(coop_steps, pG, pG1)
            if not one: record(f"phi[{mode}]_square_1step", G, show(G1))
            if not refl: record(f"phi[{mode}]_square_refl", G, show(G1))
            if not st: record(f"phi[{mode}]_square_star", G, show(G1))

print("graphs checked:", n, "max edges", MAXE)
for k in sorted(stats):
    G, extra = first[k]
    print(f"\n== {k}: {stats[k]} failures; smallest ({len(G)} edges):\n  G  = {show(G)}\n  G1 = {extra}")
