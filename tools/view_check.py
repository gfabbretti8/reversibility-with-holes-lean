"""Brute-force check of the view squares (RevHoles/Unified.lean).

usage: view_check.py [MAX_EDGES]

For every reachable graph Ψ of at most MAX_EDGES edges (three locations, two
processes on ⊥) and every backward step Ψ ↜ Ψ' = Ψ \\ D, checks the statement of
`view_square_nc` and `view_square_coop`: with H = 𝒱(Ψ) \\ D,

  * 𝒱(Ψ) reaches H in at most one step of the same semantics,
  * 𝒱(Ψ') ⊆ H,
  * H \\ 𝒱(Ψ') is garbage: nothing outside it reads from it, and each of its
    edges reads a live location whose failure H keeps outside it.

It also replays two runs that justify the design of the cooperative rule:

  * revival (11 edges): with the rule of CooperativeGC.lean, undoing n's failure
    removes the kill of m by a forgotten process, and m's lost work comes back;
  * message (13 edges): recursive forgetting fails if "work at m" means work by a
    process *located* at m (a message is located at its sender); it holds if it
    means work *done* at m, as in `Fgt`.
"""
import os, sys
_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4
sys.argv = ['x', '0']
_src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "filter_check.py")).read()
exec(_src.split("stats = {}")[0])

# ---------- the view ----------
def seed(G, e):
    return is_kill(e) or any(r[0] == 'l' and r[2] > 0 and not killed(G, r[1], r[2])
                             for r in e[0] | e[1])

def view(G):
    V = {e for e in G if seed(G, e)}
    while True:
        more = {d for d in G if d not in V and any(d[1] & q[0] for q in V)}
        if not more: return frozenset(V)
        V |= more

# ---------- remembering (RememberedC) ----------
def alive_key(G, k): return iskey(k) and (lambda l: l is not None and alive(G, *l))(locof(G, k))
def remC(G, r): return any(alive_key(G, k) for k in causes_from(G, r) | {r})
def quiet(G, k): return all(not remC(G, a) for a in k[1])
def loc_remC(G, n, l): return any(remC(G, k) for k in keys_on(G, n, l))

def feeds_closure(G, D):
    D = set(D)
    while True:
        more = {e for e in G if e not in D and any(d[1] & e[0] for d in D)}
        if not more: return D
        D |= more

def kill_locs(e):
    return [(r[1], r[2]) for r in e[0] if r[0] == 'l' and r[2] > 0 and L(r[1], -r[2]) in e[1]]

# ---------- cooperative rules ----------
def fgt_site(G, m, g):      # Fgt: work done at m_g whose outputs nobody remembers
    return {e for e in G if L(m, g) in e[0] and not any(remC(G, a) for a in e[1])}

def fgt_located(G, m, g):   # rejected: work by a process located at m_g, none remembered
    out = set()
    for e in G:
        ks = [x for x in e[0] | e[1] if iskey(x)]
        if any(locof(G, x) == (m, g) for x in ks) and not any(remC(G, x) for x in ks): out.add(e)
    return out

def rclosure(G, k, fgt, recursive=True):
    D = feeds_closure(G, {k})
    if not recursive:   # rule of CooperativeGC.lean: only the forgotten work of n_l
        for (n, l) in kill_locs(k): D = feeds_closure(G, D | fgt(G, n, l))
        return frozenset(D)
    while True:
        extra = set()
        for kk in D:
            for (m, g) in kill_locs(kk): extra |= fgt(G, m, g)
        D2 = feeds_closure(G, D | extra)
        if D2 == D: return frozenset(D)
        D = D2

def coop_rule(fgt, recursive=True):
    def steps(G):
        res = set()
        for e in G:
            if not is_kill(e) and can_undo(G, e): res.add(G - {e})
        for k in G:
            for (n, l) in kill_locs(k):
                if loc_remC(G, n, l) and quiet(G, k): res.add(G - rclosure(G, k, fgt, recursive))
        return res
    return steps

coopR = coop_rule(fgt_site)

# ---------- the square ----------
def reads_live(y):
    return [(r[1], r[2]) for r in y[0] if r[0] == 'l' and r[2] > 0
            and not any(t[0] == 'l' and t[1] == r[1] for t in y[1])]

def garbage(H, X):
    if not X <= H: return False
    if any(x[1] & q[0] and q not in X for x in X for q in H): return False
    return all(any(L(n, l) in k[0] and L(n, -l) in k[1]
                   for (n, l) in reads_live(x) for k in H - X) for x in X)

def square(steps, G, G1):
    V = view(G)
    H = V - (G - G1)
    T = view(G1)
    return (H == V or H in steps(V)) and T <= H and garbage(H, H - T)

def replay(seq):
    def go(G, procs, nxt, i):
        if i == len(seq): return G
        for (e2, newp, used, cnt) in successors(G, procs, nxt):
            if e2 == seq[i]:
                p2 = dict(procs)
                for u in (used if isinstance(used, tuple) else (used,)): del p2[u]
                p2.update(newp)
                r = go(G | {e2}, p2, nxt + cnt, i + 1)
                if r is not None: return r
        return None
    G = go(frozenset(), {0: ('at', BOT, 1), 1: ('at', BOT, 1)}, 2, 0)
    assert G is not None, "run not replayable"
    return G

def fails(steps, G): return sum(1 for G1 in steps(G) if not square(steps, G, G1))

E = lambda h, t: (frozenset(h), frozenset(t))
B = BOT; n, m = [x for x in LOCS if x != B][:2]
revival = replay([
    E({K(0), L(B, 1), L(n, 0)}, {K(2), L(n, 1)}), E({K(1), L(B, 1), L(m, 0)}, {K(3), L(m, 1)}),
    E({K(3), L(m, 1)}, {K(4), K(5)}), E({K(2), L(n, 1)}, {K(6), K(7)}),
    E({K(6), L(n, 1)}, {K(8)}), E({K(8), L(m, 1)}, {K(9)}),
    E({K(9), L(m, 1)}, {K(10), L(m, -1)}), E({K(7), L(n, 1)}, {K(11), K(12)}),
    E({K(11), L(n, 1)}, {K(13)}), E({K(13), L(B, 1)}, {K(14)}),
    E({K(12), L(n, 1)}, {K(15), L(n, -1)})])
message = replay([
    E({K(0), L(B, 1)}, {K(2), K(3)}), E({K(2), L(B, 1), L(m, 0)}, {K(4), L(m, 1)}),
    E({K(1), L(B, 1), L(n, 0)}, {K(5), L(n, 1)}), E({K(3), L(B, 1)}, {K(6)}),
    E({K(6), L(m, 1)}, {K(7)}), E({K(5), L(n, 1)}, {K(8), K(9)}),
    E({K(8), L(n, 1)}, {K(10)}), E({K(10), L(m, 1)}, {K(11)}),
    E({K(11), L(m, 1)}, {K(12), L(m, -1)}), E({K(9), L(n, 1)}, {K(13), K(14)}),
    E({K(13), L(n, 1)}, {K(15)}), E({K(15), L(B, 1)}, {K(16)}),
    E({K(14), L(n, 1)}, {K(17), L(n, -1)})])

print("revival run (11 edges): rule of CooperativeGC fails",
      fails(coop_rule(fgt_located, recursive=False), revival), "| recursive forgetting fails",
      fails(coopR, revival))
print("message run (13 edges): forgetting by location fails", fails(coop_rule(fgt_located), message),
      "| forgetting by site fails", fails(coopR, message))

stats = {'graphs': 0, 'steps nc': 0, 'steps co': 0, 'fail nc': 0, 'fail co': 0,
         'exact nc': 0, 'exact co': 0}
for G in enumerate_graphs(_MAX):
    stats['graphs'] += 1
    for name, steps in (('nc', nc_steps), ('co', coopR)):
        for G1 in steps(G):
            stats['steps ' + name] += 1
            if not square(steps, G, G1):
                stats['fail ' + name] += 1
                if stats['fail ' + name] == 1: print("first failure", name, show(G), "->", show(G1))
            elif view(G) - (G - G1) == view(G1):
                stats['exact ' + name] += 1
print("up to", _MAX, "edges:", stats)
