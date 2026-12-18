"""Revival: undoing a failure can bring back a node killed by a forgotten process.

usage: revival_check.py [MAX_EDGES]

1. Replays an 11-edge run (⊥ creates n and m; a process on m forks; a forgotten
   process from n spawns to m and kills it; a remembered one returns to ⊥; n is
   killed) and shows that the repaired filter fails under the rule of
   CooperativeGC.lean: undoing n's failure revives m, and with it m's lost work.
2. Checks the fix, recursive forgetting (when the removed set contains the kill of
   m_g, it also removes the forgotten work of m_g), on that run and on all graphs
   up to MAX_EDGES.
"""
import sys; _MAX=int(sys.argv[1]) if len(sys.argv)>1 else 0
import sys, importlib.util
sys.argv=['x','0']
import os
spec=importlib.util.spec_from_file_location("r",os.path.join(os.path.dirname(os.path.abspath(__file__)),"filter_repair_check.py"))
src=open(spec.origin).read().split("stats={}")[0]
src=src.replace('os.path.dirname(os.path.abspath(__file__))','os.path.dirname(os.path.abspath(__file__))')
g={'__name__':'x','__file__':os.path.abspath(__file__)}; exec(src,g)
f=g['f']; K,L=f.K,f.L
print("LOCS",f.LOCS,"BOT",f.BOT)
B=f.BOT; n,m=[x for x in f.LOCS if x!=B][:2]
E=lambda h,t: (frozenset(h),frozenset(t))
seq=[E({K(0),L(B,1),L(n,0)},{K(2),L(n,1)}),
     E({K(1),L(B,1),L(m,0)},{K(3),L(m,1)}),
     E({K(3),L(m,1)},{K(4),K(5)}),
     E({K(2),L(n,1)},{K(6),K(7)}),
     E({K(6),L(n,1)},{K(8)}),
     E({K(8),L(m,1)},{K(9)}),
     E({K(9),L(m,1)},{K(10),L(m,-1)}),
     E({K(7),L(n,1)},{K(11),K(12)}),
     E({K(11),L(n,1)},{K(13)}),
     E({K(13),L(B,1)},{K(14)}),
     E({K(12),L(n,1)},{K(15),L(n,-1)})]
# replay (DFS over identical edges with different continuations)
def replay(G,procs,nxt,i):
    if i==len(seq): return G
    for (e2,newp,used,cnt) in f.successors(G,procs,nxt):
        if e2==seq[i]:
            p2=dict(procs)
            for u in (used if isinstance(used,tuple) else (used,)): del p2[u]
            p2.update(newp)
            r=replay(G|{e2},p2,nxt+cnt,i+1)
            if r is not None: return r
    return None
G=replay(frozenset(),{0:('at',B,1),1:('at',B,1)},2,0)
assert G is not None

for name,(flt,top,bot) in g['variants'].items():
    if name.split()[0]!='PA': continue
    FG=flt(G); R=g['reach'](bot,FG)
    for G1 in top(G):
        T=flt(G1)
        if not (T in R or any(T<=H and g['garbage'](H,H-T) for H in R)):
            print("rule of CooperativeGC: square fails; revived:",f.show(T-FG))

G_rev=None
for _n in ("down","kills","remC","locremC","quiet","feeds_closure","touchA"): globals()[_n]=g[_n]
def forgottenHC(G,n,l):
    # forgotten work of n_l, as in Lean's `Fgt`: edges involving a process located
    # at n_l and no remembered process
    out=set()
    for e in G:
        ks=[x for x in e[0]|e[1] if f.iskey(x)]
        if any(f.locof(G,x)==(n,l) for x in ks) and not any(remC(G,x) for x in ks): out.add(e)
    return out
def gc2_steps(G):
    res=set()
    for e in G:
        if not f.is_kill(e) and f.can_undo(G,e): res.add(G-{e})
    for k in G:
        for r in k[0]:
            if r[0]=='l' and r[2]>0 and L(r[1],-r[2]) in k[1]:
                n,l=r[1],r[2]
                if locremC(G,n,l) and quiet(G,k):
                    D=set(feeds_closure(G,{k}))
                    while True:
                        extra=set()
                        for kk in D:
                            for rr in kk[0]:
                                if rr[0]=='l' and rr[2]>0 and L(rr[1],-rr[2]) in kk[1]:
                                    extra|=forgottenHC(G,rr[1],rr[2])
                        D2=set(feeds_closure(G,D|extra))
                        if D2==D: break
                        D=D2
                    res.add(G-frozenset(D))
    return res
reach=g['reach']; garbage=g['garbage']
PA=lambda G: down(G,g['touchA'](G)|kills(G))
def check(G):
    FG=PA(G); R=None; bad=0
    for G1 in gc2_steps(G):
        T=PA(G1)
        if R is None: R=reach(gc2_steps,FG)
        if not (T in R or any(T<=H and garbage(H,H-T) for H in R)): bad+=1
    return bad
print('recursive forgetting, 11-edge run, failures:',check(G))
MAXE=_MAX
tot=0;n=0
for G in f.enumerate_graphs(MAXE):
    n+=1; b=check(G); tot+=b
    if b and tot==b: print("first fail:",f.show(G))
print("graphs",n,"fails",tot)
