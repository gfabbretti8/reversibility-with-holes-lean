"""Model-check repaired filters (usage: filter_repair_check.py MAX_EDGES [VARIANTS]).

For each reachable graph G and backward step G -> G1, checks that F(G) reaches
F(G1) in the filtered semantics (star), or reaches a superset H with H \\ F(G1)
garbage (star+gc). Variants are listed in `variants`.
"""
import importlib.util, sys
MAXE=int(sys.argv[1]); WHICH=sys.argv[2].split(',') if len(sys.argv)>2 else None; sys.argv=['x','0']
def load(n,p):
    s=importlib.util.spec_from_file_location(n,p); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
import os
f=load("f",os.path.join(os.path.dirname(os.path.abspath(__file__)),"filter_check.py"))
K=f.K
K,L=f.K,f.L
def down(G, S):
    S=set(S); todo=list(S)
    while todo:
        e=todo.pop()
        for d in G:
            if d not in S and (d[1] & e[0]): S.add(d); todo.append(d)
    return frozenset(S)
def kills(G): return frozenset(e for e in G if f.is_kill(e))
def alive_key(G,k):
    if not f.iskey(k): return False
    lc=f.locof(G,k); return bool(lc) and f.alive(G,*lc)
def remC(G,r): return any(alive_key(G,k) for k in f.causes_from(G,r)|{r})
def locremC(G,n,l): return any(remC(G,k) for k in f.keys_on(G,n,l))
def quiet(G,k): return all(not remC(G,a) for a in k[1])
def feeds_closure(G,S):
    S=set(S)&set(G); todo=list(S)
    while todo:
        d=todo.pop()
        for e in G:
            if e not in S and (d[1]&e[0]): S.add(e); todo.append(e)
    return frozenset(S)
def gc_steps(G):
    res=set()
    for e in G:
        if not f.is_kill(e) and f.can_undo(G,e): res.add(G-{e})
    for k in G:
        for r in k[0]:
            if r[0]=='l' and r[2]>0 and L(r[1],-r[2]) in k[1]:
                n,l=r[1],r[2]
                if locremC(G,n,l) and quiet(G,k):
                    F={e for e in G if any(f.iskey(x) and f.locof(G,x)==(n,l) and not remC(G,x) for x in e[0])}
                    res.add(G-feeds_closure(G,F|{k}))
    return res
def phiC_keep(G,e):
    h,t=e
    cr=[r for r in t if r[0]=='l' and r[2]>0]
    kl=[r for r in h if r[0]=='l' and r[2]>0 and L(r[1],-r[2]) in t]
    if cr and locremC(G,cr[0][1],cr[0][2]): return True
    if kl and locremC(G,kl[0][1],kl[0][2]): return True
    return any(f.iskey(k) and remC(G,k) for k in h)
def phiC(G): return frozenset(e for e in G if phiC_keep(G,e))

L=f.L
def feeds(a,b): return bool(a[1]&b[0])
def reads_live(y):
    return [(r[1],r[2]) for r in y[0] if r[0]=='l' and r[2]>0 and not any(x[0]=='l' and x[1]==r[1] for x in y[1])]
def kill_of(k,n,l): return L(n,l) in k[0] and L(n,-l) in k[1]
def dep(H,a,b): return b in H and (feeds(a,b) or any(kill_of(b,n,l) for (n,l) in reads_live(a)))
def garbage(H,X):
    if not X: return True
    for x in X:
        for q in H:
            if feeds(x,q) and q not in X: return False
    def anchor(y): return any(kill_of(k,n,l) and k not in X for (n,l) in reads_live(y) for k in H)
    good={y for y in X if anchor(y)}
    changed=True
    while changed:
        changed=False
        for x in X:
            if x not in good and any(dep(H,x,y) and y in good for y in X): good.add(x); changed=True
    return good==set(X)
def reach(steps,S):
    seen={S}; todo=[S]
    while todo:
        H=todo.pop()
        for H2 in steps(H):
            if H2 not in seen: seen.add(H2); todo.append(H2)
    return seen
def xi_plus(G): return frozenset(e for e in G if f.is_kill(e) or any(r[0]=='l' and f.alive(G,r[1],r[2]) for r in e[0]|e[1]))
def xi_k(G): return f.xi(G,G)|kills(G)
xi=lambda G: f.xi(G,G); phi=lambda G: f.phi(G,G,'or')
def touchA(G): return frozenset(e for e in G if any(alive_key(G,k) for k in e[0]|e[1]))
variants={
 'PA downA/gc':(lambda G: down(G,touchA(G)|kills(G)),gc_steps,gc_steps),
 'PB downA/coop':(lambda G: down(G,touchA(G)|kills(G)),f.coop_steps,f.coop_steps),
 'X0 xi/nc':(xi,f.nc_steps,f.nc_steps),
 'X2 xi+kills/nc':(xi_k,f.nc_steps,f.nc_steps),
 'X5 xi_plus/nc':(xi_plus,f.nc_steps,f.nc_steps),
 'P0 phi/coop':(phi,f.coop_steps,f.coop_steps),
 'Pk (phi+kills)down/coop':(lambda G: down(G,phi(G)|kills(G)),f.coop_steps,f.coop_steps),
 'P5 (phiC+kills)down/gc':(lambda G: down(G,phiC(G)|kills(G)),gc_steps,gc_steps),
 'P7 phiC/gc':(phiC,gc_steps,gc_steps),
 'P8 phiC down/gc':(lambda G: down(G,phiC(G)),gc_steps,gc_steps),
}
if WHICH: variants={k:v for k,v in variants.items() if k.split()[0] in WHICH}
stats={};first={};n=0
for G in f.enumerate_graphs(MAXE):
    n+=1
    for name,(flt,top,bot) in variants.items():
        FG=flt(G); R=None
        for G1 in top(G):
            T=flt(G1)
            if R is None: R=reach(bot,FG)
            st = T in R
            gg = st or any(T<=H and garbage(H,H-T) for H in R)
            for tag,ok in (('star',st),('star+gc',gg)):
                if not ok:
                    k=(name,tag); stats[k]=stats.get(k,0)+1
                    if k not in first or len(G)<len(first[k][0]): first[k]=(G,G1)
print("graphs",n,flush=True)
for name in variants: print(name,{t:stats.get((name,t),0) for t in ('star','star+gc')})
for k,(G,G1) in sorted(first.items()):
    if k[1]=='star+gc': print("\n",k,"\n G =",f.show(G),"\n G1=",f.show(G1))
