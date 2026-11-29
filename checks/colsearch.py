# Residual cases of the "+3" refinement of Sivashankar's Lemma 2.
# U = [u] (unmatched points), t matched triples M_i = {3i,3i+1,3i+2}. Colour each pair of U with a C-point or None.
# (i)  in each F_i (pairs coloured from M_i) no two vertex-disjoint edges have different colours;
# (ii) every x in U sees >= t+2 distinct colours on its pairs.
# Prints whether such a colouring exists.
import itertools, sys
def search(u,t):
    P=list(itertools.combinations(range(u),2)); C=list(range(3*t))+[None]
    col={}
    def ok(p,c):
        if c is None: return True
        i=c//3
        for q,d in col.items():
            if d is not None and d//3==i and d!=c and not (set(p)&set(q)): return False
        return True
    def feasible():
        # each x must still be able to reach t+2 distinct colours
        for x in range(u):
            seen={col[p] for p in P if x in p and p in col and col[p] is not None}
            free=sum(1 for p in P if x in p and p not in col)
            if len(seen)+free < t+2: return False
        return True
    sol=[None]
    def rec(k):
        if k==len(P):
            sol[0]=dict(col); return True
        p=P[k]
        for c in C:
            if c is not None and k==0 and c!=0: continue   # symmetry: first pair gets colour 0 or None
            if ok(p,c):
                col[p]=c
                if feasible() and rec(k+1): return True
                del col[p]
        return False
    r=rec(0); print("u=%d t=%d: %s"%(u,t,"EXISTS "+str(sol[0]) if r else "none"),flush=True)
for u,t in [(5,2),(7,4),(7,3),(5,1),(9,6)][:int(sys.argv[1]) if len(sys.argv)>1 else 3]: search(u,t)
