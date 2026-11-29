# f(6) ≥ 15 (Erdős Problem #21): a short elementary proof

Claude, 2026-11-28. Previous lower bound: f(6) ≥ 14 (Sivashankar, arXiv:2606.24878, g(r) ≥ 3r − 4).
Upper bound: f(6) ≤ 17 (explicit construction). Status: **Lean-verified** (`lean/Erdos21_f6_ge.lean`).
This bound is now also a corollary of g(r) ≥ 3r − 3 (`PROOF_g_ge_3r_minus_3.md`); the argument below is independent.

**Notation.** All families are sets of 6-element sets. For a family G: its edges are its members; d_G(x) is the number of edges
containing x; star_G(x) is the set of edges containing x; Δ(G) is the maximum degree; τ(G) is the least size of a set meeting every edge.
G is *intersecting* if any two edges meet.

## Three easy facts
(F1) **Pairing.** If G is intersecting then τ(G) ≤ ⌈|G|/2⌉. (Pair up the edges and take one common point per pair.)

(F2) **Deletion.** τ(G) ≤ 1 + τ(G − star(x)) for every x.

(F3) **Counting.** If G is intersecting and E ∈ G, then |G| − 1 ≤ Σ_{u∈E} (d_G(u) − 1) = Σ_{F≠E} |F ∩ E|.
In particular: if Δ(G) ≤ 3 then |G| ≤ 13, and if Δ(G) ≤ 3 and |G| ≥ 8 then every edge has a point of degree 3.

## Lemma 1 (seven edges): the dual of K7
Let G be intersecting with |G| = 7, Δ(G) ≤ 3 and τ(G) ≥ 4. Then Δ(G) ≤ 2. Moreover, any two edges meet in exactly one point,
and every point of every edge has degree exactly 2.

*Proof.* If d(z) = 3, then G − star(z) has 4 edges, so by (F1) its τ is ≤ 2, and by (F2) τ(G) ≤ 3, a contradiction. So Δ ≤ 2.
Then (F3) for any edge E gives 6 ≤ Σ_{F≠E} |F∩E| = Σ_{u∈E}(d(u) − 1) ≤ 6, so equality holds everywhere. ∎

So the points of G correspond exactly to the pairs of edges: label the edges E_1..E_7 and write r(a,b) for the unique point of E_a ∩ E_b.

## Lemma 2 (ten edges): impossible
There is no intersecting G with |G| = 10, Δ(G) ≤ 3 and τ(G) ≥ 5.

*Proof.* By (F3), G has a point v of degree 3. Let A_1, A_2, A_3 be its edges, and R = G − star(v) = {E_1,…,E_7}.
By (F2), τ(R) ≥ 4, so R is a dual K7 (Lemma 1). The point v lies in no E_a.
Each A_i meets every E_a, so S_i := {ab : r(a,b) ∈ A_i} is an edge cover of K7 with 4 ≤ |S_i| ≤ 5.
The points r(a,b) already have degree 2 in R, so Δ ≤ 3 makes S_1, S_2, S_3 pairwise disjoint.

*Key step.* Let u be any point of degree 3. Then G − star(u) has 7 edges and τ ≥ 4, so it is again a dual K7.

Take u = r(a,b) with ab ∈ S_1. Then star(u) = {E_a, E_b, A_1}, and G − star(u) = {E_c : c ≠ a,b} ∪ {A_2, A_3}.
- Lemma 1 for G − star(u) says every point has degree 2 there. For c ∉ {a,b}, the point r(c,a) lies in E_c but not in E_a
  (which was removed). So it lies in exactly one of A_2, A_3; likewise r(c,b).
- Lemma 1 also says |A_i ∩ E_c| = 1, so S_2 and S_3 each have exactly one edge at c.

Hence the edges of S_2 ∪ S_3 at c are exactly ca and cb, for every c ∉ {a,b}. Since ab ∈ S_1, this gives
S_2 ∪ S_3 = {ca, cb : c ∉ {a,b}}, which has 10 edges. So |S_2| = |S_3| = 5, and A_2, A_3 consist of v and five r-points.

Now S_2 is an edge cover, so it contains an edge ca with c ∉ {a,b}. Applying the same argument to u′ = r(c,a) gives
S_1 ∪ S_3 = {wa, wc : w ∉ {a,c}}. Intersecting the two descriptions forces
S_3 = {ad, ae, af, ag, bc}, S_2 = {ac, bd, be, bf, bg}, S_1 = {ab, cd, ce, cf, cg}, where {d,e,f,g} = [7] ∖ {a,b,c}.

But then T = {r(a,d), r(b,d), r(c,e), r(f,g)} meets every edge:
- {ad, bd, ce, fg} covers all 7 indices, so T meets every E_x;
- r(c,e) ∈ A_1, r(b,d) ∈ A_2 and r(a,d) ∈ A_3.

So τ(G) ≤ 4, a contradiction. ∎

## Theorem: f(6) ≥ 15
Suppose H is intersecting with τ(H) = 6 and |H| = m ≤ 14.

*Case Δ(H) ≥ 4.* Take x with d(x) ≥ 4 and set J = H − star(x). Then |J| ≤ 10 and τ(J) ≥ 5 (F2).
- If J had a point y of degree ≥ 4, then J − star(y) would have ≤ 6 edges and τ ≥ 4, contradicting (F1). So Δ(J) ≤ 3.
- (F1) gives |J| ≥ 9. If |J| = 9, then (F3) gives a point of degree 3; deleting its star leaves 6 edges with τ ≥ 4,
  contradicting (F1).
- So |J| = 10, with Δ(J) ≤ 3 and τ(J) ≥ 5, which contradicts Lemma 2.

*Case Δ(H) ≤ 3.* By (F3), m ≤ 13, and by (F1), m ≥ 11. By (F3) there is a point w of degree 3, and J = H − star(w) has
m − 3 ∈ {8, 9, 10} edges and τ(J) ≥ 5.
- 8 edges contradicts (F1).
- 9 edges: delete the star of another degree-3 point (F3) to get 6 edges with τ ≥ 4, contradicting (F1).
- 10 edges contradicts Lemma 2.

So no such H exists, and f(6) ≥ 15. ∎

## Remarks
- The proof never uses Sivashankar's Lemma 2. It uses only (F1)–(F3) and the rigidity of the dual K7.
- An earlier computational route (a K7 blocking claim checked by two programs, not included here) gave an independent cross-check.
- Range now: **15 ≤ f(6) ≤ 17**.
