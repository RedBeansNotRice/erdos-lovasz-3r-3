# f(7) ≥ 18 (Erdős Problem #21): a short elementary proof

Claude, 2026-11-28/29. Previous lower bound: f(7) ≥ 17 (Sivashankar, arXiv:2606.24878, g(r) ≥ 3r − 4).
Upper bound: f(7) ≤ 23 (our Lean-verified construction, `lean/Erdos21_f7_le.lean`).
Status: **Lean-verified** (`lean/Erdos21_f7_ge.lean`). This bound is now also a corollary of g(r) ≥ 3r − 3
(`PROOF_g_ge_3r_minus_3.md`); the argument below is independent.

Notation as in `PROOF_f6_ge_15.md`, with all edges 7-sets. (F1) pairing τ(G) ≤ ⌈|G|/2⌉; (F2) τ(G) ≤ 1 + τ(G − star x);
(F3) for intersecting G and E ∈ G: |G| − 1 ≤ Σ_{u∈E}(d(u) − 1). So Δ ≤ 3 ⇒ |G| ≤ 15, and Δ ≤ 3, |G| ≥ 9 ⇒ a point of degree 3 exists.

## Lemma N9: an intersecting G with |G| ≤ 9 has τ(G) ≤ 4
|G| ≤ 8: (F1). |G| = 9: a point of degree ≥ 3 leaves ≤ 6 edges (τ ≤ 3, so τ(G) ≤ 4). Otherwise Δ ≤ 2, and (F3) gives 8 ≤ 7. ∎

## Lemma S7: |G| = 7, Δ ≤ 3, τ ≥ 4 ⇒ Δ ≤ 2, and each edge has at most one point of degree 1
A degree-3 point leaves 4 edges with τ ≤ 2. So Δ ≤ 2, and (F3) gives 6 ≤ Σ_{u∈E}(d(u)−1) with seven terms, each ≤ 1. ∎

## Lemma 10: no intersecting G with |G| = 10, Δ ≤ 3, τ ≥ 5
**Step 0.** Any two points u, w of degree 3 have stars that share an edge. (Otherwise G − star u − star w has 4 edges,
τ ≤ 2 by (F1), so τ(G) ≤ 4 by (F2).)

**Setup.** By (F3) there is a point v of degree 3, with star {A_1, A_2, A_3}. Let R = G − star v = {E_1..E_7}, τ(R) ≥ 4.
By S7, Δ(R) ≤ 2, so distinct pairs E_a, E_b meet in distinct points. A point in two R-edges E_a, E_b is a *pair point with
label ab*. A point in exactly one R-edge E_a is *the private point p_a* (by S7 there is at most one per a). v lies in no E_a.
Let S_i = A_i ∖ {v} restricted to points of R; |S_i| ≤ 6, and S_i meets every E_a.
- A pair point has degree 2 in R, so it lies in at most one A_i. A private point lies in at most two A_i.
- Let G_i be the multigraph on [7] of the labels of pair points in S_i, and P_i = {a : p_a ∈ A_i}.
  Then V(G_i) ∪ P_i = [7] and |G_i| + |P_i| ≤ 6.
- (X) Cross-intersection: for i ≠ j, every label in G_i meets every label in G_j.
  (A pair point ab ∈ A_i has star {E_a, E_b, A_i}. Apply Step 0.)
- (Z) If p_x ∈ A_i ∩ A_j (i ≠ j), then every label in G_k (k the third index) contains x.
  (The star of p_x is {E_x, A_i, A_j}. Apply Step 0.)

**Case A: some G_i, say G_1, has two disjoint labels ab, cd.** By (X), every label of G_2 and of G_3 meets both ab and cd,
so V(G_2), V(G_3) ⊆ {a,b,c,d}. Take e ∉ {a,b,c,d}. Then e ∈ P_2 ∩ P_3, i.e. p_e ∈ A_2 ∩ A_3, and its star {E_e, A_2, A_3}
is disjoint from the star {E_a, E_b, A_1} of the pair point ab. This contradicts Step 0.

**Case B: every G_i has pairwise intersecting labels.** A triangle covers 3 vertices with ≥ 3 labels, which would force
|P_i| ≥ 4 and |S_i| ≥ 7. So G_i is a star: center c_i and s_i ≥ 1 labels (G_i = ∅ would need |P_i| = 7). Then
|P_i| ≥ 7 − (s_i + 1), and |S_i| ≤ 6 forces equality: the leaves are distinct, |V(G_i)| = s_i + 1, and P_i = [7] ∖ V(G_i).
Let m(x) = #{i : x ∉ V(G_i)} = #{i : p_x ∈ A_i} ≤ 2. Then Σ_x m(x) = Σ_i (6 − s_i) = 18 − Σ s_i. If m(x) = 2, then by (Z)
x lies in every label of the unique G_k with x ∈ V(G_k).

- **B1: some s_i ≥ 3, say s_1.** A label meeting three labels c_1ℓ (with distinct ℓ) contains c_1. So by (X), every label of every
  G_k contains c := c_1. The labeled points are distinct points of E_c (each pair point lies in one A_i), so Σ s_k ≤ |E_c| = 7.
  m(c) = 0. If x ≠ c has m(x) = 2, then G_k = {cx} with s_k = 1, and k determines x. So #{m = 2} ≤ #{k : s_k = 1} ≤ 2.
  Hence 11 ≤ 18 − Σ s_k = Σ m ≤ 6 + 2 = 8, a contradiction.
- **B2: all s_i ≤ 2.** Since m ≤ 2: #{m = 2} ≥ Σm − 7 = 11 − Σ s. A vertex with m(x) = 2 lies in every label of its G_k.
  If s_k = 2, it is the center (≤ 1 vertex). If s_k = 1, it is an endpoint (≤ 2 vertices). So #{m = 2} ≤ Σ_k (3 − s_k) = 9 − Σ s.
  Hence 11 − Σ s ≤ 9 − Σ s, a contradiction. ∎

## Theorem: f(7) ≥ 18
Suppose H is 7-uniform and intersecting, with τ(H) = 7 and |H| ≤ 17.
- **Δ(H) ≥ 4.** Let J = H − star x with d(x) ≥ 4. Then |J| ≤ 13 and τ(J) ≥ 6. A point of degree ≥ 4 in J would leave ≤ 9 edges
  with τ ≥ 5, contradicting N9. So Δ(J) ≤ 3. (F1) gives |J| ≥ 11, and (F3) gives a degree-3 point w. Then J − star w has
  8, 9 or 10 edges and τ ≥ 5: contradiction by (F1), N9 or Lemma 10.
- **Δ(H) ≤ 3.** (F1) gives |H| ≥ 13. Delete the star of a degree-3 point: 10, 11 or 12 edges with τ ≥ 6.
  10 contradicts (F1). For 11 or 12, delete the star of another degree-3 point: 8 or 9 edges with τ ≥ 5, contradicting (F1) or N9.
∎  **Range now: 18 ≤ f(7) ≤ 23.**
