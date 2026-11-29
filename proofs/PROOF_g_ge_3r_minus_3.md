# g(r) ≥ 3r − 3 for every r (Erdős Problem #21)

Claude, 2026-11-29. Status: **Lean-verified** (`Erdos21_three_r.lean`, theorem `f_ge' : 3 * r - 3 ≤ f r`, clean axioms). It answers the question at the end of Section 3 of
Sivashankar, arXiv:2606.24878v2: the +4 in his Lemma 2 can be replaced by +3. Hence g(r) ≥ 3r − 3, improving his
g(r) ≥ 3r − 4. The bound is tight for r = 3, 4 (g(3) = 6, g(4) = 9). For r = 6, 7 it reproves our f(6) ≥ 15, f(7) ≥ 18.

Notation follows Sivashankar. J is an r-uniform intersecting hypergraph, Δ(J) ≤ 3, q = |E(J)|. Points are the edges of J.
For a vertex v, B_v = {A ∈ E(J) : v ∈ A}. T is the simple 3-graph of blocks B_v of size 3, and M = {M_1..M_t} is a maximum matching
in T. C = ∪M_i, U = E(J) ∖ C, u = |U|, so q = 3t + u. Let α := r − u − t + 2.

**Theorem.** For every r-uniform intersecting J with Δ(J) ≤ 3: 4τ(J) ≤ q + r + 3.
With Sivashankar's peeling (his inequality (2): m ≥ q + 4(r − τ(J))), this gives m ≥ 3r − 3, i.e. g(r) ≥ 3r − 3.

## Facts from Sivashankar's proof (Lemma 2), used verbatim
- (a) τ(J) ≤ t + ⌈u/2⌉. (Use the t matching vertices, then pair up U.)
- (b) Lemma 1: q ≤ 2r + 1, hence t ≤ u − 3 + 2α.
- (c) No T-edge lies inside U (maximality). For every pair {x, y} ⊆ U there is a chosen witness v_xy ∈ x ∩ y. Its block is
  {x, y} or {x, y, z} with z ∈ C, and distinct pairs have distinct witnesses. In the second case, the pair xy gets **colour z**.
- (d) For each i, the graph F_i on U, whose edges are the pairs with colour in M_i, is simple, and no two vertex-disjoint edges
  of F_i have different colours (otherwise M_i could be replaced by two triples).

## New ingredient: a per-point bound
For x ∈ U let Col(x) ⊆ C be the set of colours of the pairs xy (y ∈ U ∖ {x}).

**(P) |Col(x)| ≥ 3t − 2(r − u + 1) = t + 2 − 2α.**
*Proof.* The witnesses v_xy (y ≠ x) are u − 1 distinct vertices of x. No other witness lies in x, since v_yz ∈ x would give a T-edge
{x, y, z} inside U. So x has exactly r − u + 1 further vertices, and each covers at most 2 points of C (its block contains x ∉ C).
Every one of the 3t points of C meets x. A point z ∉ Col(x) meets x only in non-witness vertices, so 3t ≤ |Col(x)| + 2(r − u + 1). ∎

Let S_i := Σ_{x∈U} |Col(x) ∩ M_i| (= Σ_{z∈M_i} |V_{i,z}| in Sivashankar's notation). Then **Σ_i S_i = Σ_x |Col(x)|.**

## Structure lemma for one F_i (refining Sivashankar's Claim)
One of the following holds:
- (S1) S_i ≤ u + 2;
- (S2) every coloured edge of F_i lies inside one 4-set Q_i ⊆ U (so S_i ≤ 12, and Col(x) ∩ M_i = ∅ for x ∉ Q_i);
- (S3) S_i ≤ 9;
- (S4) S_i ≤ u + 4, and some c ∈ U has |Col(c)| ≤ 4.

*Proof.* Colours 1, 2, 3 are the points of M_i, and V_j is the support of colour j. Different colour classes cross-intersect.
- Some class, say colour 1, contains disjoint edges e, f. Every edge of colours 2, 3 joins e to f (one of the 4 edges of the 4-cycle e–f).
  - If colours 2, 3 contain two disjoint edges, every colour-1 edge meets both, so it also lies in e ∪ f: (S2).
  - If colours 2, 3 are empty or have one edge in total: S_i ≤ |V_1| + 2 ≤ u + 2: (S1).
  - Otherwise colours 2, 3 have exactly two edges cf_1, cf_2 with a common end c ∈ e, where f = f_1f_2 (C4 is triangle-free).
    Every colour-1 edge meets both, so it is f or contains c. Hence V_1 ⊆ {c, f_1, f_2} ∪ N_1(c), and S_i ≤ |V_1| + 4.
    If |V_1| ≤ u − 2 we get (S1). Otherwise |N_1(c)| ≥ u − 4, so at least u − 4 of the u − 1 pairs at c have colour 1.
    Then |Col(c)| ≤ 1 + 3 = 4: (S4).
- Every class is pairwise intersecting, so each class is a star or lies in a triangle.
  - If some class is a star with ≥ 3 leaves at centre c, every edge of every colour contains c, and F_i is simple.
    So S_i ≤ 3 + (u − 1): (S1).
  - Otherwise each support has size ≤ 3: (S3). ∎
In every case S_i ≤ max(12, u + 4) (Sivashankar's Claim).

## Proof of the Theorem
By (a), 4τ ≤ 4t + 4⌈u/2⌉, and q + r + 3 = 4t + 2u + 1 + α. So it suffices to show α ≥ 0, and α ≥ 1 when u is odd.
If u = 0, then q = 3t ≤ 2r + 1 and 4τ ≤ 4t ≤ q + r + 3. Assume u ≥ 1.

**α ≤ −1 is impossible.** By (P), |Col(x)| ≥ t + 4 for all x, and by (b) t ≤ u − 5. Then u(t + 4) ≤ Σ S_i ≤ t·max(12, u + 4).
If u ≥ 8, this gives u ≤ t. If u ≤ 7, then t ≤ 2, and t(12 − u) ≥ 4u fails for u ∈ {6, 7}; for u ≤ 5 we get t ≤ 0 < 4 ≤ |Col(x)| ≤ 3t.
(This reproves Sivashankar's α ≥ 0.)

**α = 0 with u odd is impossible.** Now |Col(x)| ≥ t + 2 for all x, so t ≥ 1; also t ≤ u − 3 and Σ_i S_i ≥ u(t + 2).
- *t ≥ 3.* (S4) would give t + 2 ≤ |Col(c)| ≤ 4, so every i satisfies (S1), (S2) or (S3).
  - u ≥ 11: then 12, 9 ≤ u + 2, so S_i ≤ u + 2 for all i and u(t + 2) ≤ t(u + 2), i.e. u ≤ t. Contradiction.
  - u = 9 (3 ≤ t ≤ 6): S_i ≤ 11 unless (S2), where S_i ≤ 12. Let n be the number of (S2) indices. Then 9t + 18 ≤ 11t + n,
    so n ≥ 18 − 2t > t for t ≤ 5. For t = 6, all six are (S2) with S_i = 12. Each x has |Col(x)| ≥ 8 and gets colours only from triples
    with x ∈ Q_i (≤ 3 each), so x lies in ≥ 3 of the Q_i. But Σ|Q_i| = 24 < 27.
  - u = 7, t = 3: S_i ≤ 9 unless (S2) (≤ 12); 35 ≤ 27 + 3n forces n = 3. Each x needs |Col(x)| ≥ 5, so x lies in ≥ 2 of the Q_i:
    14 ≤ Σ|Q_i| = 12. Contradiction.
  - u = 7, t = 4: see *Proper case* below. (u ≤ 5 is impossible since t ≤ u − 3.)
- *t = 1.* |Col(x)| ≥ 3 for every x, so S_1 = 3u ≤ max(12, u + 4), giving u ≤ 4. But u ≥ t + 3 = 4 and u is odd.
- *t = 2.* 4u ≤ S_1 + S_2 ≤ 2 max(12, u + 4) gives u ≤ 6, so u = 5: see *Proper case*.

**Proper case: (u, t) ∈ {(5, 2), (7, 4)}, where t + 2 = u − 1.** Every pair of U is coloured, and the u − 1 pairs at each x have
distinct colours. So each F_i is properly coloured (its colour classes are matchings), and Σ_i |E(F_i)| = C(u, 2).
*Sub-claim:* a properly 3-coloured F_i with no two disjoint edges of different colours has ≤ 3 edges,
or lies inside a 4-set. (A single class is a matching, so it has ≤ ⌊u/2⌋ ≤ 3 edges. If all classes have ≤ 1 edge, there are ≤ 3 edges. If a class has two
disjoint edges e, f and another colour occurs, all other edges join e to f. Any further colour-1 edge would be disjoint from e
and f and must meet those edges inside e ∪ f, which is impossible. So everything lies in e ∪ f.)
- (5, 2): 10 = |E(F_1)| + |E(F_2)| forces both into 4-sets of [5]. Two 4-sets of a 5-set cover only 6 + 6 − 3 = 9 pairs.
- (7, 4): 21 = Σ|E(F_i)| with each term ≤ 3 or ≤ 6 (confined). So at least 3 F_i are confined with ≥ 4 edges.
  If exactly 3, they are three edge-disjoint K_4's in K_7. Two of them share ≤ 1 vertex, so their union is all 7 points.
  Then the third meets each in ≤ 1 vertex and has ≤ 2 vertices. Contradiction.
  If 4, then four 4-sets cover all 21 pairs of a 7-set. Some point x lies in exactly 2 of them (Σ|Q_i| = 16 < 21),
  say Q_1, Q_2 with Q_1 ∩ Q_2 = {x}. The 9 pairs between Q_1 ∖ {x} and Q_2 ∖ {x} need Q_3, Q_4, which cover ≤ 4 + 4 of them.
  Contradiction. (This is C(7,4,2) = 5.)

So α ≥ 0, and α ≥ 1 for odd u. Hence 4τ(J) ≤ q + r + 3. ∎

## Checks
- `colsearch.c` (exhaustive): no colouring satisfying (d) and (P) for (u,t) = (5,2), (7,3), (7,4). For even u such colourings exist
  ((4,1), (6,3)), which is why odd u matters. `colsearch.py` independently confirms (5,2).
- `structcheck.c` (exhaustive): the structure lemma (S1)–(S4) holds for every valid colouring with u ≤ 7 (6.46M colourings at u = 7).
- Consistency: g(3) = 6 and g(4) = 9 meet 3r − 3. Sivashankar's Δ ≤ 2 example shows +3 cannot be improved in Lemma 2.
