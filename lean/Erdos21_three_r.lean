import FormalConjectures.ErdosProblems.«21»

/-! # Erdős #21: `3r − 3 ≤ f r` for every `r` (previously `3r − 4 ≤ f r`, Sivashankar 2026)

Claude, 2026-11-29. This answers the question at the end of §3 of Sivashankar, arXiv:2606.24878: his residual bound
`4τ(J) ≤ q + r + 4` (for `Δ(J) ≤ 3`) holds with `+3` (`resid`). Peeling vertices of degree `≥ 4` (`peel`) then gives
`4τ ≤ |F| + r + 3` for every intersecting `r`-uniform family, so an Erdős–Lovász family has `≥ 3r − 3` members.
Proof of `resid`: a maximum matching `M` of degree-3 blocks, unmatched edges `U`, witnesses and colours as in
Sivashankar. New ingredients: the per-point bound (`per_point`), a refined structure lemma for each matched triple
(`struct`, `proper_struct`), and the arithmetic in `resid` and `case74`. Human proof: `PROOF_g_ge_3r_minus_3.md`. -/

namespace Erdos21

open Finset

/-- `S` meets every member of `G`. -/
def Hits (S : Finset ℕ) (G : Finset (Finset ℕ)) : Prop := ∀ A ∈ G, ¬ Disjoint S A

/-- `G` is intersecting. -/
def Inter (G : Finset (Finset ℕ)) : Prop := ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty

/-- cover number at least `t` -/
def TauGe (G : Finset (Finset ℕ)) (t : ℕ) : Prop := ∀ S : Finset ℕ, S.card < t → ¬ Hits S G

/-- degree -/
def deg (x : ℕ) (G : Finset (Finset ℕ)) : ℕ := (G.filter (fun A => x ∈ A)).card

/-- delete the star of `x` -/
def del (x : ℕ) (G : Finset (Finset ℕ)) : Finset (Finset ℕ) := G.filter (fun A => x ∉ A)

lemma Inter.mono {G G' : Finset (Finset ℕ)} (h : Inter G) (hs : G' ⊆ G) : Inter G' :=
  fun A hA B hB => h A (hs hA) B (hs hB)

lemma del_subset (x : ℕ) (G : Finset (Finset ℕ)) : del x G ⊆ G := filter_subset _ _

lemma card_del (x : ℕ) (G : Finset (Finset ℕ)) : (del x G).card + deg x G = G.card := by
  unfold del deg
  rw [add_comm]
  exact card_filter_add_card_filter_not _

lemma deg_mono {x : ℕ} {G G' : Finset (Finset ℕ)} (hs : G' ⊆ G) : deg x G' ≤ deg x G :=
  card_le_card (filter_subset_filter _ hs)

/-- (F1) pairing. -/
lemma pairing : ∀ (n : ℕ) (G : Finset (Finset ℕ)), G.card = n → Inter G →
    ∃ S : Finset ℕ, 2 * S.card ≤ G.card + 1 ∧ Hits S G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hI
  rcases G.eq_empty_or_nonempty with h0 | ⟨A, hA⟩
  · exact ⟨∅, by simp, by intro A hA; simp [h0] at hA⟩
  rcases (G.erase A).eq_empty_or_nonempty with h1 | ⟨B, hB⟩
  · obtain ⟨a, ha⟩ := hI A hA A hA
    refine ⟨{a}, ?_, ?_⟩
    · have : G.card = 1 := by
        have := card_erase_add_one hA; rw [h1] at this; simpa using this.symm
      simp [this]
    · intro C hC
      have hCA : C = A := by
        by_contra hne; have : C ∈ G.erase A := mem_erase.2 ⟨hne, hC⟩; simp [h1] at this
      subst hCA
      rw [Finset.not_disjoint_iff]; exact ⟨a, mem_singleton_self a, (mem_inter.1 ha).1⟩
  · have hBA : B ≠ A := (mem_erase.1 hB).1
    have hBG : B ∈ G := (mem_erase.1 hB).2
    obtain ⟨y, hy⟩ := hI A hA B hBG
    set G' := (G.erase A).erase B with hG'
    have hc : G'.card + 2 = G.card := by
      rw [hG', card_erase_of_mem hB, card_erase_of_mem hA]
      have : 2 ≤ G.card := by
        have h2 : ({A, B} : Finset (Finset ℕ)) ⊆ G := by
          intro X hX; simp at hX; rcases hX with rfl | rfl <;> assumption
        have := card_le_card h2; rw [card_pair hBA.symm] at this; exact this
      omega
    obtain ⟨S', hS'1, hS'2⟩ := ih G'.card (by omega) G' rfl
      (hI.mono (fun X hX => (mem_erase.1 (mem_erase.1 hX).2).2))
    refine ⟨insert y S', ?_, ?_⟩
    · have := card_insert_le y S'; omega
    · intro C hC
      by_cases hCA : C = A
      · subst hCA; rw [Finset.not_disjoint_iff]
        exact ⟨y, mem_insert_self _ _, (mem_inter.1 hy).1⟩
      by_cases hCB : C = B
      · subst hCB; rw [Finset.not_disjoint_iff]
        exact ⟨y, mem_insert_self _ _, (mem_inter.1 hy).2⟩
      have hC' : C ∈ G' := mem_erase.2 ⟨hCB, mem_erase.2 ⟨hCA, hC⟩⟩
      intro hd
      exact hS'2 C hC' (Finset.disjoint_of_subset_left (subset_insert _ _) hd)

lemma two_tau_le {G : Finset (Finset ℕ)} {t : ℕ} (hI : Inter G) (hT : TauGe G t) :
    2 * t ≤ G.card + 1 := by
  obtain ⟨S, h1, h2⟩ := pairing G.card G rfl hI
  have : ¬ S.card < t := fun h => hT S h h2
  omega

/-- (F2) deletion. -/
lemma tau_del {G : Finset (Finset ℕ)} {t : ℕ} (x : ℕ) (hT : TauGe G (t + 1)) :
    TauGe (del x G) t := by
  intro S hS hH
  apply hT (insert x S) (lt_of_le_of_lt (card_insert_le _ _) (by omega))
  intro A hA hd
  by_cases hx : x ∈ A
  · exact Finset.disjoint_left.1 hd (mem_insert_self x S) hx
  · exact hH A (mem_filter.2 ⟨hA, hx⟩) (Finset.disjoint_of_subset_left (subset_insert _ _) hd)

/-- double counting: `Σ_{u ∈ E} deg u G' = Σ_{F ∈ G'} |F ∩ E|`. -/
lemma sum_deg_eq (E : Finset ℕ) (G' : Finset (Finset ℕ)) :
    ∑ u ∈ E, deg u G' = ∑ F ∈ G', (F ∩ E).card := by
  unfold deg
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun F _ => ?_)
  rw [← sum_filter]
  congr 1
  ext u; simp [and_comm]

lemma deg_erase {u : ℕ} {E : Finset ℕ} {G : Finset (Finset ℕ)} (hE : E ∈ G) (hu : u ∈ E) :
    deg u (G.erase E) + 1 = deg u G := by
  unfold deg
  rw [filter_erase]
  exact card_erase_add_one (mem_filter.2 ⟨hE, hu⟩)

/-- (F3) counting. -/
lemma card_le_sum {G : Finset (Finset ℕ)} (hI : Inter G) {E : Finset ℕ} (hE : E ∈ G) :
    (G.erase E).card ≤ ∑ u ∈ E, deg u (G.erase E) := by
  rw [sum_deg_eq]
  calc (G.erase E).card = ∑ F ∈ G.erase E, 1 := card_eq_sum_ones _
    _ ≤ ∑ F ∈ G.erase E, (F ∩ E).card := by
      apply sum_le_sum; intro F hF
      exact Nonempty.card_pos (hI F (mem_erase.1 hF).2 E hE)


/- ### Small helpers about stars -/

lemma exists_ne_of_card_two {s : Finset (Finset ℕ)} {a : Finset ℕ} (h : s.card = 2) (ha : a ∈ s) :
    ∃ b ∈ s, b ≠ a := by
  have : (s.erase a).card = 1 := by rw [card_erase_of_mem ha, h]
  obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < (s.erase a).card)
  exact ⟨b, (mem_erase.1 hb).2, (mem_erase.1 hb).1⟩

lemma mem_pair_of_card_two {s : Finset (Finset ℕ)} {a b x : Finset ℕ} (h : s.card = 2) (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) (hx : x ∈ s) : x = a ∨ x = b := by
  have hsub : ({a, b} : Finset (Finset ℕ)) ⊆ s := by
    intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
  have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hab, h])
  rw [← heq] at hx; simpa using hx

lemma mem_triple_of_card_le {s : Finset (Finset ℕ)} {a b c x : Finset ℕ} (h : s.card ≤ 3) (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hx : x ∈ s) :
    x = a ∨ x = b ∨ x = c := by
  have hsub : ({a, b, c} : Finset (Finset ℕ)) ⊆ s := by
    intro y hy; simp at hy; rcases hy with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset (Finset ℕ)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have heq := eq_of_subset_of_card_le hsub (by omega)
  rw [← heq] at hx; simpa using hx

lemma not_four {s : Finset (Finset ℕ)} {a b c d : Finset ℕ} (h : s.card ≤ 3) (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hd : d ∈ s) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : False := by
  have hsub : ({a, b, c, d} : Finset (Finset ℕ)) ⊆ s := by
    intro y hy; simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({a, b, c, d} : Finset (Finset ℕ)).card = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]),
      card_pair hcd]
  have := card_le_card hsub; omega

lemma mem_star {p : ℕ} {G : Finset (Finset ℕ)} {X : Finset ℕ} (hX : X ∈ G) (hp : p ∈ X) :
    X ∈ G.filter (fun A => p ∈ A) := mem_filter.2 ⟨hX, hp⟩

lemma three_le_deg {p : ℕ} {G : Finset (Finset ℕ)} {X Y Z : Finset ℕ} (hX : X ∈ G) (hY : Y ∈ G)
    (hZ : Z ∈ G) (pX : p ∈ X) (pY : p ∈ Y) (pZ : p ∈ Z) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    3 ≤ deg p G := by
  have hsub : ({X, Y, Z} : Finset (Finset ℕ)) ⊆ G.filter (fun A => p ∈ A) := by
    intro y hy; simp at hy
    rcases hy with rfl | rfl | rfl
    exacts [mem_star hX pX, mem_star hY pY, mem_star hZ pZ]
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hXY, hXZ]), card_pair hYZ] at this
  exact this

/- ### The residual cover bound `4 τ(J) ≤ q + r + 3` (setup) -/

/-- the block of a vertex: the edges containing it -/
def blk (J : Finset (Finset ℕ)) (v : ℕ) : Finset (Finset ℕ) := J.filter (fun A => v ∈ A)

/-- a matching of degree-3 blocks, given by one vertex per block -/
def IsMatch (J : Finset (Finset ℕ)) (M : Finset ℕ) : Prop :=
  (∀ w ∈ M, (blk J w).card = 3) ∧ ∀ w ∈ M, ∀ w' ∈ M, w ≠ w' → Disjoint (blk J w) (blk J w')

lemma exists_max_match (J : Finset (Finset ℕ)) :
    ∃ M, IsMatch J M ∧ ∀ M', IsMatch J M' → M'.card ≤ M.card := by
  classical
  obtain ⟨M, hM, hmax⟩ := exists_max_image ((J.biUnion id).powerset.filter (fun M => IsMatch J M))
    Finset.card ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [IsMatch]⟩⟩
  refine ⟨M, (mem_filter.1 hM).2, fun M' hM' => hmax M' (mem_filter.2 ⟨?_, hM'⟩)⟩
  rw [mem_powerset]; intro w hw
  have : 0 < (blk J w).card := by rw [hM'.1 w hw]; norm_num
  obtain ⟨A, hA⟩ := card_pos.1 this
  exact mem_biUnion.2 ⟨A, (mem_filter.1 hA).1, (mem_filter.1 hA).2⟩

/-- the matched edges -/
def cov (J : Finset (Finset ℕ)) (M : Finset ℕ) : Finset (Finset ℕ) := M.biUnion (blk J)

lemma mem_cov {J : Finset (Finset ℕ)} {M : Finset ℕ} {A : Finset ℕ} :
    A ∈ cov J M ↔ ∃ w ∈ M, A ∈ J ∧ w ∈ A := by
  unfold cov blk; simp [mem_biUnion, mem_filter]

lemma card_cov {J : Finset (Finset ℕ)} {M : Finset ℕ} (hM : IsMatch J M) :
    (cov J M).card = 3 * M.card := by
  unfold cov
  rw [card_biUnion (fun w hw w' hw' hne => hM.2 w hw w' hw' hne), sum_congr rfl hM.1]
  simp [mul_comm]

lemma cov_subset (J : Finset (Finset ℕ)) (M : Finset ℕ) : cov J M ⊆ J := by
  intro A hA; exact (mem_cov.1 hA).choose_spec.2.1

lemma cover_bound {J : Finset (Finset ℕ)} (M : Finset ℕ) (hI : Inter J) :
    ∃ S, Hits S J ∧ 2 * S.card ≤ 2 * M.card + (J \ cov J M).card + 1 := by
  obtain ⟨S', h1, h2⟩ := pairing _ (J \ cov J M) rfl (hI.mono sdiff_subset)
  refine ⟨M ∪ S', ?_, ?_⟩
  · intro A hA hd
    by_cases hAC : A ∈ cov J M
    · obtain ⟨w, hw, -, hwA⟩ := mem_cov.1 hAC
      exact disjoint_left.1 hd (mem_union_left _ hw) hwA
    · exact h2 A (mem_sdiff.2 ⟨hA, hAC⟩) (disjoint_of_subset_left subset_union_right hd)
  · have := card_union_le M S'; omega

/-- maximality: no block of size 3 avoids the matched edges, so a block has at most 2 unmatched edges -/
lemma noTriple {J : Finset (Finset ℕ)} {M : Finset ℕ} (hD : ∀ v, deg v J ≤ 3) (hM : IsMatch J M)
    (hmax : ∀ M', IsMatch J M' → M'.card ≤ M.card) (v : ℕ) :
    ((blk J v).filter (fun A => A ∉ cov J M)).card ≤ 2 := by
  by_contra h
  push Not at h
  have hle : (blk J v).card ≤ 3 := hD v
  have hsub := filter_subset (fun A => A ∉ cov J M) (blk J v)
  have h3 : (blk J v).card = 3 := by have := card_le_card hsub; omega
  have heq : (blk J v).filter (fun A => A ∉ cov J M) = blk J v :=
    eq_of_subset_of_card_le hsub (by omega)
  have out : ∀ A ∈ blk J v, A ∉ cov J M := by
    intro A hA
    have : A ∈ (blk J v).filter (fun A => A ∉ cov J M) := by rw [heq]; exact hA
    exact (mem_filter.1 this).2
  have hvM : v ∉ M := by
    intro hv
    obtain ⟨A, hA⟩ := card_pos.1 (by omega : 0 < (blk J v).card)
    exact out A hA (mem_cov.2 ⟨v, hv, (mem_filter.1 hA).1, (mem_filter.1 hA).2⟩)
  have key : ∀ w ∈ M, Disjoint (blk J v) (blk J w) := by
    intro w hw
    rw [disjoint_left]; intro A hAv hAw
    exact out A hAv (mem_cov.2 ⟨w, hw, (mem_filter.1 hAw).1, (mem_filter.1 hAw).2⟩)
  have hM' : IsMatch J (insert v M) := by
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases mem_insert.1 hw with h | h
      · rw [h]; exact h3
      · exact hM.1 w h
    · intro w hw w' hw' hne
      rcases mem_insert.1 hw with h | h <;> rcases mem_insert.1 hw' with h' | h'
      · exact absurd (h.trans h'.symm) hne
      · rw [h]; exact key w' h'
      · rw [h']; exact (key w h).symm
      · exact hM.2 w h w' h' hne
  have := hmax _ hM'
  rw [card_insert_of_notMem hvM] at this
  omega

/-- the chosen witness of a pair of edges -/
def wit (x y : Finset ℕ) : ℕ := if h : (x ∩ y).Nonempty then (x ∩ y).min' h else 0

lemma wit_comm (x y : Finset ℕ) : wit x y = wit y x := by
  unfold wit
  rw [inter_comm]

lemma wit_mem {x y : Finset ℕ} (h : (x ∩ y).Nonempty) : wit x y ∈ x ∧ wit x y ∈ y := by
  unfold wit; rw [dif_pos h]; exact mem_inter.1 (min'_mem _ _)

section setup
variable {J : Finset (Finset ℕ)} {M : Finset ℕ} {r : ℕ}

/-- the witness of two unmatched edges lies in no third unmatched edge -/
lemma wit_U (hI : Inter J) (hD : ∀ v, deg v J ≤ 3) (hM : IsMatch J M)
    (hmax : ∀ M', IsMatch J M' → M'.card ≤ M.card) {x y y' : Finset ℕ} (hx : x ∈ J \ cov J M)
    (hy : y ∈ J \ cov J M) (hy' : y' ∈ J \ cov J M) (hxy : x ≠ y) (hw : wit x y ∈ y') :
    y' = x ∨ y' = y := by
  by_contra h
  push Not at h
  have hm := wit_mem (hI x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1)
  have mk : ∀ {A : Finset ℕ}, A ∈ J \ cov J M → wit x y ∈ A →
      A ∈ (blk J (wit x y)).filter (fun A => A ∉ cov J M) := fun hA hwA =>
    mem_filter.2 ⟨mem_filter.2 ⟨(mem_sdiff.1 hA).1, hwA⟩, (mem_sdiff.1 hA).2⟩
  have hsub : ({x, y, y'} : Finset (Finset ℕ)) ⊆ (blk J (wit x y)).filter (fun A => A ∉ cov J M) := by
    intro A hA
    simp only [mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact mk hx hm.1
    · exact mk hy hm.2
    · exact mk hy' hw
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hxy, Ne.symm h.1]), card_pair (Ne.symm h.2)] at this
  have := noTriple hD hM hmax (wit x y)
  omega

/-- a pair of unmatched edges has at most one colour -/
lemma col_uniq (hI : Inter J) (hD : ∀ v, deg v J ≤ 3) {x y z z' : Finset ℕ} (hx : x ∈ J \ cov J M)
    (hy : y ∈ J \ cov J M) (hxy : x ≠ y) (hz : z ∈ cov J M) (hz' : z' ∈ cov J M) (h1 : wit x y ∈ z)
    (h2 : wit x y ∈ z') : z = z' := by
  by_contra hne
  have hm := wit_mem (hI x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1)
  have hxz : x ≠ z := fun h => (mem_sdiff.1 hx).2 (h ▸ hz)
  have hxz' : x ≠ z' := fun h => (mem_sdiff.1 hx).2 (h ▸ hz')
  have hyz : y ≠ z := fun h => (mem_sdiff.1 hy).2 (h ▸ hz)
  have hyz' : y ≠ z' := fun h => (mem_sdiff.1 hy).2 (h ▸ hz')
  exact not_four (hD (wit x y)) (mem_star (mem_sdiff.1 hx).1 hm.1) (mem_star (mem_sdiff.1 hy).1 hm.2)
    (mem_star (cov_subset J M hz) h1) (mem_star (cov_subset J M hz') h2) hxy hxz hxz' hyz hyz' hne

/-- the colours seen by an unmatched edge `x` -/
def Col (J : Finset (Finset ℕ)) (M : Finset ℕ) (x : Finset ℕ) : Finset (Finset ℕ) :=
  (cov J M).filter (fun z => ∃ y ∈ J \ cov J M, y ≠ x ∧ wit x y ∈ z)

/-- **Per-point bound**: `3t ≤ |Col x| + 2 (r − u + 1)`, written without subtraction. -/
lemma per_point (hU : ∀ A ∈ J, A.card = r) (hI : Inter J) (hD : ∀ v, deg v J ≤ 3)
    (hM : IsMatch J M) (hmax : ∀ M', IsMatch J M' → M'.card ≤ M.card) {x : Finset ℕ}
    (hx : x ∈ J \ cov J M) :
    (J \ cov J M).card ≤ r + 1 ∧ 3 * M.card + 2 * (J \ cov J M).card ≤ (Col J M x).card + 2 * r + 2 := by
  set U := J \ cov J M with hUdef
  have hxJ : x ∈ J := (mem_sdiff.1 hx).1
  set W := (U.erase x).image (wit x) with hW
  have hinj : Set.InjOn (wit x) (U.erase x : Set (Finset ℕ)) := by
    intro y hy y' hy' he
    have hy1 := mem_erase.1 hy
    have hy1' := mem_erase.1 hy'
    have hmem : wit x y ∈ y' := by
      rw [he]; exact (wit_mem (hI x hxJ y' (mem_sdiff.1 hy1'.2).1)).2
    rcases wit_U hI hD hM hmax hx hy1.2 hy1'.2 (Ne.symm hy1.1) hmem with h | h
    · exact absurd h hy1'.1
    · exact h.symm
  have hWc : W.card = U.card - 1 := by
    rw [hW, card_image_of_injOn hinj, card_erase_of_mem hx]
  have hWx : W ⊆ x := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
    exact (wit_mem (hI x hxJ y (mem_sdiff.1 (mem_erase.1 hy).2).1)).1
  have hWr : W.card ≤ r := by rw [← hU x hxJ]; exact card_le_card hWx
  have hupos : 0 < U.card := card_pos.2 ⟨x, hx⟩
  refine ⟨by omega, ?_⟩
  -- every matched edge meets `x` in a witness (then it is a colour of `x`) or in another vertex
  have hcov : cov J M ⊆ Col J M x ∪ (x \ W).biUnion (fun w => (blk J w).filter (fun A => A ∈ cov J M)) := by
    intro z hz
    obtain ⟨w, hw⟩ := hI x hxJ z (cov_subset J M hz)
    rw [mem_inter] at hw
    by_cases hwW : w ∈ W
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hwW
      exact mem_union_left _ (mem_filter.2 ⟨hz, y, (mem_erase.1 hy).2, (mem_erase.1 hy).1, hw.2⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨w, mem_sdiff.2 ⟨hw.1, hwW⟩,
        mem_filter.2 ⟨mem_filter.2 ⟨cov_subset J M hz, hw.2⟩, hz⟩⟩)
  have h2 : ∀ w ∈ x \ W, ((blk J w).filter (fun A => A ∈ cov J M)).card ≤ 2 := by
    intro w hw
    have hxb : x ∈ blk J w := mem_filter.2 ⟨hxJ, (mem_sdiff.1 hw).1⟩
    have hsub : (blk J w).filter (fun A => A ∈ cov J M) ⊆ (blk J w).erase x := by
      intro A hA
      refine mem_erase.2 ⟨?_, (mem_filter.1 hA).1⟩
      intro h; rw [h] at hA; exact (mem_sdiff.1 hx).2 (mem_filter.1 hA).2
    have := card_le_card hsub
    rw [card_erase_of_mem hxb] at this
    have := hD w
    unfold deg at this
    change (blk J w).card ≤ 3 at this
    omega
  have hc1 := card_le_card hcov
  have hc2 := card_union_le (Col J M x) ((x \ W).biUnion (fun w => (blk J w).filter (fun A => A ∈ cov J M)))
  have hc3 := card_biUnion_le (s := x \ W) (t := fun w => (blk J w).filter (fun A => A ∈ cov J M))
  have hc4 : ∑ w ∈ x \ W, ((blk J w).filter (fun A => A ∈ cov J M)).card ≤ ∑ w ∈ x \ W, 2 :=
    sum_le_sum h2
  have hc5 : (x \ W).card = r - W.card := by rw [card_sdiff_of_subset hWx, hU x hxJ]
  rw [card_cov hM] at hc1
  simp only [sum_const, smul_eq_mul] at hc4
  omega

end setup

/- ### The structure lemma for one matched triple (abstract 3-coloured graphs) -/

section graph
variable {α β : Type*}

/-- A partial 3-colouring `P x y z` of pairs of `U` with colours `a, b, c`: symmetric, at most one colour per pair, and
no two vertex-disjoint edges of different colours. -/
structure Good (U : Finset α) (P : α → α → β → Prop) (a b c : β) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  symm : ∀ {x y z}, P x y z → P y x z
  uniq : ∀ {x y z z'}, x ∈ U → y ∈ U → x ≠ y → (z = a ∨ z = b ∨ z = c) → (z' = a ∨ z' = b ∨ z' = c) →
    P x y z → P x y z' → z = z'
  disj : ∀ {x y x' y' z z'}, x ∈ U → y ∈ U → x' ∈ U → y' ∈ U → x ≠ y → x' ≠ y' → x ≠ x' → x ≠ y' →
    y ≠ x' → y ≠ y' → (z = a ∨ z = b ∨ z = c) → (z' = a ∨ z' = b ∨ z' = c) → z ≠ z' → P x y z →
    P x' y' z' → False

lemma Good.swap12 {U : Finset α} {P : α → α → β → Prop} {a b c : β} (h : Good U P a b c) :
    Good U P b a c where
  ab := h.ab.symm
  ac := h.bc
  bc := h.ac
  symm := h.symm
  uniq := fun hx hy hxy hz hz' => h.uniq hx hy hxy (by tauto) (by tauto)
  disj := fun hx hy hx' hy' a1 a2 a3 a4 a5 a6 hz hz' =>
    h.disj hx hy hx' hy' a1 a2 a3 a4 a5 a6 (by tauto) (by tauto)

lemma Good.swap13 {U : Finset α} {P : α → α → β → Prop} {a b c : β} (h : Good U P a b c) :
    Good U P c b a where
  ab := h.bc.symm
  ac := h.ac.symm
  bc := h.ab.symm
  symm := h.symm
  uniq := fun hx hy hxy hz hz' => h.uniq hx hy hxy (by tauto) (by tauto)
  disj := fun hx hy hx' hy' a1 a2 a3 a4 a5 a6 hz hz' =>
    h.disj hx hy hx' hy' a1 a2 a3 a4 a5 a6 (by tauto) (by tauto)

variable [DecidableEq α] [DecidableEq β]

/-- the support of colour `z` -/
def supp (U : Finset α) (P : α → α → β → Prop) [∀ x y z, Decidable (P x y z)] (z : β) : Finset α :=
  U.filter (fun x => ∃ y ∈ U, y ≠ x ∧ P x y z)

/-- the `z`-neighbours of `v` -/
def nbr (U : Finset α) (P : α → α → β → Prop) [∀ x y z, Decidable (P x y z)] (v : α) (z : β) :
    Finset α :=
  (U.erase v).filter (fun y => P v y z)

variable {U : Finset α} {P : α → α → β → Prop} [∀ x y z, Decidable (P x y z)] {a b c : β}

/-- If colour `a` is pairwise intersecting with support `≥ 4`, everything is a star: `S ≤ u + 2`. -/
lemma caseB (h : Good U P a b c)
    (hnd : ∀ {x y x' y'}, x ∈ U → y ∈ U → x' ∈ U → y' ∈ U → x ≠ y → x' ≠ y' → P x y a → P x' y' a →
      x = x' ∨ x = y' ∨ y = x' ∨ y = y')
    (h4 : 4 ≤ (supp U P a).card) :
    (supp U P a).card + (supp U P b).card + (supp U P c).card ≤ U.card + 2 := by
  obtain ⟨x0, hx0⟩ := card_pos.1 (by omega : 0 < (supp U P a).card)
  obtain ⟨hx0U, y0, hy0U, hyx, hP0⟩ := mem_filter.1 hx0
  have hsuppN : supp U P a ⊆ {x0, y0} ∪ (nbr U P x0 a ∪ nbr U P y0 a) := by
    intro v hv
    obtain ⟨hvU, w, hwU, hwv, hPv⟩ := mem_filter.1 hv
    rcases hnd hvU hwU hx0U hy0U (Ne.symm hwv) (Ne.symm hyx) hPv hP0 with h1 | h1 | h1 | h1
    · simp [h1]
    · simp [h1]
    · subst h1
      exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_erase.2 ⟨Ne.symm hwv, hvU⟩, h.symm hPv⟩))
    · subst h1
      exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_erase.2 ⟨Ne.symm hwv, hvU⟩, h.symm hPv⟩))
  -- a centre `c0`: every `a`-edge contains it
  have hstar : ∃ c0 ∈ U, ∀ {x y}, x ∈ U → y ∈ U → x ≠ y → P x y a → x = c0 ∨ y = c0 := by
    by_cases h1 : ∀ q ∈ nbr U P y0 a, q = x0
    · refine ⟨x0, hx0U, fun {x y} hx hy hxy hP => ?_⟩
      rcases hnd hx hy hx0U hy0U hxy (Ne.symm hyx) hP hP0 with e | e | e | e
      · exact Or.inl e
      · subst e; right
        exact h1 y (mem_filter.2 ⟨mem_erase.2 ⟨Ne.symm hxy, hy⟩, hP⟩)
      · exact Or.inr e
      · subst e; left
        exact h1 x (mem_filter.2 ⟨mem_erase.2 ⟨hxy, hx⟩, h.symm hP⟩)
    by_cases h2 : ∀ q ∈ nbr U P x0 a, q = y0
    · refine ⟨y0, hy0U, fun {x y} hx hy hxy hP => ?_⟩
      rcases hnd hx hy hx0U hy0U hxy (Ne.symm hyx) hP hP0 with e | e | e | e
      · subst e; right
        exact h2 y (mem_filter.2 ⟨mem_erase.2 ⟨Ne.symm hxy, hy⟩, hP⟩)
      · exact Or.inl e
      · subst e; left
        exact h2 x (mem_filter.2 ⟨mem_erase.2 ⟨hxy, hx⟩, h.symm hP⟩)
      · exact Or.inr e
    exfalso
    push Not at h1 h2
    obtain ⟨q1, hq1, hq1x⟩ := h1
    obtain ⟨q2, hq2, hq2y⟩ := h2
    obtain ⟨hq1e, hP1⟩ := mem_filter.1 hq1
    obtain ⟨hq2e, hP2⟩ := mem_filter.1 hq2
    obtain ⟨hq1y, hq1U⟩ := mem_erase.1 hq1e
    obtain ⟨hq2x, hq2U⟩ := mem_erase.1 hq2e
    -- the two edges `y0 q1` and `x0 q2` meet, so `q1 = q2 =: z`
    have hz : q1 = q2 := by
      rcases hnd hy0U hq1U hx0U hq2U (Ne.symm hq1y) (Ne.symm hq2x) hP1 hP2 with e | e | e | e
      · exact absurd e hyx
      · exact absurd e.symm hq2y
      · exact absurd e hq1x
      · exact e
    subst hz
    -- every `a`-vertex lies in `{x0, y0, q1}`
    have hsub : supp U P a ⊆ {x0, y0, q1} := by
      intro v hv
      obtain ⟨hvU, w, hwU, hwv, hPv⟩ := mem_filter.1 hv
      have m1 := hnd hvU hwU hx0U hy0U (Ne.symm hwv) (Ne.symm hyx) hPv hP0
      have m2 := hnd hvU hwU hy0U hq1U (Ne.symm hwv) (Ne.symm hq1y) hPv hP1
      have m3 := hnd hvU hwU hx0U hq1U (Ne.symm hwv) (Ne.symm hq2x) hPv hP2
      simp only [mem_insert, mem_singleton]
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2, n3⟩ := hno
      have hw1 : w = x0 ∨ w = y0 := by
        rcases m1 with e | e | e | e
        exacts [absurd e n1, absurd e n2, Or.inl e, Or.inr e]
      have hw2 : w = y0 ∨ w = q1 := by
        rcases m2 with e | e | e | e
        exacts [absurd e n2, absurd e n3, Or.inl e, Or.inr e]
      have hw3 : w = x0 ∨ w = q1 := by
        rcases m3 with e | e | e | e
        exacts [absurd e n1, absurd e n3, Or.inl e, Or.inr e]
      rcases hw1 with e | e <;> rcases hw2 with e' | e' <;> rcases hw3 with e'' | e''
      · exact hyx (e'.symm.trans e)
      · exact hyx (e'.symm.trans e)
      · exact hq2x (e'.symm.trans e)
      · exact hq2x (e'.symm.trans e)
      · exact hyx (e.symm.trans e'')
      · exact hq1y (e''.symm.trans e)
      · exact hq1y (e'.symm.trans e)
      · exact hq1y (e'.symm.trans e)
    have := card_le_card hsub
    have := card_le_three (a := x0) (b := y0) (c := q1)
    omega
  obtain ⟨c0, hc0U, hc0⟩ := hstar
  -- at least three leaves
  have hleaf : supp U P a ⊆ insert c0 (nbr U P c0 a) := by
    intro v hv
    obtain ⟨hvU, w, hwU, hwv, hPv⟩ := mem_filter.1 hv
    rcases hc0 hvU hwU (Ne.symm hwv) hPv with e | e
    · exact mem_insert.2 (Or.inl e)
    · subst e
      exact mem_insert.2 (Or.inr (mem_filter.2 ⟨mem_erase.2 ⟨Ne.symm hwv, hvU⟩, h.symm hPv⟩))
  have h3 : 2 < (nbr U P c0 a).card := by
    have := card_le_card hleaf
    have := card_insert_le c0 (nbr U P c0 a)
    omega
  obtain ⟨l1, hl1, l2, hl2, l3, hl3, h12, h13, h23⟩ := two_lt_card.1 h3
  obtain ⟨hl1e, hPl1⟩ := mem_filter.1 hl1
  obtain ⟨hl2e, hPl2⟩ := mem_filter.1 hl2
  obtain ⟨hl3e, hPl3⟩ := mem_filter.1 hl3
  -- every edge of colour `b` or `c` contains `c0`
  have hall : ∀ {x y z}, x ∈ U → y ∈ U → x ≠ y → (z = b ∨ z = c) → P x y z → x = c0 ∨ y = c0 := by
    intro x y z hx hy hxy hz hP
    by_contra hno
    push Not at hno
    have hza : z ≠ a := by rcases hz with rfl | rfl; exacts [h.ab.symm, h.ac.symm]
    have meet : ∀ {l}, l ∈ nbr U P c0 a → x = l ∨ y = l := by
      intro l hl
      obtain ⟨hle, hPl⟩ := mem_filter.1 hl
      obtain ⟨hlc, hlU⟩ := mem_erase.1 hle
      by_contra hn
      push Not at hn
      exact h.disj hx hy hc0U hlU hxy (Ne.symm hlc) hno.1 hn.1 hno.2 hn.2 (Or.inr hz) (Or.inl rfl) hza hP hPl
    rcases meet hl1 with e1 | e1 <;> rcases meet hl2 with e2 | e2 <;> rcases meet hl3 with e3 | e3
    · exact h12 (e1.symm.trans e2)
    · exact h12 (e1.symm.trans e2)
    · exact h13 (e1.symm.trans e3)
    · exact h23 (e2.symm.trans e3)
    · exact h23 (e2.symm.trans e3)
    · exact h13 (e1.symm.trans e3)
    · exact h12 (e1.symm.trans e2)
    · exact h12 (e1.symm.trans e2)
  -- every vertex other than `c0` sees at most one colour
  have hone : ∀ x ∈ U.erase c0, (if x ∈ supp U P a then 1 else 0) + (if x ∈ supp U P b then 1 else 0) +
      (if x ∈ supp U P c then 1 else 0) ≤ 1 := by
    intro x hx
    obtain ⟨hxc, hxU⟩ := mem_erase.1 hx
    have toc : ∀ {z}, (z = a ∨ z = b ∨ z = c) → x ∈ supp U P z → P x c0 z := by
      intro z hz hxz
      obtain ⟨-, y, hyU, hyx', hPy⟩ := mem_filter.1 hxz
      have : y = c0 := by
        rcases hz with rfl | hz
        · rcases hc0 hxU hyU (Ne.symm hyx') hPy with e | e
          · exact absurd e hxc
          · exact e
        · rcases hall hxU hyU (Ne.symm hyx') hz hPy with e | e
          · exact absurd e hxc
          · exact e
      rw [← this]; exact hPy
    have two : ∀ {z z'}, (z = a ∨ z = b ∨ z = c) → (z' = a ∨ z' = b ∨ z' = c) → z ≠ z' →
        ¬ (x ∈ supp U P z ∧ x ∈ supp U P z') := fun hz hz' hne hh =>
      hne (h.uniq hxU hc0U hxc hz hz' (toc hz hh.1) (toc hz' hh.2))
    have tab := two (Or.inl rfl) (Or.inr (Or.inl rfl)) h.ab
    have tac := two (Or.inl rfl) (Or.inr (Or.inr rfl)) h.ac
    have tbc := two (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h.bc
    split_ifs <;> first | omega | (exfalso; tauto)
  have hsum : (supp U P a).card + (supp U P b).card + (supp U P c).card =
      ∑ x ∈ U, ((if x ∈ supp U P a then 1 else 0) + (if x ∈ supp U P b then 1 else 0) +
        (if x ∈ supp U P c then 1 else 0)) := by
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    have e : ∀ z, U.filter (fun x => x ∈ supp U P z) = supp U P z := fun z => by
      ext x; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
    rw [e, e, e]
  rw [hsum, ← add_sum_erase _ _ hc0U]
  have hb := sum_le_sum hone
  simp only [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hc0U] at hb
  have hc : (if c0 ∈ supp U P a then 1 else 0) + (if c0 ∈ supp U P b then 1 else 0) +
      (if c0 ∈ supp U P c then 1 else 0) ≤ 3 := by split_ifs <;> omega
  have := card_pos.2 ⟨c0, hc0U⟩
  omega

/-- If colour `a` has two disjoint edges: `S ≤ u + 2`, or everything lies in a 4-set, or `S ≤ u + 4` with a vertex
having `≥ u − 4` neighbours of colour `a`. -/
lemma caseA (h : Good U P a b c) {e1 e2 f1 f2 : α} (he1 : e1 ∈ U) (he2 : e2 ∈ U) (hf1 : f1 ∈ U)
    (hf2 : f2 ∈ U) (hee : e1 ≠ e2) (hff : f1 ≠ f2) (d11 : e1 ≠ f1) (d12 : e1 ≠ f2) (d21 : e2 ≠ f1)
    (d22 : e2 ≠ f2) (hPe : P e1 e2 a) (hPf : P f1 f2 a) :
    (supp U P a).card + (supp U P b).card + (supp U P c).card ≤ U.card + 2 ∨
    (∃ Q ⊆ U, Q.card ≤ 4 ∧ ∀ x ∈ U, x ∉ Q → x ∉ supp U P a ∧ x ∉ supp U P b ∧ x ∉ supp U P c) ∨
    ((supp U P a).card + (supp U P b).card + (supp U P c).card ≤ U.card + 4 ∧
      ∃ v ∈ U, U.card ≤ (nbr U P v a).card + 4) := by
  have NAa : ∀ {z}, (z = b ∨ z = c) → z ≠ a := fun hz => by
    rcases hz with rfl | rfl
    exacts [h.ab.symm, h.ac.symm]
  have abc : ∀ {z}, (z = b ∨ z = c) → (z = a ∨ z = b ∨ z = c) := fun hz => Or.inr hz
  have meet : ∀ {x y x' y' z z'}, x ∈ U → y ∈ U → x' ∈ U → y' ∈ U → x ≠ y → x' ≠ y' →
      (z = a ∨ z = b ∨ z = c) → (z' = a ∨ z' = b ∨ z' = c) → z ≠ z' → P x y z → P x' y' z' →
      x = x' ∨ x = y' ∨ y = x' ∨ y = y' := by
    intro x y x' y' z z' hx hy hx' hy' hxy hxy' hz hz' hne hP hP'
    by_contra hn
    push Not at hn
    exact h.disj hx hy hx' hy' hxy hxy' hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 hz hz' hne hP hP'
  have inW : ∀ {x y z}, x ∈ U → y ∈ U → x ≠ y → (z = b ∨ z = c) → P x y z →
      x = e1 ∨ x = e2 ∨ x = f1 ∨ x = f2 := by
    intro x y z hx hy hxy hz hP
    have m1 := meet hx hy he1 he2 hxy hee (abc hz) (Or.inl rfl) (NAa hz) hP hPe
    have m2 := meet hx hy hf1 hf2 hxy hff (abc hz) (Or.inl rfl) (NAa hz) hP hPf
    by_contra hn
    push Not at hn
    obtain ⟨n1, n2, n3, n4⟩ := hn
    rcases m1 with e | e | e | e
    · exact n1 e
    · exact n2 e
    · rcases m2 with e' | e' | e' | e'
      · exact n3 e'
      · exact n4 e'
      · exact d11 (e.symm.trans e')
      · exact d12 (e.symm.trans e')
    · rcases m2 with e' | e' | e' | e'
      · exact n3 e'
      · exact n4 e'
      · exact d21 (e.symm.trans e')
      · exact d22 (e.symm.trans e')
  have suppW : ∀ {z}, (z = b ∨ z = c) → supp U P z ⊆ {e1, e2, f1, f2} := by
    intro z hz x hx
    obtain ⟨hxU, y, hyU, hyx, hP⟩ := mem_filter.1 hx
    rcases inW hxU hyU (Ne.symm hyx) hz hP with e | e | e | e <;> simp [e]
  have mkS : ∀ {x y z}, x ∈ U → y ∈ U → x ≠ y → P x y z → x ∈ supp U P z := fun hx hy hxy hP =>
    mem_filter.2 ⟨hx, _, hy, Ne.symm hxy, hP⟩
  by_cases A1 : ∃ x y x' y' z z', x ∈ U ∧ y ∈ U ∧ x' ∈ U ∧ y' ∈ U ∧ x ≠ y ∧ x' ≠ y' ∧ x ≠ x' ∧
      x ≠ y' ∧ y ≠ x' ∧ y ≠ y' ∧ (z = b ∨ z = c) ∧ (z' = b ∨ z' = c) ∧ P x y z ∧ P x' y' z'
  · right; left
    obtain ⟨x, y, x', y', z, z', hx, hy, hx', hy', hxy, hxy', h1, h2, h3, h4, hz, hz', hP, hP'⟩ := A1
    refine ⟨{e1, e2, f1, f2}, ?_, card_le_four, ?_⟩
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · intro v hvU hvW
      refine ⟨?_, fun hv => hvW (suppW (Or.inl rfl) hv), fun hv => hvW (suppW (Or.inr rfl) hv)⟩
      intro hv
      obtain ⟨-, w, hwU, hwv, hPa⟩ := mem_filter.1 hv
      have g1 := meet hvU hwU hx hy (Ne.symm hwv) hxy (Or.inl rfl) (abc hz) (NAa hz).symm hPa hP
      have g2 := meet hvU hwU hx' hy' (Ne.symm hwv) hxy' (Or.inl rfl) (abc hz') (NAa hz').symm hPa hP'
      have nx : v ≠ x := fun e => hvW (suppW hz (e ▸ mkS hx hy hxy hP))
      have ny : v ≠ y := fun e => hvW (suppW hz (e ▸ mkS hy hx (Ne.symm hxy) (h.symm hP)))
      have nx' : v ≠ x' := fun e => hvW (suppW hz' (e ▸ mkS hx' hy' hxy' hP'))
      have ny' : v ≠ y' := fun e => hvW (suppW hz' (e ▸ mkS hy' hx' (Ne.symm hxy') (h.symm hP')))
      rcases g1 with e | e | e | e
      · exact nx e
      · exact ny e
      · rcases g2 with e' | e' | e' | e'
        · exact nx' e'
        · exact ny' e'
        · exact h1 (e.symm.trans e')
        · exact h2 (e.symm.trans e')
      · rcases g2 with e' | e' | e' | e'
        · exact nx' e'
        · exact ny' e'
        · exact h3 (e.symm.trans e')
        · exact h4 (e.symm.trans e')
  -- now any two non-`a` edges meet
  have A2 : ∀ {x y x' y' z z'}, x ∈ U → y ∈ U → x' ∈ U → y' ∈ U → x ≠ y → x' ≠ y' →
      (z = b ∨ z = c) → (z' = b ∨ z' = c) → P x y z → P x' y' z' → x = x' ∨ x = y' ∨ y = x' ∨ y = y' := by
    intro x y x' y' z z' hx hy hx' hy' hxy hxy' hz hz' hP hP'
    by_contra hn
    push Not at hn
    exact A1 ⟨x, y, x', y', z, z', hx, hy, hx', hy', hxy, hxy', hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hz, hz',
      hP, hP'⟩
  have hSa : (supp U P a).card ≤ U.card := card_le_card (filter_subset _ _)
  by_cases A2a : ∃ c0 p p' z1 z2, c0 ∈ U ∧ p ∈ U ∧ p' ∈ U ∧ c0 ≠ p ∧ c0 ≠ p' ∧ p ≠ p' ∧
      (z1 = b ∨ z1 = c) ∧ (z2 = b ∨ z2 = c) ∧ P c0 p z1 ∧ P c0 p' z2
  · obtain ⟨c0, p, p', z1, z2, hc0, hp, hp', hc0p, hc0p', hpp, hz1, hz2, hP1, hP2⟩ := A2a
    -- (T) an `a`-edge cannot meet a triangle `c0 p p'` of non-`a` edges in all three sides
    have tri : ∀ {z}, (z = b ∨ z = c) → P p p' z → False := by
      intro z hz hP3
      have inT : ∀ {x1 x2}, x1 ∈ U → x2 ∈ U → x1 ≠ x2 → P x1 x2 a → x1 = c0 ∨ x1 = p ∨ x1 = p' := by
        intro x1 x2 hx1 hx2 hx12 hPa
        have m1 := meet hx1 hx2 hc0 hp hx12 hc0p (Or.inl rfl) (abc hz1) (NAa hz1).symm hPa hP1
        have m2 := meet hx1 hx2 hc0 hp' hx12 hc0p' (Or.inl rfl) (abc hz2) (NAa hz2).symm hPa hP2
        have m3 := meet hx1 hx2 hp hp' hx12 hpp (Or.inl rfl) (abc hz) (NAa hz).symm hPa hP3
        by_contra hn
        push Not at hn
        obtain ⟨n1, n2, n3⟩ := hn
        have q1 : x2 = c0 ∨ x2 = p := by
          rcases m1 with e | e | e | e
          exacts [absurd e n1, absurd e n2, Or.inl e, Or.inr e]
        have q2 : x2 = c0 ∨ x2 = p' := by
          rcases m2 with e | e | e | e
          exacts [absurd e n1, absurd e n3, Or.inl e, Or.inr e]
        have q3 : x2 = p ∨ x2 = p' := by
          rcases m3 with e | e | e | e
          exacts [absurd e n2, absurd e n3, Or.inl e, Or.inr e]
        rcases q1 with e | e <;> rcases q3 with e' | e'
        · exact hc0p (e.symm.trans e')
        · exact hc0p' (e.symm.trans e')
        · rcases q2 with e'' | e''
          · exact hc0p (e''.symm.trans e)
          · exact hpp (e.symm.trans e'')
        · exact hpp (e.symm.trans e')
      have hsub : ({e1, e2, f1, f2} : Finset α) ⊆ {c0, p, p'} := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact inT he1 he2 hee hPe
        · exact inT he2 he1 (Ne.symm hee) (h.symm hPe)
        · exact inT hf1 hf2 hff hPf
        · exact inT hf2 hf1 (Ne.symm hff) (h.symm hPf)
      have h4 : ({e1, e2, f1, f2} : Finset α).card = 4 := by
        rw [card_insert_of_notMem (by simp [hee, d11, d12]), card_insert_of_notMem (by simp [d21, d22]),
          card_pair hff]
      have := card_le_card hsub
      have := card_le_three (a := c0) (b := p) (c := p')
      omega
    -- every non-`a` edge contains `c0`
    have hc0all : ∀ {s w z}, s ∈ U → w ∈ U → s ≠ w → (z = b ∨ z = c) → P s w z → s = c0 ∨ w = c0 := by
      intro s w z hs hw hsw hz hP
      have m1 := A2 hs hw hc0 hp hsw hc0p hz hz1 hP hP1
      have m2 := A2 hs hw hc0 hp' hsw hc0p' hz hz2 hP hP2
      by_contra hn
      push Not at hn
      obtain ⟨n1, n2⟩ := hn
      have q1 : s = p ∨ w = p := by
        rcases m1 with e | e | e | e
        exacts [absurd e n1, Or.inl e, absurd e n2, Or.inr e]
      have q2 : s = p' ∨ w = p' := by
        rcases m2 with e | e | e | e
        exacts [absurd e n1, Or.inl e, absurd e n2, Or.inr e]
      rcases q1 with e | e <;> rcases q2 with e' | e'
      · exact hpp (e.symm.trans e')
      · subst e; subst e'; exact tri hz hP
      · subst e; subst e'; exact tri hz (h.symm hP)
      · exact hpp (e.symm.trans e')
    -- the non-`a` neighbours of `c0` lie in a 2-set
    have hG : ∃ G : Finset α, G.card ≤ 2 ∧ ∀ {q z}, q ∈ U → q ≠ c0 → (z = b ∨ z = c) → P c0 q z → q ∈ G := by
      have hc0W := inW hc0 hp hc0p hz1 hP1
      have side : ∀ {q z}, q ∈ U → q ≠ c0 → (z = b ∨ z = c) → P c0 q z →
          (c0 = e1 ∨ c0 = e2 ∨ q = e1 ∨ q = e2) ∧ (c0 = f1 ∨ c0 = f2 ∨ q = f1 ∨ q = f2) :=
        fun hq hqc hz hP => ⟨meet hc0 hq he1 he2 (Ne.symm hqc) hee (abc hz) (Or.inl rfl) (NAa hz) hP hPe,
          meet hc0 hq hf1 hf2 (Ne.symm hqc) hff (abc hz) (Or.inl rfl) (NAa hz) hP hPf⟩
      rcases hc0W with e | e | e | e
      · refine ⟨{f1, f2}, card_le_two, fun hq hqc hz hP => ?_⟩
        rcases (side hq hqc hz hP).2 with e' | e' | e' | e'
        · exact absurd (e.symm.trans e') d11
        · exact absurd (e.symm.trans e') d12
        · simp [e']
        · simp [e']
      · refine ⟨{f1, f2}, card_le_two, fun hq hqc hz hP => ?_⟩
        rcases (side hq hqc hz hP).2 with e' | e' | e' | e'
        · exact absurd (e.symm.trans e') d21
        · exact absurd (e.symm.trans e') d22
        · simp [e']
        · simp [e']
      · refine ⟨{e1, e2}, card_le_two, fun hq hqc hz hP => ?_⟩
        rcases (side hq hqc hz hP).1 with e' | e' | e' | e'
        · exact absurd (e'.symm.trans e) d11
        · exact absurd (e'.symm.trans e) d21
        · simp [e']
        · simp [e']
      · refine ⟨{e1, e2}, card_le_two, fun hq hqc hz hP => ?_⟩
        rcases (side hq hqc hz hP).1 with e' | e' | e' | e'
        · exact absurd (e'.symm.trans e) d12
        · exact absurd (e'.symm.trans e) d22
        · simp [e']
        · simp [e']
    obtain ⟨G, hGc, hGm⟩ := hG
    have hU1 : supp U P b ∪ supp U P c ⊆ insert c0 G := by
      intro x hx
      have hx' : ∃ z, (z = b ∨ z = c) ∧ x ∈ supp U P z := by
        rcases mem_union.1 hx with hx | hx
        exacts [⟨b, Or.inl rfl, hx⟩, ⟨c, Or.inr rfl, hx⟩]
      obtain ⟨z, hz, hxz⟩ := hx'
      obtain ⟨hxU, y, hyU, hyx, hP⟩ := mem_filter.1 hxz
      rcases hc0all hxU hyU (Ne.symm hyx) hz hP with e | e
      · exact mem_insert.2 (Or.inl e)
      · subst e
        exact mem_insert.2 (Or.inr (hGm hxU (Ne.symm hyx) hz (h.symm hP)))
    have hI1 : supp U P b ∩ supp U P c ⊆ {c0} := by
      intro x hx
      obtain ⟨hxb, hxc⟩ := mem_inter.1 hx
      by_contra hne
      rw [mem_singleton] at hne
      obtain ⟨hxU, y, hyU, hyx, hPb⟩ := mem_filter.1 hxb
      obtain ⟨-, y', hyU', hyx', hPc⟩ := mem_filter.1 hxc
      have ey : y = c0 := (hc0all hxU hyU (Ne.symm hyx) (Or.inl rfl) hPb).resolve_left hne
      have ey' : y' = c0 := (hc0all hxU hyU' (Ne.symm hyx') (Or.inr rfl) hPc).resolve_left hne
      subst ey; subst ey'
      exact h.bc (h.uniq hxU hyU hne (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hPb hPc)
    have hbc : (supp U P b).card + (supp U P c).card ≤ 4 := by
      have := card_union_add_card_inter (supp U P b) (supp U P c)
      have := card_le_card hU1
      have := card_le_card hI1
      have := card_insert_le c0 G
      simp only [card_singleton] at *
      omega
    have hSa' : supp U P a ⊆ {c0, p, p'} ∪ nbr U P c0 a := by
      intro x hx
      obtain ⟨hxU, w, hwU, hwx, hPa⟩ := mem_filter.1 hx
      by_cases hx3 : x = c0 ∨ x = p ∨ x = p'
      · apply mem_union_left; simpa using hx3
      push Not at hx3
      obtain ⟨n1, n2, n3⟩ := hx3
      have m1 := meet hxU hwU hc0 hp (Ne.symm hwx) hc0p (Or.inl rfl) (abc hz1) (NAa hz1).symm hPa hP1
      have m2 := meet hxU hwU hc0 hp' (Ne.symm hwx) hc0p' (Or.inl rfl) (abc hz2) (NAa hz2).symm hPa hP2
      have q1 : w = c0 ∨ w = p := by
        rcases m1 with e | e | e | e
        exacts [absurd e n1, absurd e n2, Or.inl e, Or.inr e]
      have q2 : w = c0 ∨ w = p' := by
        rcases m2 with e | e | e | e
        exacts [absurd e n1, absurd e n3, Or.inl e, Or.inr e]
      rcases q1 with e | e
      · subst e
        exact mem_union_right _ (mem_filter.2 ⟨mem_erase.2 ⟨n1, hxU⟩, h.symm hPa⟩)
      · rcases q2 with e' | e'
        · exact absurd (e.symm.trans e') (Ne.symm hc0p)
        · exact absurd (e.symm.trans e') hpp
    have ha3 : (supp U P a).card ≤ 3 + (nbr U P c0 a).card := by
      have := card_le_card hSa'
      have := card_union_le ({c0, p, p'} : Finset α) (nbr U P c0 a)
      have := card_le_three (a := c0) (b := p) (c := p')
      omega
    by_cases hsmall : (supp U P a).card + 2 ≤ U.card
    · left; omega
    · right; right
      exact ⟨by omega, c0, hc0, by omega⟩
  · -- no vertex has two distinct non-`a` neighbours: all non-`a` edges are one pair
    left
    have hno2 : ∀ {v q q' z1 z2}, v ∈ U → q ∈ U → q' ∈ U → v ≠ q → v ≠ q' → (z1 = b ∨ z1 = c) →
        (z2 = b ∨ z2 = c) → P v q z1 → P v q' z2 → q = q' := by
      intro v q q' z1 z2 hv hq hq' hvq hvq' hz1 hz2 hP1 hP2
      by_contra hne
      exact A2a ⟨v, q, q', z1, z2, hv, hq, hq', hvq, hvq', hne, hz1, hz2, hP1, hP2⟩
    by_cases hex : ∃ g1 g2 z0, g1 ∈ U ∧ g2 ∈ U ∧ g1 ≠ g2 ∧ (z0 = b ∨ z0 = c) ∧ P g1 g2 z0
    · obtain ⟨g1, g2, z0, hg1, hg2, hg12, hz0, hP0⟩ := hex
      have hU1 : supp U P b ∪ supp U P c ⊆ {g1, g2} := by
        intro x hx
        have hx' : ∃ z, (z = b ∨ z = c) ∧ x ∈ supp U P z := by
          rcases mem_union.1 hx with hx | hx
          exacts [⟨b, Or.inl rfl, hx⟩, ⟨c, Or.inr rfl, hx⟩]
        obtain ⟨z, hz, hxz⟩ := hx'
        obtain ⟨hxU, y, hyU, hyx, hP⟩ := mem_filter.1 hxz
        simp only [mem_insert, mem_singleton]
        rcases A2 hxU hyU hg1 hg2 (Ne.symm hyx) hg12 hz hz0 hP hP0 with e | e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · subst e
          exact Or.inr (hno2 hyU hxU hg2 hyx hg12 hz hz0 (h.symm hP) hP0)
        · subst e
          exact Or.inl (hno2 hyU hxU hg1 hyx (Ne.symm hg12) hz hz0 (h.symm hP) (h.symm hP0))
      have hI1 : supp U P b ∩ supp U P c = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hxb, hxc⟩ := mem_inter.1 hx
        obtain ⟨hxU, y, hyU, hyx, hPb⟩ := mem_filter.1 hxb
        obtain ⟨-, y', hyU', hyx', hPc⟩ := mem_filter.1 hxc
        have e := hno2 hxU hyU hyU' (Ne.symm hyx) (Ne.symm hyx') (Or.inl rfl) (Or.inr rfl) hPb hPc
        subst e
        exact h.bc (h.uniq hxU hyU (Ne.symm hyx) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hPb hPc)
      have := card_union_add_card_inter (supp U P b) (supp U P c)
      have := card_le_card hU1
      have := card_le_two (a := g1) (b := g2)
      rw [hI1, card_empty] at *
      omega
    · push Not at hex
      have e0 : ∀ {z}, (z = b ∨ z = c) → supp U P z = ∅ := by
        intro z hz
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hxU, y, hyU, hyx, hP⟩ := mem_filter.1 hx
        exact hex x y z hxU hyU (Ne.symm hyx) hz hP
      rw [e0 (Or.inl rfl), e0 (Or.inr rfl)]
      simp only [card_empty]
      omega

/-- two disjoint edges of colour `z` -/
def TwoDisj (U : Finset α) (P : α → α → β → Prop) (z : β) : Prop :=
  ∃ e1 e2 f1 f2, e1 ∈ U ∧ e2 ∈ U ∧ f1 ∈ U ∧ f2 ∈ U ∧ e1 ≠ e2 ∧ f1 ≠ f2 ∧ e1 ≠ f1 ∧ e1 ≠ f2 ∧
    e2 ≠ f1 ∧ e2 ≠ f2 ∧ P e1 e2 z ∧ P f1 f2 z

lemma nd_of_not {z : β} (hz : ¬ TwoDisj U P z) :
    ∀ {x y x' y'}, x ∈ U → y ∈ U → x' ∈ U → y' ∈ U → x ≠ y → x' ≠ y' → P x y z → P x' y' z →
      x = x' ∨ x = y' ∨ y = x' ∨ y = y' := by
  intro x y x' y' hx hy hx' hy' hxy hxy' hP hP'
  by_contra hn
  push Not at hn
  exact hz ⟨x, y, x', y', hx, hy, hx', hy', hxy, hxy', hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hP, hP'⟩

/-- **Structure lemma** (refining Sivashankar's Claim). -/
lemma struct (h : Good U P a b c) :
    (supp U P a).card + (supp U P b).card + (supp U P c).card ≤ U.card + 2 ∨
    (supp U P a).card + (supp U P b).card + (supp U P c).card ≤ 9 ∨
    (∃ Q ⊆ U, Q.card ≤ 4 ∧ ∀ x ∈ U, x ∉ Q → x ∉ supp U P a ∧ x ∉ supp U P b ∧ x ∉ supp U P c) ∨
    ((supp U P a).card + (supp U P b).card + (supp U P c).card ≤ U.card + 4 ∧
      ∃ v ∈ U, ∃ z, (z = a ∨ z = b ∨ z = c) ∧ U.card ≤ (nbr U P v z).card + 4) := by
  by_cases ha : TwoDisj U P a
  · obtain ⟨e1, e2, f1, f2, he1, he2, hf1, hf2, hee, hff, d11, d12, d21, d22, hPe, hPf⟩ := ha
    rcases caseA h he1 he2 hf1 hf2 hee hff d11 d12 d21 d22 hPe hPf with r | ⟨Q, hQ, hQc, hQx⟩ | ⟨r, v, hv, hn⟩
    · exact Or.inl r
    · exact Or.inr (Or.inr (Or.inl ⟨Q, hQ, hQc, hQx⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r, v, hv, a, Or.inl rfl, hn⟩))
  by_cases hb : TwoDisj U P b
  · obtain ⟨e1, e2, f1, f2, he1, he2, hf1, hf2, hee, hff, d11, d12, d21, d22, hPe, hPf⟩ := hb
    rcases caseA h.swap12 he1 he2 hf1 hf2 hee hff d11 d12 d21 d22 hPe hPf with
      r | ⟨Q, hQ, hQc, hQx⟩ | ⟨r, v, hv, hn⟩
    · left; omega
    · refine Or.inr (Or.inr (Or.inl ⟨Q, hQ, hQc, fun x hx hxQ => ?_⟩))
      obtain ⟨h1, h2, h3⟩ := hQx x hx hxQ
      exact ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, v, hv, b, Or.inr (Or.inl rfl), hn⟩))
  by_cases hc : TwoDisj U P c
  · obtain ⟨e1, e2, f1, f2, he1, he2, hf1, hf2, hee, hff, d11, d12, d21, d22, hPe, hPf⟩ := hc
    rcases caseA h.swap13 he1 he2 hf1 hf2 hee hff d11 d12 d21 d22 hPe hPf with
      r | ⟨Q, hQ, hQc, hQx⟩ | ⟨r, v, hv, hn⟩
    · left; omega
    · refine Or.inr (Or.inr (Or.inl ⟨Q, hQ, hQc, fun x hx hxQ => ?_⟩))
      obtain ⟨h1, h2, h3⟩ := hQx x hx hxQ
      exact ⟨h3, h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, v, hv, c, Or.inr (Or.inr rfl), hn⟩))
  by_cases h4a : 4 ≤ (supp U P a).card
  · exact Or.inl (caseB h (nd_of_not ha) h4a)
  by_cases h4b : 4 ≤ (supp U P b).card
  · have := caseB h.swap12 (nd_of_not hb) h4b
    left; omega
  by_cases h4c : 4 ≤ (supp U P c).card
  · have := caseB h.swap13 (nd_of_not hc) h4c
    left; omega
  right; left; omega

/-- proper colourings, colour `a` with two disjoint edges: confined or monochromatic -/
lemma properA (h : Good U P a b c)
    (hp : ∀ {x y y' z}, x ∈ U → y ∈ U → y' ∈ U → x ≠ y → x ≠ y' → y ≠ y' → (z = a ∨ z = b ∨ z = c) →
      P x y z → P x y' z → False)
    {e1 e2 f1 f2 : α} (he1 : e1 ∈ U) (he2 : e2 ∈ U) (hf1 : f1 ∈ U)
    (hf2 : f2 ∈ U) (hee : e1 ≠ e2) (hff : f1 ≠ f2) (d11 : e1 ≠ f1) (d12 : e1 ≠ f2) (d21 : e2 ≠ f1)
    (d22 : e2 ≠ f2) (hPe : P e1 e2 a) (hPf : P f1 f2 a) :
    (∃ Q ⊆ U, Q.card ≤ 4 ∧ ∀ x ∈ U, x ∉ Q → x ∉ supp U P a ∧ x ∉ supp U P b ∧ x ∉ supp U P c) ∨
    (supp U P a).card + (supp U P b).card + (supp U P c).card ≤ U.card := by
  have NAa : ∀ {z}, (z = b ∨ z = c) → z ≠ a := fun hz => by
    rcases hz with rfl | rfl
    exacts [h.ab.symm, h.ac.symm]
  have meet : ∀ {x y x' y' z z'}, x ∈ U → y ∈ U → x' ∈ U → y' ∈ U → x ≠ y → x' ≠ y' →
      (z = a ∨ z = b ∨ z = c) → (z' = a ∨ z' = b ∨ z' = c) → z ≠ z' → P x y z → P x' y' z' →
      x = x' ∨ x = y' ∨ y = x' ∨ y = y' := by
    intro x y x' y' z z' hx hy hx' hy' hxy hxy' hz hz' hne hP hP'
    by_contra hn
    push Not at hn
    exact h.disj hx hy hx' hy' hxy hxy' hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 hz hz' hne hP hP'
  have inW : ∀ {x y z}, x ∈ U → y ∈ U → x ≠ y → (z = b ∨ z = c) → P x y z →
      x = e1 ∨ x = e2 ∨ x = f1 ∨ x = f2 := by
    intro x y z hx hy hxy hz hP
    have m1 := meet hx hy he1 he2 hxy hee (Or.inr hz) (Or.inl rfl) (NAa hz) hP hPe
    have m2 := meet hx hy hf1 hf2 hxy hff (Or.inr hz) (Or.inl rfl) (NAa hz) hP hPf
    by_contra hn
    push Not at hn
    obtain ⟨n1, n2, n3, n4⟩ := hn
    rcases m1 with e | e | e | e
    · exact n1 e
    · exact n2 e
    · rcases m2 with e' | e' | e' | e'
      · exact n3 e'
      · exact n4 e'
      · exact d11 (e.symm.trans e')
      · exact d12 (e.symm.trans e')
    · rcases m2 with e' | e' | e' | e'
      · exact n3 e'
      · exact n4 e'
      · exact d21 (e.symm.trans e')
      · exact d22 (e.symm.trans e')
  by_cases hex : ∃ g1 g2 z0, g1 ∈ U ∧ g2 ∈ U ∧ g1 ≠ g2 ∧ (z0 = b ∨ z0 = c) ∧ P g1 g2 z0
  · left
    obtain ⟨g1, g2, z0, hg1, hg2, hg12, hz0, hP0⟩ := hex
    have g1W := inW hg1 hg2 hg12 hz0 hP0
    have g2W := inW hg2 hg1 (Ne.symm hg12) hz0 (h.symm hP0)
    -- every `a`-edge has both ends in `W`
    have aW : ∀ {s w}, s ∈ U → w ∈ U → s ≠ w → P s w a → s = e1 ∨ s = e2 ∨ s = f1 ∨ s = f2 := by
      intro s w hs hw hsw hP
      by_contra hn
      push Not at hn
      obtain ⟨n1, n2, n3, n4⟩ := hn
      have m := meet hs hw hg1 hg2 hsw hg12 (Or.inl rfl) (Or.inr hz0) (NAa hz0).symm hP hP0
      have hwW : w = g1 ∨ w = g2 := by
        rcases m with e | e | e | e
        · rcases g1W with e' | e' | e' | e' <;> [exact absurd (e.trans e') n1; exact absurd (e.trans e') n2;
            exact absurd (e.trans e') n3; exact absurd (e.trans e') n4]
        · rcases g2W with e' | e' | e' | e' <;> [exact absurd (e.trans e') n1; exact absurd (e.trans e') n2;
            exact absurd (e.trans e') n3; exact absurd (e.trans e') n4]
        · exact Or.inl e
        · exact Or.inr e
      have hwW' : w = e1 ∨ w = e2 ∨ w = f1 ∨ w = f2 := by
        rcases hwW with e | e <;> rw [e] <;> assumption
      have hPs := h.symm hP
      rcases hwW' with rfl | rfl | rfl | rfl
      · exact hp hw he2 hs hee (Ne.symm hsw) (fun e => n2 e.symm) (Or.inl rfl) hPe hPs
      · exact hp hw he1 hs (Ne.symm hee) (Ne.symm hsw) (fun e => n1 e.symm) (Or.inl rfl) (h.symm hPe) hPs
      · exact hp hw hf2 hs hff (Ne.symm hsw) (fun e => n4 e.symm) (Or.inl rfl) hPf hPs
      · exact hp hw hf1 hs (Ne.symm hff) (Ne.symm hsw) (fun e => n3 e.symm) (Or.inl rfl) (h.symm hPf) hPs
    refine ⟨{e1, e2, f1, f2}, ?_, card_le_four, fun x hx hxW => ?_⟩
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · have nW : ¬ (x = e1 ∨ x = e2 ∨ x = f1 ∨ x = f2) := by simpa using hxW
      refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
      · obtain ⟨-, y, hy, hyx, hP⟩ := mem_filter.1 hs
        exact nW (aW hx hy (Ne.symm hyx) hP)
      · obtain ⟨-, y, hy, hyx, hP⟩ := mem_filter.1 hs
        exact nW (inW hx hy (Ne.symm hyx) (Or.inl rfl) hP)
      · obtain ⟨-, y, hy, hyx, hP⟩ := mem_filter.1 hs
        exact nW (inW hx hy (Ne.symm hyx) (Or.inr rfl) hP)
  · right
    push Not at hex
    have e0 : ∀ {z}, (z = b ∨ z = c) → supp U P z = ∅ := by
      intro z hz
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxU, y, hyU, hyx, hP⟩ := mem_filter.1 hx
      exact hex x y z hxU hyU (Ne.symm hyx) hz hP
    rw [e0 (Or.inl rfl), e0 (Or.inr rfl)]
    simp only [card_empty, add_zero]
    exact card_le_card (filter_subset _ _)

/-- a proper colour class without two disjoint edges is a single pair -/
lemma proper_single {z : β} (h : Good U P a b c) (hz : z = a ∨ z = b ∨ z = c)
    (hp : ∀ {x y y' z}, x ∈ U → y ∈ U → y' ∈ U → x ≠ y → x ≠ y' → y ≠ y' → (z = a ∨ z = b ∨ z = c) →
      P x y z → P x y' z → False)
    (hnd : ¬ TwoDisj U P z) : (supp U P z).card ≤ 2 := by
  rcases (supp U P z).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · simp [he]
  obtain ⟨hx0U, y0, hy0U, hyx, hP0⟩ := mem_filter.1 hx0
  have hsub : supp U P z ⊆ {x0, y0} := by
    intro x hx
    obtain ⟨hxU, y, hyU, hyx', hP⟩ := mem_filter.1 hx
    simp only [mem_insert, mem_singleton]
    rcases nd_of_not hnd hxU hyU hx0U hy0U (Ne.symm hyx') (Ne.symm hyx) hP hP0 with e | e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · subst e
      by_contra hn
      push Not at hn
      exact hp hx0U hxU hy0U (Ne.symm hn.1) hyx.symm (hn.2) hz (h.symm hP) hP0
    · subst e
      by_contra hn
      push Not at hn
      exact hp hy0U hxU hx0U (Ne.symm hn.2) hyx (hn.1) hz (h.symm hP) (h.symm hP0)
  exact le_trans (card_le_card hsub) card_le_two

/-- **Proper structure lemma**: confined, or `S ≤ u`, or `S ≤ 6`. -/
lemma proper_struct (h : Good U P a b c)
    (hp : ∀ {x y y' z}, x ∈ U → y ∈ U → y' ∈ U → x ≠ y → x ≠ y' → y ≠ y' → (z = a ∨ z = b ∨ z = c) →
      P x y z → P x y' z → False) :
    (∃ Q ⊆ U, Q.card ≤ 4 ∧ ∀ x ∈ U, x ∉ Q → x ∉ supp U P a ∧ x ∉ supp U P b ∧ x ∉ supp U P c) ∨
    (supp U P a).card + (supp U P b).card + (supp U P c).card ≤ U.card ∨
    (supp U P a).card + (supp U P b).card + (supp U P c).card ≤ 6 := by
  have hp12 : ∀ {x y y' z}, x ∈ U → y ∈ U → y' ∈ U → x ≠ y → x ≠ y' → y ≠ y' →
      (z = b ∨ z = a ∨ z = c) → P x y z → P x y' z → False := fun a1 a2 a3 a4 a5 a6 hz =>
    hp a1 a2 a3 a4 a5 a6 (by rcases hz with h | h | h <;> simp [h])
  have hp13 : ∀ {x y y' z}, x ∈ U → y ∈ U → y' ∈ U → x ≠ y → x ≠ y' → y ≠ y' →
      (z = c ∨ z = b ∨ z = a) → P x y z → P x y' z → False := fun a1 a2 a3 a4 a5 a6 hz =>
    hp a1 a2 a3 a4 a5 a6 (by rcases hz with h | h | h <;> simp [h])
  by_cases ha : TwoDisj U P a
  · obtain ⟨e1, e2, f1, f2, he1, he2, hf1, hf2, hee, hff, d11, d12, d21, d22, hPe, hPf⟩ := ha
    rcases properA h hp he1 he2 hf1 hf2 hee hff d11 d12 d21 d22 hPe hPf with r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
  by_cases hb : TwoDisj U P b
  · obtain ⟨e1, e2, f1, f2, he1, he2, hf1, hf2, hee, hff, d11, d12, d21, d22, hPe, hPf⟩ := hb
    rcases properA h.swap12 hp12 he1 he2 hf1 hf2 hee hff d11 d12 d21 d22 hPe hPf with
      ⟨Q, hQ, hQc, hQx⟩ | r
    · refine Or.inl ⟨Q, hQ, hQc, fun x hx hxQ => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hQx x hx hxQ
      exact ⟨h2, h1, h3⟩
    · right; left; omega
  by_cases hc : TwoDisj U P c
  · obtain ⟨e1, e2, f1, f2, he1, he2, hf1, hf2, hee, hff, d11, d12, d21, d22, hPe, hPf⟩ := hc
    rcases properA h.swap13 hp13 he1 he2 hf1 hf2 hee hff d11 d12 d21 d22 hPe hPf with
      ⟨Q, hQ, hQc, hQx⟩ | r
    · refine Or.inl ⟨Q, hQ, hQc, fun x hx hxQ => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hQx x hx hxQ
      exact ⟨h3, h2, h1⟩
    · right; left; omega
  have := proper_single h (Or.inl rfl) hp ha
  have := proper_single h (Or.inr (Or.inl rfl)) hp hb
  have := proper_single h (Or.inr (Or.inr rfl)) hp hc
  right; right; omega

end graph

/- ### Glue: the colouring of each matched triple is `Good` -/

/-- the colouring relation: the witness of `x, y` lies in `z` -/
def Pw (x y z : Finset ℕ) : Prop := wit x y ∈ z

instance (x y z : Finset ℕ) : Decidable (Pw x y z) := inferInstanceAs (Decidable (wit x y ∈ z))

section glue
variable {J : Finset (Finset ℕ)} {M : Finset ℕ} {r : ℕ}

lemma mem_cov_of_blk {m : ℕ} (hm : m ∈ M) {z : Finset ℕ} (hz : z ∈ blk J m) : z ∈ cov J M :=
  mem_cov.2 ⟨m, hm, (mem_filter.1 hz).1, (mem_filter.1 hz).2⟩

/-- maximality: two disjoint pairs coloured by two different points of one matched triple would augment `M` -/
lemma augment (hI : Inter J) (hD : ∀ v, deg v J ≤ 3) (hM : IsMatch J M)
    (hmax : ∀ M', IsMatch J M' → M'.card ≤ M.card) {m : ℕ} (hm : m ∈ M)
    {x y x' y' z z' : Finset ℕ} (hx : x ∈ J \ cov J M) (hy : y ∈ J \ cov J M) (hx' : x' ∈ J \ cov J M)
    (hy' : y' ∈ J \ cov J M) (hxy : x ≠ y) (hxy' : x' ≠ y') (h1 : x ≠ x') (h2 : x ≠ y') (h3 : y ≠ x')
    (h4 : y ≠ y') (hz : z ∈ blk J m) (hz' : z' ∈ blk J m) (hzz : z ≠ z') (hw : wit x y ∈ z)
    (hw' : wit x' y' ∈ z') : False := by
  have hzc := mem_cov_of_blk hm hz
  have hzc' := mem_cov_of_blk hm hz'
  have xJ := (mem_sdiff.1 hx).1
  have yJ := (mem_sdiff.1 hy).1
  have xJ' := (mem_sdiff.1 hx').1
  have yJ' := (mem_sdiff.1 hy').1
  have zJ := cov_subset J M hzc
  have zJ' := cov_subset J M hzc'
  have nx := (mem_sdiff.1 hx).2
  have ny := (mem_sdiff.1 hy).2
  have nx' := (mem_sdiff.1 hx').2
  have ny' := (mem_sdiff.1 hy').2
  have hpm := wit_mem (hI x xJ y yJ)
  have hpm' := wit_mem (hI x' xJ' y' yJ')
  have hxz : x ≠ z := fun e => nx (e ▸ hzc)
  have hyz : y ≠ z := fun e => ny (e ▸ hzc)
  have hxz' : x' ≠ z' := fun e => nx' (e ▸ hzc')
  have hyz' : y' ≠ z' := fun e => ny' (e ▸ hzc')
  have pst : ∀ A ∈ blk J (wit x y), A = x ∨ A = y ∨ A = z := fun A hA =>
    mem_triple_of_card_le (hD _) (mem_star xJ hpm.1) (mem_star yJ hpm.2) (mem_star zJ hw) hxy hxz hyz hA
  have pst' : ∀ A ∈ blk J (wit x' y'), A = x' ∨ A = y' ∨ A = z' := fun A hA =>
    mem_triple_of_card_le (hD _) (mem_star xJ' hpm'.1) (mem_star yJ' hpm'.2) (mem_star zJ' hw') hxy' hxz'
      hyz' hA
  have c3 : (blk J (wit x y)).card = 3 :=
    le_antisymm (hD _) (three_le_deg xJ yJ zJ hpm.1 hpm.2 hw hxy hxz hyz)
  have c3' : (blk J (wit x' y')).card = 3 :=
    le_antisymm (hD _) (three_le_deg xJ' yJ' zJ' hpm'.1 hpm'.2 hw' hxy' hxz' hyz')
  have inC : ∀ {w A}, w ∈ M → A ∈ blk J w → A ∈ cov J M := fun hw hA =>
    mem_cov.2 ⟨_, hw, (mem_filter.1 hA).1, (mem_filter.1 hA).2⟩
  have hpM : wit x y ∉ M := fun h => nx (inC h (mem_filter.2 ⟨xJ, hpm.1⟩))
  have hpM' : wit x' y' ∉ M := fun h => nx' (inC h (mem_filter.2 ⟨xJ', hpm'.1⟩))
  have dpw : ∀ w ∈ M, w ≠ m → Disjoint (blk J (wit x y)) (blk J w) := by
    intro w hwM hwm
    rw [disjoint_left]; intro A hA hAw
    rcases pst A hA with rfl | rfl | rfl
    · exact nx (inC hwM hAw)
    · exact ny (inC hwM hAw)
    · exact disjoint_left.1 (hM.2 m hm w hwM (Ne.symm hwm)) hz hAw
  have dpw' : ∀ w ∈ M, w ≠ m → Disjoint (blk J (wit x' y')) (blk J w) := by
    intro w hwM hwm
    rw [disjoint_left]; intro A hA hAw
    rcases pst' A hA with rfl | rfl | rfl
    · exact nx' (inC hwM hAw)
    · exact ny' (inC hwM hAw)
    · exact disjoint_left.1 (hM.2 m hm w hwM (Ne.symm hwm)) hz' hAw
  have dpp : Disjoint (blk J (wit x y)) (blk J (wit x' y')) := by
    rw [disjoint_left]; intro A hA hA'
    rcases pst A hA with rfl | rfl | rfl <;> rcases pst' A hA' with e | e | e
    · exact h1 e
    · exact h2 e
    · exact nx (e ▸ hzc')
    · exact h3 e
    · exact h4 e
    · exact ny (e ▸ hzc')
    · exact nx' (e ▸ hzc)
    · exact ny' (e ▸ hzc)
    · exact hzz e
  have hpp : wit x y ≠ wit x' y' := by
    intro e
    have : x ∈ blk J (wit x' y') := by rw [← e]; exact mem_filter.2 ⟨xJ, hpm.1⟩
    exact disjoint_left.1 dpp (mem_filter.2 ⟨xJ, hpm.1⟩) this
  set M' := insert (wit x y) (insert (wit x' y') (M.erase m)) with hM'
  have hM'm : IsMatch J M' := by
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases mem_insert.1 hw with h | hw
      · rw [h]; exact c3
      rcases mem_insert.1 hw with h | hw
      · rw [h]; exact c3'
      exact hM.1 w (mem_of_mem_erase hw)
    · intro w hw w' hw' hne
      rcases mem_insert.1 hw with e | hw <;> rcases mem_insert.1 hw' with e' | hw'
      · exact absurd (e.trans e'.symm) hne
      · rw [e]
        rcases mem_insert.1 hw' with e'' | hw'
        · rw [e'']; exact dpp
        · exact dpw w' (mem_of_mem_erase hw') (ne_of_mem_erase hw')
      · rw [e']
        rcases mem_insert.1 hw with e'' | hw
        · rw [e'']; exact dpp.symm
        · exact (dpw w (mem_of_mem_erase hw) (ne_of_mem_erase hw)).symm
      · rcases mem_insert.1 hw with e | hw <;> rcases mem_insert.1 hw' with e' | hw'
        · exact absurd (e.trans e'.symm) hne
        · rw [e]; exact dpw' w' (mem_of_mem_erase hw') (ne_of_mem_erase hw')
        · rw [e']; exact (dpw' w (mem_of_mem_erase hw) (ne_of_mem_erase hw)).symm
        · exact hM.2 w (mem_of_mem_erase hw) w' (mem_of_mem_erase hw') hne
  have := hmax M' hM'm
  have hn1 : wit x' y' ∉ M.erase m := fun h => hpM' (mem_of_mem_erase h)
  have hn2 : wit x y ∉ insert (wit x' y') (M.erase m) := by
    rw [mem_insert]; push Not; exact ⟨hpp, fun h => hpM (mem_of_mem_erase h)⟩
  rw [hM', card_insert_of_notMem hn2, card_insert_of_notMem hn1, card_erase_of_mem hm] at this
  have := card_pos.2 ⟨m, hm⟩
  omega

lemma good_of (hI : Inter J) (hD : ∀ v, deg v J ≤ 3) (hM : IsMatch J M)
    (hmax : ∀ M', IsMatch J M' → M'.card ≤ M.card) {m : ℕ} (hm : m ∈ M) {a b c : Finset ℕ}
    (habc : blk J m = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Good (J \ cov J M) Pw a b c := by
  have zb : ∀ {z}, (z = a ∨ z = b ∨ z = c) → z ∈ blk J m := fun hz => by
    rw [habc]; rcases hz with rfl | rfl | rfl <;> simp
  exact {
    ab := hab, ac := hac, bc := hbc
    symm := fun {x y z} h => by unfold Pw at *; rw [wit_comm]; exact h
    uniq := fun hx hy hxy hz hz' h1 h2 =>
      col_uniq hI hD hx hy hxy (mem_cov_of_blk hm (zb hz)) (mem_cov_of_blk hm (zb hz')) h1 h2
    disj := fun hx hy hx' hy' hxy hxy' a1 a2 a3 a4 hz hz' hne h h' =>
      augment hI hD hM hmax hm hx hy hx' hy' hxy hxy' a1 a2 a3 a4 (zb hz) (zb hz') hne h h' }

/-- `Col x` in terms of supports -/
lemma Col_eq {x : Finset ℕ} (hx : x ∈ J \ cov J M) :
    Col J M x = (cov J M).filter (fun z => x ∈ supp (J \ cov J M) Pw z) := by
  ext z
  unfold Col supp
  rw [mem_filter, mem_filter, mem_filter]
  constructor
  · rintro ⟨hz, h⟩; exact ⟨hz, hx, h⟩
  · rintro ⟨hz, -, h⟩; exact ⟨hz, h⟩

/-- the colour count of `x` in the triple of `m` -/
def dd (J : Finset (Finset ℕ)) (M : Finset ℕ) (m : ℕ) (x : Finset ℕ) : ℕ :=
  ((blk J m).filter (fun z => x ∈ supp (J \ cov J M) Pw z)).card

lemma Col_card_eq (hM : IsMatch J M) {x : Finset ℕ} (hx : x ∈ J \ cov J M) :
    (Col J M x).card = ∑ m ∈ M, dd J M m x := by
  rw [Col_eq hx]
  have hc : (cov J M).filter (fun z => x ∈ supp (J \ cov J M) Pw z) =
      M.biUnion (fun m => (blk J m).filter (fun z => x ∈ supp (J \ cov J M) Pw z)) :=
    filter_biUnion M (blk J) _
  rw [hc, card_biUnion (fun w hw w' hw' hne => disjoint_of_subset_left (filter_subset _ _)
    (disjoint_of_subset_right (filter_subset _ _) (hM.2 w hw w' hw' hne)))]
  rfl

lemma sum_dd (m : ℕ) :
    ∑ x ∈ J \ cov J M, dd J M m x = ∑ z ∈ blk J m, (supp (J \ cov J M) Pw z).card := by
  unfold dd
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => ?_)
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_filter, supp]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨h.1, h⟩

lemma dd_le (hM : IsMatch J M) {m : ℕ} (hm : m ∈ M) (x : Finset ℕ) : dd J M m x ≤ 3 := by
  unfold dd; rw [← hM.1 m hm]; exact card_le_card (filter_subset _ _)

/-- a vertex with `≥ u − 4` neighbours of one colour sees at most 4 colours -/
lemma heavy_col (hI : Inter J) (hD : ∀ v, deg v J ≤ 3) {v z : Finset ℕ} (hv : v ∈ J \ cov J M)
    (hz : z ∈ cov J M) (hn : (J \ cov J M).card ≤ (nbr (J \ cov J M) Pw v z).card + 4) :
    (Col J M v).card ≤ 4 := by
  set U := J \ cov J M
  set R := (U.erase v) \ nbr U Pw v z
  have hsub : Col J M v ⊆ insert z (R.biUnion (fun y => (cov J M).filter (fun z' => wit v y ∈ z'))) := by
    intro z' hz'
    obtain ⟨hz'c, y, hyU, hyv, hw⟩ := mem_filter.1 hz'
    by_cases e : z' = z
    · exact mem_insert.2 (Or.inl e)
    refine mem_insert.2 (Or.inr (mem_biUnion.2 ⟨y, mem_sdiff.2 ⟨mem_erase.2 ⟨hyv, hyU⟩, ?_⟩,
      mem_filter.2 ⟨hz'c, hw⟩⟩))
    intro hyn
    have hwz : wit v y ∈ z := (mem_filter.1 hyn).2
    exact e (col_uniq hI hD hv hyU (Ne.symm hyv) hz'c hz hw hwz)
  have hpiece : ∀ y ∈ R, ((cov J M).filter (fun z' => wit v y ∈ z')).card ≤ 1 := by
    intro y hy
    obtain ⟨hy1, -⟩ := mem_sdiff.1 hy
    obtain ⟨hyv, hyU⟩ := mem_erase.1 hy1
    rw [card_le_one]
    intro p hp q hq
    exact col_uniq hI hD hv hyU (Ne.symm hyv) (mem_filter.1 hp).1 (mem_filter.1 hq).1 (mem_filter.1 hp).2
      (mem_filter.1 hq).2
  have hR : R.card + (nbr U Pw v z).card = (U.erase v).card := by
    have e1 : R.card = (U.erase v).card - (nbr U Pw v z).card := card_sdiff_of_subset (filter_subset _ _)
    have e2 : (nbr U Pw v z).card ≤ (U.erase v).card := card_le_card (filter_subset _ _)
    omega
  rw [card_erase_of_mem hv] at hR
  have h1 := card_le_card hsub
  have h2 := card_insert_le z (R.biUnion (fun y => (cov J M).filter (fun z' => wit v y ∈ z')))
  have h3 := card_biUnion_le (s := R) (t := fun y => (cov J M).filter (fun z' => wit v y ∈ z'))
  have h4 : ∑ y ∈ R, ((cov J M).filter (fun z' => wit v y ∈ z')).card ≤ ∑ y ∈ R, 1 := sum_le_sum hpiece
  simp only [sum_const, smul_eq_mul, mul_one] at h4
  have := card_pos.2 ⟨v, hv⟩
  omega

/-- Lemma 1: `q ≤ 2r + 1` -/
lemma card_le_2r (hU : ∀ A ∈ J, A.card = r) (hI : Inter J) (hD : ∀ v, deg v J ≤ 3) :
    J.card ≤ 2 * r + 1 := by
  rcases J.eq_empty_or_nonempty with h | ⟨E, hE⟩
  · simp [h]
  have hle : ∑ u ∈ E, deg u (J.erase E) ≤ ∑ u ∈ E, 2 := by
    apply sum_le_sum; intro u hu
    have h1 := deg_erase hE hu; have h2 := hD u; omega
  have := card_le_sum hI hE
  rw [card_erase_of_mem hE] at this
  simp [hU E hE] at hle
  omega

end glue

/- ### The arithmetic -/

section arith
variable {J : Finset (Finset ℕ)} {M : Finset ℕ} {r : ℕ}

/-- the colour mass of the triple of `m` -/
def SS (J : Finset (Finset ℕ)) (M : Finset ℕ) (m : ℕ) : ℕ :=
  ∑ z ∈ blk J m, (supp (J \ cov J M) Pw z).card

lemma sum_Col (hM : IsMatch J M) :
    ∑ x ∈ J \ cov J M, (Col J M x).card = ∑ m ∈ M, SS J M m := by
  rw [sum_congr rfl (fun x hx => Col_card_eq hM hx), sum_comm]
  exact sum_congr rfl (fun m _ => sum_dd m)

lemma SS_eq_sum_dd (m : ℕ) : SS J M m = ∑ x ∈ J \ cov J M, dd J M m x := (sum_dd m).symm

/-- the structure lemma for the triple of `m` -/
lemma struct_m (hI : Inter J) (hD : ∀ v, deg v J ≤ 3) (hM : IsMatch J M)
    (hmax : ∀ M', IsMatch J M' → M'.card ≤ M.card) {m : ℕ} (hm : m ∈ M) :
    SS J M m ≤ (J \ cov J M).card + 2 ∨ SS J M m ≤ 9 ∨
    (∃ Q ⊆ J \ cov J M, Q.card ≤ 4 ∧ ∀ x ∈ J \ cov J M, x ∉ Q → dd J M m x = 0) ∨
    (SS J M m ≤ (J \ cov J M).card + 4 ∧ ∃ v ∈ J \ cov J M, (Col J M v).card ≤ 4) := by
  obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := card_eq_three.1 (hM.1 m hm)
  have hG := good_of hI hD hM hmax hm habc hab hac hbc
  have hS : SS J M m = (supp (J \ cov J M) Pw a).card + (supp (J \ cov J M) Pw b).card +
      (supp (J \ cov J M) Pw c).card := by
    unfold SS; rw [habc, sum_insert (by simp [hab, hac]), sum_pair hbc]; ring
  have zc : ∀ {z}, (z = a ∨ z = b ∨ z = c) → z ∈ cov J M := fun hz => mem_cov_of_blk hm (by
    rw [habc]; rcases hz with rfl | rfl | rfl <;> simp)
  rcases struct hG with h | h | ⟨Q, hQ, hQc, hQx⟩ | ⟨h, v, hv, z, hz, hn⟩
  · left; omega
  · right; left; omega
  · right; right; left
    refine ⟨Q, hQ, hQc, fun x hx hxQ => ?_⟩
    obtain ⟨n1, n2, n3⟩ := hQx x hx hxQ
    unfold dd
    rw [card_eq_zero, filter_eq_empty_iff, habc]
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · right; right; right
    exact ⟨by omega, v, hv, heavy_col hI hD hv (zc hz) hn⟩

/-- a confined triple has mass `≤ 12` -/
lemma SS_conf (hM : IsMatch J M) {m : ℕ} (hm : m ∈ M) {Q : Finset (Finset ℕ)} (hQc : Q.card ≤ 4)
    (hQx : ∀ x ∈ J \ cov J M, x ∉ Q → dd J M m x = 0) : SS J M m ≤ 12 := by
  rw [SS_eq_sum_dd, ← sum_filter_add_sum_filter_not (J \ cov J M) (fun x => x ∈ Q)]
  have h0 : ∑ x ∈ (J \ cov J M).filter (fun x => x ∉ Q), dd J M m x = 0 :=
    sum_eq_zero (fun x hx => hQx x (mem_filter.1 hx).1 (mem_filter.1 hx).2)
  have h1 : ∑ x ∈ (J \ cov J M).filter (fun x => x ∈ Q), dd J M m x ≤
      ∑ x ∈ (J \ cov J M).filter (fun x => x ∈ Q), 3 := sum_le_sum (fun x _ => dd_le hM hm x)
  have h2 : ((J \ cov J M).filter (fun x => x ∈ Q)).card ≤ Q.card :=
    card_le_card (fun x hx => (mem_filter.1 hx).2)
  simp only [sum_const, smul_eq_mul] at h1
  omega

lemma Col_le_cov {x : Finset ℕ} : (Col J M x).card ≤ (cov J M).card := card_le_card (filter_subset _ _)

/-- all triples confined: counting incidences -/
lemma allconf (hM : IsMatch J M) {k : ℕ}
    (hall : ∀ m ∈ M, ∃ Q, Q ⊆ J \ cov J M ∧ Q.card ≤ 4 ∧ ∀ x ∈ J \ cov J M, x ∉ Q → dd J M m x = 0)
    (hcol : ∀ x ∈ J \ cov J M, k ≤ (Col J M x).card) :
    (J \ cov J M).card * ((k + 2) / 3) ≤ 4 * M.card := by
  choose! Q hQ using hall
  have hn : ∀ x ∈ J \ cov J M, (k + 2) / 3 ≤ (M.filter (fun m => x ∈ Q m)).card := by
    intro x hx
    have h1 := hcol x hx
    rw [Col_card_eq hM hx] at h1
    have h2 : ∑ m ∈ M, dd J M m x ≤ ∑ m ∈ M, (if x ∈ Q m then 3 else 0) := by
      apply sum_le_sum; intro m hm
      by_cases hxq : x ∈ Q m
      · simp only [hxq, if_true]; exact dd_le hM hm x
      · simp only [hxq, if_false]; exact le_of_eq ((hQ m hm).2.2 x hx hxq)
    rw [← sum_filter] at h2
    simp only [sum_const, smul_eq_mul] at h2
    omega
  have hs1 : ∑ x ∈ J \ cov J M, (k + 2) / 3 ≤ ∑ x ∈ J \ cov J M, (M.filter (fun m => x ∈ Q m)).card :=
    sum_le_sum hn
  have hs2 : ∑ x ∈ J \ cov J M, (M.filter (fun m => x ∈ Q m)).card =
      ∑ m ∈ M, ((J \ cov J M).filter (fun x => x ∈ Q m)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hs3 : ∑ m ∈ M, ((J \ cov J M).filter (fun x => x ∈ Q m)).card ≤ ∑ m ∈ M, 4 :=
    sum_le_sum (fun m hm => le_trans (card_le_card (fun x hx => (mem_filter.1 hx).2)) (hQ m hm).2.1)
  simp only [sum_const, smul_eq_mul] at hs1 hs3
  rw [hs2] at hs1
  linarith

/-- confined triple: the mass is a sum over `Q` -/
lemma SS_Q {m : ℕ} {Q : Finset (Finset ℕ)} (hQ : Q ⊆ J \ cov J M)
    (hQx : ∀ x ∈ J \ cov J M, x ∉ Q → dd J M m x = 0) : SS J M m = ∑ x ∈ Q, dd J M m x := by
  rw [SS_eq_sum_dd]; exact (sum_subset hQ (fun x hx hxQ => hQx x hx hxQ)).symm

/-- a point seeing all three colours of a confined triple is joined to every other point of `Q` -/
lemma full_adj (hI : Inter J) (hD : ∀ v, deg v J ≤ 3) (hM : IsMatch J M) {m : ℕ} (hm : m ∈ M)
    {Q : Finset (Finset ℕ)} (hQc : Q.card ≤ 4) (hQx : ∀ x ∈ J \ cov J M, x ∉ Q → dd J M m x = 0)
    {x : Finset ℕ} (hx : x ∈ J \ cov J M) (h3 : dd J M m x = 3) :
    4 ≤ Q.card ∧ x ∈ Q ∧ ∀ y ∈ Q, y ≠ x → ∃ z ∈ blk J m, wit x y ∈ z := by
  have hxQ : x ∈ Q := by
    by_contra h; have := hQx x hx h; omega
  have hall : (blk J m).filter (fun z => x ∈ supp (J \ cov J M) Pw z) = blk J m :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [hM.1 m hm]; unfold dd at h3; omega)
  obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := card_eq_three.1 (hM.1 m hm)
  have getn : ∀ {z}, z ∈ blk J m → ∃ y ∈ J \ cov J M, y ≠ x ∧ wit x y ∈ z ∧ y ∈ Q := by
    intro z hz
    have : z ∈ (blk J m).filter (fun z => x ∈ supp (J \ cov J M) Pw z) := by rw [hall]; exact hz
    obtain ⟨-, y, hy, hyx, hw⟩ := mem_filter.1 (mem_filter.1 this).2
    refine ⟨y, hy, hyx, hw, ?_⟩
    by_contra hyQ
    have h0 := hQx y hy hyQ
    unfold dd at h0
    rw [card_eq_zero, filter_eq_empty_iff] at h0
    exact h0 hz (mem_filter.2 ⟨hy, x, hx, Ne.symm hyx, by unfold Pw; rw [wit_comm]; exact hw⟩)
  have ha : a ∈ blk J m := by rw [habc]; simp
  have hb : b ∈ blk J m := by rw [habc]; simp
  have hc : c ∈ blk J m := by rw [habc]; simp
  obtain ⟨ya, hya, hyax, hwa, hyaQ⟩ := getn ha
  obtain ⟨yb, hyb, hybx, hwb, hybQ⟩ := getn hb
  obtain ⟨yc, hyc, hycx, hwc, hycQ⟩ := getn hc
  have zc : ∀ {z}, z ∈ blk J m → z ∈ cov J M := fun hz => mem_cov_of_blk hm hz
  have dab : ya ≠ yb := fun e => hab (col_uniq hI hD hx hya (Ne.symm hyax) (zc ha) (zc hb) hwa
    (by rw [e]; exact hwb))
  have dac : ya ≠ yc := fun e => hac (col_uniq hI hD hx hya (Ne.symm hyax) (zc ha) (zc hc) hwa
    (by rw [e]; exact hwc))
  have dbc : yb ≠ yc := fun e => hbc (col_uniq hI hD hx hyb (Ne.symm hybx) (zc hb) (zc hc) hwb
    (by rw [e]; exact hwc))
  have h4 : 4 ≤ Q.card := by
    have hsub : ({x, ya, yb, yc} : Finset (Finset ℕ)) ⊆ Q := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [Ne.symm hyax, Ne.symm hybx, Ne.symm hycx]),
      card_insert_of_notMem (by simp [dab, dac]), card_pair dbc] at this
    exact this
  refine ⟨h4, hxQ, fun y hy hyx => ?_⟩
  have hle : (Q.erase x).card ≤ 3 := by rw [card_erase_of_mem hxQ]; omega
  rcases mem_triple_of_card_le hle (mem_erase.2 ⟨hyax, hyaQ⟩) (mem_erase.2 ⟨hybx, hybQ⟩)
      (mem_erase.2 ⟨hycx, hycQ⟩) dab dac dbc (mem_erase.2 ⟨hyx, hy⟩) with e | e | e
  · exact ⟨a, ha, e ▸ hwa⟩
  · exact ⟨b, hb, e ▸ hwb⟩
  · exact ⟨c, hc, e ▸ hwc⟩

/-- a pair cannot be coloured from two different triples -/
lemma conflict (hI : Inter J) (hD : ∀ v, deg v J ≤ 3) (hM : IsMatch J M) {m m' : ℕ} (hm : m ∈ M)
    (hm' : m' ∈ M) (hne : m ≠ m') {x y : Finset ℕ} (hx : x ∈ J \ cov J M) (hy : y ∈ J \ cov J M)
    (hxy : x ≠ y) {z z' : Finset ℕ} (hz : z ∈ blk J m) (hz' : z' ∈ blk J m') (h1 : wit x y ∈ z)
    (h2 : wit x y ∈ z') : False := by
  have := col_uniq hI hD hx hy hxy (mem_cov_of_blk hm hz) (mem_cov_of_blk hm' hz') h1 h2
  subst this
  exact disjoint_left.1 (hM.2 m hm m' hm' hne) hz hz'

lemma SS12 (hM : IsMatch J M) {m : ℕ} (hm : m ∈ M) {Q : Finset (Finset ℕ)} (hQ : Q ⊆ J \ cov J M)
    (hQc : Q.card ≤ 4) (hQx : ∀ x ∈ J \ cov J M, x ∉ Q → dd J M m x = 0) (h12 : SS J M m = 12) :
    ∀ x ∈ Q, dd J M m x = 3 := by
  rw [SS_Q hQ hQx] at h12
  intro x hx
  by_contra hne
  have h2 : dd J M m x ≤ 2 := by have := dd_le hM hm x; omega
  rw [← add_sum_erase _ _ hx] at h12
  have := sum_le_sum (fun y (_ : y ∈ Q.erase x) => dd_le hM hm y)
  simp only [sum_const, smul_eq_mul, card_erase_of_mem hx] at this
  have hq3 : Q.card - 1 ≤ 3 := by omega
  have : (Q.card - 1) * 3 ≤ 9 := by omega
  omega

lemma SS11 (hM : IsMatch J M) {m : ℕ} (hm : m ∈ M) {Q : Finset (Finset ℕ)} (hQ : Q ⊆ J \ cov J M)
    (hQc : Q.card ≤ 4) (hQx : ∀ x ∈ J \ cov J M, x ∉ Q → dd J M m x = 0) (h11 : 11 ≤ SS J M m) :
    ∃ x1 ∈ Q, ∃ x2 ∈ Q, x1 ≠ x2 ∧ dd J M m x1 = 3 ∧ dd J M m x2 = 3 := by
  rw [SS_Q hQ hQx] at h11
  have hb : ∑ x ∈ Q, dd J M m x ≤ ∑ x ∈ Q, (2 + if dd J M m x = 3 then 1 else 0) := by
    apply sum_le_sum; intro x _
    have := dd_le hM hm x
    split_ifs <;> omega
  rw [sum_add_distrib, ← sum_filter] at hb
  simp only [sum_const, smul_eq_mul, mul_one] at hb
  have : 1 < (Q.filter (fun x => dd J M m x = 3)).card := by omega
  obtain ⟨x1, h1, x2, h2, hne⟩ := one_lt_card.1 this
  exact ⟨x1, (mem_filter.1 h1).1, x2, (mem_filter.1 h2).1, hne, (mem_filter.1 h1).2, (mem_filter.1 h2).2⟩

/-- the case `u = 7`, `t = 4` (every unmatched point sees 6 colours) -/
lemma case74 (hI : Inter J) (hD : ∀ v, deg v J ≤ 3) (hM : IsMatch J M)
    (hmax : ∀ M', IsMatch J M' → M'.card ≤ M.card) (hu : (J \ cov J M).card = 7) (ht : M.card = 4)
    (hcol : ∀ x ∈ J \ cov J M, 6 ≤ (Col J M x).card) : False := by
  classical
  set U := J \ cov J M with hUdef
  -- (1) the colours of `x` are witnessed by distinct partners
  have colT : ∀ {x : Finset ℕ} {T : Finset (Finset ℕ)}, x ∈ U → T ⊆ U.erase x →
      (∀ z ∈ Col J M x, ∃ y ∈ T, wit x y ∈ z) → (Col J M x).card ≤ T.card := by
    intro x T hx hT hw
    have hsub : Col J M x ⊆ T.biUnion (fun y => (cov J M).filter (fun z => wit x y ∈ z)) := by
      intro z hz
      obtain ⟨y, hy, hwy⟩ := hw z hz
      exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨(mem_filter.1 hz).1, hwy⟩⟩
    have hp : ∀ y ∈ T, ((cov J M).filter (fun z => wit x y ∈ z)).card ≤ 1 := by
      intro y hy
      obtain ⟨hyx, hyU⟩ := mem_erase.1 (hT hy)
      rw [card_le_one]; intro p hp q hq
      exact col_uniq hI hD hx hyU (Ne.symm hyx) (mem_filter.1 hp).1 (mem_filter.1 hq).1
        (mem_filter.1 hp).2 (mem_filter.1 hq).2
    have h1 := card_le_card hsub
    have h2 := card_biUnion_le (s := T) (t := fun y => (cov J M).filter (fun z => wit x y ∈ z))
    have h3 : ∑ y ∈ T, ((cov J M).filter (fun z => wit x y ∈ z)).card ≤ ∑ y ∈ T, 1 := sum_le_sum hp
    simp only [sum_const, smul_eq_mul, mul_one] at h3
    omega
  -- (2) every pair is coloured, and the colours at a point are distinct
  have total : ∀ {x y : Finset ℕ}, x ∈ U → y ∈ U → x ≠ y → ∃ z ∈ cov J M, wit x y ∈ z := by
    intro x y hx hy hxy
    by_contra hno
    push Not at hno
    have := colT (T := (U.erase x).erase y) hx (erase_subset _ _) (by
      intro z hz
      obtain ⟨hzc, y', hy', hy'x, hw⟩ := mem_filter.1 hz
      refine ⟨y', mem_erase.2 ⟨?_, mem_erase.2 ⟨hy'x, hy'⟩⟩, hw⟩
      rintro rfl; exact hno z hzc hw)
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hxy, hy⟩), card_erase_of_mem hx, hu] at this
    have := hcol x hx; omega
  have proper : ∀ {x y y' z : Finset ℕ}, x ∈ U → y ∈ U → y' ∈ U → x ≠ y → x ≠ y' → y ≠ y' →
      z ∈ cov J M → wit x y ∈ z → wit x y' ∈ z → False := by
    intro x y y' z hx hy hy' hxy hxy' hyy' hz h1 h2
    have := colT (T := (U.erase x).erase y') hx (erase_subset _ _) (by
      intro z' hz'
      obtain ⟨hz'c, w, hw, hwx, hww⟩ := mem_filter.1 hz'
      by_cases e : w = y'
      · subst e
        have : z' = z := col_uniq hI hD hx hw (Ne.symm hwx) hz'c hz hww h2
        subst this
        exact ⟨y, mem_erase.2 ⟨hyy', mem_erase.2 ⟨Ne.symm hxy, hy⟩⟩, h1⟩
      · exact ⟨w, mem_erase.2 ⟨e, mem_erase.2 ⟨hwx, hw⟩⟩, hww⟩)
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hxy', hy'⟩), card_erase_of_mem hx, hu] at this
    have := hcol x hx; omega
  -- (3) each triple is confined or has mass `≤ 7`
  have cls : ∀ m ∈ M, (∃ Q, Q ⊆ U ∧ Q.card ≤ 4 ∧ ∀ x ∈ U, x ∉ Q → dd J M m x = 0) ∨ SS J M m ≤ 7 := by
    intro m hm
    obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := card_eq_three.1 (hM.1 m hm)
    have hG := good_of hI hD hM hmax hm habc hab hac hbc
    have zc : ∀ {z}, (z = a ∨ z = b ∨ z = c) → z ∈ cov J M := fun hz => mem_cov_of_blk hm (by
      rw [habc]; rcases hz with rfl | rfl | rfl <;> simp)
    have hS : SS J M m = (supp U Pw a).card + (supp U Pw b).card + (supp U Pw c).card := by
      unfold SS; rw [habc, sum_insert (by simp [hab, hac]), sum_pair hbc]; ring
    rcases proper_struct hG (fun hx hy hy' hxy hxy' hyy' hz h1 h2 =>
        proper hx hy hy' hxy hxy' hyy' (zc hz) h1 h2) with ⟨Q, hQ, hQc, hQx⟩ | h | h
    · left
      refine ⟨Q, hQ, hQc, fun x hx hxQ => ?_⟩
      obtain ⟨n1, n2, n3⟩ := hQx x hx hxQ
      unfold dd
      rw [card_eq_zero, filter_eq_empty_iff, habc]
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · right; simp only [← hUdef] at h hS; omega
    · right; simp only [← hUdef] at h hS; omega
  -- (4) total mass `≥ 42`
  have hmass : 42 ≤ ∑ m ∈ M, SS J M m := by
    rw [← sum_Col hM]
    have := sum_le_sum hcol
    simp only [sum_const, smul_eq_mul] at this
    rw [hu] at this; omega
  set Mc := M.filter (fun m => ∃ Q, Q ⊆ U ∧ Q.card ≤ 4 ∧ ∀ x ∈ U, x ∉ Q → dd J M m x = 0) with hMc
  have hsplit : ∑ m ∈ Mc, SS J M m + ∑ m ∈ M.filter (fun m => ¬ ∃ Q, Q ⊆ U ∧ Q.card ≤ 4 ∧
      ∀ x ∈ U, x ∉ Q → dd J M m x = 0), SS J M m = ∑ m ∈ M, SS J M m :=
    sum_filter_add_sum_filter_not _ _ _
  have hcard : Mc.card + (M.filter (fun m => ¬ ∃ Q, Q ⊆ U ∧ Q.card ≤ 4 ∧
      ∀ x ∈ U, x ∉ Q → dd J M m x = 0)).card = M.card := card_filter_add_card_filter_not _
  have hc12 : ∑ m ∈ Mc, SS J M m ≤ ∑ m ∈ Mc, 12 := by
    apply sum_le_sum; intro m hm
    obtain ⟨hmM, Q, -, hQc, hQx⟩ := mem_filter.1 hm
    exact SS_conf hM hmM hQc hQx
  have hc7 : ∑ m ∈ M.filter (fun m => ¬ ∃ Q, Q ⊆ U ∧ Q.card ≤ 4 ∧ ∀ x ∈ U, x ∉ Q → dd J M m x = 0),
      SS J M m ≤ ∑ m ∈ M.filter (fun m => ¬ ∃ Q, Q ⊆ U ∧ Q.card ≤ 4 ∧ ∀ x ∈ U, x ∉ Q → dd J M m x = 0),
      7 := by
    apply sum_le_sum; intro m hm
    obtain ⟨hmM, hn⟩ := mem_filter.1 hm
    rcases cls m hmM with h | h
    · exact absurd h hn
    · exact h
  simp only [sum_const, smul_eq_mul] at hc12 hc7
  have hMc3 : 3 ≤ Mc.card := by omega
  have hQall : ∀ m ∈ Mc, ∃ Q, Q ⊆ U ∧ Q.card ≤ 4 ∧ ∀ x ∈ U, x ∉ Q → dd J M m x = 0 :=
    fun m hm => (mem_filter.1 hm).2
  choose! Q hQ using hQall
  have McM : Mc ⊆ M := filter_subset _ _
  -- adjacency inside two full confined triples is impossible
  have twofull : ∀ {m m' : ℕ}, m ∈ Mc → m' ∈ Mc → m ≠ m' → ∀ {y y' : Finset ℕ}, y ∈ Q m → y ∈ Q m' →
      y' ∈ Q m → y' ∈ Q m' → y ≠ y' → dd J M m y = 3 → dd J M m' y = 3 → False := by
    intro m m' hm hm' hne y y' h1 h2 h3 h4 hyy hd hd'
    have hyU := (hQ m hm).1 h1
    have hy'U := (hQ m hm).1 h3
    obtain ⟨-, -, adj⟩ := full_adj hI hD hM (McM hm) (hQ m hm).2.1 (hQ m hm).2.2 hyU hd
    obtain ⟨-, -, adj'⟩ := full_adj hI hD hM (McM hm') (hQ m' hm').2.1 (hQ m' hm').2.2 hyU hd'
    obtain ⟨z, hz, hw⟩ := adj y' h3 (Ne.symm hyy)
    obtain ⟨z', hz', hw'⟩ := adj' y' h4 (Ne.symm hyy)
    exact conflict hI hD hM (McM hm) (McM hm') hne hyU hy'U hyy hz hz' hw hw'
  rcases (by omega : Mc.card = 3 ∨ Mc.card = 4) with h3 | h4
  · -- three confined triples: two have mass 12, the third `≥ 11`
    obtain ⟨i, j, l, hij, hil, hjl, hMeq⟩ := card_eq_three.1 h3
    have hi : i ∈ Mc := by rw [hMeq]; simp
    have hj : j ∈ Mc := by rw [hMeq]; simp
    have hl : l ∈ Mc := by rw [hMeq]; simp
    have hsum3 : ∑ m ∈ Mc, SS J M m = SS J M i + SS J M j + SS J M l := by
      rw [hMeq, sum_insert (by simp [hij, hil]), sum_pair hjl]; ring
    have b12 : ∀ m ∈ Mc, SS J M m ≤ 12 := fun m hm =>
      SS_conf hM (McM hm) (hQ m hm).2.1 (hQ m hm).2.2
    have bi := b12 i hi
    have bj := b12 j hj
    have bl := b12 l hl
    have h35 : 35 ≤ SS J M i + SS J M j + SS J M l := by omega
    -- the generic contradiction
    have K4 : ∀ {m1 m2 m3 : ℕ}, m1 ∈ Mc → m2 ∈ Mc → m3 ∈ Mc → m1 ≠ m2 → m1 ≠ m3 → m2 ≠ m3 →
        SS J M m1 = 12 → SS J M m2 = 12 → 11 ≤ SS J M m3 → False := by
      intro m1 m2 m3 h1 h2 h3' n12 n13 n23 s1 s2 s3
      have f1 := SS12 hM (McM h1) (hQ m1 h1).1 (hQ m1 h1).2.1 (hQ m1 h1).2.2 s1
      have f2 := SS12 hM (McM h2) (hQ m2 h2).1 (hQ m2 h2).2.1 (hQ m2 h2).2.2 s2
      obtain ⟨x1, hx1, x2, hx2, hx12, d1, d2⟩ :=
        SS11 hM (McM h3') (hQ m3 h3').1 (hQ m3 h3').2.1 (hQ m3 h3').2.2 s3
      -- `Q m1 ∩ Q m2` has at most one point, so `Q m1 ∪ Q m2 = U`
      have hI12 : (Q m1 ∩ Q m2).card ≤ 1 := by
        rw [card_le_one]; intro y hy y' hy'
        by_contra hne
        rw [mem_inter] at hy hy'
        exact twofull h1 h2 n12 hy.1 hy.2 hy'.1 hy'.2 hne (f1 y hy.1) (f2 y hy.2)
      have c1 : 4 ≤ (Q m1).card := by
        obtain ⟨y, hy⟩ : (Q m1).Nonempty := by
          rw [nonempty_iff_ne_empty]; intro h0
          have := SS_Q (hQ m1 h1).1 (hQ m1 h1).2.2 (m := m1)
          rw [h0, sum_empty] at this; omega
        exact (full_adj hI hD hM (McM h1) (hQ m1 h1).2.1 (hQ m1 h1).2.2 ((hQ m1 h1).1 hy) (f1 y hy)).1
      have c2 : 4 ≤ (Q m2).card := by
        obtain ⟨y, hy⟩ : (Q m2).Nonempty := by
          rw [nonempty_iff_ne_empty]; intro h0
          have := SS_Q (hQ m2 h2).1 (hQ m2 h2).2.2 (m := m2)
          rw [h0, sum_empty] at this; omega
        exact (full_adj hI hD hM (McM h2) (hQ m2 h2).2.1 (hQ m2 h2).2.2 ((hQ m2 h2).1 hy) (f2 y hy)).1
      have hUn : U ⊆ Q m1 ∪ Q m2 := by
        have hsub : Q m1 ∪ Q m2 ⊆ U := union_subset (hQ m1 h1).1 (hQ m2 h2).1
        have := card_union_add_card_inter (Q m1) (Q m2)
        have heq := eq_of_subset_of_card_le hsub (by omega)
        rw [heq]
      -- a full point `p` of `m3` in `Q mk` leaves no other point of `Q m3 ∩ Q mk`
      have only : ∀ {p : Finset ℕ} {mk : ℕ}, mk ∈ Mc → mk ≠ m3 → (∀ y ∈ Q mk, dd J M mk y = 3) →
          p ∈ Q m3 → dd J M m3 p = 3 → p ∈ Q mk → ∀ y ∈ Q m3, y ∈ Q mk → y = p := by
        intro p mk hk hk3 hfull hp3 hpd hpk y hy3 hyk
        by_contra hne
        exact twofull h3' hk (Ne.symm hk3) hp3 hpk hy3 hyk (Ne.symm hne) hpd (hfull p hpk)
      have c3 := (full_adj hI hD hM (McM h3') (hQ m3 h3').2.1 (hQ m3 h3').2.2 ((hQ m3 h3').1 hx1) d1).1
      have small : ∀ {k1 k2 : ℕ}, k1 ∈ Mc → k2 ∈ Mc → k1 ≠ m3 → k2 ≠ m3 →
          (∀ y ∈ Q k1, dd J M k1 y = 3) → (∀ y ∈ Q k2, dd J M k2 y = 3) → U ⊆ Q k1 ∪ Q k2 →
          x1 ∈ Q k1 → x2 ∈ Q k2 → False := by
        intro k1 k2 hk1 hk2 hk13 hk23 hf1 hf2 hU12 hx1k hx2k
        have hsub : Q m3 ⊆ {x1, x2} := by
          intro y hy
          rcases mem_union.1 (hU12 ((hQ m3 h3').1 hy)) with hyk | hyk
          · have := only hk1 hk13 hf1 hx1 d1 hx1k y hy hyk; simp [this]
          · have := only hk2 hk23 hf2 hx2 d2 hx2k y hy hyk; simp [this]
        have := card_le_card hsub
        have := card_le_two (a := x1) (b := x2)
        omega
      rcases mem_union.1 (hUn ((hQ m3 h3').1 hx1)) with hx1k | hx1k <;>
        rcases mem_union.1 (hUn ((hQ m3 h3').1 hx2)) with hx2k | hx2k
      · exact hx12 (only h1 n13 f1 hx2 d2 hx2k x1 hx1 hx1k)
      · exact small h1 h2 n13 n23 f1 f2 hUn hx1k hx2k
      · exact small h2 h1 n23 n13 f2 f1 (by rw [union_comm]; exact hUn) hx1k hx2k
      · exact hx12 (only h2 n23 f2 hx2 d2 hx2k x1 hx1 hx1k)
    rcases (by omega : (SS J M i = 12 ∧ SS J M j = 12) ∨ (SS J M i = 12 ∧ SS J M l = 12) ∨
        (SS J M j = 12 ∧ SS J M l = 12)) with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact K4 hi hj hl hij hil hjl a1 a2 (by omega)
    · exact K4 hi hl hj hil hij (Ne.symm hjl) a1 a2 (by omega)
    · exact K4 hj hl hi hjl (Ne.symm hij) (Ne.symm hil) a1 a2 (by omega)
  · -- all four triples confined
    have hMcM : Mc = M := eq_of_subset_of_card_le McM (by omega)
    have hQM : ∀ m ∈ M, Q m ⊆ U ∧ (Q m).card ≤ 4 ∧ ∀ x ∈ U, x ∉ Q m → dd J M m x = 0 := by
      intro m hm; rw [← hMcM] at hm; exact hQ m hm
    have hn : ∀ x ∈ U, 2 ≤ (M.filter (fun m => x ∈ Q m)).card ∧
        6 ≤ ∑ m ∈ M.filter (fun m => x ∈ Q m), dd J M m x := by
      intro x hx
      have h1 := hcol x hx
      rw [Col_card_eq hM hx, ← sum_filter_add_sum_filter_not M (fun m => x ∈ Q m)] at h1
      have h0 : ∑ m ∈ M.filter (fun m => x ∉ Q m), dd J M m x = 0 :=
        sum_eq_zero (fun m hm => (hQM m (mem_filter.1 hm).1).2.2 x hx (mem_filter.1 hm).2)
      have h2 := sum_le_sum (fun m (hm : m ∈ M.filter (fun m => x ∈ Q m)) => dd_le hM (mem_filter.1 hm).1 x)
      simp only [sum_const, smul_eq_mul] at h2
      omega
    -- some point lies in exactly two confining sets
    have hsumn : ∑ x ∈ U, (M.filter (fun m => x ∈ Q m)).card ≤ 16 := by
      have e : ∑ x ∈ U, (M.filter (fun m => x ∈ Q m)).card = ∑ m ∈ M, (U.filter (fun x => x ∈ Q m)).card := by
        simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
      rw [e]
      have h' : ∀ m ∈ M, (U.filter (fun x => x ∈ Q m)).card ≤ 4 := fun m hm =>
        le_trans (card_le_card (show U.filter (fun x => x ∈ Q m) ⊆ Q m from
          fun x hx => (mem_filter.1 hx).2)) (hQM m hm).2.1
      have := sum_le_sum h'
      simp only [sum_const, smul_eq_mul] at this
      omega
    obtain ⟨x0, hx0, hx0n⟩ : ∃ x ∈ U, (M.filter (fun m => x ∈ Q m)).card ≤ 2 := by
      by_contra hno
      push Not at hno
      have := sum_le_sum (fun x (hx : x ∈ U) => Nat.succ_le_of_lt (hno x hx))
      simp only [sum_const, smul_eq_mul] at this
      rw [hu] at this; omega
    obtain ⟨hn2, hn6⟩ := hn x0 hx0
    obtain ⟨i, j, hij, hijeq⟩ := card_eq_two.1 (le_antisymm hx0n hn2)
    have hi : i ∈ M.filter (fun m => x0 ∈ Q m) := by rw [hijeq]; simp
    have hj : j ∈ M.filter (fun m => x0 ∈ Q m) := by rw [hijeq]; simp
    obtain ⟨hiM, hx0i⟩ := mem_filter.1 hi
    obtain ⟨hjM, hx0j⟩ := mem_filter.1 hj
    rw [hijeq, sum_pair hij] at hn6
    have di : dd J M i x0 = 3 := by have := dd_le hM hiM x0; have := dd_le hM hjM x0; omega
    have dj : dd J M j x0 = 3 := by have := dd_le hM hiM x0; have := dd_le hM hjM x0; omega
    obtain ⟨ci, -, adji⟩ := full_adj hI hD hM hiM (hQM i hiM).2.1 (hQM i hiM).2.2 hx0 di
    obtain ⟨cj, -, adjj⟩ := full_adj hI hD hM hjM (hQM j hjM).2.1 (hQM j hjM).2.2 hx0 dj
    have hint : ∀ y ∈ Q i, y ∈ Q j → y = x0 := by
      intro y hyi hyj
      by_contra hne
      obtain ⟨z, hz, hw⟩ := adji y hyi hne
      obtain ⟨z', hz', hw'⟩ := adjj y hyj hne
      exact conflict hI hD hM hiM hjM hij hx0 ((hQM i hiM).1 hyi) (Ne.symm hne) hz hz' hw hw'
    set A := (Q i).erase x0
    set B := (Q j).erase x0
    have hA : A.card = 3 := by rw [card_erase_of_mem hx0i]; have := (hQM i hiM).2.1; omega
    have hB : B.card = 3 := by rw [card_erase_of_mem hx0j]; have := (hQM j hjM).2.1; omega
    have hAB : Disjoint A B := by
      rw [disjoint_left]; intro y hyA hyB
      exact (mem_erase.1 hyA).1 (hint y (mem_erase.1 hyA).2 (mem_erase.1 hyB).2)
    -- every cross pair lies in one of the two other confining sets
    have hcross : A ×ˢ B ⊆ ((M.erase i).erase j).biUnion (fun m => (Q m ∩ A) ×ˢ (Q m ∩ B)) := by
      rintro ⟨p, q⟩ hpq
      obtain ⟨hpA, hqB⟩ := mem_product.1 hpq
      have hpU := (hQM i hiM).1 (mem_erase.1 hpA).2
      have hqU := (hQM j hjM).1 (mem_erase.1 hqB).2
      have hpq' : p ≠ q := fun e => disjoint_left.1 hAB hpA (e ▸ hqB)
      obtain ⟨z, hz, hw⟩ := total hpU hqU hpq'
      obtain ⟨m, hm, hzJ, hmz⟩ := mem_cov.1 hz
      have hzb : z ∈ blk J m := mem_filter.2 ⟨hzJ, hmz⟩
      have inQ : ∀ {y y'}, y ∈ U → y' ∈ U → y ≠ y' → wit y y' ∈ z → y ∈ Q m := by
        intro y y' hy hy' hyy hw'
        by_contra hyQ
        have h0 := (hQM m hm).2.2 y hy hyQ
        unfold dd at h0
        rw [card_eq_zero, filter_eq_empty_iff] at h0
        exact h0 hzb (mem_filter.2 ⟨hy, y', hy', Ne.symm hyy, hw'⟩)
      have hpm := inQ hpU hqU hpq' hw
      have hqm := inQ hqU hpU (Ne.symm hpq') (by rw [wit_comm]; exact hw)
      have hmi : m ≠ i := by
        rintro rfl
        exact (mem_erase.1 hqB).1 (hint q hqm (mem_erase.1 hqB).2)
      have hmj : m ≠ j := by
        rintro rfl
        exact (mem_erase.1 hpA).1 (hint p (mem_erase.1 hpA).2 hpm)
      exact mem_biUnion.2 ⟨m, mem_erase.2 ⟨hmj, mem_erase.2 ⟨hmi, hm⟩⟩,
        mem_product.2 ⟨mem_inter.2 ⟨hpm, hpA⟩, mem_inter.2 ⟨hqm, hqB⟩⟩⟩
    have h9 := card_le_card hcross
    rw [card_product, hA, hB] at h9
    have hb := card_biUnion_le (s := (M.erase i).erase j) (t := fun m => (Q m ∩ A) ×ˢ (Q m ∩ B))
    have h4 : ∀ m ∈ (M.erase i).erase j, ((Q m ∩ A) ×ˢ (Q m ∩ B)).card ≤ 4 := by
      intro m hm
      have hmM := mem_of_mem_erase (mem_of_mem_erase hm)
      rw [card_product]
      have hu' : (Q m ∩ A).card + (Q m ∩ B).card ≤ 4 := by
        have := card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
          (disjoint_of_subset_right inter_subset_right hAB) : Disjoint (Q m ∩ A) (Q m ∩ B))
        have := card_le_card (union_subset (inter_subset_left (s₁ := Q m) (s₂ := A))
          (inter_subset_left (s₁ := Q m) (s₂ := B)))
        have := (hQM m hmM).2.1
        omega
      generalize (Q m ∩ A).card = a at hu' ⊢
      generalize (Q m ∩ B).card = b at hu' ⊢
      have : a ≤ 4 := by omega
      interval_cases a <;> omega
    have hs := sum_le_sum h4
    simp only [sum_const, smul_eq_mul] at hs
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, hjM⟩), card_erase_of_mem hiM, ht] at hs
    omega


/-- **Residual cover bound**: `4 τ(J) ≤ q + r + 3` when `Δ(J) ≤ 3`. -/
lemma resid (hU : ∀ A ∈ J, A.card = r) (hI : Inter J) (hD : ∀ v, deg v J ≤ 3) :
    ∃ S, Hits S J ∧ 4 * S.card ≤ J.card + r + 3 := by
  obtain ⟨M, hM, hmax⟩ := exists_max_match J
  obtain ⟨S, hS, hSc⟩ := cover_bound M hI
  refine ⟨S, hS, ?_⟩
  have hJ : J.card = 3 * M.card + (J \ cov J M).card := by
    have := card_sdiff_add_card_inter J (cov J M)
    rw [inter_eq_right.2 (cov_subset J M), card_cov hM] at this
    omega
  have hq := card_le_2r hU hI hD
  have hpp : ∀ x ∈ J \ cov J M, (J \ cov J M).card ≤ r + 1 ∧
      3 * M.card + 2 * (J \ cov J M).card ≤ (Col J M x).card + 2 * r + 2 :=
    fun x hx => per_point hU hI hD hM hmax hx
  have hsum := sum_Col hM
  have hstr := fun m (hm : m ∈ M) => struct_m hI hD hM hmax hm
  have hcovc := card_cov hM
  set u := (J \ cov J M).card with hu
  set t := M.card with ht
  -- lower bound for the total colour mass
  have lower : ∀ k, (∀ x ∈ J \ cov J M, k ≤ (Col J M x).card) → u * k ≤ ∑ m ∈ M, SS J M m := by
    intro k hk
    rw [← hsum]
    have := sum_le_sum hk
    simpa [sum_const, smul_eq_mul] using this
  have upper : ∀ B, (∀ m ∈ M, SS J M m ≤ B) → ∑ m ∈ M, SS J M m ≤ t * B := by
    intro B hB
    have := sum_le_sum hB
    simpa [sum_const, smul_eq_mul] using this
  have hmax12 : ∀ m ∈ M, SS J M m ≤ max 12 (u + 4) := by
    intro m hm
    rcases hstr m hm with h | h | ⟨Q, -, hQc, hQx⟩ | ⟨h, -⟩
    · exact le_trans h (by omega)
    · exact le_trans h (by omega)
    · exact le_trans (SS_conf hM hm hQc hQx) (le_max_left _ _)
    · exact le_trans h (le_max_right _ _)
  -- (I) `α ≥ 0`
  have key1 : 0 < u → u + t ≤ r + 2 := by
    intro hu0
    by_contra hneg
    push Not at hneg
    have hc : ∀ x ∈ J \ cov J M, t + 4 ≤ (Col J M x).card := fun x hx => by
      have := hpp x hx; omega
    have h1 := lower _ hc
    have h2 := upper _ hmax12
    have ht5 : t + 5 ≤ u := by omega
    by_cases hu8 : 8 ≤ u
    · have : max 12 (u + 4) = u + 4 := by omega
      rw [this] at h2
      nlinarith
    · have : max 12 (u + 4) = 12 := by omega
      rw [this] at h2
      have hu7 : u ≤ 7 := by omega
      have ht2 : t ≤ 2 := by omega
      interval_cases u <;> interval_cases t <;> omega
  -- (II) `α ≥ 1` when `u` is odd
  have key2 : u % 2 = 1 → u + t ≤ r + 1 := by
    intro hodd
    by_contra hneg
    push Not at hneg
    have hα : u + t = r + 2 := le_antisymm (key1 (by omega)) (by omega)
    have hc : ∀ x ∈ J \ cov J M, t + 2 ≤ (Col J M x).card := fun x hx => by
      have := hpp x hx; omega
    have ht3 : t + 3 ≤ u := by omega
    have hlow := lower _ hc
    obtain ⟨x0, hx0⟩ := card_pos.1 (by omega : 0 < u)
    have ht1 : 1 ≤ t := by
      have := hc x0 hx0; have := @Col_le_cov J M x0; omega
    by_cases ht3' : 3 ≤ t
    · -- no heavy triple
      have hnh : ∀ m ∈ M, SS J M m ≤ u + 2 ∨ SS J M m ≤ 9 ∨
          ∃ Q, Q ⊆ J \ cov J M ∧ Q.card ≤ 4 ∧ ∀ x ∈ J \ cov J M, x ∉ Q → dd J M m x = 0 := by
        intro m hm
        rcases hstr m hm with h | h | ⟨Q, hQ, hQc, hQx⟩ | ⟨-, v, hv, hv4⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨Q, hQ, hQc, hQx⟩)
        · have := hc v hv; omega
      have h12 : ∀ m ∈ M, SS J M m ≤ max 12 (u + 2) := by
        intro m hm
        rcases hnh m hm with h | h | ⟨Q, -, hQc, hQx⟩
        · exact le_trans h (le_max_right _ _)
        · exact le_trans h (by omega)
        · exact le_trans (SS_conf hM hm hQc hQx) (le_max_left _ _)
      by_cases hu11 : 10 ≤ u
      · have := upper _ h12
        have e : max 12 (u + 2) = u + 2 := by omega
        rw [e] at this
        nlinarith
      · -- `u ∈ {7, 9}`
        have hu79 : u = 7 ∨ u = 9 := by omega
        have hup := upper _ h12
        -- a non-confined triple has mass `≤ u + 2`
        have one_small : ∀ m0 ∈ M, SS J M m0 ≤ u + 2 → u * (t + 2) ≤ (u + 2) + 12 * (t - 1) := by
          intro m0 hm0 hs
          rw [← add_sum_erase _ _ hm0] at hlow
          have := sum_le_sum (fun m (hm : m ∈ M.erase m0) => le_trans (h12 m (mem_of_mem_erase hm))
            (le_of_eq (by omega : max 12 (u + 2) = 12)))
          simp only [sum_const, smul_eq_mul, card_erase_of_mem hm0] at this
          rw [← ht] at this
          have : u * (t + 2) ≤ SS J M m0 + (t - 1) * 12 := le_trans hlow (by omega)
          rw [mul_comm 12]; omega
        rcases hu79 with h7 | h9
        · -- `u = 7`: `t ∈ {3, 4}`
          have ht4 : t = 3 ∨ t = 4 := by omega
          rcases ht4 with h3 | h4
          · have hall : ∀ m ∈ M, ∃ Q, Q ⊆ J \ cov J M ∧ Q.card ≤ 4 ∧
                ∀ x ∈ J \ cov J M, x ∉ Q → dd J M m x = 0 := by
              intro m hm
              rcases hnh m hm with h | h | hQ
              · have := one_small m hm h; rw [h7, h3] at this; omega
              · have := one_small m hm (by omega); rw [h7, h3] at this; omega
              · exact hQ
            have := allconf hM hall hc
            rw [← hu, ← ht, h7, h3] at this; omega
          · exact case74 hI hD hM hmax (by omega) (by omega) (fun x hx => by have := hc x hx; omega)
        · -- `u = 9`: `t = 6`
          have e : max 12 (u + 2) = 12 := by omega
          rw [e] at hup
          have h6 : t = 6 := by rw [h9] at hlow; omega
          have hall : ∀ m ∈ M, ∃ Q, Q ⊆ J \ cov J M ∧ Q.card ≤ 4 ∧
              ∀ x ∈ J \ cov J M, x ∉ Q → dd J M m x = 0 := by
            intro m hm
            rcases hnh m hm with h | h | hQ
            · have := one_small m hm h; rw [h9, h6] at this; omega
            · have := one_small m hm (by omega); rw [h9, h6] at this; omega
            · exact hQ
          have := allconf hM hall hc
          rw [← hu, ← ht, h9, h6] at this; omega
    · -- `t ≤ 2`: every unmatched point meets every triple, so nothing is confined
      have hu5 : 5 ≤ u := by omega
      have hpos : ∀ m ∈ M, ∀ x ∈ J \ cov J M, 1 ≤ dd J M m x := by
        intro m hm x hx
        have h1 := hc x hx
        rw [Col_card_eq hM hx, ← add_sum_erase _ _ hm] at h1
        have h2 := sum_le_sum (fun m' (hm' : m' ∈ M.erase m) => dd_le hM (mem_of_mem_erase hm') x)
        simp only [sum_const, smul_eq_mul, card_erase_of_mem hm] at h2
        rw [← ht] at h2
        have : t - 1 ≤ 1 := by omega
        have : (t - 1) * 3 ≤ 3 := by omega
        omega
      have hb : ∀ m ∈ M, SS J M m ≤ u + 4 := by
        intro m hm
        rcases hstr m hm with h | h | ⟨Q, hQ, hQc, hQx⟩ | ⟨h, -⟩
        · omega
        · omega
        · exfalso
          have : ¬ (J \ cov J M ⊆ Q) := fun hs => by have := card_le_card hs; omega
          rw [not_subset] at this
          obtain ⟨x, hx, hxQ⟩ := this
          have := hpos m hm x hx
          rw [hQx x hx hxQ] at this
          omega
        · exact h
      have := upper _ hb
      nlinarith
  rcases Nat.even_or_odd u with ⟨k, hk⟩ | ⟨k, hk⟩
  · by_cases h0 : u = 0
    · omega
    · have := key1 (by omega); omega
  · have := key2 (by omega); omega

end arith

/- ### Peeling and the main theorem -/

/-- Peeling vertices of degree `≥ 4`: every intersecting `r`-uniform family has a cover `S` with
`4|S| ≤ |G| + r + 3`. -/
lemma peel (r : ℕ) : ∀ n (G : Finset (Finset ℕ)), G.card = n → (∀ A ∈ G, A.card = r) → Inter G →
    ∃ S, Hits S G ∧ 4 * S.card ≤ G.card + r + 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hU hI
  by_cases hx : ∃ x, 4 ≤ deg x G
  · obtain ⟨x, hx⟩ := hx
    have hc := card_del x G
    obtain ⟨S, hS, hSc⟩ := ih (del x G).card (by omega) (del x G) rfl
      (fun A hA => hU A (del_subset x G hA)) (hI.mono (del_subset x G))
    refine ⟨insert x S, ?_, ?_⟩
    · intro A hA hd
      by_cases hxA : x ∈ A
      · exact disjoint_left.1 hd (mem_insert_self x S) hxA
      · exact hS A (mem_filter.2 ⟨hA, hxA⟩) (disjoint_of_subset_left (subset_insert _ _) hd)
    · have := card_insert_le x S; omega
  · push Not at hx
    exact resid hU hI (fun v => by have := hx v; omega)

/-- **Main theorem**: every Erdős–Lovász family of order `r` has at least `3r − 3` members. -/
theorem card_ge (r : ℕ) (F : Finset (Finset ℕ)) (h : IsErdosLovaszFamily r F) :
    3 * r ≤ F.card + 3 := by
  obtain ⟨hU, hI', hS⟩ := h
  obtain ⟨S, hHit, hSc⟩ := peel r F.card F rfl hU hI'
  by_contra hlt
  push Not at hlt
  obtain ⟨A, hA, hd⟩ := hS S (by omega)
  exact hHit A hA hd

/-- the `r`-subsets of a `(2r−1)`-set form an Erdős–Lovász family (for `r ≥ 1`) -/
lemma exists_EL {r : ℕ} (hr : 1 ≤ r) : IsErdosLovaszFamily r (powersetCard r (range (2 * r - 1))) := by
  refine ⟨fun A hA => (mem_powersetCard.1 hA).2, fun A hA B hB => ?_, fun S hS => ?_⟩
  · obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
    obtain ⟨hB1, hB2⟩ := mem_powersetCard.1 hB
    have h1 := card_union_add_card_inter A B
    have h2 : (A ∪ B).card ≤ 2 * r - 1 := by
      have := card_le_card (union_subset hA1 hB1); simpa using this
    rw [← card_pos]; omega
  · have h1 : r ≤ ((range (2 * r - 1)) \ S).card := by
      have := le_card_sdiff S (range (2 * r - 1)); simp at this; omega
    obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq h1
    refine ⟨A, mem_powersetCard.2 ⟨fun x hx => (mem_sdiff.1 (hA hx)).1, hAc⟩, ?_⟩
    rw [disjoint_right]; intro x hx; exact (mem_sdiff.1 (hA hx)).2

/-- **New lower bound**: `3r − 3 ≤ f r` for every `r` (previously `3r − 4 ≤ f r`). -/
theorem f_ge (r : ℕ) : 3 * r ≤ f r + 3 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hne : {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily r F ∧ F.card = m}.Nonempty :=
    ⟨_, _, exists_EL hr, rfl⟩
  obtain ⟨F, hF, hc⟩ := Nat.sInf_mem hne
  unfold f
  rw [← hc]
  exact card_ge r F hF

theorem f_ge' (r : ℕ) : 3 * r - 3 ≤ f r := by have := f_ge r; omega

/-- The repository statement `erdos_21.variants.lower` (Erdős–Lovász), verbatim, as a corollary. -/
theorem erdos_21_variants_lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ f n := by
  have h : ((3 * n : ℕ) : ℝ) ≤ ((f n + 3 : ℕ) : ℝ) := by exact_mod_cast f_ge n
  push_cast at h
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The lower half of `erdos_21.variants.three_n` holds for every `n` with `C = 3`. -/
theorem three_n_lower (n : ℕ) : 3 * n ≤ f n + 3 := f_ge n

end Erdos21

#print axioms Erdos21.card_ge
#print axioms Erdos21.f_ge
#print axioms Erdos21.f_ge'
#print axioms Erdos21.erdos_21_variants_lower
