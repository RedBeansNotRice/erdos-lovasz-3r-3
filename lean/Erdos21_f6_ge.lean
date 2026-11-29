import FormalConjectures.ErdosProblems.«21»

/-! # Erdős #21: `15 ≤ f 6` (new lower bound; previously `14 ≤ f 6`)

Elementary proof (Claude, 2026-11-28). Write `τ` for the cover number, and recall that `deg` and `del` are degree and star removal.
* (F1) intersecting ⇒ `τ ≤ ⌈|G|/2⌉`; (F2) `τ(G) ≤ 1 + τ(G − star x)`; (F3) `|G| − 1 ≤ Σ_{u∈E} (deg u − 1)`.
* Lemma 1: 7 edges, `Δ ≤ 3`, `τ ≥ 4` ⇒ the dual of `K₇` (pairwise intersections of size 1, all degrees 2).
* Lemma 2: there is no family with 10 edges, `Δ ≤ 3`, `τ ≥ 5` (rigidity: deleting the star of any degree-3 point gives a dual `K₇`).
* Main: an Erdős–Lovász family of order 6 with `≤ 14` members reduces to Lemma 2.
-/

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

/-- With `Δ ≤ 3`, an edge of a family of size `≥ 8` has a point of degree 3. -/
lemma exists_deg3 {G : Finset (Finset ℕ)} (hI : Inter G) (hU : ∀ A ∈ G, A.card = 6)
    (hD : ∀ x, deg x G ≤ 3) (h8 : 8 ≤ G.card) {E : Finset ℕ} (hE : E ∈ G) :
    ∃ u ∈ E, deg u G = 3 := by
  by_contra hno
  push Not at hno
  have hle : ∑ u ∈ E, deg u (G.erase E) ≤ ∑ u ∈ E, 1 := by
    apply sum_le_sum; intro u hu
    have h1 := deg_erase hE hu; have h2 := hD u; have h3 := hno u hu; omega
  have := card_le_sum hI hE
  rw [card_erase_of_mem hE] at this
  simp [hU E hE] at hle
  omega

lemma card_le_13 {G : Finset (Finset ℕ)} (hI : Inter G) (hU : ∀ A ∈ G, A.card = 6)
    (hD : ∀ x, deg x G ≤ 3) : G.card ≤ 13 := by
  rcases G.eq_empty_or_nonempty with h | ⟨E, hE⟩
  · simp [h]
  have hle : ∑ u ∈ E, deg u (G.erase E) ≤ ∑ u ∈ E, 2 := by
    apply sum_le_sum; intro u hu
    have h1 := deg_erase hE hu; have h2 := hD u; omega
  have := card_le_sum hI hE
  rw [card_erase_of_mem hE] at this
  simp [hU E hE] at hle
  omega

/-- Lemma 1: seven edges, `Δ ≤ 3`, `τ ≥ 4` force the dual of `K₇`. -/
lemma seven {G : Finset (Finset ℕ)} (hI : Inter G) (hU : ∀ A ∈ G, A.card = 6) (hC : G.card = 7)
    (hD : ∀ x, deg x G ≤ 3) (hT : TauGe G 4) :
    (∀ x, deg x G ≤ 2) ∧ (∀ E ∈ G, ∀ u ∈ E, deg u G = 2) ∧
      (∀ E ∈ G, ∀ F ∈ G, E ≠ F → (E ∩ F).card = 1) := by
  have hD2 : ∀ x, deg x G ≤ 2 := by
    intro z
    by_contra hz
    have h3 : deg z G = 3 := by have := hD z; omega
    have hc := card_del z G
    have := two_tau_le (hI.mono (del_subset z G)) (tau_del (t := 3) z hT)
    omega
  have key : ∀ E ∈ G, (∀ u ∈ E, deg u (G.erase E) = 1) ∧ (∀ F ∈ G.erase E, (F ∩ E).card = 1) := by
    intro E hE
    have hle : ∀ u ∈ E, deg u (G.erase E) ≤ 1 := by
      intro u hu; have := deg_erase hE hu; have := hD2 u; omega
    have hge : ∀ F ∈ G.erase E, 1 ≤ (F ∩ E).card := fun F hF =>
      Nonempty.card_pos (hI F (mem_erase.1 hF).2 E hE)
    have hs1 : ∑ u ∈ E, deg u (G.erase E) ≤ ∑ u ∈ E, 1 := sum_le_sum hle
    have hs2 : ∑ F ∈ G.erase E, 1 ≤ ∑ F ∈ G.erase E, (F ∩ E).card := sum_le_sum hge
    have hE6 : ∑ u ∈ E, (1 : ℕ) = 6 := by simp [hU E hE]
    have hG6 : ∑ F ∈ G.erase E, (1 : ℕ) = 6 := by simp [card_erase_of_mem hE, hC]
    have heq := sum_deg_eq E (G.erase E)
    constructor
    · intro u hu
      have := (sum_eq_sum_iff_of_le hle).1 (by omega) u hu
      exact this
    · intro F hF
      have := (sum_eq_sum_iff_of_le hge).1 (by omega) F hF
      exact this.symm
  refine ⟨hD2, ?_, ?_⟩
  · intro E hE u hu
    have := deg_erase hE hu; have := (key E hE).1 u hu; omega
  · intro E hE F hF hne
    rw [inter_comm]
    exact (key E hE).2 F (mem_erase.2 ⟨hne.symm, hF⟩)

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

/-- One application of the rigidity: `w` has star `{Z1, Z2, B}` (`Z1, Z2 ∈ R`, `v ∈ B`), and `del w G` is a dual `K₇`.
Then every point of `X ∩ Z` (`X ∈ R ∖ {Z1, Z2}`, `Z ∈ {Z1, Z2}`) lies in one of the other two members of the star of `v`. -/
lemma side {G : Finset (Finset ℕ)} {v w : ℕ} {Z1 Z2 B B' B'' : Finset ℕ}
    (hKdeg : ∀ E ∈ del w G, ∀ p ∈ E, deg p (del w G) = 2)
    (hRdeg : ∀ E ∈ del v G, ∀ p ∈ E, deg p (del v G) = 2)
    (hw : ∀ X ∈ G, w ∈ X → X = Z1 ∨ X = Z2 ∨ X = B)
    (hZ1 : Z1 ∈ del v G) (hZ2 : Z2 ∈ del v G) (hwZ1 : w ∈ Z1) (hwZ2 : w ∈ Z2) (hwB : w ∈ B) (hvB : v ∈ B)
    (hAv : ∀ X ∈ G, v ∈ X → X = B ∨ X = B' ∨ X = B'')
    {X Z : Finset ℕ} (hX : X ∈ del v G) (h1 : X ≠ Z1) (h2 : X ≠ Z2) (hZ : Z = Z1 ∨ Z = Z2)
    {p : ℕ} (hpX : p ∈ X) (hpZ : p ∈ Z) : p ∈ B' ∨ p ∈ B'' := by
  have hXG : X ∈ G := del_subset v G hX
  have hvX : v ∉ X := (mem_filter.1 hX).2
  have hwX : w ∉ X := by
    intro hw'
    rcases hw X hXG hw' with h | h | h
    · exact h1 h
    · exact h2 h
    · exact hvX (h ▸ hvB)
  have hXw : X ∈ del w G := mem_filter.2 ⟨hXG, hwX⟩
  obtain ⟨Y, hY, hYX⟩ := exists_ne_of_card_two (hKdeg X hXw p hpX) (mem_star hXw hpX)
  have hYw : Y ∈ del w G := (mem_filter.1 hY).1
  have hpY : p ∈ Y := (mem_filter.1 hY).2
  have hYG : Y ∈ G := del_subset w G hYw
  have hwY : w ∉ Y := (mem_filter.1 hYw).2
  have hwZ : w ∈ Z := by rcases hZ with rfl | rfl <;> assumption
  by_cases hvY : v ∈ Y
  · rcases hAv Y hYG hvY with h | h | h
    · exact absurd (by rw [h]; exact hwB) hwY
    · left; rw [← h]; exact hpY
    · right; rw [← h]; exact hpY
  · have hYR : Y ∈ del v G := mem_filter.2 ⟨hYG, hvY⟩
    have hZR : Z ∈ del v G := by rcases hZ with rfl | rfl <;> assumption
    have hZX : Z ≠ X := by rcases hZ with rfl | rfl <;> [exact h1.symm; exact h2.symm]
    rcases mem_pair_of_card_two (hRdeg Z hZR p hpZ) (mem_star hZR hpZ) (mem_star hX hpX) hZX
        (mem_star hYR hpY) with h | h
    · exact absurd (by rw [h]; exact hwZ) hwY
    · exact absurd h hYX

/-- Lemma 1 applied after deleting the star of a degree-3 point of a 10-edge family. -/
lemma seven_del {G : Finset (Finset ℕ)} (hI : Inter G) (hU : ∀ A ∈ G, A.card = 6) (hC : G.card = 10)
    (hD : ∀ x, deg x G ≤ 3) (hT : TauGe G 5) {w : ℕ} (hw : deg w G = 3) :
    (∀ E ∈ del w G, ∀ p ∈ E, deg p (del w G) = 2) ∧
      (∀ E ∈ del w G, ∀ F ∈ del w G, E ≠ F → (E ∩ F).card = 1) := by
  have hc := card_del w G
  obtain ⟨-, h2, h3⟩ := seven (hI.mono (del_subset w G)) (fun A hA => hU A (del_subset w G hA))
    (by omega) (fun x => le_trans (deg_mono (del_subset w G)) (hD x)) (tau_del (t := 4) w hT)
  exact ⟨h2, h3⟩

/-- Lemma 2: no intersecting family of ten 6-sets with `Δ ≤ 3` has cover number `≥ 5`. -/
lemma ten {G : Finset (Finset ℕ)} (hI : Inter G) (hU : ∀ A ∈ G, A.card = 6) (hC : G.card = 10)
    (hD : ∀ x, deg x G ≤ 3) (hT : TauGe G 5) : False := by
  -- a point `v` of degree 3, its star `A`, and the rest `R = del v G`
  obtain ⟨E0, hE0⟩ := card_pos.1 (by omega : 0 < G.card)
  obtain ⟨v, -, hv3⟩ := exists_deg3 hI hU hD (by omega) hE0
  have hRc : (del v G).card = 7 := by have := card_del v G; omega
  obtain ⟨-, hRdeg, hRint⟩ := seven (hI.mono (del_subset v G)) (fun A hA => hU A (del_subset v G hA))
    hRc (fun x => le_trans (deg_mono (del_subset v G)) (hD x)) (tau_del (t := 4) v hT)
  have inR : ∀ {X : Finset ℕ}, X ∈ G → v ∉ X → X ∈ del v G := fun hX hv => mem_filter.2 ⟨hX, hv⟩
  have RG : ∀ {X : Finset ℕ}, X ∈ del v G → X ∈ G := fun hX => del_subset v G hX
  have Rv : ∀ {X : Finset ℕ}, X ∈ del v G → v ∉ X := fun hX => (mem_filter.1 hX).2
  -- points lying in three distinct edges of `G` have exactly these as star; four are impossible
  have star3 : ∀ {p : ℕ} {X Y Z : Finset ℕ}, X ∈ G → Y ∈ G → Z ∈ G → p ∈ X → p ∈ Y → p ∈ Z →
      X ≠ Y → X ≠ Z → Y ≠ Z → ∀ W ∈ G, p ∈ W → W = X ∨ W = Y ∨ W = Z :=
    fun hX hY hZ pX pY pZ hXY hXZ hYZ W hW pW => mem_triple_of_card_le (hD _) (mem_star hX pX)
      (mem_star hY pY) (mem_star hZ pZ) hXY hXZ hYZ (mem_star hW pW)
  have no4 : ∀ {p : ℕ} {X Y Z W : Finset ℕ}, X ∈ G → Y ∈ G → Z ∈ G → W ∈ G → p ∈ X → p ∈ Y →
      p ∈ Z → p ∈ W → X ≠ Y → X ≠ Z → X ≠ W → Y ≠ Z → Y ≠ W → Z ≠ W → False :=
    fun hX hY hZ hW pX pY pZ pW a b c d e f => not_four (hD _) (mem_star hX pX) (mem_star hY pY)
      (mem_star hZ pZ) (mem_star hW pW) a b c d e f
  -- a point of an `R`-edge lies in exactly two `R`-edges
  have noR3 : ∀ {p : ℕ} {X Y Z : Finset ℕ}, X ∈ del v G → Y ∈ del v G → Z ∈ del v G → p ∈ X →
      p ∈ Y → p ∈ Z → X ≠ Y → X ≠ Z → Y ≠ Z → False := by
    intro p X Y Z hX hY hZ pX pY pZ hXY hXZ hYZ
    rcases mem_pair_of_card_two (hRdeg X hX p pX) (mem_star hX pX) (mem_star hY pY) hXY
      (mem_star hZ pZ) with h | h
    · exact hXZ h.symm
    · exact hYZ h.symm
  -- the star of `v`
  have hAc : (G.filter (fun A => v ∈ A)).card = 3 := hv3
  obtain ⟨A1, hA1f⟩ := card_pos.1 (by omega : 0 < (G.filter (fun A => v ∈ A)).card)
  have hA1 : A1 ∈ G := (mem_filter.1 hA1f).1
  have hvA1 : v ∈ A1 := (mem_filter.1 hA1f).2
  obtain ⟨Ea, hEa⟩ := card_pos.1 (by omega : 0 < (del v G).card)
  obtain ⟨u, hu⟩ := hI A1 hA1 Ea (RG hEa)
  have huA1 : u ∈ A1 := (mem_inter.1 hu).1
  have huEa : u ∈ Ea := (mem_inter.1 hu).2
  obtain ⟨Eb, hEbf, hEbEa⟩ := exists_ne_of_card_two (hRdeg Ea hEa u huEa) (mem_star hEa huEa)
  have hEb : Eb ∈ del v G := (mem_filter.1 hEbf).1
  have huEb : u ∈ Eb := (mem_filter.1 hEbf).2
  have hA1Ea : A1 ≠ Ea := fun h => Rv hEa (h ▸ hvA1)
  have hA1Eb : A1 ≠ Eb := fun h => Rv hEb (h ▸ hvA1)
  have ustar : ∀ W ∈ G, u ∈ W → W = Ea ∨ W = Eb ∨ W = A1 :=
    star3 (RG hEa) (RG hEb) hA1 huEa huEb huA1 hEbEa.symm hA1Ea.symm hA1Eb.symm
  have hu3 : deg u G = 3 := by
    apply le_antisymm (hD u)
    have hsub : ({Ea, Eb, A1} : Finset (Finset ℕ)) ⊆ G.filter (fun A => u ∈ A) := by
      intro y hy; simp at hy
      rcases hy with rfl | rfl | rfl
      exacts [mem_star (RG hEa) huEa, mem_star (RG hEb) huEb, mem_star hA1 huA1]
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hEbEa.symm, hA1Ea.symm]), card_pair hA1Eb.symm] at this
    exact this
  -- a second member `A2` and the third member `A3` of the star of `v`
  have hAe : ((G.filter (fun A => v ∈ A)).erase A1).card = 2 := by rw [card_erase_of_mem hA1f, hAc]
  obtain ⟨A2, hA2e⟩ := card_pos.1 (by omega : 0 < ((G.filter (fun A => v ∈ A)).erase A1).card)
  have hA2A1 : A2 ≠ A1 := (mem_erase.1 hA2e).1
  have hA2f : A2 ∈ G.filter (fun A => v ∈ A) := (mem_erase.1 hA2e).2
  have hA2 : A2 ∈ G := (mem_filter.1 hA2f).1
  have hvA2 : v ∈ A2 := (mem_filter.1 hA2f).2
  have hAe' : (((G.filter (fun A => v ∈ A)).erase A1).erase A2).card = 1 := by
    rw [card_erase_of_mem hA2e, hAe]
  obtain ⟨A3, hA3e⟩ := card_pos.1 (by omega : 0 < (((G.filter (fun A => v ∈ A)).erase A1).erase A2).card)
  have hA3A2 : A3 ≠ A2 := (mem_erase.1 hA3e).1
  have hA3A1 : A3 ≠ A1 := (mem_erase.1 (mem_erase.1 hA3e).2).1
  have hA3f : A3 ∈ G.filter (fun A => v ∈ A) := (mem_erase.1 (mem_erase.1 hA3e).2).2
  have hA3 : A3 ∈ G := (mem_filter.1 hA3f).1
  have hvA3 : v ∈ A3 := (mem_filter.1 hA3f).2
  have vstar : ∀ W ∈ G, v ∈ W → W = A1 ∨ W = A2 ∨ W = A3 :=
    star3 hA1 hA2 hA3 hvA1 hvA2 hvA3 hA2A1.symm hA3A1.symm hA3A2.symm
  have vR : ∀ {X : Finset ℕ} {A : Finset ℕ}, X ∈ del v G → v ∈ A → A ≠ X :=
    fun hX hA h => Rv hX (h ▸ hA)
  -- uniqueness of intersection points of two `R`-edges
  have uniq : ∀ {X Y : Finset ℕ} {p q : ℕ}, X ∈ del v G → Y ∈ del v G → X ≠ Y → p ∈ X → p ∈ Y →
      q ∈ X → q ∈ Y → p = q := by
    intro X Y p q hX hY hXY pX pY qX qY
    obtain ⟨a, ha⟩ := card_eq_one.1 (hRint X hX Y hY hXY)
    have hp : p ∈ X ∩ Y := mem_inter.2 ⟨pX, pY⟩
    have hq : q ∈ X ∩ Y := mem_inter.2 ⟨qX, qY⟩
    rw [ha] at hp hq; simp at hp hq; rw [hp, hq]
  -- `u'` : where `A2` meets `Ea`
  obtain ⟨u', hu'⟩ := hI A2 hA2 Ea (RG hEa)
  have hu'A2 : u' ∈ A2 := (mem_inter.1 hu').1
  have hu'Ea : u' ∈ Ea := (mem_inter.1 hu').2
  have hu'u : u' ≠ u := by
    intro h; rw [h] at hu'A2
    rcases ustar A2 hA2 hu'A2 with h' | h' | h'
    · exact Rv hEa (h' ▸ hvA2)
    · exact Rv hEb (h' ▸ hvA2)
    · exact hA2A1 h'
  obtain ⟨Ec, hEcf, hEcEa⟩ := exists_ne_of_card_two (hRdeg Ea hEa u' hu'Ea) (mem_star hEa hu'Ea)
  have hEc : Ec ∈ del v G := (mem_filter.1 hEcf).1
  have hu'Ec : u' ∈ Ec := (mem_filter.1 hEcf).2
  have hEcEb : Ec ≠ Eb := by
    intro h; rw [h] at hu'Ec
    exact hu'u (uniq hEa hEb hEbEa.symm hu'Ea hu'Ec huEa huEb)
  have hA2Ea : A2 ≠ Ea := vR hEa hvA2
  have hA2Ec : A2 ≠ Ec := vR hEc hvA2
  have u'star : ∀ W ∈ G, u' ∈ W → W = Ea ∨ W = Ec ∨ W = A2 :=
    star3 (RG hEa) (RG hEc) hA2 hu'Ea hu'Ec hu'A2 hEcEa.symm hA2Ea.symm hA2Ec.symm
  have deg3 : ∀ {p : ℕ} {X Y Z : Finset ℕ}, X ∈ G → Y ∈ G → Z ∈ G → p ∈ X → p ∈ Y → p ∈ Z →
      X ≠ Y → X ≠ Z → Y ≠ Z → deg p G = 3 := by
    intro p X Y Z hX hY hZ pX pY pZ hXY hXZ hYZ
    apply le_antisymm (hD p)
    have hsub : ({X, Y, Z} : Finset (Finset ℕ)) ⊆ G.filter (fun A => p ∈ A) := by
      intro y hy; simp at hy
      rcases hy with rfl | rfl | rfl
      exacts [mem_star hX pX, mem_star hY pY, mem_star hZ pZ]
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hXY, hXZ]), card_pair hYZ] at this
    exact this
  have hu'3 : deg u' G = 3 :=
    deg3 (RG hEa) (RG hEc) hA2 hu'Ea hu'Ec hu'A2 hEcEa.symm hA2Ea.symm hA2Ec.symm
  obtain ⟨hKu, hKuI⟩ := seven_del hI hU hC hD hT hu3
  obtain ⟨hKu', -⟩ := seven_del hI hU hC hD hT hu'3
  -- the two applications of the rigidity
  have sideU : ∀ {X Z : Finset ℕ}, X ∈ del v G → X ≠ Ea → X ≠ Eb → (Z = Ea ∨ Z = Eb) →
      ∀ {p : ℕ}, p ∈ X → p ∈ Z → p ∈ A2 ∨ p ∈ A3 :=
    fun hX h1 h2 hZ _ hpX hpZ => side hKu hRdeg ustar hEa hEb huEa huEb huA1 hvA1 vstar hX h1 h2 hZ
      hpX hpZ
  have vstar' : ∀ W ∈ G, v ∈ W → W = A2 ∨ W = A1 ∨ W = A3 := by
    intro W hW hvW; rcases vstar W hW hvW with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have sideU' : ∀ {X Z : Finset ℕ}, X ∈ del v G → X ≠ Ea → X ≠ Ec → (Z = Ea ∨ Z = Ec) →
      ∀ {p : ℕ}, p ∈ X → p ∈ Z → p ∈ A1 ∨ p ∈ A3 :=
    fun hX h1 h2 hZ _ hpX hpZ => side hKu' hRdeg u'star hEa hEc hu'Ea hu'Ec hu'A2 hvA2 vstar' hX h1
      h2 hZ hpX hpZ
  have U2 : ∀ {X : Finset ℕ}, X ∈ del v G → X ≠ Ea → X ≠ Eb → (A3 ∩ X).card = 1 := by
    intro X hX h1 h2
    have huA3 : u ∉ A3 := by
      intro h; rcases ustar A3 hA3 h with h' | h' | h'
      · exact Rv hEa (h' ▸ hvA3)
      · exact Rv hEb (h' ▸ hvA3)
      · exact hA3A1 h'
    have huX : u ∉ X := by
      intro h; rcases ustar X (RG hX) h with h' | h' | h'
      · exact h1 h'
      · exact h2 h'
      · exact Rv hX (h' ▸ hvA1)
    exact hKuI A3 (mem_filter.2 ⟨hA3, huA3⟩) X (mem_filter.2 ⟨RG hX, huX⟩) (vR hX hvA3)
  -- the four remaining `R`-edges
  have hD4 : ((((del v G).erase Ea).erase Eb).erase Ec).card = 4 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hEcEb, mem_erase.2 ⟨hEcEa, hEc⟩⟩),
      card_erase_of_mem (mem_erase.2 ⟨hEbEa, hEb⟩), card_erase_of_mem hEa, hRc]
  obtain ⟨Ed, hEdD⟩ := card_pos.1 (by omega : 0 < ((((del v G).erase Ea).erase Eb).erase Ec).card)
  have hD3 : (((((del v G).erase Ea).erase Eb).erase Ec).erase Ed).card = 3 := by
    rw [card_erase_of_mem hEdD, hD4]
  obtain ⟨Ee, Ef, Eg, hEeEf, hEeEg, hEfEg, hDeq⟩ := card_eq_three.1 hD3
  have memD : ∀ {X : Finset ℕ}, X ∈ (((del v G).erase Ea).erase Eb).erase Ec →
      X ∈ del v G ∧ X ≠ Ea ∧ X ≠ Eb ∧ X ≠ Ec := by
    intro X hX
    simp only [mem_erase] at hX
    exact ⟨hX.2.2.2, hX.2.2.1, hX.2.1, hX.1⟩
  have hEeD : Ee ∈ ((((del v G).erase Ea).erase Eb).erase Ec).erase Ed := by rw [hDeq]; simp
  have hEfD : Ef ∈ ((((del v G).erase Ea).erase Eb).erase Ec).erase Ed := by rw [hDeq]; simp
  have hEgD : Eg ∈ ((((del v G).erase Ea).erase Eb).erase Ec).erase Ed := by rw [hDeq]; simp
  obtain ⟨hEd, hEdEa, hEdEb, hEdEc⟩ := memD hEdD
  obtain ⟨hEe, hEeEa, hEeEb, hEeEc⟩ := memD (mem_erase.1 hEeD).2
  obtain ⟨hEf, -, -, -⟩ := memD (mem_erase.1 hEfD).2
  obtain ⟨hEg, -, -, -⟩ := memD (mem_erase.1 hEgD).2
  have hEfEg' : Ef ≠ Eg := hEfEg
  have Rclass : ∀ X ∈ del v G, X = Ea ∨ X = Eb ∨ X = Ec ∨ X = Ed ∨ X = Ee ∨ X = Ef ∨ X = Eg := by
    intro X hX
    by_cases ha : X = Ea; · exact Or.inl ha
    by_cases hb : X = Eb; · exact Or.inr (Or.inl hb)
    by_cases hc : X = Ec; · exact Or.inr (Or.inr (Or.inl hc))
    by_cases hd : X = Ed; · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
    have : X ∈ ((((del v G).erase Ea).erase Eb).erase Ec).erase Ed := by
      simp only [mem_erase]; exact ⟨hd, hc, hb, ha, hX⟩
    rw [hDeq] at this; simp at this
    rcases this with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  -- Claim C1: an `R`-edge `X ∉ {Ea, Eb, Ec}` meets `Ea` inside `A3`
  have C1 : ∀ {X : Finset ℕ}, X ∈ del v G → X ≠ Ea → X ≠ Eb → X ≠ Ec → ∀ {p : ℕ}, p ∈ X → p ∈ Ea →
      p ∈ A3 := by
    intro X hX h1 h2 h3 p hpX hpEa
    rcases sideU hX h1 h2 (Or.inl rfl) hpX hpEa with h | h
    · rcases sideU' hX h1 h3 (Or.inl rfl) hpX hpEa with h' | h'
      · exact (no4 (RG hEa) (RG hX) hA1 hA2 hpEa hpX h' h (Ne.symm h1) (vR hEa hvA1).symm
          (vR hEa hvA2).symm (vR hX hvA1).symm (vR hX hvA2).symm hA2A1.symm).elim
      · exact h'
    · exact h
  -- the points
  obtain ⟨pda, hpda⟩ := hI Ed (RG hEd) Ea (RG hEa)
  obtain ⟨pdb, hpdb⟩ := hI Ed (RG hEd) Eb (RG hEb)
  obtain ⟨pea, hpea⟩ := hI Ee (RG hEe) Ea (RG hEa)
  obtain ⟨pec, hpec⟩ := hI Ee (RG hEe) Ec (RG hEc)
  obtain ⟨pfg, hpfg⟩ := hI Ef (RG hEf) Eg (RG hEg)
  simp only [mem_inter] at hpda hpdb hpea hpec hpfg
  have hda3 : pda ∈ A3 := C1 hEd hEdEa hEdEb hEdEc hpda.1 hpda.2
  have hea3 : pea ∈ A3 := C1 hEe hEeEa hEeEb hEeEc hpea.1 hpea.2
  have hdb2 : pdb ∈ A2 := by
    rcases sideU hEd hEdEa hEdEb (Or.inr rfl) hpdb.1 hpdb.2 with h | h
    · exact h
    · exfalso
      obtain ⟨a, ha⟩ := card_eq_one.1 (U2 hEd hEdEa hEdEb)
      have h1 : pda ∈ A3 ∩ Ed := mem_inter.2 ⟨hda3, hpda.1⟩
      have h2 : pdb ∈ A3 ∩ Ed := mem_inter.2 ⟨h, hpdb.1⟩
      rw [ha] at h1 h2; simp at h1 h2
      have : pda = pdb := by rw [h1, h2]
      rw [← this] at hpdb
      exact noR3 hEa hEb hEd hpda.2 hpdb.2 hpda.1 hEbEa.symm hEdEa.symm hEdEb.symm
  have hec1 : pec ∈ A1 := by
    rcases sideU' hEe hEeEa hEeEc (Or.inr rfl) hpec.1 hpec.2 with h | h
    · exact h
    · exfalso
      obtain ⟨a, ha⟩ := card_eq_one.1 (U2 hEe hEeEa hEeEb)
      have h1 : pea ∈ A3 ∩ Ee := mem_inter.2 ⟨hea3, hpea.1⟩
      have h2 : pec ∈ A3 ∩ Ee := mem_inter.2 ⟨h, hpec.1⟩
      rw [ha] at h1 h2; simp at h1 h2
      have : pea = pec := by rw [h1, h2]
      rw [← this] at hpec
      exact noR3 hEa hEc hEe hpea.2 hpec.2 hpea.1 hEcEa.symm hEeEa.symm hEeEc.symm
  -- the cover of size 4
  apply hT {pda, pdb, pec, pfg}
  · exact lt_of_le_of_lt (card_le_four) (by norm_num)
  · intro X hX hd
    have nd : ∀ {p : ℕ}, p ∈ ({pda, pdb, pec, pfg} : Finset ℕ) → p ∉ X := fun hp hpX =>
      Finset.disjoint_left.1 hd hp hpX
    by_cases hvX : v ∈ X
    · rcases vstar X hX hvX with rfl | rfl | rfl
      · exact nd (by simp) hec1
      · exact nd (by simp) hdb2
      · exact nd (by simp) hda3
    · rcases Rclass X (inR hX hvX) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nd (by simp) hpda.2
      · exact nd (by simp) hpdb.2
      · exact nd (by simp) hpec.2
      · exact nd (by simp) hpda.1
      · exact nd (by simp) hpec.1
      · exact nd (by simp) hpfg.1
      · exact nd (by simp) hpfg.2

lemma nine {G : Finset (Finset ℕ)} (hI : Inter G) (hU : ∀ A ∈ G, A.card = 6) (hC : G.card = 9)
    (hD : ∀ x, deg x G ≤ 3) (hT : TauGe G 5) : False := by
  obtain ⟨E0, hE0⟩ := card_pos.1 (by omega : 0 < G.card)
  obtain ⟨w, -, hw⟩ := exists_deg3 hI hU hD (by omega) hE0
  have hc := card_del w G
  have := two_tau_le (hI.mono (del_subset w G)) (tau_del (t := 4) w hT)
  omega

/-- **Main theorem**: every Erdős–Lovász family of order 6 has at least 15 members. -/
theorem card_ge_fifteen (F : Finset (Finset ℕ)) (h : IsErdosLovaszFamily 6 F) : 15 ≤ F.card := by
  obtain ⟨hU, hI', hS⟩ := h
  have hI : Inter F := hI'
  have hT : TauGe F 6 := fun S hS' hH => by
    obtain ⟨A, hA, hd⟩ := hS S (by omega)
    exact hH A hA hd
  by_contra hlt
  push Not at hlt
  by_cases hx : ∃ x, 4 ≤ deg x F
  · obtain ⟨x, hx⟩ := hx
    have hJc := card_del x F
    have hJI : Inter (del x F) := hI.mono (del_subset x F)
    have hJU : ∀ A ∈ del x F, A.card = 6 := fun A hA => hU A (del_subset x F hA)
    have hJT : TauGe (del x F) 5 := tau_del x hT
    have hJD : ∀ y, deg y (del x F) ≤ 3 := by
      intro y; by_contra hy; push Not at hy
      have hc := card_del y (del x F)
      have := two_tau_le (hJI.mono (del_subset y _)) (tau_del (t := 4) y hJT)
      omega
    have h9 := two_tau_le hJI hJT
    rcases (by omega : (del x F).card = 9 ∨ (del x F).card = 10) with h | h
    · exact nine hJI hJU h hJD hJT
    · exact ten hJI hJU h hJD hJT
  · push Not at hx
    have hD : ∀ x, deg x F ≤ 3 := fun x => by have := hx x; omega
    have h13 := card_le_13 hI hU hD
    have h11 := two_tau_le hI hT
    obtain ⟨E0, hE0⟩ := card_pos.1 (by omega : 0 < F.card)
    obtain ⟨w, -, hw⟩ := exists_deg3 hI hU hD (by omega) hE0
    have hJc := card_del w F
    have hJI : Inter (del w F) := hI.mono (del_subset w F)
    have hJU : ∀ A ∈ del w F, A.card = 6 := fun A hA => hU A (del_subset w F hA)
    have hJT : TauGe (del w F) 5 := tau_del w hT
    have hJD : ∀ y, deg y (del w F) ≤ 3 := fun y => le_trans (deg_mono (del_subset w F)) (hD y)
    have h8 := two_tau_le hJI hJT
    rcases (by omega : (del w F).card = 9 ∨ (del w F).card = 10) with h | h
    · exact nine hJI hJU h hJD hJT
    · exact ten hJI hJU h hJD hJT

/- ### The 17-set witness (from `Erdos21_f6_le.lean`), for nonemptiness -/

def Ls17 : List (List ℕ) := [[8,11,16,19,21,24], [1,4,7,11,12,13], [6,13,15,19,20,23], [0,2,11,12,15,20], [5,10,12,16,17,19], [4,8,9,10,14,15], [2,3,4,18,19,22], [2,7,8,10,13,22], [0,9,13,14,16,18], [0,1,3,6,8,10], [6,9,11,12,14,22], [1,2,14,17,23,24], [0,4,5,6,7,24], [1,5,15,16,21,22], [3,7,9,17,20,21], [5,8,11,17,18,23], [10,12,18,21,23,24]]

def F17 : Finset (Finset ℕ) := (Ls17.map List.toFinset).toFinset

/-- `canHit L k`: can at most `k` points meet every list in `L`? (branching search) -/
def canHit : List (List ℕ) → ℕ → Bool
  | L, 0 => L.isEmpty
  | [], _ + 1 => true
  | A :: rest, k + 1 => A.any fun x => canHit ((A :: rest).filter fun B => !(B.contains x)) k

lemma canHit_complete : ∀ (k : ℕ) (L : List (List ℕ)) (S : Finset ℕ), S.card ≤ k →
    (∀ B ∈ L, ∃ y ∈ S, y ∈ B) → canHit L k = true := by
  intro k
  induction k with
  | zero =>
    intro L S hS h
    cases L with
    | nil => rfl
    | cons B rest =>
      exfalso
      obtain ⟨y, hy, -⟩ := h B List.mem_cons_self
      have : S = ∅ := card_eq_zero.1 (by omega)
      simp [this] at hy
  | succ k ih =>
    intro L S hS h
    cases L with
    | nil => rfl
    | cons A rest =>
      obtain ⟨x, hxS, hxA⟩ := h A List.mem_cons_self
      simp only [canHit]
      rw [List.any_eq_true]
      refine ⟨x, hxA, ih _ (S.erase x) ?_ ?_⟩
      · rw [card_erase_of_mem hxS]; omega
      · intro B hB
        rw [List.mem_filter] at hB
        obtain ⟨hBL, hxB⟩ := hB
        have hxB' : x ∉ B := by simpa using hxB
        obtain ⟨y, hyS, hyB⟩ := h B hBL
        exact ⟨y, mem_erase.2 ⟨fun e => hxB' (e ▸ hyB), hyS⟩, hyB⟩

theorem canHit_five : canHit Ls17 5 = false := by decide +kernel

theorem F17_card : F17.card = 17 := by decide +kernel

theorem F17_sizes : ∀ A ∈ F17, A.card = 6 := by decide +kernel

theorem F17_intersecting : ∀ A ∈ F17, ∀ B ∈ F17, (A ∩ B).Nonempty := by decide +kernel

theorem F17_isErdosLovasz : IsErdosLovaszFamily 6 F17 := by
  refine ⟨F17_sizes, F17_intersecting, ?_⟩
  intro S hS
  by_contra hcon
  push Not at hcon
  have hhit : ∀ B ∈ Ls17, ∃ y ∈ S, y ∈ B := by
    intro B hB
    have hBF : B.toFinset ∈ F17 := by
      simp only [F17, List.mem_toFinset, List.mem_map]
      exact ⟨B, hB, rfl⟩
    obtain ⟨y, hyS, hyB⟩ := not_disjoint_iff.1 (hcon _ hBF)
    exact ⟨y, hyS, List.mem_toFinset.1 hyB⟩
  have := canHit_complete 5 Ls17 S (by omega) hhit
  rw [canHit_five] at this
  exact Bool.false_ne_true this


/-- **New lower bound**: `15 ≤ f 6` (previously `14 ≤ f 6`). Together with the witness: `15 ≤ f 6 ≤ 17`. -/
theorem f_six_ge_fifteen : 15 ≤ f 6 := by
  apply le_csInf
  · exact ⟨17, F17, F17_isErdosLovasz, F17_card⟩
  · rintro m ⟨F, hF, rfl⟩
    exact card_ge_fifteen F hF

theorem f_six_le_seventeen' : f 6 ≤ 17 := Nat.sInf_le ⟨F17, F17_isErdosLovasz, F17_card⟩

end Erdos21

#print axioms Erdos21.card_ge_fifteen
#print axioms Erdos21.f_six_ge_fifteen
#print axioms Erdos21.f_six_le_seventeen'
