import FormalConjectures.ErdosProblems.«21»

/-! # Erdős #21: `18 ≤ f 7` (new lower bound; previously `17 ≤ f 7`)

Elementary proof (Claude, 2026-11-29). `τ` is the cover number; `deg` and `del` are degree and star removal.
* (F1) intersecting ⇒ `τ ≤ ⌈|G|/2⌉`; (F2) `τ(G) ≤ 1 + τ(G − star x)`; (F3) `|G| − 1 ≤ Σ_{u∈E} (deg u − 1)`.
* `le_nine`: at most 9 edges ⇒ `τ ≤ 4`. `seven`: 7 edges, `Δ ≤ 3`, `τ ≥ 4` ⇒ `Δ ≤ 2`, at most one point of degree 1 per edge.
* `ten`: no family with 10 edges, `Δ ≤ 3`, `τ ≥ 5`. The stars of any two degree-3 points share an edge (`common_edge`).
  Delete the star `{A₁, A₂, A₃}` of a degree-3 point `v`; the rest `R` is a dual `K₇` with slack.
  Case A: some `Aᵢ` holds two pair points with no common `R`-edge. Then the private point of a fifth `R`-edge lies in both other `Aⱼ`.
  Otherwise all labelled pair points share `R`-edges pairwise: a triangle (a private point of degree 4) or a star at `E_c`
  (double counting: `Σ |Nᵢ| ≥ 11` against `≤ 9`).
* Main: an Erdős–Lovász family of order 7 with `≤ 17` members reduces to `le_nine` or `ten`.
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

/-- With `Δ ≤ 3`, an edge of a family of size `≥ 9` has a point of degree 3. -/
lemma exists_deg3 {G : Finset (Finset ℕ)} (hI : Inter G) (hU : ∀ A ∈ G, A.card = 7)
    (hD : ∀ x, deg x G ≤ 3) (h9 : 9 ≤ G.card) {E : Finset ℕ} (hE : E ∈ G) :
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

lemma card_le_15 {G : Finset (Finset ℕ)} (hI : Inter G) (hU : ∀ A ∈ G, A.card = 7)
    (hD : ∀ x, deg x G ≤ 3) : G.card ≤ 15 := by
  rcases G.eq_empty_or_nonempty with h | ⟨E, hE⟩
  · simp [h]
  have hle : ∑ u ∈ E, deg u (G.erase E) ≤ ∑ u ∈ E, 2 := by
    apply sum_le_sum; intro u hu
    have h1 := deg_erase hE hu; have h2 := hD u; omega
  have := card_le_sum hI hE
  rw [card_erase_of_mem hE] at this
  simp [hU E hE] at hle
  omega

/-- Seven edges, `Δ ≤ 3`, `τ ≥ 4`: then `Δ ≤ 2`, and each edge has at most one point of degree `≤ 1`. -/
lemma seven {G : Finset (Finset ℕ)} (hI : Inter G) (hU : ∀ A ∈ G, A.card = 7) (hC : G.card = 7)
    (hD : ∀ x, deg x G ≤ 3) (hT : TauGe G 4) :
    (∀ x, deg x G ≤ 2) ∧ (∀ E ∈ G, ∀ p ∈ E, ∀ q ∈ E, deg p G ≤ 1 → deg q G ≤ 1 → p = q) := by
  have hD2 : ∀ x, deg x G ≤ 2 := by
    intro z
    by_contra hz
    have h3 : deg z G = 3 := by have := hD z; omega
    have hc := card_del z G
    have := two_tau_le (hI.mono (del_subset z G)) (tau_del (t := 3) z hT)
    omega
  refine ⟨hD2, ?_⟩
  intro E hE p hp q hq hp1 hq1
  by_contra hpq
  have hle : ∀ u ∈ E, deg u (G.erase E) ≤ 1 := by
    intro u hu; have := deg_erase hE hu; have := hD2 u; omega
  have hp0 : deg p (G.erase E) = 0 := by have := deg_erase hE hp; omega
  have hq0 : deg q (G.erase E) = 0 := by have := deg_erase hE hq; omega
  have hqE : q ∈ E.erase p := mem_erase.2 ⟨Ne.symm hpq, hq⟩
  have hs := card_le_sum hI hE
  rw [card_erase_of_mem hE, hC] at hs
  have e1 : deg p (G.erase E) + ∑ u ∈ E.erase p, deg u (G.erase E) = ∑ u ∈ E, deg u (G.erase E) :=
    add_sum_erase E (fun u => deg u (G.erase E)) hp
  have e2 : deg q (G.erase E) + ∑ u ∈ (E.erase p).erase q, deg u (G.erase E) =
      ∑ u ∈ E.erase p, deg u (G.erase E) := add_sum_erase (E.erase p) (fun u => deg u (G.erase E)) hqE
  have h5 : ∑ u ∈ (E.erase p).erase q, deg u (G.erase E) ≤ ∑ u ∈ (E.erase p).erase q, 1 :=
    sum_le_sum (fun u hu => hle u (mem_of_mem_erase (mem_of_mem_erase hu)))
  have hc5 : ((E.erase p).erase q).card = 5 := by
    rw [card_erase_of_mem hqE, card_erase_of_mem hp, hU E hE]
  simp only [sum_const, smul_eq_mul, mul_one, hc5] at h5
  omega

/-- An intersecting family of at most nine 7-sets has cover number `≤ 4`. -/
lemma le_nine {G : Finset (Finset ℕ)} (hI : Inter G) (hU : ∀ A ∈ G, A.card = 7) (hC : G.card ≤ 9)
    (hT : TauGe G 5) : False := by
  have h10 := two_tau_le hI hT
  by_cases hx : ∃ x, 3 ≤ deg x G
  · obtain ⟨x, hx⟩ := hx
    have hc := card_del x G
    have := two_tau_le (hI.mono (del_subset x G)) (tau_del (t := 4) x hT)
    omega
  · push Not at hx
    obtain ⟨E, hE⟩ := card_pos.1 (by omega : 0 < G.card)
    have hle : ∑ u ∈ E, deg u (G.erase E) ≤ ∑ u ∈ E, 1 := by
      apply sum_le_sum; intro u hu
      have h1 := deg_erase hE hu; have h2 := hx u; omega
    have := card_le_sum hI hE
    rw [card_erase_of_mem hE] at this
    simp [hU E hE] at hle
    omega

/-- In a 10-edge family with `τ ≥ 5`, the stars of two points of degree 3 share an edge. -/
lemma common_edge {G : Finset (Finset ℕ)} (hI : Inter G) (hC : G.card = 10) (hT : TauGe G 5)
    {u w : ℕ} (hu : deg u G = 3) (hw : deg w G = 3) : ∃ X ∈ G, u ∈ X ∧ w ∈ X := by
  by_contra hno
  push Not at hno
  have hw' : deg w (del u G) = 3 := by
    rw [← hw]; unfold deg del
    congr 1; ext X; simp only [mem_filter]
    constructor
    · rintro ⟨⟨hX, -⟩, hwX⟩; exact ⟨hX, hwX⟩
    · rintro ⟨hX, hwX⟩; exact ⟨⟨hX, fun huX => hno X hX huX hwX⟩, hwX⟩
  have h1 := card_del u G
  have h2 := card_del w (del u G)
  have := two_tau_le ((hI.mono (del_subset u G)).mono (del_subset w _))
    (tau_del (t := 3) w (tau_del (t := 4) u hT))
  omega

/-- `p` lies in two distinct members of `R`. -/
def IsPair (R : Finset (Finset ℕ)) (p : ℕ) : Prop := ∃ X ∈ R, ∃ Y ∈ R, X ≠ Y ∧ p ∈ X ∧ p ∈ Y

/-- the members of `R` other than `Ec` whose intersection with `A` avoids `Ec` -/
def Nset (R : Finset (Finset ℕ)) (Ec A : Finset ℕ) : Finset (Finset ℕ) :=
  (R.erase Ec).filter (fun E => ∀ p ∈ A, p ∈ E → p ∉ Ec)

/-- Lemma 10: no intersecting family of ten 7-sets with `Δ ≤ 3` has cover number `≥ 5`. -/
lemma ten {G : Finset (Finset ℕ)} (hI : Inter G) (hU : ∀ A ∈ G, A.card = 7) (hC : G.card = 10)
    (hD : ∀ x, deg x G ≤ 3) (hT : TauGe G 5) : False := by
  obtain ⟨E0, hE0⟩ := card_pos.1 (by omega : 0 < G.card)
  obtain ⟨v, -, hv3⟩ := exists_deg3 hI hU hD (by omega) hE0
  have hRc : (del v G).card = 7 := by have := card_del v G; omega
  obtain ⟨hRD, hRpriv⟩ := seven (hI.mono (del_subset v G)) (fun A hA => hU A (del_subset v G hA))
    hRc (fun x => le_trans (deg_mono (del_subset v G)) (hD x)) (tau_del (t := 4) v hT)
  have RG : ∀ {X : Finset ℕ}, X ∈ del v G → X ∈ G := fun hX => del_subset v G hX
  have Rv : ∀ {X : Finset ℕ}, X ∈ del v G → v ∉ X := fun hX => (mem_filter.1 hX).2
  have inR : ∀ {X : Finset ℕ}, X ∈ G → v ∉ X → X ∈ del v G := fun hX hv => mem_filter.2 ⟨hX, hv⟩
  have vsR : ∀ {A X : Finset ℕ}, v ∈ A → X ∈ del v G → A ≠ X := fun hA hX h => Rv hX (h ▸ hA)
  have S0 : ∀ {u w : ℕ}, deg u G = 3 → deg w G = 3 → ∃ X ∈ G, u ∈ X ∧ w ∈ X :=
    fun hu hw => common_edge hI hC hT hu hw
  -- the star of `v`
  obtain ⟨A1, A2, A3, h12, h13, h23, hvs⟩ :=
    card_eq_three.1 (show (G.filter (fun A => v ∈ A)).card = 3 from hv3)
  have hA1' : A1 ∈ G.filter (fun A => v ∈ A) := by rw [hvs]; simp
  have hA2' : A2 ∈ G.filter (fun A => v ∈ A) := by rw [hvs]; simp
  have hA3' : A3 ∈ G.filter (fun A => v ∈ A) := by rw [hvs]; simp
  obtain ⟨hA1, hvA1⟩ := mem_filter.1 hA1'
  obtain ⟨hA2, hvA2⟩ := mem_filter.1 hA2'
  obtain ⟨hA3, hvA3⟩ := mem_filter.1 hA3'
  have vstar : ∀ {A : Finset ℕ}, A ∈ G → v ∈ A → A = A1 ∨ A = A2 ∨ A = A3 := by
    intro A hA hvA
    have : A ∈ G.filter (fun A => v ∈ A) := mem_filter.2 ⟨hA, hvA⟩
    rw [hvs] at this; simpa using this
  -- basic facts about degrees
  have noR3 : ∀ {p : ℕ} {X Y Z : Finset ℕ}, X ∈ del v G → Y ∈ del v G → Z ∈ del v G → p ∈ X →
      p ∈ Y → p ∈ Z → X ≠ Y → X ≠ Z → Y ≠ Z → False := by
    intro p X Y Z hX hY hZ pX pY pZ hXY hXZ hYZ
    have := three_le_deg hX hY hZ pX pY pZ hXY hXZ hYZ
    have := hRD p; omega
  have no4 : ∀ {p : ℕ} {X Y Z W : Finset ℕ}, X ∈ G → Y ∈ G → Z ∈ G → W ∈ G → p ∈ X → p ∈ Y →
      p ∈ Z → p ∈ W → X ≠ Y → X ≠ Z → X ≠ W → Y ≠ Z → Y ≠ W → Z ≠ W → False :=
    fun hX hY hZ hW pX pY pZ pW a b c d e f => not_four (hD _) (mem_star hX pX) (mem_star hY pY)
      (mem_star hZ pZ) (mem_star hW pW) a b c d e f
  have deg3 : ∀ {p : ℕ} {X Y Z : Finset ℕ}, X ∈ G → Y ∈ G → Z ∈ G → p ∈ X → p ∈ Y → p ∈ Z →
      X ≠ Y → X ≠ Z → Y ≠ Z → deg p G = 3 :=
    fun hX hY hZ pX pY pZ hXY hXZ hYZ =>
      le_antisymm (hD _) (three_le_deg hX hY hZ pX pY pZ hXY hXZ hYZ)
  have pairR : ∀ {p : ℕ} {X Y Z : Finset ℕ}, X ∈ del v G → Y ∈ del v G → Z ∈ del v G → X ≠ Y →
      p ∈ X → p ∈ Y → p ∈ Z → Z = X ∨ Z = Y := by
    intro p X Y Z hX hY hZ hXY pX pY pZ
    by_contra h; push Not at h
    exact noR3 hX hY hZ pX pY pZ hXY (Ne.symm h.1) (Ne.symm h.2)
  have priv : ∀ {E : Finset ℕ} {p q : ℕ}, E ∈ del v G → p ∈ E → q ∈ E → ¬ IsPair (del v G) p →
      ¬ IsPair (del v G) q → p = q := by
    intro E p q hE hp hq hnp hnq
    have one : ∀ {r : ℕ}, ¬ IsPair (del v G) r → deg r (del v G) ≤ 1 := by
      intro r hr
      by_contra h; push Not at h
      unfold deg at h
      obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 h
      exact hr ⟨X, (mem_filter.1 hX).1, Y, (mem_filter.1 hY).1, hXY, (mem_filter.1 hX).2,
        (mem_filter.1 hY).2⟩
    exact hRpriv E hE p hp q hq (one hnp) (one hnq)
  have pdeg3 : ∀ {p : ℕ} {A X Y : Finset ℕ}, A ∈ G → v ∈ A → X ∈ del v G → Y ∈ del v G → X ≠ Y →
      p ∈ A → p ∈ X → p ∈ Y → deg p G = 3 ∧ ∀ W ∈ G, p ∈ W → W = X ∨ W = Y ∨ W = A := by
    intro p A X Y hA hvA hX hY hXY hpA hpX hpY
    have hAX := vsR hvA hX
    have hAY := vsR hvA hY
    refine ⟨deg3 (RG hX) (RG hY) hA hpX hpY hpA hXY hAX.symm hAY.symm, ?_⟩
    intro W hW hpW
    exact mem_triple_of_card_le (hD p) (mem_star (RG hX) hpX) (mem_star (RG hY) hpY)
      (mem_star hA hpA) hXY hAX.symm hAY.symm (mem_star hW hpW)
  -- a non-pair point of an `R`-edge cannot lie in all three members of the star of `v`
  have hTP : ∀ {A B C E : Finset ℕ} {y1 y2 y3 : ℕ}, A ∈ G → B ∈ G → C ∈ G → v ∈ A → v ∈ B →
      v ∈ C → A ≠ B → A ≠ C → B ≠ C → E ∈ del v G → y1 ∈ A → y2 ∈ B → y3 ∈ C → y1 ∈ E →
      y2 ∈ E → y3 ∈ E → ¬ IsPair (del v G) y1 → ¬ IsPair (del v G) y2 →
      ¬ IsPair (del v G) y3 → False := by
    intro A B C E y1 y2 y3 hA hB hC' hvA hvB hvC hAB hAC hBC hE h1 h2 h3 h1E h2E h3E n1 n2 n3
    have e12 := priv hE h1E h2E n1 n2
    have e13 := priv hE h1E h3E n1 n3
    rw [← e12] at h2
    rw [← e13] at h3
    exact no4 hA hB hC' (RG hE) h1 h2 h3 h1E hAB hAC (vsR hvA hE) hBC (vsR hvB hE) (vsR hvC hE)
  /- Case A: some member of the star of `v` contains two pair points with no common `R`-edge. -/
  by_cases hCA : ∃ A ∈ G, v ∈ A ∧ ∃ q ∈ A, ∃ q' ∈ A, IsPair (del v G) q ∧ IsPair (del v G) q' ∧
      ∀ X ∈ del v G, q ∈ X → q' ∉ X
  · obtain ⟨A, hA, hvA, q, hqA, q', hq'A, ⟨Ea, hEa, Eb, hEb, hab, hqa, hqb⟩,
      ⟨Ec, hEc, Ed, hEd, hcd, hq'c, hq'd⟩, hnc⟩ := hCA
    have hac : Ea ≠ Ec := fun h => hnc Ea hEa hqa (by rw [h]; exact hq'c)
    have had : Ea ≠ Ed := fun h => hnc Ea hEa hqa (by rw [h]; exact hq'd)
    have hbc : Eb ≠ Ec := fun h => hnc Eb hEb hqb (by rw [h]; exact hq'c)
    have hbd : Eb ≠ Ed := fun h => hnc Eb hEb hqb (by rw [h]; exact hq'd)
    obtain ⟨hq3, qstar⟩ := pdeg3 hA hvA hEa hEb hab hqA hqa hqb
    obtain ⟨hq'3, q'star⟩ := pdeg3 hA hvA hEc hEd hcd hq'A hq'c hq'd
    have h5 : 0 < ((del v G) \ {Ea, Eb, Ec, Ed}).card := by
      have := le_card_sdiff {Ea, Eb, Ec, Ed} (del v G)
      have := card_le_four (a := Ea) (b := Eb) (c := Ec) (d := Ed)
      omega
    obtain ⟨Ee, hEe'⟩ := card_pos.1 h5
    rw [mem_sdiff] at hEe'
    obtain ⟨hEe, hEe4⟩ := hEe'
    simp only [mem_insert, mem_singleton, not_or] at hEe4
    obtain ⟨hea, heb, hec, hed⟩ := hEe4
    have privD : ∀ {D : Finset ℕ} {y : ℕ}, D ∈ G → v ∈ D → D ≠ A → y ∈ D → y ∈ Ee →
        ¬ IsPair (del v G) y := by
      rintro D y hD hvD hDA hyD hyE ⟨X, hX, Y, hY, hXY, hyX, hyY⟩
      obtain ⟨hy3, -⟩ := pdeg3 hD hvD hX hY hXY hyD hyX hyY
      have bad : ∀ {r : ℕ} {P Q : Finset ℕ}, deg r G = 3 → (∀ W ∈ G, r ∈ W → W = P ∨ W = Q ∨ W = A) →
          y ∈ P ∨ y ∈ Q := by
        intro r P Q hr rstar
        obtain ⟨Z, hZ, hrZ, hyZ⟩ := S0 hr hy3
        rcases rstar Z hZ hrZ with h | h | h
        · exact Or.inl (h ▸ hyZ)
        · exact Or.inr (h ▸ hyZ)
        · exact (no4 hA hD (RG hX) (RG hY) (h ▸ hyZ) hyD hyX hyY (Ne.symm hDA) (vsR hvA hX)
            (vsR hvA hY) (vsR hvD hX) (vsR hvD hY) hXY).elim
      rcases bad hq3 qstar with h1 | h1 <;> rcases bad hq'3 q'star with h2 | h2
      · exact noR3 hEe hEa hEc hyE h1 h2 hea hec hac
      · exact noR3 hEe hEa hEd hyE h1 h2 hea hed had
      · exact noR3 hEe hEb hEc hyE h1 h2 heb hec hbc
      · exact noR3 hEe hEb hEd hyE h1 h2 heb hed hbd
    have hBC : ∃ B C : Finset ℕ, B ≠ A ∧ C ≠ A ∧ B ≠ C ∧ B ∈ G ∧ C ∈ G ∧ v ∈ B ∧ v ∈ C := by
      rcases vstar hA hvA with h | h | h
      · exact ⟨A2, A3, by rw [h]; exact h12.symm, by rw [h]; exact h13.symm, h23, hA2, hA3, hvA2, hvA3⟩
      · exact ⟨A1, A3, by rw [h]; exact h12, by rw [h]; exact h23.symm, h13, hA1, hA3, hvA1, hvA3⟩
      · exact ⟨A1, A2, by rw [h]; exact h13, by rw [h]; exact h23, h12, hA1, hA2, hvA1, hvA2⟩
    obtain ⟨B, C, hBA, hCA', hBC, hBG, hCG, hvB, hvC⟩ := hBC
    obtain ⟨yB, hyB⟩ := hI B hBG Ee (RG hEe)
    obtain ⟨yC, hyC⟩ := hI C hCG Ee (RG hEe)
    rw [mem_inter] at hyB hyC
    have nB := privD hBG hvB hBA hyB.1 hyB.2
    have nC := privD hCG hvC hCA' hyC.1 hyC.2
    have e := priv hEe hyB.2 hyC.2 nB nC
    rw [← e] at hyC
    have hy3 : deg yB G = 3 := deg3 (RG hEe) hBG hCG hyB.2 hyB.1 hyC.1 (vsR hvB hEe).symm
      (vsR hvC hEe).symm hBC
    obtain ⟨Z, hZ, hqZ, hyZ⟩ := S0 hq3 hy3
    rcases qstar Z hZ hqZ with h | h | h
    · exact nB ⟨Ea, hEa, Ee, hEe, fun h' => hea h'.symm, h ▸ hyZ, hyB.2⟩
    · exact nB ⟨Eb, hEb, Ee, hEe, fun h' => heb h'.symm, h ▸ hyZ, hyB.2⟩
    · exact no4 hA hBG hCG (RG hEe) (h ▸ hyZ) hyB.1 hyC.1 hyB.2 hBA.symm hCA'.symm (vsR hvA hEe)
        hBC (vsR hvB hEe) (vsR hvC hEe)
  /- Otherwise any two labelled points (pair points in the star of `v`) share an `R`-edge. -/
  push Not at hCA
  have P : ∀ {q q' : ℕ} {A B : Finset ℕ}, A ∈ G → v ∈ A → q ∈ A → IsPair (del v G) q → B ∈ G →
      v ∈ B → q' ∈ B → IsPair (del v G) q' → ∃ X ∈ del v G, q ∈ X ∧ q' ∈ X := by
    intro q q' A B hA hvA hqA hq hB hvB hq'B hq'
    by_cases hAB : A = B
    · subst hAB; exact hCA A hA hvA q hqA q' hq'B hq hq'
    obtain ⟨X, hX, Y, hY, hXY, hqX, hqY⟩ := hq
    obtain ⟨X', hX', Y', hY', hXY', hq'X, hq'Y⟩ := hq'
    obtain ⟨h3, -⟩ := pdeg3 hA hvA hX hY hXY hqA hqX hqY
    obtain ⟨h3', -⟩ := pdeg3 hB hvB hX' hY' hXY' hq'B hq'X hq'Y
    obtain ⟨Z, hZ, hqZ, hq'Z⟩ := S0 h3 h3'
    by_cases hvZ : v ∈ Z
    · exfalso
      by_cases hZA : Z = A
      · rw [hZA] at hq'Z
        exact no4 hA hB (RG hX') (RG hY') hq'Z hq'B hq'X hq'Y hAB (vsR hvA hX') (vsR hvA hY')
          (vsR hvB hX') (vsR hvB hY') hXY'
      · exact no4 hZ hA (RG hX) (RG hY) hqZ hqA hqX hqY hZA (vsR hvZ hX) (vsR hvZ hY)
          (vsR hvA hX) (vsR hvA hY) hXY
    · exact ⟨Z, inR hZ hvZ, hqZ, hq'Z⟩
  /- Star case: every labelled point lies in one `R`-edge `Ec`. Double counting. -/
  have starCase : ∀ Ec ∈ del v G, (∀ q A, A ∈ G → v ∈ A → q ∈ A → IsPair (del v G) q → q ∈ Ec) →
      False := by
    intro Ec hEc hstar
    have hR' : ((del v G).erase Ec).card = 6 := by rw [card_erase_of_mem hEc, hRc]
    have nR : ∀ {A E : Finset ℕ}, E ∈ Nset (del v G) Ec A → E ∈ del v G ∧ E ≠ Ec := by
      intro A E hE
      have := (mem_filter.1 hE).1
      exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
    have n1 : ∀ {A E : Finset ℕ} {y : ℕ}, A ∈ G → v ∈ A → E ∈ Nset (del v G) Ec A → y ∈ A → y ∈ E →
        ¬ IsPair (del v G) y :=
      fun hA hvA hE hyA hyE hy => (mem_filter.1 hE).2 _ hyA hyE (hstar _ _ hA hvA hyA hy)
    have n2 : ∀ {A B C E : Finset ℕ}, A ∈ G → B ∈ G → C ∈ G → v ∈ A → v ∈ B → v ∈ C → A ≠ B →
        A ≠ C → B ≠ C → E ∈ Nset (del v G) Ec A → E ∈ Nset (del v G) Ec B →
        E ∈ Nset (del v G) Ec C → False := by
      intro A B C E hA hB hC' hvA hvB hvC hAB hAC hBC hEA hEB hEC
      have hE := (nR hEA).1
      obtain ⟨y1, hy1⟩ := hI A hA E (RG hE)
      obtain ⟨y2, hy2⟩ := hI B hB E (RG hE)
      obtain ⟨y3, hy3⟩ := hI C hC' E (RG hE)
      rw [mem_inter] at hy1 hy2 hy3
      exact hTP hA hB hC' hvA hvB hvC hAB hAC hBC hE hy1.1 hy2.1 hy3.1 hy1.2 hy2.2 hy3.2
        (n1 hA hvA hEA hy1.1 hy1.2) (n1 hB hvB hEB hy2.1 hy2.2) (n1 hC' hvC hEC hy3.1 hy3.2)
    have n3 : ∀ {A B C E E' : Finset ℕ}, A ∈ G → B ∈ G → C ∈ G → v ∈ A → v ∈ B → v ∈ C → A ≠ B →
        A ≠ C → B ≠ C → E ∈ Nset (del v G) Ec A → E ∈ Nset (del v G) Ec B → E' ∈ del v G →
        E' ≠ Ec → E' ≠ E → E' ∉ Nset (del v G) Ec C → False := by
      intro A B C E E' hA hB hC' hvA hvB hvC hAB hAC hBC hEA hEB hE' hE'c hE'E hE'C
      obtain ⟨hE, hEc'⟩ := nR hEA
      obtain ⟨y1, hy1⟩ := hI A hA E (RG hE)
      obtain ⟨y2, hy2⟩ := hI B hB E (RG hE)
      rw [mem_inter] at hy1 hy2
      have e := priv hE hy1.2 hy2.2 (n1 hA hvA hEA hy1.1 hy1.2) (n1 hB hvB hEB hy2.1 hy2.2)
      rw [← e] at hy2
      have hAE := vsR hvA hE
      have hBE := vsR hvB hE
      have hp3 : deg y1 G = 3 := deg3 (RG hE) hA hB hy1.2 hy1.1 hy2.1 hAE.symm hBE.symm hAB
      have pstar : ∀ W ∈ G, y1 ∈ W → W = E ∨ W = A ∨ W = B := fun W hW hW' =>
        mem_triple_of_card_le (hD y1) (mem_star (RG hE) hy1.2) (mem_star hA hy1.1)
          (mem_star hB hy2.1) hAE.symm hBE.symm hAB (mem_star hW hW')
      have hq : ∃ q ∈ C, q ∈ E' ∧ q ∈ Ec := by
        by_contra hno
        push Not at hno
        exact hE'C (mem_filter.2 ⟨mem_erase.2 ⟨hE'c, hE'⟩, hno⟩)
      obtain ⟨q, hqC, hqE', hqEc⟩ := hq
      obtain ⟨hq3, -⟩ := pdeg3 hC' hvC hE' hEc hE'c hqC hqE' hqEc
      obtain ⟨Z, hZ, hpZ, hqZ⟩ := S0 hp3 hq3
      rcases pstar Z hZ hpZ with h | h | h
      · rw [h] at hqZ
        exact noR3 hE hE' hEc hqZ hqE' hqEc (Ne.symm hE'E) hEc' hE'c
      · rw [h] at hqZ
        exact no4 hA hC' (RG hE') (RG hEc) hqZ hqC hqE' hqEc hAC (vsR hvA hE') (vsR hvA hEc)
          (vsR hvC hE') (vsR hvC hEc) hE'c
      · rw [h] at hqZ
        exact no4 hB hC' (RG hE') (RG hEc) hqZ hqC hqE' hqEc hBC (vsR hvB hE') (vsR hvB hEc)
          (vsR hvC hE') (vsR hvC hEc) hE'c
    have n4 : ∀ {A B C : Finset ℕ}, A ∈ G → B ∈ G → C ∈ G → v ∈ A → v ∈ B → v ∈ C → A ≠ B →
        A ≠ C → B ≠ C → (Nset (del v G) Ec A ∩ Nset (del v G) Ec B).card ≤ 1 := by
      intro A B C hA hB hC' hvA hvB hvC hAB hAC hBC
      by_contra h
      push Not at h
      obtain ⟨E, hE, E', hE', hne⟩ := one_lt_card.1 h
      rw [mem_inter] at hE hE'
      by_cases hE'C : E' ∈ Nset (del v G) Ec C
      · exact n2 hA hB hC' hvA hvB hvC hAB hAC hBC hE'.1 hE'.2 hE'C
      · exact n3 hA hB hC' hvA hvB hvC hAB hAC hBC hE.1 hE.2 (nR hE'.1).1 (nR hE'.1).2
          (Ne.symm hne) hE'C
    have n5 : (Nset (del v G) Ec A1).card + (Nset (del v G) Ec A2).card +
        (Nset (del v G) Ec A3).card ≤ 9 := by
      have u1 := card_union_add_card_inter (Nset (del v G) Ec A1) (Nset (del v G) Ec A2)
      have u2 := card_union_add_card_inter (Nset (del v G) Ec A1 ∪ Nset (del v G) Ec A2)
        (Nset (del v G) Ec A3)
      have i1 : ((Nset (del v G) Ec A1 ∪ Nset (del v G) Ec A2) ∩ Nset (del v G) Ec A3).card ≤
          (Nset (del v G) Ec A1 ∩ Nset (del v G) Ec A3).card +
            (Nset (del v G) Ec A2 ∩ Nset (del v G) Ec A3).card := by
        rw [union_inter_distrib_right]; exact card_union_le _ _
      have s1 : (Nset (del v G) Ec A1 ∪ Nset (del v G) Ec A2 ∪ Nset (del v G) Ec A3).card ≤ 6 := by
        rw [← hR']; apply card_le_card; intro E hE
        simp only [mem_union] at hE
        rcases hE with (h | h) | h <;> exact (mem_filter.1 h).1
      have c12 := n4 hA1 hA2 hA3 hvA1 hvA2 hvA3 h12 h13 h23
      have c13 := n4 hA1 hA3 hA2 hvA1 hvA3 hvA2 h13 h12 h23.symm
      have c23 := n4 hA2 hA3 hA1 hvA2 hvA3 hvA1 h23 h12.symm h13.symm
      omega
    have n6 : ∀ (A : Finset ℕ), 6 ≤ (Nset (del v G) Ec A).card +
        ∑ u ∈ Ec.filter (fun u => u ∈ A), deg u ((del v G).erase Ec) := by
      intro A
      have hsplit : (Nset (del v G) Ec A).card +
          (((del v G).erase Ec).filter (fun E => ¬ ∀ p ∈ A, p ∈ E → p ∉ Ec)).card =
            ((del v G).erase Ec).card := card_filter_add_card_filter_not _
      have hneg : (((del v G).erase Ec).filter (fun E => ¬ ∀ p ∈ A, p ∈ E → p ∉ Ec)).card ≤
          ∑ F ∈ (del v G).erase Ec, (F ∩ Ec.filter (fun u => u ∈ A)).card := by
        calc _ = ∑ F ∈ ((del v G).erase Ec).filter (fun E => ¬ ∀ p ∈ A, p ∈ E → p ∉ Ec), 1 :=
              card_eq_sum_ones _
          _ ≤ ∑ F ∈ ((del v G).erase Ec).filter (fun E => ¬ ∀ p ∈ A, p ∈ E → p ∉ Ec),
                (F ∩ Ec.filter (fun u => u ∈ A)).card := by
              apply sum_le_sum; intro F hF
              have := (mem_filter.1 hF).2
              push Not at this
              obtain ⟨p, hpA, hpF, hpEc⟩ := this
              exact card_pos.2 ⟨p, mem_inter.2 ⟨hpF, mem_filter.2 ⟨hpEc, hpA⟩⟩⟩
          _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
      rw [← sum_deg_eq] at hneg
      omega
    have n7 : ∑ u ∈ Ec.filter (fun u => u ∈ A1), deg u ((del v G).erase Ec) +
        ∑ u ∈ Ec.filter (fun u => u ∈ A2), deg u ((del v G).erase Ec) +
        ∑ u ∈ Ec.filter (fun u => u ∈ A3), deg u ((del v G).erase Ec) ≤ 7 := by
      rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
      calc _ ≤ ∑ u ∈ Ec, 1 := by
            apply sum_le_sum; intro u hu
            have hd := deg_erase hEc hu
            have hd2 := hRD u
            by_cases h0 : deg u ((del v G).erase Ec) = 0
            · simp [h0]
            · have h1 : deg u ((del v G).erase Ec) = 1 := by omega
              have hpos : 0 < (((del v G).erase Ec).filter (fun A => u ∈ A)).card := by
                unfold deg at h1; omega
              obtain ⟨F, hF⟩ := card_pos.1 hpos
              obtain ⟨hF', huF⟩ := mem_filter.1 hF
              have hFR : F ∈ del v G := mem_of_mem_erase hF'
              have hFEc : F ≠ Ec := ne_of_mem_erase hF'
              have two : ∀ {A B : Finset ℕ}, A ∈ G → B ∈ G → v ∈ A → v ∈ B → A ≠ B →
                  ¬ (u ∈ A ∧ u ∈ B) := fun hA hB hvA hvB hAB h =>
                no4 hA hB (RG hEc) (RG hFR) h.1 h.2 hu huF hAB (vsR hvA hEc) (vsR hvA hFR)
                  (vsR hvB hEc) (vsR hvB hFR) hFEc.symm
              have t12 := two hA1 hA2 hvA1 hvA2 h12
              have t13 := two hA1 hA3 hvA1 hvA3 h13
              have t23 := two hA2 hA3 hvA2 hvA3 h23
              rw [h1]
              split_ifs <;> first | omega | (exfalso; tauto)
        _ = 7 := by simp [hU Ec (RG hEc)]
    have m1 := n6 A1
    have m2 := n6 A2
    have m3 := n6 A3
    omega
  /- Some labelled point exists. -/
  obtain ⟨E1, hE1⟩ := card_pos.1 (by omega : 0 < (del v G).card)
  obtain ⟨y1, hy1⟩ := hI A1 hA1 E1 (RG hE1)
  obtain ⟨y2, hy2⟩ := hI A2 hA2 E1 (RG hE1)
  obtain ⟨y3, hy3⟩ := hI A3 hA3 E1 (RG hE1)
  rw [mem_inter] at hy1 hy2 hy3
  have hlab : ∃ q A, A ∈ G ∧ v ∈ A ∧ q ∈ A ∧ IsPair (del v G) q := by
    by_contra hno
    push Not at hno
    exact hTP hA1 hA2 hA3 hvA1 hvA2 hvA3 h12 h13 h23 hE1 hy1.1 hy2.1 hy3.1 hy1.2 hy2.2 hy3.2
      (hno _ _ hA1 hvA1 hy1.1) (hno _ _ hA2 hvA2 hy2.1) (hno _ _ hA3 hvA3 hy3.1)
  obtain ⟨q0, B0, hB0, hvB0, hq0B, Ea, hEa, Eb, hEb, hab, hq0a, hq0b⟩ := hlab
  have inab : ∀ {q : ℕ} {A : Finset ℕ}, A ∈ G → v ∈ A → q ∈ A → IsPair (del v G) q →
      q ∈ Ea ∨ q ∈ Eb := by
    intro q A hA hvA hqA hq
    obtain ⟨X, hX, hq0X, hqX⟩ := P hB0 hvB0 hq0B ⟨Ea, hEa, Eb, hEb, hab, hq0a, hq0b⟩ hA hvA hqA hq
    rcases pairR hEa hEb hX hab hq0a hq0b hq0X with h | h
    · exact Or.inl (h ▸ hqX)
    · exact Or.inr (h ▸ hqX)
  by_cases sa : ∀ q A, A ∈ G → v ∈ A → q ∈ A → IsPair (del v G) q → q ∈ Ea
  · exact starCase Ea hEa sa
  by_cases sb : ∀ q A, A ∈ G → v ∈ A → q ∈ A → IsPair (del v G) q → q ∈ Eb
  · exact starCase Eb hEb sb
  /- Triangle case. -/
  push Not at sa sb
  obtain ⟨q1, C1, hC1, hvC1, hq1C, hq1, hq1a⟩ := sa
  obtain ⟨q2, C2, hC2, hvC2, hq2C, hq2, hq2b⟩ := sb
  have hq1b : q1 ∈ Eb := (inab hC1 hvC1 hq1C hq1).resolve_left hq1a
  have hq2a : q2 ∈ Ea := (inab hC2 hvC2 hq2C hq2).resolve_right hq2b
  obtain ⟨Ex, hEx, hxb, hq1x⟩ : ∃ Ex ∈ del v G, Ex ≠ Eb ∧ q1 ∈ Ex := by
    obtain ⟨X, hX, Y, hY, hXY, hq1X, hq1Y⟩ := hq1
    by_cases hXb : X = Eb
    · exact ⟨Y, hY, fun h => hXY (hXb.trans h.symm), hq1Y⟩
    · exact ⟨X, hX, hXb, hq1X⟩
  have hxa : Ex ≠ Ea := fun h => hq1a (h ▸ hq1x)
  have hq2x : q2 ∈ Ex := by
    obtain ⟨X, hX, hq1X, hq2X⟩ := P hC1 hvC1 hq1C hq1 hC2 hvC2 hq2C hq2
    rcases pairR hEb hEx hX (Ne.symm hxb) hq1b hq1x hq1X with h | h
    · exact absurd (h ▸ hq2X) hq2b
    · exact h ▸ hq2X
  have tri : ∀ {q : ℕ} {A : Finset ℕ}, A ∈ G → v ∈ A → q ∈ A → IsPair (del v G) q →
      (q ∈ Ea ∧ q ∈ Eb) ∨ (q ∈ Eb ∧ q ∈ Ex) ∨ (q ∈ Ea ∧ q ∈ Ex) := by
    intro q A hA hvA hqA hq
    have h1 := inab hA hvA hqA hq
    have h2 : q ∈ Eb ∨ q ∈ Ex := by
      obtain ⟨X, hX, hq1X, hqX⟩ := P hC1 hvC1 hq1C hq1 hA hvA hqA hq
      rcases pairR hEb hEx hX (Ne.symm hxb) hq1b hq1x hq1X with h | h
      · exact Or.inl (h ▸ hqX)
      · exact Or.inr (h ▸ hqX)
    have h3 : q ∈ Ea ∨ q ∈ Ex := by
      obtain ⟨X, hX, hq2X, hqX⟩ := P hC2 hvC2 hq2C hq2 hA hvA hqA hq
      rcases pairR hEa hEx hX (Ne.symm hxa) hq2a hq2x hq2X with h | h
      · exact Or.inl (h ▸ hqX)
      · exact Or.inr (h ▸ hqX)
    tauto
  have h4 : 0 < ((del v G) \ {Ea, Eb, Ex}).card := by
    have := le_card_sdiff {Ea, Eb, Ex} (del v G)
    have := card_le_three (a := Ea) (b := Eb) (c := Ex)
    omega
  obtain ⟨Ee, hEe'⟩ := card_pos.1 h4
  rw [mem_sdiff] at hEe'
  obtain ⟨hEe, hEe3⟩ := hEe'
  simp only [mem_insert, mem_singleton, not_or] at hEe3
  obtain ⟨hea, heb, hex⟩ := hEe3
  have nopair : ∀ {y : ℕ} {A : Finset ℕ}, A ∈ G → v ∈ A → y ∈ A → y ∈ Ee →
      ¬ IsPair (del v G) y := by
    intro y A hA hvA hyA hyE hy
    rcases tri hA hvA hyA hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact noR3 hEe hEa hEb hyE h1 h2 hea heb hab
    · exact noR3 hEe hEb hEx hyE h1 h2 heb hex (Ne.symm hxb)
    · exact noR3 hEe hEa hEx hyE h1 h2 hea hex (Ne.symm hxa)
  obtain ⟨z1, hz1⟩ := hI A1 hA1 Ee (RG hEe)
  obtain ⟨z2, hz2⟩ := hI A2 hA2 Ee (RG hEe)
  obtain ⟨z3, hz3⟩ := hI A3 hA3 Ee (RG hEe)
  rw [mem_inter] at hz1 hz2 hz3
  exact hTP hA1 hA2 hA3 hvA1 hvA2 hvA3 h12 h13 h23 hEe hz1.1 hz2.1 hz3.1 hz1.2 hz2.2 hz3.2
    (nopair hA1 hvA1 hz1.1 hz1.2) (nopair hA2 hvA2 hz2.1 hz2.2) (nopair hA3 hvA3 hz3.1 hz3.2)

/-- **Main theorem**: every Erdős–Lovász family of order 7 has at least 18 members. -/
theorem card_ge_eighteen (F : Finset (Finset ℕ)) (h : IsErdosLovaszFamily 7 F) : 18 ≤ F.card := by
  obtain ⟨hU, hI', hS⟩ := h
  have hI : Inter F := hI'
  have hT : TauGe F 7 := fun S hS' hH => by
    obtain ⟨A, hA, hd⟩ := hS S (by omega)
    exact hH A hA hd
  by_contra hlt
  push Not at hlt
  by_cases hx : ∃ x, 4 ≤ deg x F
  · obtain ⟨x, hx⟩ := hx
    have hJc := card_del x F
    have hJI : Inter (del x F) := hI.mono (del_subset x F)
    have hJU : ∀ A ∈ del x F, A.card = 7 := fun A hA => hU A (del_subset x F hA)
    have hJT : TauGe (del x F) 6 := tau_del x hT
    have hJD : ∀ y, deg y (del x F) ≤ 3 := by
      intro y; by_contra hy; push Not at hy
      have hc := card_del y (del x F)
      exact le_nine (hJI.mono (del_subset y _)) (fun A hA => hJU A (del_subset y _ hA)) (by omega)
        (tau_del (t := 5) y hJT)
    have h11 := two_tau_le hJI hJT
    obtain ⟨E0, hE0⟩ := card_pos.1 (by omega : 0 < (del x F).card)
    obtain ⟨w, -, hw⟩ := exists_deg3 hJI hJU hJD (by omega) hE0
    have hKc := card_del w (del x F)
    have hKI : Inter (del w (del x F)) := hJI.mono (del_subset w _)
    have hKU : ∀ A ∈ del w (del x F), A.card = 7 := fun A hA => hJU A (del_subset w _ hA)
    have hKT : TauGe (del w (del x F)) 5 := tau_del w hJT
    have hKD : ∀ y, deg y (del w (del x F)) ≤ 3 :=
      fun y => le_trans (deg_mono (del_subset w _)) (hJD y)
    rcases (by omega : (del w (del x F)).card ≤ 9 ∨ (del w (del x F)).card = 10) with h | h
    · exact le_nine hKI hKU h hKT
    · exact ten hKI hKU h hKD hKT
  · push Not at hx
    have hD : ∀ x, deg x F ≤ 3 := fun x => by have := hx x; omega
    have h15 := card_le_15 hI hU hD
    have h13 := two_tau_le hI hT
    obtain ⟨E0, hE0⟩ := card_pos.1 (by omega : 0 < F.card)
    obtain ⟨w, -, hw⟩ := exists_deg3 hI hU hD (by omega) hE0
    have hJc := card_del w F
    have hJI : Inter (del w F) := hI.mono (del_subset w F)
    have hJU : ∀ A ∈ del w F, A.card = 7 := fun A hA => hU A (del_subset w F hA)
    have hJT : TauGe (del w F) 6 := tau_del w hT
    have hJD : ∀ y, deg y (del w F) ≤ 3 := fun y => le_trans (deg_mono (del_subset w F)) (hD y)
    have h11 := two_tau_le hJI hJT
    obtain ⟨E1, hE1⟩ := card_pos.1 (by omega : 0 < (del w F).card)
    obtain ⟨w', -, hw'⟩ := exists_deg3 hJI hJU hJD (by omega) hE1
    have hKc := card_del w' (del w F)
    exact le_nine (hJI.mono (del_subset w' _)) (fun A hA => hJU A (del_subset w' _ hA)) (by omega)
      (tau_del (t := 5) w' hJT)

/- ### The 23-set witness (from `Erdos21_f7_le.lean`), for nonemptiness -/

def Ls23 : List (List ℕ) := [[5,10,12,13,16,18,31], [8,9,11,12,14,23,29], [3,7,14,24,31,33,34], [7,16,21,23,27,30,32], [5,6,17,18,23,27,31], [9,13,21,23,28,33,35], [5,8,20,21,24,25,35], [6,7,11,13,15,22,25], [2,15,18,21,24,28,29], [3,12,19,20,22,27,28], [3,8,9,16,17,25,29], [2,4,11,12,17,21,34], [0,7,8,26,28,31,34], [7,9,10,17,20,29,35], [4,11,16,18,20,26,33], [4,13,19,27,29,31,35], [2,6,8,10,19,30,33], [3,10,11,18,26,32,35], [1,4,10,14,23,25,28], [1,5,22,29,32,33,34], [0,3,4,5,9,15,30], [0,1,6,12,16,24,35], [0,2,13,14,17,20,32]]

def F23 : Finset (Finset ℕ) := (Ls23.map List.toFinset).toFinset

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

theorem canHit_lt : canHit Ls23 6 = false := by decide +kernel

theorem F23_card : F23.card = 23 := by decide +kernel

theorem F23_sizes : ∀ A ∈ F23, A.card = 7 := by decide +kernel

theorem F23_intersecting : ∀ A ∈ F23, ∀ B ∈ F23, (A ∩ B).Nonempty := by decide +kernel

theorem F23_isErdosLovasz : IsErdosLovaszFamily 7 F23 := by
  refine ⟨F23_sizes, F23_intersecting, ?_⟩
  intro S hS
  by_contra hcon
  push Not at hcon
  have hhit : ∀ B ∈ Ls23, ∃ y ∈ S, y ∈ B := by
    intro B hB
    have hBF : B.toFinset ∈ F23 := by
      simp only [F23, List.mem_toFinset, List.mem_map]
      exact ⟨B, hB, rfl⟩
    obtain ⟨y, hyS, hyB⟩ := not_disjoint_iff.1 (hcon _ hBF)
    exact ⟨y, hyS, List.mem_toFinset.1 hyB⟩
  have := canHit_complete 6 Ls23 S (by omega) hhit
  rw [canHit_lt] at this
  exact Bool.false_ne_true this


/-- **New lower bound**: `18 ≤ f 7` (previously `17 ≤ f 7`). With the witness: `18 ≤ f 7 ≤ 23`. -/
theorem f_seven_ge_eighteen : 18 ≤ f 7 := by
  apply le_csInf
  · exact ⟨23, F23, F23_isErdosLovasz, F23_card⟩
  · rintro m ⟨F, hF, rfl⟩
    exact card_ge_eighteen F hF

theorem f_seven_le_twentythree : f 7 ≤ 23 := Nat.sInf_le ⟨F23, F23_isErdosLovasz, F23_card⟩

end Erdos21

#print axioms Erdos21.card_ge_eighteen
#print axioms Erdos21.f_seven_ge_eighteen
#print axioms Erdos21.f_seven_le_twentythree
