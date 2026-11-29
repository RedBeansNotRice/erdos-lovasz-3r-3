import FormalConjectures.ErdosProblems.«21»

/-! New upper bound for the Erdős–Lovász function at `n = 6`: `f 6 ≤ 17`.

Previously known: `13 ≤ f(6) ≤ 18` (Barát–Wanless 2021). The witness is an explicit intersecting
family of 17 six-element subsets of `{0,…,24}` with covering number 6. The infinitely many conditions
"every set of size ≤ 5 misses some member" are reduced to a finite branching search `canHit`
(a transversal must contain an element of the first member), proved sound below and evaluated by the
kernel. Found by simulated annealing (`search/el21.c`), independently re-verified by two Python
checks (`checks/verify21.py`, `verify21_tau.py`). -/

namespace Erdos21

open Finset

def Ls : List (List ℕ) := [[8,11,16,19,21,24], [1,4,7,11,12,13], [6,13,15,19,20,23], [0,2,11,12,15,20], [5,10,12,16,17,19], [4,8,9,10,14,15], [2,3,4,18,19,22], [2,7,8,10,13,22], [0,9,13,14,16,18], [0,1,3,6,8,10], [6,9,11,12,14,22], [1,2,14,17,23,24], [0,4,5,6,7,24], [1,5,15,16,21,22], [3,7,9,17,20,21], [5,8,11,17,18,23], [10,12,18,21,23,24]]

def F : Finset (Finset ℕ) := (Ls.map List.toFinset).toFinset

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

theorem canHit_five : canHit Ls 5 = false := by decide +kernel

theorem F_card : F.card = 17 := by decide +kernel

theorem F_sizes : ∀ A ∈ F, A.card = 6 := by decide +kernel

theorem F_intersecting : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty := by decide +kernel

theorem F_isErdosLovasz : IsErdosLovaszFamily 6 F := by
  refine ⟨F_sizes, F_intersecting, ?_⟩
  intro S hS
  by_contra hcon
  push Not at hcon
  have hhit : ∀ B ∈ Ls, ∃ y ∈ S, y ∈ B := by
    intro B hB
    have hBF : B.toFinset ∈ F := by
      simp only [F, List.mem_toFinset, List.mem_map]
      exact ⟨B, hB, rfl⟩
    obtain ⟨y, hyS, hyB⟩ := not_disjoint_iff.1 (hcon _ hBF)
    exact ⟨y, hyS, List.mem_toFinset.1 hyB⟩
  have := canHit_complete 5 Ls S (by omega) hhit
  rw [canHit_five] at this
  exact Bool.false_ne_true this

/-- **New upper bound** (verified): `f 6 ≤ 17`. -/
theorem f_six_le_seventeen : f 6 ≤ 17 :=
  Nat.sInf_le ⟨F, F_isErdosLovasz, F_card⟩

end Erdos21

#print axioms Erdos21.f_six_le_seventeen
