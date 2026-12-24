/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Polynomial.AdaptedPolynomialSubstitution
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHSubmoduleRemainder

/-! # An abelian flag for a filtered subgroup of the trajectory group

At stage t the degree-j coefficient lies in the sum of the target
space and ambient filtration level max(t,j). Move the ambient level
to t+1 in descending order of j. Each step has a quotient of a single
homogeneous degree, even when the target filtration is smaller than the
one induced from the ambient group. -/

@[expose] public section
noncomputable section
open OAI.Erdos3

namespace Chowla.Transport

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s}

/-- Polynomial orbit in one parameter with unit weight. -/
abbrev Orbit (F : NilpotentLieFiltration L s) :=
  F.PolynomialOrbit (fun _ : Unit => 1)

/-- Only inclusion, nesting, and the bracket condition are needed.
The target need not equal the induced filtration. -/
structure Target (F : NilpotentLieFiltration L s) where
  /-- Target submodule at each filtration index. -/
  space : ℕ → Submodule ℚ L
  le : ∀ j, space j ≤ F.layer j
  mono : Antitone space
  bracket : ∀ {i j : ℕ} {x y : L}, x ∈ space i → y ∈ space j → ⁅x, y⁆ ∈ space (i + j)

/-- Layer index used at the specified place in the flag traversal. -/
def index (t k j : ℕ) := max j (if j < k then t else t + 1)

namespace Target

variable (A : Target F) {t k i j : ℕ}

/-- Sum of the target submodule and the current filtration layer. -/
def cut (t k j : ℕ) : Submodule ℚ L :=
  A.space j ⊔ F.layer (index t k j)

theorem sub (t k j : ℕ) : A.space j ≤ A.cut t k j := le_sup_left

theorem ambient (t k j : ℕ) : A.cut t k j ≤ F.layer j :=
  sup_le (A.le j) (F.antitone (le_max_left _ _))

theorem nested (t k : ℕ) : Antitone (A.cut t k) := by
  intro i j hij
  apply sup_le_sup (A.mono hij)
  apply F.antitone
  unfold index
  split_ifs <;> omega

theorem down (t k j : ℕ) : A.cut t k j ≤ A.cut t (k + 1) j := by
  apply sup_le_sup le_rfl
  apply F.antitone
  unfold index
  split_ifs <;> omega

theorem same (hjk : j ≠ k) (t : ℕ) : A.cut t k j = A.cut t (k + 1) j := by
  unfold cut index
  split_ifs <;> first | rfl | omega

theorem higher (hkj : k < j) (t : ℕ) : A.cut t (k + 1) j ≤ A.cut t k k := by
  rw [← A.same hkj.ne' t]
  exact A.nested _ _ hkj.le

theorem start : A.cut 1 2 = F.layer := by
  funext j
  have hj : index 1 2 j = max j 1 := by unfold index; split <;> omega
  rw [cut, hj]
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · simp [F.one_eq_top, show F.layer 0 = ⊤ from top_unique
      (F.one_eq_top ▸ F.antitone (by decide : 0 ≤ 1))]
  · rw [max_eq_left hj', sup_eq_right.mpr (A.le _)]

theorem transition (t : ℕ) : A.cut t 0 = A.cut (t + 1) (t + 2) := by
  funext j
  have h : index t 0 j = index (t + 1) (t + 2) j := by unfold index; split_ifs <;> omega
  rw [cut, cut, h]

theorem finish : A.cut s 0 = A.space := by
  funext j
  have hz : F.layer (index s 0 j) = ⊥ := by
    refine bot_unique ((F.antitone ?_).trans F.terminal.le)
    unfold index
    split_ifs <;> omega
  rw [cut, hz, sup_bot_eq]

private lemma bracket_bound {x y : L} (hx : x ∈ F.layer i) (hy : y ∈ F.layer j)
    (hxy : t ≤ i ∨ t ≤ j) {i' j' : ℕ} (hi : i' ≤ i) (hj : j' ≤ j) :
    ⁅x, y⁆ ∈ F.layer (index t k (i' + j')) := by
  have hx' : x ∈ F.layer (max i 1) := by
    rcases le_total i 1 with hh | hh
    · rw [max_eq_right hh, F.one_eq_top]; trivial
    rwa [max_eq_left hh]
  have hy' : y ∈ F.layer (max j 1) := by
    rcases le_total j 1 with hh | hh
    · rw [max_eq_right hh, F.one_eq_top]; trivial
    rwa [max_eq_left hh]
  exact F.antitone (by unfold index; split_ifs <;> omega) (F.lie_mem hx' hy')

theorem lie_next {x y : L} (hx : x ∈ A.cut t k i) (hy : y ∈ A.cut t k j)
    (r : ℕ) : ⁅x, y⁆ ∈ A.cut t r (i + j) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.mp hy
  have ht (d) : t ≤ index t k d := by unfold index; split <;> omega
  have hi (d) : d ≤ index t k d := le_max_left _ _
  rw [add_lie, lie_add, lie_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ (A.sub _ _ _ (A.bracket ha hc)) ?_)
    (Submodule.add_mem _ ?_ ?_)
  · exact (le_sup_right : F.layer (index t r _) ≤ A.cut t r _)
      (bracket_bound (A.le _ ha) he (Or.inr (ht _)) le_rfl (hi _))
  · exact (le_sup_right : F.layer (index t r _) ≤ A.cut t r _)
      (bracket_bound hb (A.le _ hc) (Or.inl (ht _)) (hi _) le_rfl)
  · exact (le_sup_right : F.layer (index t r _) ≤ A.cut t r _)
      (bracket_bound hb he (Or.inl (ht _)) (hi _) (hi _))

end Target
end Chowla.Transport
