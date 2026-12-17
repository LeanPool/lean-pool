/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Horizontal obstructions for proper projections of nilpotent Lie algebras -/

@[expose] public section
noncomputable section

open LieModule

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

/-- The m-th lower central term, indexed from zero. -/
abbrev layer (L : Type*) [LieRing L] [LieAlgebra ℚ L] (m : ℕ) : LieIdeal ℚ L :=
  lowerCentralSeries ℚ L L m

/-- The commutator subspace. -/
abbrev comm (L : Type*) [LieRing L] [LieAlgebra ℚ L] : Submodule ℚ L :=
  (layer L 1).toSubmodule

/-- The horizontal functionals are exactly the annihilator of the
    commutator subspace. -/
def Horizontal (χ : L →ₗ[ℚ] ℚ) : Prop := ∀ x y : L, χ ⁅x, y⁆ = 0

theorem bracket_mem {n : ℕ} (x : L) {y : L} (hy : y ∈ layer L n) :
    ⁅x, y⁆ ∈ layer L (n + 1) := by
  rw [layer, lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hy

theorem mem_comm (x y : L) : ⁅x, y⁆ ∈ comm L :=
  bracket_mem x (show y ∈ layer L 0 from LieSubmodule.mem_top _)

theorem layer_le {U : Submodule ℚ L} {n : ℕ}
    (h : ∀ x y : L, y ∈ layer L n → ⁅x, y⁆ ∈ U) :
    (layer L (n + 1)).toSubmodule ≤ U := by
  rw [layer, lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
    Submodule.span_le]
  rintro _ ⟨x, _, y, hy, rfl⟩
  exact h x y hy

theorem comm_le {U : Submodule ℚ L} (h : ∀ x y : L, ⁅x, y⁆ ∈ U) :
    comm L ≤ U := layer_le (n := 0) (fun x y _ => h x y)

theorem horizontal_iff (χ : L →ₗ[ℚ] ℚ) :
    Horizontal χ ↔ comm L ≤ LinearMap.ker χ :=
  ⟨fun h => comm_le (fun x y => h x y), fun h x y => h (mem_comm x y)⟩

theorem subalgebra_supplement (A : LieSubalgebra ℚ L)
    (h : A.toSubmodule ⊔ comm L = ⊤) (n : ℕ) :
    A.toSubmodule ⊔ (layer L n).toSubmodule = ⊤ := by
  induction n with
  | zero => simp [layer, LieSubmodule.top_toSubmodule]
  | succ n ih =>
    apply top_unique
    rw [← h]
    refine sup_le le_sup_left (comm_le ?_)
    intro x y
    have hx : x ∈ A.toSubmodule ⊔ (layer L n).toSubmodule := by rw [ih]; trivial
    have hy : y ∈ A.toSubmodule ⊔ (layer L n).toSubmodule := by rw [ih]; trivial
    obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b, hb, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    refine Submodule.mem_sup.mpr ⟨⁅a, b⁆, A.lie_mem ha hb, ⁅u, b⁆ + ⁅a + u, v⁆, ?_, ?_⟩
    · apply Submodule.add_mem
      · have hbr := bracket_mem b (show u ∈ layer L n from hu)
        rw [← lie_skew u b]
        exact Submodule.neg_mem _ hbr
      · exact bracket_mem (n := n) _ hv
    · simp only [lie_add, add_lie, add_assoc]

theorem subalgebra_eq_top (hnil : layer L s = ⊥) (A : LieSubalgebra ℚ L)
    (h : A.toSubmodule ⊔ comm L = ⊤) : A = ⊤ := by
  have hu := subalgebra_supplement A h s
  rw [hnil, LieSubmodule.bot_toSubmodule, sup_bot_eq] at hu
  exact top_unique fun x _ => show x ∈ A.toSubmodule by rw [hu]; trivial

theorem separating_form (U : Submodule ℚ L) (hU : U ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ U ≤ LinearMap.ker χ := by
  have h : U.dualAnnihilator ≠ ⊥ := mt Submodule.dualAnnihilator_eq_bot_iff.mp hU
  obtain ⟨χ, hχ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨χ, hne, fun x hx => (Submodule.mem_dualAnnihilator _).mp hχ x hx⟩

theorem proper_obstruction (hnil : layer L s = ⊥) (A : LieSubalgebra ℚ L) (ha : A ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Horizontal χ ∧ ∀ x ∈ A, χ x = 0 := by
  obtain ⟨χ, hχ, hker⟩ := separating_form (A.toSubmodule ⊔ comm L)
    (fun h => ha (subalgebra_eq_top hnil A h))
  obtain ⟨h₁, h₂⟩ := sup_le_iff.mp hker
  exact ⟨χ, hχ, (horizontal_iff χ).mpr h₂, fun _ hx => h₁ hx⟩

end Chowla.Subdirect
