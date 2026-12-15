/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! The bounded-operator cancellation of the first-order Hermite weights in
C112 Appendix A.2. The Hermite kernel and diagonal action are explicit inputs. -/

@[expose] public section

namespace C112

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem operator_ext_of_hilbert_entries
    (e f : HilbertBasis ℕ ℂ E) {A B : E →L[ℂ] E}
    (h : ∀ j t, ⟪e j, A (f t)⟫_ℂ = ⟪e j, B (f t)⟫_ℂ) :
    A = B := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr f.dense_span)
  rintro _ ⟨t, rfl⟩
  apply e.repr.injective
  apply Subtype.ext
  funext j
  exact (e.repr_apply_apply _ _).trans ((h j t).trans (e.repr_apply_apply _ _).symm)

private theorem half_shift_ne_zero (j t : ℕ) :
    (t : ℂ) - (j : ℂ) + 1 / 2 ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr
  have hr' : 2 * ((t : ℝ) - (j : ℝ)) + 1 = 0 := by linarith
  have hz : 2 * ((t : ℤ) - (j : ℤ)) + 1 = 0 := by exact_mod_cast hr'
  omega

private theorem hermite_cancel_entry (p r : ℂ) (j t : ℕ) :
    let u := p * r / (2 * ((t : ℂ) - (j : ℂ) + 1 / 2))
    let dj := (1 : ℂ) / ((j : ℂ) + 1)
    let dt := (1 : ℂ) / ((t : ℂ) + 1)
    dj * u - dt * u = (1 / 2 : ℂ) * (p * dj * (r * dt)) - (1 / 2 : ℂ) * (dt * (dj * u)) := by
  have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have ht : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  have hden : 2 * ((t : ℂ) - (j : ℂ) + 1 / 2) = 1 + (t : ℂ) * 2 - (j : ℂ) * 2 := by
    ring
  have hnz : 1 + (t : ℂ) * 2 - (j : ℂ) * 2 ≠ 0 := by
    rw [← hden]
    exact mul_ne_zero (by norm_num) (half_shift_ne_zero j t)
  dsimp only
  rw [hden]
  field_simp [hj, ht, hnz]
  ring

/-- Equation (A.7) as an equality of bounded Hilbert-space operators. The entry
formula is (A.3), and the two bases represent the even and odd blocks. -/
theorem hermite_commutator
    (e f : HilbertBasis ℕ ℂ E) (J U : E →L[ℂ] E) (p r : ℕ → ℂ) (α β : E)
    (hLeft : ∀ j x, ⟪e j, J x⟫_ℂ = (1 / ((j : ℂ) + 1)) * ⟪e j, x⟫_ℂ)
    (hRight : ∀ t, J (f t) = (1 / ((t : ℂ) + 1)) • f t)
    (hU : ∀ j t, ⟪e j, U (f t)⟫_ℂ = p j * r t / (2 * ((t : ℂ) - j + 1 / 2)))
    (ha : ∀ j, ⟪e j, α⟫_ℂ = p j * (1 / ((j : ℂ) + 1)))
    (hb : ∀ t, ⟪β, f t⟫_ℂ = r t * (1 / ((t : ℂ) + 1))) :
    J * U - U * J = (1 / 2 : ℂ) • InnerProductSpace.rankOne ℂ α β -
      (1 / 2 : ℂ) • (J * U * J) := by
  apply operator_ext_of_hilbert_entries e f
  intro j t
  simp only [sub_apply, mul_apply_eq_comp,
    smul_apply, inner_sub_right, hLeft, hRight, map_smul,
    inner_smul_right, InnerProductSpace.rankOne_apply, ha, hb, hU,
    mul_comm (r t * (1 / ((t : ℂ) + 1)))]
  exact hermite_cancel_entry (p j) (r t) j t

/-- Equation (A.8). Opposite first-order diagonal corrections leave a commutator
and the two-sided weighted term, together with the remainder terms. -/
theorem weighted_hermite_perturbation
    (J U A D Ra Rb : E →L[ℂ] E) (κ : ℂ)
    (ha : A = 1 + κ • J + Ra) (hd : D = 1 - κ • J + Rb) :
    A * U * D - U =
      κ • (J * U - U * J) - κ ^ 2 • (J * U * J) +
      Ra * U * D + (1 + κ • J) * U * Rb := by
  rw [ha, hd]
  simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, smul_sub, smul_add,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc, pow_two]
  abel

end C112

end
