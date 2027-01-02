/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Determinant

/-! # Descent of the area functional through a linear reduction

Only the kernel on forms of degree 2n−2 matters. Multipliers witnessing
membership in the ideal may have arbitrary degree. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Finset Module
open Angular.Cartesian

variable {n : ℕ} {f g : Form}

/-- Spherical averaging expressed as a real linear functional on ternary polynomials. -/
def meanLinear : Form →ₗ[ℝ] ℝ where
  toFun := average
  map_add' := mean_add
  map_smul' c p := by rw [smul_eq_C_mul, mean_const]; rfl

theorem Harmonic.kills_component (hf : Harmonic n f) (hn : 0 < n) (p : Form) :
    average (homogeneousComponent (n - 1 + (n - 1)) (p * f)) = 0 := by
  rw [← sum_homogeneousComponent p, sum_mul, map_sum, mean_sum]
  apply sum_eq_zero
  intro i _
  have hp := homogeneousComponent_isHomogeneous i p
  rw [homogeneousComponent_of_mem (hp.mul hf.1)]
  split
  · rw [mul_comm]
    exact hf.lower hp (by omega)
  · exact Angular.Cartesian.mean_zero

theorem kills_ideal (hf : Harmonic n f) (hg : Harmonic n g) (hn : 0 < n)
    {p : Form} (hp : p.IsHomogeneous (n - 1 + (n - 1)))
    (hi : p ∈ Ideal.span ({f, g} : Set Form)) : average p = 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hi
  have he := homogeneousComponent_of_mem (m := n - 1 + (n - 1)) hp
  rw [ite_eq_left rfl] at he
  rw [← he, map_add, mean_add, hf.kills_component hn, hg.kills_component hn, add_zero]

theorem factor_functional {E A B : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup A] [Module ℝ A] (r : E →ₗ[ℝ] A) (L : E →ₗ[ℝ] B)
    (h : ∀ p, r p = 0 → L p = 0) : ∃ l : A →ₗ[ℝ] B, ∀ p, l (r p) = L p := by
  have hh : r.ker ≤ L.ker := fun p hp => h p hp
  let l := r.ker.liftQ L hh
  obtain ⟨v, hv⟩ := (l.comp r.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨v, fun p => ?_⟩
  have he := LinearMap.congr_fun hv (r.quotKerEquivRange (Submodule.Quotient.mk p))
  change v (r p) = l (r.quotKerEquivRange.symm (r.quotKerEquivRange _)) at he
  rw [LinearEquiv.symm_apply_apply] at he
  exact he

theorem descend {A : Type} [AddCommGroup A] [Module ℝ A]
    (hf : Harmonic n f) (hg : Harmonic n g) (hn : 0 < n)
    (r : Form →ₗ[ℝ] A)
    (hr : ∀ p : Form, p.IsHomogeneous (n - 1 + (n - 1)) → r p = 0 →
      p ∈ Ideal.span ({f, g} : Set Form)) :
    ∃ L : A →ₗ[ℝ] ℝ, ∀ p : Form, p.IsHomogeneous (n - 1 + (n - 1)) → L (r p) = average p := by
  let i := (homogeneousSubmodule (Fin 3) ℝ (n - 1 + (n - 1))).subtype
  obtain ⟨L, hL⟩ := factor_functional (r.comp i) (meanLinear.comp i)
    (fun p hp => kills_ideal hf hg hn p.property (hr _ p.property hp))
  exact ⟨L, fun p hp => hL ⟨p, hp⟩⟩

end ForgetDB.Harmonics.Signed
