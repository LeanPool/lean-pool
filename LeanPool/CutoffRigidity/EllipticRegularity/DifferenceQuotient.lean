/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from the cutoff-rigidity elliptic regularity development.

module

public import LeanPool.CutoffRigidity.EllipticRegularity.SobolevCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic

/-! # Difference quotients

`dq v h f x = (f (x + h v) - f x) / h`: `L²` bounds, discrete integration by parts, Leibniz
rule, commutation with weak derivatives.
-/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace CutoffRigidity.Riemann.Diff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Difference quotient in direction `v` with step `h`. -/
noncomputable def dq (v : E) (h : ℝ) (f : E → ℝ) : E → ℝ := fun x => (f (x + h • v) - f x) / h

theorem memLp_comp_add {f : E → ℝ} (hf : MemLp f 2 volume) (c : E) :
    MemLp (fun x => f (x + c)) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_add_right volume c)

theorem memLp_dq {v : E} {h : ℝ} {f : E → ℝ} (hf : MemLp f 2 volume) :
    MemLp (dq v h f) 2 volume := by
  have := MemLp.const_mul (MemLp.sub (memLp_comp_add hf (h • v)) hf) h⁻¹
  refine this.ae_eq (Filter.Eventually.of_forall fun x => ?_)
  simp [dq, div_eq_inv_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dq_mul {v : E} {h : ℝ} (hh : h ≠ 0) (a f : E → ℝ) (x : E) :
    dq v h (fun x => a x * f x) x = a (x + h • v) * dq v h f x + dq v h a x * f x := by
  unfold dq
  field_simp
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dq_add {v : E} {h : ℝ} (f g : E → ℝ) : dq v h (f + g) = dq v h f + dq v h g := by
  funext x; unfold dq; simp only [Pi.add_apply]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dq_sub {v : E} {h : ℝ} (f g : E → ℝ) : dq v h (f - g) = dq v h f - dq v h g := by
  funext x; unfold dq; simp only [Pi.sub_apply]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dq_const_mul {v : E} {h : ℝ} (c : ℝ) (f : E → ℝ) :
    dq v h (fun x => c * f x) = fun x => c * dq v h f x := by
  funext x; unfold dq; ring

/-- Discrete integration by parts. -/
theorem integral_mul_dq_neg {v : E} {h : ℝ} (hh : h ≠ 0) {f g : E → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    ∫ x, f x * dq v (-h) g x = -∫ x, dq v h f x * g x := by
  have i1 : Integrable (fun x => f x * g x) volume := hf.integrable_mul hg
  have i2 : Integrable (fun x => f x * g (x + (-h) • v)) volume :=
    hf.integrable_mul (memLp_comp_add hg _)
  have i3 : Integrable (fun x => f (x + h • v) * g x) volume :=
    (memLp_comp_add hf _).integrable_mul hg
  have i4 : Integrable (fun x => f x * g x) volume := i1
  have e : ∫ x, f x * g (x + (-h) • v) = ∫ x, f (x + h • v) * g x := by
    have := integral_add_right_eq_self (μ := volume) (fun x => f x * g (x + (-h) • v)) (h • v)
    rw [← this]
    congr 1; funext x
    simp
  have lhs : ∫ x, f x * dq v (-h) g x = ((∫ x, f x * g (x + (-h) • v)) - ∫ x, f x * g x) / (-h)
    := by
    rw [← integral_sub i2 i1, ← integral_div]
    congr 1; funext x; unfold dq; ring
  have rhs : ∫ x, dq v h f x * g x = ((∫ x, f (x + h • v) * g x) - ∫ x, f x * g x) / h := by
    rw [← integral_sub i3 i1, ← integral_div]
    congr 1; funext x; unfold dq; ring
  rw [lhs, rhs, e]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dq_eq_mul {v : E} {h : ℝ} (f : E → ℝ) :
    dq v h f = fun x => h⁻¹ * (f (x + h • v) - f x) := by
  funext x; simp [dq, div_eq_inv_mul]

/-- Difference quotients commute with weak derivatives. -/
theorem hasWDeriv_dq {v e : E} {h : ℝ} {u w : E → ℝ} (H : HasWDeriv Set.univ v u w) :
    HasWDeriv Set.univ v (dq e h u) (dq e h w) := by
  have hweak := H.restrictTo (U := (⊤ : Opens E)) (Set.subset_univ _)
  have htranslate : MapsTo (· + h • e) (⊤ : Opens E) (⊤ : Opens E) :=
    fun _ _ => Set.mem_univ _
  simpa only [dq_eq_mul, Pi.smul_def, Pi.sub_def, smul_eq_mul] using
    HasWDeriv.of_hasWeakLineDerivOn (((hweak.comp_add_right htranslate).sub hweak).const_smul h⁻¹)

theorem AESupp.dq {f : E → ℝ} (hf : AESupp f) (e : E) (h : ℝ) : AESupp (dq e h f) := by
  obtain ⟨R, hR⟩ := hf
  refine ⟨R + |h| * ‖e‖, ?_⟩
  have h2 : ∀ᵐ x ∂(volume : Measure E), R < ‖x + h • e‖ → f (x + h • e) = 0 :=
    (measurePreserving_add_right volume (h • e)).quasiMeasurePreserving.ae hR
  filter_upwards [hR, h2] with x h1 h3 hx
  have hn : ‖x‖ - |h| * ‖e‖ ≤ ‖x + h • e‖ := by
    have := norm_sub_norm_le x (-(h • e))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs] at this
    exact this
  have hx1 : R < ‖x‖ := by
    linarith only [hx, mul_nonneg (abs_nonneg h) (norm_nonneg e)]
  have hx2 : R < ‖x + h • e‖ := by linarith
  change (f (x + h • e) - f x) / h = 0
  rw [h3 hx2, h1 hx1]; simp

end CutoffRigidity.Riemann.Diff
