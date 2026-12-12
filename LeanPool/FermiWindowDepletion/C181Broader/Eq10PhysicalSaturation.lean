/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10PhysicalHardPressure

/-! At fields u≥C the difference between hard and soft **actual spectral**
actions is ≤β/R after the manuscript normalization. In particular, no finite
pressure or hard-hole limit is silently identified by this estimate alone. -/
public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology
namespace C181Broader

private theorem chargediff {z x e : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ e)
    (x0 : 0 ≤ x) (ep : 0 < e) (eg : e ≤ 1 - x) :
    0 ≤ -Real.log (1-x) - -Real.log (1-x + z * x) ∧
      -Real.log (1-x) - -Real.log (1-x + z * x) ≤ x := by
  have D := ep.trans_le eg
  have nx := mul_nonneg hz x0
  have Q := add_pos_of_pos_of_nonneg D nx
  have eq : -Real.log (1-x) - -Real.log (1-x + z * x) = Real.log (1 + z * x / (1-x)) := by
    rw [show 1 + z * x / (1-x) = (1-x + z * x) / (1-x) by rw [add_div, div_self D.ne'],
      Real.log_div Q.ne'
      D.ne']
    ring
  rw [eq]
  have nn := div_nonneg nx D.le
  refine ⟨Real.log_nonneg (le_add_of_nonneg_right nn), ?_⟩
  have q : z * x / (1-x) ≤ x := by
    rw [div_le_iff₀ D, mul_comm x]
    exact mul_le_mul_of_nonneg_right (hz1.trans eg) x0
  linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + z * x / (1-x) by linarith only [nn]), q]

/-- For each true bounded window one common modal decomposition controls every
field in the saturated range. The error is normalized by the actual R^(d+1). -/
theorem eq10Synthesis_saturation_real {d : ℕ} (hd : 0 < d)
    {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    {F A : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet (R • A))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (R • A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L) :
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict (R • A))
    let beta := volume.real A * volume.real F / (2 * Real.pi)^d
    ∃ (I : Type) (b : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (eq10CycleBand F)))) (x : I → ℝ),
      (∀ i, (G.adjoint ∘L G) (b i) = (x i : ℂ) • b i) ∧
      (∀ i, 0 ≤ x i ∧ Real.exp (-(eq10EscapeRate M L) * R) ≤ 1-x i) ∧ Summable x ∧
      Summable (fun i => -Real.log (1-x i)) ∧
      ∀ u : ℝ, eq10EscapeRate M L ≤ u →
        let soft := fun i => -Real.log (1-x i + Real.exp (-u * R) * x i)
        Summable soft ∧ (0 ≤ ((∑' i, -Real.log (1-x i))-(∑' i, soft i)) / R^(d + 1)) ∧
        ((∑' i, -Real.log (1-x i))-(∑' i, soft i)) / R^(d + 1) ≤ beta / R := by
  classical
  obtain ⟨I, b, x, he, hx, hs, tr, hh, _, _⟩ := eq10Synthesis_dilated_spectrum_hard hd hM hL hR
    hF hH hP hA
  refine ⟨I, b, x, he, hx, hs, hh, ?_⟩
  intro u hu
  let z := Real.exp (-u * R)
  let D (i : I) := -Real.log (1-x i) - -Real.log (1-x i + z * x i)
  have R0 : 0 < R := zero_lt_one.trans_le hR
  have ze : z ≤ Real.exp (-(eq10EscapeRate M L) * R) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hu) R0.le)
  have bound (i : I) : 0 ≤ D i ∧ D i ≤ x i :=
     chargediff (Real.exp_pos _).le ze (hx i).1 (Real.exp_pos _) (hx i).2
  have ds : Summable D := hs.of_norm_bounded (fun i => by
    rw [Real.norm_of_nonneg (bound i).1]; exact (bound i).2)
  have soft : Summable (fun i => -Real.log (1-x i + z * x i)) :=
    (hh.sub ds).congr (fun i => sub_sub_cancel _ _)
  have s : (∑' i, D i) = (∑' i, -Real.log (1-x i)) - (∑' i, -Real.log (1-x i + z * x i)) :=
    hh.tsum_sub soft
  have upper := (ds.tsum_le_tsum (fun i => (bound i).2) hs).trans tr
  refine ⟨soft, ?_, ?_⟩
  · rw [← s]; exact div_nonneg (tsum_nonneg fun i => (bound i).1) (pow_nonneg R0.le _)
  · rw [← s, div_le_div_iff₀ (pow_pos R0 _) R0, pow_succ]
    exact (mul_le_mul_of_nonneg_right upper R0.le).trans_eq (mul_assoc _ _ _)

end C181Broader
