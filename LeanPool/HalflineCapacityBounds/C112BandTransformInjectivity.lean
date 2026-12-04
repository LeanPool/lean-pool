/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112BandTransform
import LeanPool.HalflineCapacityBounds.C112BandSquare
import Mathlib.Tactic.NormNum

/-! Injectivity and dense range for the actual transform in C112 Appendix B.1. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace C112

private theorem bandIntegrable {a b : ℝ} (g : BandL2 a b) : IntegrableOn g (Ioo a b) :=
  (Lp.memLp g).integrable (by norm_num)

/-- The actual adjoint in (B.3) has trivial kernel. -/
theorem bandTransform_adjoint_injective {a b : ℝ} (hab : a < b) :
    Function.Injective (bandTransform a b).adjoint := by
  change Function.Injective (bandTransform a b).adjoint.toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  change (bandTransform a b).adjoint g = 0 at hg
  have horig := bandTransform_adjoint_ae a b g
  have hzero := Lp.eq_zero_iff_ae_eq_zero.mp hg
  have hrelation : ∀ᵐ u : ℝ ∂BandMeasure a b,
      bandFourierIntegral g.fst ((u : ℂ) ^ 2) +
        (u : ℂ) * bandFourierIntegral g.snd ((u : ℂ) ^ 2) = 0 := by
    filter_upwards [horig, hzero] with u hu hz
    change _ = bandFourierIntegral g.fst ((u : ℂ) ^ 2) +
      (u : ℂ) * bandFourierIntegral g.snd ((u : ℂ) ^ 2) at hu
    exact hu.symm.trans hz
  obtain ⟨hfst, hsnd⟩ := bandFourierIntegral_pair_ae_zero hab
    (bandIntegrable g.fst) (bandIntegrable g.snd) hrelation
  apply (WithLp.equiv 2 (BandTimeL2 × BandTimeL2)).injective
  exact Prod.ext (Lp.eq_zero_iff_ae_eq_zero.mpr hfst) (Lp.eq_zero_iff_ae_eq_zero.mpr hsnd)

/-- The range of the actual transform in (B.1) is dense in both time channels together. -/
theorem bandTransform_denseRange {a b : ℝ} (hab : a < b) :
    DenseRange (bandTransform a b) := by
  have horth : (bandTransform a b).rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, LinearMap.ker_eq_bot]
    exact bandTransform_adjoint_injective hab
  have hclosure : (bandTransform a b).range.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr horth
  change Dense ((bandTransform a b).range : Set BandTimePair)
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hclosure, Submodule.top_coe]

/-- The first component of the actual transform is injective on the positive-momentum band. -/
theorem bandTransform_fst_injective {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Function.Injective (fun f ↦ (bandTransform a b f).fst) := by
  let U := (WithLp.fstL 2 ℂ BandTimeL2 BandTimeL2).comp (bandTransform a b)
  change Function.Injective U.toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  change (bandTransform a b f).fst = 0 at hf
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply bandFirstComponent_ae_zero ha hab (bandIntegrable f)
  filter_upwards [bandTransform_fst_ae a b f, Lp.eq_zero_iff_ae_eq_zero.mp hf]
    with t ht hz
  exact ht.symm.trans hz

/-- Injectivity of the actual two-component transform in (B.1). -/
theorem bandTransform_injective {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Function.Injective (bandTransform a b) :=
  fun _ _ h ↦ bandTransform_fst_injective ha hab (congrArg WithLp.fst h)

/-- The band backflow compression has trivial kernel, as asserted in Proposition 1. -/
theorem bandBackflow_injective {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Function.Injective (bandBackflow a b) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hscalar : (-(2 * (Real.pi : ℂ))⁻¹ : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) hπ))
  have hJ : Function.Involutive bandExchange := by
    intro g
    apply (WithLp.equiv 2 (BandTimeL2 × BandTimeL2)).injective
    exact Prod.ext
      (show (bandExchange (bandExchange g)).fst = g.fst by simp)
      (show (bandExchange (bandExchange g)).snd = g.snd by simp)
  intro f g hfg
  apply bandTransform_injective ha hab
  apply hJ.injective
  apply bandTransform_adjoint_injective hab
  apply smul_right_injective (BandL2 a b) hscalar
  exact hfg

end C112

end
