/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalHardRateBothVariables
public import LeanPool.FermiWindowDepletion.C181Broader.CanonicalHardHomothety
import Mathlib.Topology.Algebra.ConstMulAction

/-! # Physical Hard Rate Translations And Dilations -/

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace C181Broader

/-- Simultaneous independent translations leave the same pre-probabilistic
hard rate unchanged, and either physical body scales with degree d+1.
These are not a claim of covariance for arbitrary invertible linear maps. -/
theorem physicalHardRate_translate_and_dilate {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F) (ca : Convex ℝ A) (cf :
      Convex ℝ F)
    (ai : (interior A).Nonempty) (fi : (interior F).Nonempty) (u v : PhysicalSpace d) {b : ℝ} (bp
      : 0 < b) :
    physicalHardRate (physicalTranslate u A) (physicalTranslate v F) = physicalHardRate A F ∧
      physicalHardRate A (b • F)=b^(d + 1) * physicalHardRate A F ∧
      physicalHardRate (b • A) F=b^(d + 1) * physicalHardRate A F := by
  have rate := (physicalHardRate_exists_pos hd A F ha hf ca cf ai fi).2
  have translate := (canonical_rate_translate u v A F (physicalHardRate A F)).2 rate
  obtain ⟨J, _, one, scaled⟩ := canonical_hard_positive_dilation hd A F ha hf ca cf ai fi bp
  obtain ⟨L, _, two, dilated⟩ := canonical_hard_positive_dilation hd F A hf ha cf ca fi ai bp
  have base : physicalHardRate A F=J := one.limUnder_eq
  have dual : physicalHardRate F A=L := two.limUnder_eq
  have inside : (interior (b • A)).Nonempty := by
    rw [interior_smul₀ bp.ne']
    exact ai.image _
  have ex := physicalHardRate_symmetric hd (b • A) F (ha.smul _) hf (ca.smul _) cf inside fi
  have back := physicalHardRate_symmetric hd A F ha hf ca cf ai fi
  refine ⟨translate.limUnder_eq, ?_, ?_⟩
  · rw [base];exact scaled.limUnder_eq
  · rw [ex, back, dual];exact dilated.limUnder_eq

end C181Broader
