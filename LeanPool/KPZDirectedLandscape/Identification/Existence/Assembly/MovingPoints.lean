/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.Readout
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.JointLaw
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridContinuumEvaluation
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLimitSlabIndependence

/-!
# Brownian last passage values at moving grid points

`blppLandscape_tendstoInDistribution` (DOV Theorem 11.1) reads the rescaled Brownian last passage
field at fixed points. Nica–Quastel–Remenik start their paths at time `0` from different rows, so in
DOV's coordinates the start and end points move with `n`. Their times are grid times `k / n`, and at
grid times DOV's readout (112) *is* the interpolated field
(`blppLandscapeReadout_eq_jointField_of_grid`). The almost sure uniform convergence of the
interpolated fields on compact rectangles then gives the comparison of distribution functions in
`CdfCompare.lean` (`le_measureReal_of_tendsto_readout`, `measureReal_le_of_tendsto_readout`).
-/

public section

open MeasureTheory ProbabilityTheory Filter PathLaws PathLaws.DL PathLaws.DL.Draft
open KPZIdentification.BLPPLandscape
open scoped Topology

namespace KPZIdentification.Existence.Assembly

local notation "I" => StrictTimeRectangleIndex
local notation "KP" i => brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)

private local instance (i : I) : CompactSpace (KP i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

private theorem readout_scale_congr {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (n₁ n₂ x y t s : ℝ) (h : n₁ = n₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hts : t < s)
    (hr₁ : -⌊s * n₁⌋ ≤ -⌊t * n₁⌋) (hr₂ : -⌊s * n₂⌋ ≤ -⌊t * n₂⌋)
    (ho₁ : t + 2 * x * n₁ ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n₁ ^ (-(1 : ℝ) / 3))
    (ho₂ : t + 2 * x * n₂ ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n₂ ^ (-(1 : ℝ) / 3)) (ω : Ω) :
    brownianPublicContinuumReadout W n₁ x y t s hn₁ hts hr₁ ho₁ ω =
      brownianPublicContinuumReadout W n₂ x y t s hn₂ hts hr₂ ho₂ ω := by
  subst n₂
  rfl

/-- At grid times the rectangle's continuum evaluation is the interpolated field itself. -/
private theorem sequenceEvaluation_eq_field_of_grid {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (k : ℕ)
    (z : brownianPhysicalRectangle R a b c d)
    (ht : (⌊brownianSequenceIndex R a b c d hR hab hbc hcd k * z.val 2⌋ : ℝ) /
      brownianSequenceIndex R a b c d hR hab hbc hcd k = z.val 2)
    (hs : (⌊brownianSequenceIndex R a b c d hR hab hbc hcd k * z.val 3⌋ : ℝ) /
      brownianSequenceIndex R a b c d hR hab hbc hcd k = z.val 3) (ω : Ω) :
    brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k z ω =
      brownianSequenceField R a b c d hR hab hbc hcd W k ω z := by
  rw [brownianSequenceContinuumEvaluation_eq]
  have hv : brownianSequenceShiftedVertex R a b c d hR hab hbc hcd k z =
      brownianSequenceInclusion R a b c d hR hab hbc hcd k z := by
    obtain ⟨h0, h1, h2, h3⟩ := brownianSequenceInclusion_coordinates R a b c d hR hab hbc hcd k z
    refine Prod.ext (Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Subtype.ext ?_))
      (Subtype.ext ?_)
    · rw [h0]
      simp only [brownianSequenceShiftedVertex, ht, sub_self, mul_zero, add_zero]
    · rw [h1]
      simp only [brownianSequenceShiftedVertex, hs, sub_self, mul_zero, add_zero]
    · rw [h2]
      exact ht
    · rw [h3]
      exact hs
  simp only [hv, ht, hs, sub_self, mul_zero, add_zero]
  rfl

/-- At a point with grid times, DOV's readout (112) is the interpolated field on any rectangle of
the cover containing the point, once the scale has passed that rectangle's threshold. -/
theorem blppLandscapeReadout_eq_jointField_of_grid {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) (i : I)
    (n : ℕ) (hn : brownianSequenceStart (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
      (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) ≤ n) (hn1 : 1 ≤ n)
    (z : DirectedLandscapeDomain) (hz : z.val ∈ KP i) {p q : ℤ}
    (ht : z.val 2 = (p : ℝ) / n) (hs : z.val 3 = (q : ℝ) / n) (ω : Ω) :
    blppLandscapeReadout W n z ω =
      brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n ω i ⟨z.val, hz⟩ := by
  set k := n - brownianSequenceStart (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
    (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i)
  have hk : brownianSequenceIndex (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
      (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) k = (n : ℝ) :=
    brownianJointIndex_eq R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ i n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hfl (u : ℝ) (m : ℤ) (hu : u = (m : ℝ) / n) : (⌊(n : ℝ) * u⌋ : ℝ) / n = u := by
    rw [hu, mul_div_cancel₀ _ hn0, Int.floor_intCast]
  have g := sequence_point_guards (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
    (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) k ⟨z.val, hz⟩
  rw [hk] at g
  have hguard : BlppGuard n z := ⟨by exact_mod_cast hn1, g.2.2.2.2⟩
  rw [blppLandscapeReadout_of_guard W n z hguard,
    brownianJointField_eq R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W i n hn ω,
    ← sequenceEvaluation_eq_field_of_grid W _ _ _ _ _ _ _ _ _ k ⟨z.val, hz⟩
      (by rw [hk]; exact hfl _ p ht) (by rw [hk]; exact hfl _ q hs) ω]
  unfold brownianSequenceContinuumEvaluation
  exact readout_scale_congr W _ _ _ _ _ _ hk.symm _ _ _ _ _ _ _ ω

end KPZIdentification.Existence.Assembly

end
