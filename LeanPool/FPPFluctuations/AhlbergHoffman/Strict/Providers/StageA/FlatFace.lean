/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.FlatFace
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.Convex.Extreme
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Infra.Convex.ContactSegment
import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Convex.Smooth

/-!
# A maximal flat face from failure of strict convexity

A supporting functional at the failed strict convex combination exposes a nontrivial compact
segment. Its endpoints are extreme points of the whole unit ball. No regularity of the norm or its
boundary is assumed.
-/

public section

open Set

namespace AhlbergHoffman.Strict.Providers.StageA

/-- Failure of strict convexity yields a maximal contact segment (`FlatFace`), whose endpoints
are extreme points of the norm ball. -/
theorem exists_flatFace_of_not_strictConvex (μ : PlaneNorm)
    (hsc : ¬ StrictConvex ℝ {x : Plane | μ.val x ≤ 1}) :
    ∃ f : FlatFace μ,
      f.a ∈ ({x : Plane | μ.val x ≤ 1}).extremePoints ℝ ∧
      f.b ∈ ({x : Plane | μ.val x ≤ 1}).extremePoints ℝ := by
  classical
  have hcv : Convex ℝ {x : Plane | μ.val x ≤ 1} := by
    simpa only [sep_univ] using μ.val.convexOn.convex_le (1 : ℝ)
  unfold StrictConvex Set.Pairwise at hsc
  push Not at hsc
  obtain ⟨x, hx, y, hy, hxy, α, β, hα, hβ, hαβ, hz⟩ := hsc
  let z := α • x + β • y
  have hzin : μ.val z ≤ 1 := hcv hx hy hα.le hβ.le hαβ
  have hznorm : μ.val z = 1 := by
    refine le_antisymm hzin (le_of_not_gt ?_)
    intro hlt
    apply hz
    have hopen : IsOpen {w : Plane | μ.val w < 1} :=
      isOpen_lt (AhlbergHoffman.Convex.continuous_seminorm μ.val) continuous_const
    have hsubset : {w : Plane | μ.val w < 1} ⊆ {w : Plane | μ.val w ≤ 1} :=
      fun w hw => (show μ.val w ≤ 1 from le_of_lt (show μ.val w < 1 from hw))
    exact interior_maximal hsubset hopen hlt
  have hz₀ : z ≠ 0 := by
    intro heq
    simp only [heq, map_zero, zero_ne_one] at hznorm
  obtain ⟨h, hh⟩ := AhlbergHoffman.Convex.exists_isSupportAt μ.property hz₀
  have hdom := hh.le μ.property
  have hhz : h z = 1 := hh.2.trans hznorm
  have hcomb : α * h x + β * h y = 1 := by
    simpa only [z, map_add, map_smul, smul_eq_mul] using hhz
  have hboundx : h x ≤ 1 := (hdom x).trans hx
  have hboundy : h y ≤ 1 := (hdom y).trans hy
  have hhx : h x = 1 := by
    nlinarith only [hboundx, hboundy, hα, hβ, hαβ, hcomb]
  have hhy : h y = 1 := by
    nlinarith only [hboundx, hboundy, hα, hβ, hαβ, hcomb]
  let K : Set Plane := {w | μ.val w ≤ 1 ∧ h w = 1}
  have hK : IsCompact K :=
    (AhlbergHoffman.Convex.isCompact_unitBall μ.property).inter_right
      (isClosed_eq h.continuous continuous_const)
  have hKcv : Convex ℝ K := by
    intro u hu v hv r s hr hs hrs
    refine ⟨hcv hu.1 hv.1 hr hs hrs, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul, hu.2, hv.2, mul_one, hrs]
  have hKnt : K.Nontrivial := ⟨x, ⟨hx, hhx⟩, y, ⟨hy, hhy⟩, hxy⟩
  have hh₀ : h ≠ 0 := by
    intro heq
    simp only [heq, zero_apply, zero_ne_one] at hhz
  obtain ⟨a, ha, b, hb, hab, hseg⟩ :=
    AhlbergHoffman.Strict.Convex.exists_eq_segment_of_subset_level
      hK hKcv hKnt h hh₀ 1 (fun _ hw => hw.2)
  have hext : IsExtreme ℝ {w : Plane | μ.val w ≤ 1} K := by
    refine ⟨fun _ hw => hw.1, ?_⟩
    rintro u hu v hv w hw ⟨r, s, hr, hs, hrs, heq⟩
    have heqh := congrArg h heq
    simp only [map_add, map_smul, smul_eq_mul, hw.2] at heqh
    refine ⟨hu, ?_⟩
    have hboundu : h u ≤ 1 := (hdom u).trans hu
    have hboundv : h v ≤ 1 := (hdom v).trans hv
    nlinarith only [hboundu, hboundv, hr, hs, hrs, heqh]
  have hna : μ.val a = 1 := le_antisymm ha.1.1 (ha.1.2 ▸ hdom a)
  have hnb : μ.val b = 1 := le_antisymm hb.1.1 (hb.1.2 ▸ hdom b)
  exact ⟨⟨h, a, b, hab, hna, hnb, hdom, hseg⟩,
    hext.extremePoints_subset_extremePoints ha, hext.extremePoints_subset_extremePoints hb⟩

/-- The flat face used in the reduction of strict convexity to the contraction property. -/
theorem nonempty_flatFace_of_not_strictConvex (μ : PlaneNorm)
    (hsc : ¬ StrictConvex ℝ {x : Plane | μ.val x ≤ 1}) : Nonempty (FlatFace μ) := by
  obtain ⟨f, _⟩ := exists_flatFace_of_not_strictConvex μ hsc
  exact ⟨f⟩

end AhlbergHoffman.Strict.Providers.StageA
