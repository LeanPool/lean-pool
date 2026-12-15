/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp

/-! # Normalization of positive curves -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.SeparatrixGap

/-- A curve with a positive derivative along a unit ray has that normalized limit
along any positive scalar path tending to zero.
Source: the first-order chart expansion in PROOF_ROUTE Section 2 item 4, expanding
the local separatrix argument in source §2.4 lines 265–267.
DAG: G11D_NormalizedPositiveCurve.

Proof: the difference quotients converge to k times ray. Normalize them using
continuity of the norm and inversion away from zero. Since the path is eventually
positive, normalization cancels its positive inverse scalar. The limiting normalized
vector is ray because k>0 and ray has norm one. -/
theorem normalizedPositiveCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {l : Filter ι} {F : ℝ → E} {a ray : E} {k : ℝ}
    (hF : HasDerivAt F (k • ray) 0) (hF0 : F 0 = a)
    (hk : 0 < k) (hray : ‖ray‖ = 1)
    {v : ι → ℝ} (hv : Tendsto v l (𝓝 0)) (hpos : ∀ᶠ t in l, 0 < v t) :
    Tendsto (fun t ↦ ‖F (v t) - a‖⁻¹ • (F (v t) - a)) l (𝓝 ray) := by
  have hvpunct : Tendsto v l (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv, hpos.mono (fun _ ht ↦ ne_of_gt ht)⟩
  have hslope : Tendsto (fun t ↦ (v t)⁻¹ • (F (v t) - a)) l (𝓝 (k • ray)) := by
    simpa only [Function.comp_def, slope_def_module, sub_zero, hF0] using
      hF.tendsto_slope.comp hvpunct
  have hnorm : ‖k • ray‖ = k := by rw [norm_smul_of_nonneg hk.le, hray, mul_one]
  have hn := (hslope.norm.inv₀ (by rw [hnorm]; exact ne_of_gt hk)).smul hslope
  have hlim : ‖k • ray‖⁻¹ • (k • ray) = ray := by
    rw [hnorm, smul_smul, inv_mul_cancel₀ (ne_of_gt hk), one_smul]
  rw [hlim] at hn
  apply hn.congr'
  filter_upwards [hpos] with t ht
  rw [norm_smul_of_nonneg (inv_pos.mpr ht).le, mul_inv_rev, smul_smul]
  congr 1
  field_simp

end Hilbert16.SeparatrixGap
