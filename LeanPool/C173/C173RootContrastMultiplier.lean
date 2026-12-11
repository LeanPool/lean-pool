/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call26MultiplierCandidate
public import LeanPool.C173.C173Call26RootAlgebra

/-! # A bounded multiplier for real square-root likelihood contrasts -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace C173

noncomputable section

/-- A clipped reciprocal of the sum of two real square roots. -/
def rootContrastMultiplier (a b : ℝ) : ℝ := (max (Real.sqrt a + Real.sqrt b) (1/2))⁻¹

/-- The clipped reciprocal is continuous, including at zero input. -/
theorem continuous_rootContrastMultiplier :
    Continuous (fun z : ℝ × ℝ ↦ rootContrastMultiplier z.1 z.2) := by
  unfold rootContrastMultiplier
  exact (((Real.continuous_sqrt.comp continuous_fst).add
    (Real.continuous_sqrt.comp continuous_snd)).max continuous_const).inv₀
    (fun _ ↦ ((show (0:ℝ) < 1/2 by norm_num).trans_le (le_max_right _ _)).ne')

/-- Both the multiplier and its distance from one half are bounded by two. -/
theorem rootContrastMultiplier_bounds (a b : ℝ) :
    0 ≤ rootContrastMultiplier a b ∧ rootContrastMultiplier a b ≤ 2 ∧
      |rootContrastMultiplier a b - 1/2| ≤ 2 := by
  have h : (0:ℝ) < 1/2 := by norm_num
  have hM : 0 ≤ rootContrastMultiplier a b := inv_nonneg.mpr (h.le.trans (le_max_right _ _))
  have hB : rootContrastMultiplier a b ≤ 2 := by
    dsimp [rootContrastMultiplier]
    calc
      _ ≤ (1/2 : ℝ)⁻¹ := inv_le_inv₀ (h.trans_le (le_max_right _ _)) h |>.2 (le_max_right _ _)
      _ = _ := by norm_num
  exact ⟨hM, hB, abs_le.2 ⟨by linarith, by linarith⟩⟩

variable {Ω I : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {l : Filter I} {f g : I → Ω → ℝ}

/-- Two densities converging in measure to one give a clipped root
multiplier converging in measure to one half. -/
theorem rootContrastMultiplier_tendstoInMeasure
    (hf : TendstoInMeasure Q f l (fun _ ↦ 1)) (hg : TendstoInMeasure Q g l (fun _ ↦ 1)) :
    TendstoInMeasure Q (fun i w ↦ rootContrastMultiplier (f i w) (g i w)) l (fun _ ↦ 1/2) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have hc : ContinuousAt (fun z : ℝ × ℝ ↦ rootContrastMultiplier z.1 z.2) (1, 1) :=
    continuous_rootContrastMultiplier.continuousAt
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hc ε hε
  have h₁ : rootContrastMultiplier 1 1 = 1/2 := by norm_num [rootContrastMultiplier]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using (hf δ hδ).add (hg δ hδ)) (fun _ ↦ bot_le) (fun i ↦ ?_)
  refine (measure_mono (t := {w | δ ≤ dist (f i w) 1} ∪ {w | δ ≤ dist (g i w) 1}) ?_).trans
    (measure_union_le _ _)
  intro w hw
  by_contra hbad
  have hnear : dist (f i w, g i w) (1, 1) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [mem_union, mem_ofPred_eq, not_or] at hbad
    exact ⟨lt_of_not_ge hbad.1, lt_of_not_ge hbad.2⟩
  have hh := hcont hnear
  rw [h₁] at hh
  exact hh.not_ge hw

end
end C173
