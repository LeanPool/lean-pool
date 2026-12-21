/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SpeedCost
public import LeanPool.LiYau.SpeedInverse

/-! # Quantitative transfer of Li–Yau for two forms related by a change of speed -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
variable {S : Set ℝ}

namespace Kernel
variable (K : h.Kernel p)
variable {Y G : Type*} [MetricSpace Y] [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {E : FormData ν G} (j : E.IsDirichlet)
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
  [ν.Regular] [SigmaFinite ν] (e : j.EnergyDominant)
  (i : j.Intrinsic e) [CompleteSpace Y] [ν.IsOpenPosMeasure]
  {q : ℝ → Y → Y → ℝ} (J : j.Kernel q)
  (T : SpeedChange (K.intrinsicHeat h d m) (J.intrinsicHeat j e i))
  (harm : ∀ U f, E.WeakPoisson U f (fun _ => 0) ↔
    D.WeakPoisson (T.e ⁻¹' U) (f ∘ T.e) (fun _ => 0))


theorem speed_one (k A δ : ℝ) : 1 ≤ SpeedChange.cost k (inputCost A δ) := le_max_left _ _

/-- The inverse-time Li–Yau coefficient obtained after changing the speed measure. -/
def speedA (k A δ : ℝ) := outputA (speed_one k A δ)
/-- The time derivative coefficient obtained after changing the speed measure. -/
def speedDelta (k A δ : ℝ) := outputDelta (speed_one k A δ)

include harm

theorem speed_LY (ha : 0 < A) (hd : 0 < δ) (hr : 0 < R)
    (L : h.HasLY d p A (A / R ^ 2) δ) :
    j.HasLY e q (speedA (T.b/T.a) A δ) (speedA (T.b/T.a) A δ / (T.a*R)^2)
      (speedDelta (T.b/T.a) A δ) := by
  let : ProperSpace X := h.intrinsic_proper d m
  let : ProperSpace Y := j.intrinsic_proper e i
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : GeodesicSpace Y := j.intrinsic_geodesic e i
  apply J.LY_of_speed j e i (mul_pos T.ha hr) (speed_one _ _ _)
  exact T.transfer (P := fun U f => D.WeakPoisson U f (fun _ => 0))
    (Q := fun U f => E.WeakPoisson U f (fun _ => 0))
    (fun _ _ _ l g V o n k s => g V o n k (s.trans l))
    (fun U f => (harm U f).mp) hr input_one (K.speed_of_LY h d m ha hd hr L)

theorem speed_global (ha : 0 < A) (hd : 0 < δ) (L : h.HasLY d p A 0 δ) :
    j.HasLY e q (speedA (T.b/T.a) A δ) 0 (speedDelta (T.b/T.a) A δ) := by
  apply (J.LY_all_scales j e i (output_pos (speed_one _ _ _))).mp
  intro r hr
  have z := speed_LY h d m K j e i J T harm ha hd (div_pos hr T.ha)
    ((K.LY_all_scales h d m ha).mpr L _ (div_pos hr T.ha))
  rwa [mul_div_cancel₀ _ T.ha.ne'] at z


theorem speed_iff :
    (∃ A δ, 0 < A ∧ 1 ≤ δ ∧ h.HasLY d p A 0 δ) ↔
      ∃ A δ, 0 < A ∧ 1 ≤ δ ∧ j.HasLY e q A 0 δ := by
  constructor
  · rintro ⟨B,r,b,l,u⟩
    exact ⟨_,_,output_pos (speed_one (T.b/T.a) B r),output_ge (speed_one (T.b/T.a) B r),
      speed_global h d m K j e i J T harm b (zero_lt_one.trans_le l) u⟩
  rintro ⟨B,r,b,l,u⟩
  let : ProperSpace X := h.intrinsic_proper d m
  let : ProperSpace Y := j.intrinsic_proper e i
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : GeodesicSpace Y := j.intrinsic_geodesic e i
  let S := T.inverse (h.localGamma_measurable d)
  have a (U : Set X) (f : X → ℝ) :
      D.WeakPoisson U f (fun _ => 0) ↔
        E.WeakPoisson (S.e ⁻¹' U) (f ∘ S.e) (fun _ => 0) := by
    change _ ↔ E.WeakPoisson (T.e.symm ⁻¹' U) (f ∘ T.e.symm) _
    rw [harm,show T.e ⁻¹' (T.e.symm ⁻¹' U) = U by ext; simp,
      show (f ∘ T.e.symm) ∘ T.e = f by ext; simp]
  exact ⟨_,_,output_pos (speed_one (S.b/S.a) B r),output_ge (speed_one (S.b/S.a) B r),
    speed_global j e i J h d m K S a b (zero_lt_one.trans_le l) u⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
