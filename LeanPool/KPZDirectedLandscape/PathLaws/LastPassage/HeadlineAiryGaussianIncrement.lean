/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryTopLongIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHActualAiryPathLimit

/-! # Headline airy gaussian increment -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- DOV `L:airy-tails`: the parabolically corrected top row of the supplied
padded melon limit has a Gaussian increment tail, by `dv_airy_top_increment_tail`. -/
theorem airy_actual_gaussian_increment_tail
    (L : ProbabilityMeasure LineEnsemble) (hL : Tendsto paddedLaw atTop (𝓝 L)) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ (t s m : ℝ), 0 < s → 0 < m →
      L.toMeasure.real {F | m * Real.sqrt s <
        |(F 0 t + t^2) - (F 0 (t+s) + (t+s)^2)|} ≤
        c * Real.exp (-a * m^2) := by
  -- Identify the certified padded limit with the supplied law.
  obtain ⟨P, hP, horder, hrect⟩ :=
    rescaledMelon_actual_ordered_padded_path_limit paddedLaw
      (fun _ => ProbabilityMeasure.toMeasure_map _)
  have heq : P = L := tendsto_nhds_unique hP hL
  subst P
  -- Apply the cited two-point estimate and separate the exponential prefactor.
  obtain ⟨C, a, _, ha, htail⟩ := dv_airy_top_increment_tail
  refine ⟨Real.exp C, a, Real.exp_pos C, ha, ?_⟩
  intro t s m hs hm
  have h := htail paddedLaw (fun _ => ProbabilityMeasure.toMeasure_map _)
    L hL horder hrect t s m hs hm
  simpa only [sub_eq_add_neg, Real.exp_add, neg_mul] using h

end PathLaws.DL
