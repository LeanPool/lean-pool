/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianConcreteLowerTailInputs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianConcreteLongExit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianConcreteShortExit
import Mathlib.Tactic

/-! The moderate lower tail of the actual finite Brownian bulk, obtained from
the common-input rectangle decomposition in Brownian tail route, Step 4. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The finite Brownian bulk has a three-halves lower-tail bound through the
moderate cutoff (`eq:BDPstatcoupling`; Brownian tail route, Step 4). -/
theorem brownian_bulk_moderate_lower_tail (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (m : ℝ) (hm : 0 ≤ m)
    (hsmall : Real.sqrt m * (n.val : ℝ) ^ ((2 : ℝ) / 3) ≤ (n.val : ℝ) / 4) :
    let N := (n.val : ℝ)
    let T := (n.val : ℝ≥0)
    let ν := rectangleBrownianInputLaw n P
    let L := fun g => lastPassage
      (rateOneVerticalProfiles n g ⟨n.val - 1, by omega⟩) (horizontalInterval T T.val_nonneg)
    ν.real {g | L g ≤ 2 * N - m * N ^ ((1 : ℝ) / 3)} ≤
      8 * Real.exp (-(m ^ ((3 : ℝ) / 2) / (128 * 32^3))) := by
  classical
  intro N T ν L
  have : IsProbabilityMeasure ν := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  -- At zero displacement the probability bound suffices.
  by_cases hm0 : m = 0
  · subst m
    calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ _ := by norm_num
  have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
  let p₀ := Real.sqrt m * N ^ ((2 : ℝ) / 3)
  let p := Real.toNNReal p₀
  let x := m * N ^ ((1 : ℝ) / 3)
  let «λ» := (1 / 32 : ℝ) * (p₀ / N)
  let a := 1 + 2 * «λ»
  let b := 1 + «λ»
  have hb : 0 < b := by dsimp [b, «λ», p₀, N]; positivity
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hpT : p ≤ T := Real.toNNReal_le_iff_le_coe.mpr (by
    change p₀ ≤ N
    change p₀ ≤ N / 4 at hsmall
    linarith only [hsmall, hN])
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let E := Measure.pi (fun _ : Fin n.val => expMeasure 1)
  let μ₁ := E.prod ν
  have : IsProbabilityMeasure E := by dsimp [E]; infer_instance
  have : IsProbabilityMeasure μ₁ := by dsimp [μ₁]; infer_instance
  let F := coupledRectangleValue n a b hb T
  let H := fun eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)) =>
    rectangleHorizontalValue n a T eg.2
  let V := rectangleVerticalValue n b hb T
  let E₁ := {eg | F eg ≤ 2 * N - x / 2}
  let E₂ := {eg | H eg ≤ V eg}
  let E₃ := {eg | F eg = rectangleHorizontalLateValue n a p T hpT eg.2}
  let E₄ := {eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)) |
    x / 2 < Hshort n a p T eg.2 - L eg.2}
  -- On each common input choose a full horizontal maximizing tuple only
  -- after excluding the threshold and the vertical winner (including ties).
  have pointwise_reduction (eg) (hL : L eg.2 ≤ 2 * N - x) :
      eg ∈ E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)) := by
    by_cases h₁ : F eg ≤ 2 * N - x / 2
    · exact Or.inl h₁
    right
    by_cases h₂ : H eg ≤ V eg
    · exact Or.inl h₂
    right
    have hFH : F eg = H eg := by
      exact (coupledRectangleValue_eq_max n a b hb T eg).trans
        (max_eq_left (le_of_lt (lt_of_not_ge h₂)))
    obtain ⟨γ, hγ, _⟩ := lastPassage_attained_ordinary
      (rateOneHorizontalProfiles n (rectangleDriftInputs n a eg.2))
      (horizontalInterval T T.val_nonneg)
    have hγF : pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n a eg.2))
        (horizontalInterval T T.val_nonneg) γ = F eg := hγ.trans hFH.symm
    -- A cutoff tie belongs to the late event; no uniqueness is required.
    by_cases hlate : (p : ℝ) ≤ γ.val 0
    · exact Or.inl ((coupledRectangleValue_eq_late_iff n a b hb p T hpT eg).mpr
        ⟨γ, hlate, hγF⟩)
    -- Otherwise the same tuple belongs to the short restricted supremum.
    have hshort : γ.val ⟨0, n.pos⟩ ≤ (p : ℝ) := by
      have hzero : (⟨0, n.pos⟩ : Fin n.val) = 0 := Fin.ext rfl
      rw [hzero]
      exact (lt_of_not_ge hlate).le
    have hbound : F eg ≤ Hshort n a p T eg.2 := by
      rw [← hγF]
      exact le_csSup (shortExit_range_bddAbove n a p T eg.2)
        (Set.mem_range_self (⟨γ, hshort⟩ : shortExitTuples n p T))
    exact Or.inr (by
      change x / 2 < Hshort n a p T eg.2 - L eg.2
      have hstrict := lt_of_not_ge h₁
      linarith only [hstrict, hbound, hL])
  -- All four estimates use the identical rates, cutoff, and common input law.
  have h₁ := brownian_concrete_lower_tail_threshold n P hB hind m hmpos hsmall
  change μ₁.real E₁ ≤ Real.exp (-(m ^ ((3 : ℝ) / 2) / 64)) at h₁
  have h₂ := brownian_concrete_lower_tail_vertical_winner n P hB hind m hmpos hsmall
  change μ₁.real E₂ ≤ Real.exp (-(m ^ ((3 : ℝ) / 2) / (128 * 32^3))) at h₂
  have h₃ := brownian_concrete_long_exit_probability n P hB hind m hmpos hsmall
  change μ₁.real E₃ ≤ Real.exp (-m ^ ((3 : ℝ) / 2) / 512) at h₃
  have h₄ := brownian_concrete_short_exit_probability n P hB hind m hmpos hsmall
  dsimp only at h₄
  simp only [shortExitBulkValue_zero] at h₄
  change μ₁.real E₄ ≤ Real.exp (-(m ^ ((3 : ℝ) / 2) / (128 * 32^3))) +
    4 * Real.exp (-(m ^ ((3 : ℝ) / 2) / 64)) at h₄
  have hunion : μ₁.real {eg | L eg.2 ≤ 2 * N - x} ≤
      μ₁.real E₁ + (μ₁.real E₂ + (μ₁.real E₃ + μ₁.real E₄)) := by
    calc
      _ ≤ μ₁.real (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) :=
        measureReal_mono (fun eg heg => pointwise_reduction eg heg)
      _ ≤ _ := (measureReal_union_le _ _).trans
        (add_le_add le_rfl ((measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_union_le _ _))))
  -- Each exponential is bounded by the slowest common cubic rate.
  let y := m ^ ((3 : ℝ) / 2)
  let K : ℝ := 128 * 32^3
  have hy : 0 ≤ y := Real.rpow_nonneg hm _
  have h64 : Real.exp (-(y / 64)) ≤ Real.exp (-(y / K)) := by
    apply Real.exp_le_exp.mpr
    dsimp [K]
    linarith only [hy]
  have h512 : Real.exp (-y / 512) ≤ Real.exp (-(y / K)) := by
    apply Real.exp_le_exp.mpr
    dsimp [K]
    linarith only [hy]
  have hprob : μ₁.real {eg | L eg.2 ≤ 2 * N - x} ≤ 8 * Real.exp (-(y / K)) := by
    change μ₁.real E₁ ≤ Real.exp (-(y / 64)) at h₁
    change μ₁.real E₂ ≤ Real.exp (-(y / K)) at h₂
    change μ₁.real E₃ ≤ Real.exp (-y / 512) at h₃
    change μ₁.real E₄ ≤ Real.exp (-(y / K)) + 4 * Real.exp (-(y / 64)) at h₄
    linarith only [hunion, h₁, h₂, h₃, h₄, h64, h512]
  -- Continuous extraction makes the literal bulk event measurable, so the
  -- second projection returns exactly the original Brownian probability.
  have hL : Measurable L := by
    have hc : Continuous (fun g => rateOneVerticalProfiles n g
        ⟨n.val - 1, by omega⟩) := by
      apply continuous_pi
      intro j
      exact (ContinuousMap.continuous_precomp
        ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply _)
    exact (measurable_lastPassage_profiles _).comp hc.measurable
  have hs : MeasurableSet {g | L g ≤ 2 * N - x} :=
    measurableSet_le hL measurable_const
  have hmap : μ₁.real {eg | L eg.2 ≤ 2 * N - x} = ν.real {g | L g ≤ 2 * N - x} := by
    unfold Measure.real
    rw [← (measurePreserving_snd (μ := E) (ν := ν)).map_eq,
      Measure.map_apply measurable_snd hs]
    rfl
  rw [← hmap]
  exact hprob

end PathLaws.DL
