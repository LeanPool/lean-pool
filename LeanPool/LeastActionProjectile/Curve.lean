/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LeastActionProjectile.CharacteristicFunction
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curves between two points and the lower bound for their action

A curve is a pair of continuous functions on `[0, 1]` with a derivative on the right inside, so that
corners are allowed. A curve inside the bounding parabola has at least the action of the lower
parabola (`Curve.lowerAction_le_action`); a curve that reaches it has at least the action of the
broken line (`Curve.brokenAction_le_action_of_mem`).
-/

@[expose] public section

open Real Set

namespace LeastActionProjectile

/-- A curve from `F = (0, f)` to `H = (2g, h)` in the half-plane `x ≥ 0`, with its derivative
`(y', x')` on the right: the curve may have corners. The weight `√x ds/dt` is integrable. -/
structure Curve (f h g : ℝ) where
  /-- The horizontal distance from `F`. -/
  y : ℝ → ℝ
  /-- The depth. -/
  x : ℝ → ℝ
  /-- The derivative of `y`. -/
  y' : ℝ → ℝ
  /-- The derivative of `x`. -/
  x' : ℝ → ℝ
  cont_y : ContinuousOn y (Icc 0 1)
  cont_x : ContinuousOn x (Icc 0 1)
  deriv_y : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Ioi t) t
  deriv_x : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt x (x' t) (Ioi t) t
  integrable : MeasureTheory.IntegrableOn (fun t ↦ √(x t) * √(y' t ^ 2 + x' t ^ 2)) (Icc 0 1)
  depth : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t
  start_y : y 0 = 0
  start_x : x 0 = f
  end_y : y 1 = 2 * g
  end_x : x 1 = h

namespace Curve

variable {f h g : ℝ} (γ : Curve f h g)

/-- The action of a part of the curve. -/
noncomputable def partialAction (a b : ℝ) : ℝ :=
  ∫ t in a..b, √(γ.x t) * √(γ.y' t ^ 2 + γ.x' t ^ 2)

/-- The action `∫ √x ds` of the curve: the Jacobi–Maupertuis action, up to a constant factor, of a
projectile that would be at rest at the depth `0`. -/
noncomputable def action : ℝ := γ.partialAction 0 1

theorem integrableOn {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    MeasureTheory.IntegrableOn (fun t ↦ √(γ.x t) * √(γ.y' t ^ 2 + γ.x' t ^ 2)) (Icc a b) :=
  γ.integrable.mono_set (Icc_subset_Icc ha hb)

theorem partialAction_nonneg {a b : ℝ} (hab : a ≤ b) : 0 ≤ γ.partialAction a b :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity

theorem partialAction_add_partialAction {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1) :
    γ.partialAction a b + γ.partialAction b c = γ.partialAction a c :=
  intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (γ.integrableOn ha (hbc.trans hc)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hbc).2 (γ.integrableOn (ha.trans hab) hc))

theorem continuousOn_lowerAction {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ContinuousOn (fun s ↦ lowerAction f (γ.y s) (γ.x s)) (Icc a b) := by
  have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  exact continuousOn_lowerAction_comp (γ.cont_y.mono hs) (γ.cont_x.mono hs)

theorem lowerAction_sub_le (hf : 0 < f) {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (hT1 : T ≤ 1)
    (hD : ∀ t ∈ Ioo a T, γ.y t ^ 2 < 4 * f * γ.x t)
    (hF : ∀ t ∈ Ioo a T, 0 < γ.y t ^ 2 + (γ.x t - f) ^ 2) :
    lowerAction f (γ.y T) (γ.x T) - lowerAction f (γ.y a) (γ.x a) ≤ γ.partialAction a T := by
  have h1 (t) (ht : t ∈ Ioo a T) : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt ht.1, ht.2.trans_le hT1⟩
  have hx (t) (ht : t ∈ Ioo a T) : 0 < γ.x t := by nlinarith [hD t ht, sq_nonneg (γ.y t)]
  have hc (t) (ht : t ∈ Ioo a T) : 0 < chord f (γ.y t) (γ.x t) := sqrt_pos.2 (hF t ht)
  have hd (t) (ht : t ∈ Ioo a T) : HasDerivWithinAt (fun s ↦ lowerAction f (γ.y s) (γ.x s))
      (slope f (γ.y t) (γ.x t) (γ.y' t) (γ.x' t)) (Ioi t) t :=
    hasDerivWithinAt_lowerAction hf (hx t ht) (hD t ht) (hc t ht) (γ.deriv_y t (h1 t ht))
      (γ.deriv_x t (h1 t ht))
  have hle (t) (ht : t ∈ Ioo a T) : slope f (γ.y t) (γ.x t) (γ.y' t) (γ.x' t) ≤
      √(γ.x t) * √(γ.y' t ^ 2 + γ.x' t ^ 2) :=
    slope_le hf (hx t ht) (hD t ht) (hc t ht)
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le haT
    (γ.continuousOn_lowerAction ha hT1) hd (γ.integrableOn ha hT1) hle
  exact key

/-- The last time at `F`. -/
theorem exists_last {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∃ a ∈ Icc 0 T, γ.y a = 0 ∧ γ.x a = f ∧
      ∀ t ∈ Ioo a T, 0 < γ.y t ^ 2 + (γ.x t - f) ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ γ.y s ^ 2 + (γ.x s - f) ^ 2
  have hφ : ContinuousOn φ (Icc 0 T) :=
    ((γ.cont_y.pow 2).add ((γ.cont_x.sub continuousOn_const).pow 2)).mono
      (Icc_subset_Icc le_rfl hT1)
  have hK : IsCompact (Icc (0 : ℝ) T ∩ φ ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨a, ⟨ha, haφ⟩, hmax⟩ := hK.exists_isGreatest
    ⟨0, ⟨le_rfl, hT0⟩, by simp [φ, γ.start_y, γ.start_x]⟩
  have haφ : γ.y a ^ 2 + (γ.x a - f) ^ 2 ≤ 0 := haφ
  refine ⟨a, ha, ?_, ?_, fun t ht ↦ ?_⟩
  · exact pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (γ.y a), sq_nonneg (γ.x a - f)])
  · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (γ.y a), sq_nonneg (γ.x a - f)]))
  · by_contra! h0
    exact absurd (hmax ⟨⟨ha.1.trans ht.1.le, ht.2.le⟩, h0⟩) (not_le.2 ht.1)

/-- Up to a time before which the curve is inside the bounding parabola, its action is at least
that of the lower parabola to the point reached. -/
theorem lowerAction_le_partialAction (hf : 0 < f) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hD : ∀ t ∈ Ioo 0 T, γ.y t ^ 2 < 4 * f * γ.x t) :
    lowerAction f (γ.y T) (γ.x T) ≤ γ.partialAction 0 T := by
  obtain ⟨a, ha, hay, hax, hF⟩ := γ.exists_last hT0 hT1
  have key := γ.lowerAction_sub_le hf ha.1 ha.2 hT1 (fun t ht ↦ hD t ⟨ha.1.trans_lt ht.1, ht.2⟩) hF
  rw [hay, hax, lowerAction_start, sub_zero] at key
  rw [← γ.partialAction_add_partialAction le_rfl ha.1 ha.2 hT1]
  linarith [γ.partialAction_nonneg ha.1]

/-- The action of a part of a curve is at least that of the vertical line to the same depth. -/
theorem vertical_le_partialAction {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    2 / 3 * (h ^ (3 / 2 : ℝ) - γ.x T ^ (3 / 2 : ℝ)) ≤ γ.partialAction T 1 := by
  have hsub : Icc T 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hT0 le_rfl
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := fun s ↦ 2 / 3 * γ.x s ^ (3 / 2 : ℝ))
    (g' := fun t ↦ √(γ.x t) * γ.x' t)
    (φ := fun t ↦ √(γ.x t) * √(γ.y' t ^ 2 + γ.x' t ^ 2)) hT1
    (((γ.cont_x.mono hsub).rpow_const fun _ _ ↦ Or.inr (by norm_num)).const_mul _)
    ?_ (γ.integrable.mono_set hsub) ?_
  · simp only [γ.end_x] at key
    rw [partialAction]
    linarith
  · intro t ht
    have := ((γ.deriv_x t ⟨hT0.trans_lt ht.1, ht.2⟩).rpow_const (p := 3 / 2)
      (Or.inr (by norm_num))).const_mul (2 / 3 : ℝ)
    refine this.congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
    ring
  · intro t _
    refine mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) (sqrt_nonneg _)
    nlinarith [sq_nonneg (γ.y' t)]

theorem partialAction_add_eq_action {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    γ.partialAction 0 T + γ.partialAction T 1 = γ.action :=
  γ.partialAction_add_partialAction le_rfl hT0 hT1 le_rfl

/-- A curve inside the bounding parabola has at least the action of the lower parabola. -/
theorem lowerAction_le_action (hf : 0 < f) (hD : ∀ t ∈ Ioo (0 : ℝ) 1, γ.y t ^ 2 < 4 * f * γ.x t) :
    lowerAction f (2 * g) h ≤ γ.action := by
  simpa [γ.end_y, γ.end_x, action] using γ.lowerAction_le_partialAction hf zero_le_one le_rfl hD

/-- A curve that reaches the bounding parabola has at least the action of the broken line. -/
theorem brokenAction_le_action_of_mem (hf : 0 < f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hD : 4 * f * γ.x t ≤ γ.y t ^ 2) : brokenAction f h ≤ γ.action := by
  -- the first time on the bounding parabola
  let φ : ℝ → ℝ := fun s ↦ γ.y s ^ 2 - 4 * f * γ.x s
  have hφ : ContinuousOn φ (Icc 0 1) := (γ.cont_y.pow 2).sub (γ.cont_x.const_mul _)
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ φ ⁻¹' Ici 0) :=
    isCompact_Icc.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨T, ⟨hT, hTφ⟩, hmin⟩ := hK.exists_isLeast ⟨t, ht, by simpa [φ] using hD⟩
  have hTφ : 0 ≤ φ T := hTφ
  have hbefore : ∀ s ∈ Ico 0 T, φ s < 0 := fun s hs ↦ by
    by_contra! h0
    exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans hT.2⟩, h0⟩) (not_le.2 hs.2)
  have h0 : φ 0 < 0 := by simp only [φ, γ.start_y, γ.start_x]; nlinarith
  have hT0 : 0 < T := lt_of_le_of_ne hT.1 fun h ↦ by rw [← h] at hTφ; linarith
  have hzero : φ T = 0 := by
    refine le_antisymm ?_ hTφ
    have hcl : T ∈ closure (Ico 0 T) := by rw [closure_Ico hT0.ne]; exact ⟨hT0.le, le_rfl⟩
    exact ContinuousWithinAt.closure_le hcl
      ((hφ T hT).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans hT.2⟩) continuousWithinAt_const
      fun s hs ↦ (hbefore s hs).le
  have hx := γ.depth T hT
  have h1 := γ.lowerAction_le_partialAction hf hT.1 hT.2 fun s hs ↦ by
    have := hbefore s ⟨hs.1.le, hs.2⟩
    simp only [φ] at this
    linarith
  rw [lowerAction_boundary hf hx (by simp only [φ] at hzero; linarith)] at h1
  have h2 := γ.vertical_le_partialAction hT.1 hT.2
  have h3 := add_rpow_le_rpow_add hf.le hx (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  rw [← γ.partialAction_add_eq_action hT.1 hT.2, brokenAction]
  linarith

/-- **The lower bound**: every curve from `F` to `H` has at least the action of the
lower parabola or that of the broken line. -/
theorem min_le_action (hf : 0 < f) :
    min (lowerAction f (2 * g) h) (brokenAction f h) ≤ γ.action := by
  by_cases hD : ∀ t ∈ Ioo (0 : ℝ) 1, γ.y t ^ 2 < 4 * f * γ.x t
  · exact (min_le_left _ _).trans (γ.lowerAction_le_action hf hD)
  · push Not at hD
    obtain ⟨t, ht, hD⟩ := hD
    exact (min_le_right _ _).trans (γ.brokenAction_le_action_of_mem hf ⟨ht.1.le, ht.2.le⟩ hD)

/-- When there is no parabola, or a single one (`gg ≥ fh`), the broken line is the least. -/
theorem brokenAction_le_action (hf : 0 < f) (hg : f * h ≤ g ^ 2) : brokenAction f h ≤ γ.action :=
  γ.brokenAction_le_action_of_mem hf (t := 1) (by simp) (by rw [γ.end_x, γ.end_y]; nlinarith)

end Curve

end LeastActionProjectile
