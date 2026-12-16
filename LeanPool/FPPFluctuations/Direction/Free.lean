/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Direction.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Model
import LeanPool.FPPFluctuations.Direction.Geometry
import LeanPool.FPPFluctuations.Direction.Probability
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.NearOptimal
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.Cones
import Mathlib.Tactic.Linarith

/-! # The cones at both ends of a free route (growth.tex l.400) -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set Metric
open IsotropicVariance.Paper.Proofs.SlabComparison
open scoped ENNReal

namespace FPPFluctuations.Direction

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem direction_free_excess {R : ℝ} (hR : 1 ≤ R) {T : Pt 1 → Pt 1 → ℝ}
    {f : ℝ → Pt 1} {z : Pt 1}
    (hshape : ∀ k : ℕ, ∀ x ∈ closedBall z (2 * (R * 2 ^ k)),
      ∀ y ∈ closedBall z (2 * (R * 2 ^ k)),
        |T x y - dist x y| ≤ (R * 2 ^ k) ^ ((9 : ℝ) / 10))
    (hdefect : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc t 1, T z (f t) + T (f t) (f v) ≤ T z (f v) + 1)
    (k : ℕ) {t v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc t 1)
    (ht' : dist (f t) z ≤ 2 * (R * 2 ^ k)) (hv' : dist (f v) z ≤ 2 * (R * 2 ^ k)) :
    dist (f t) z + dist (f t) (f v) - dist (f v) z ≤ 4 * (R * 2 ^ k) ^ ((24 : ℝ) / 25) := by
  let s := R * (2 : ℝ) ^ k
  have hs : 1 ≤ s := hR.trans (le_mul_of_one_le_right (zero_le_one.trans hR) (one_le_pow₀ (by
    norm_num)))
  have hz : z ∈ closedBall z (2 * s) := mem_closedBall_self (by dsimp only [s]; positivity)
  have htB := mem_closedBall.mpr ht'
  have hvB := mem_closedBall.mpr hv'
  have hpow : s ^ ((9 : ℝ) / 10) ≤ s ^ ((24 : ℝ) / 25) :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hOne : 1 ≤ s ^ ((24 : ℝ) / 25) := Real.one_le_rpow hs (by norm_num)
  have h₁ := (abs_le.mp (hshape k z hz (f t) htB)).1
  have h₂ := (abs_le.mp (hshape k (f t) htB (f v) hvB)).1
  have h₃ := (abs_le.mp (hshape k z hz (f v) hvB)).2
  rw [dist_comm z (f t)] at h₁
  rw [dist_comm z (f v)] at h₃
  have h := hdefect t ht v hv
  change _ ≤ 4 * s ^ ((24 : ℝ) / 25)
  change -(s ^ ((9 : ℝ) / 10)) ≤ _ at h₁ h₂
  change _ ≤ s ^ ((9 : ℝ) / 10) at h₃
  linarith only [h, h₁, h₂, h₃, hpow, hOne]

/-- **Lemma `direction` (2)** (growth.tex l.400), conditional on the free conclusion of
SHAPE-1. Free routes from `0` to `n e₁` within one of optimal satisfy both endpoint cones. -/
theorem measure_freeRoute_not_cone_of_shape (m M : ℝ) (X : Setting.{u} 1)
    (_hnorm : X.IsNormalized) (_hm : 0 < m) (_hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hshape : ∀ C₁ : ℝ, 0 < C₁ →
      ∃ C c₀ σ r₀ : ℝ, 0 < c₀ ∧ 0 < σ ∧ ∀ r : ℝ, r₀ ≤ r → ∀ z : Pt 1,
        X.P {ω | ∃ x ∈ Metric.closedBall z (C₁ * r), ∃ y ∈ Metric.closedBall z (C₁ * r),
            r ^ ((9 : ℝ) / 10) < |X.passTime ω x y - dist x y|} ≤
          ENNReal.ofReal (C * Real.exp (-(c₀ * r ^ σ)))) :
    ∃ C c₀ σ R₁ : ℝ, 0 < c₀ ∧ 0 < σ ∧ ∀ R₀ : ℝ, R₁ ≤ R₀ → ∀ n : ℝ, 1 ≤ n →
      X.P {ω | ∃ γ : RectifiableCurve (Pt 1), IsFreeRoute (X.ρ ω) 0 (n • e₁) 1 γ ∧
          ∃ t ∈ Icc (0 : ℝ) 1,
            (R₀ ≤ dist (γ.toFun t) 0 ∧ Pt.lon (γ.toFun t) < dist (γ.toFun t) 0 / 2) ∨
            (R₀ ≤ dist (γ.toFun t) (n • e₁) ∧
              n - Pt.lon (γ.toFun t) < dist (γ.toFun t) (n • e₁) / 2)} ≤
        ENNReal.ofReal (C * Real.exp (-(c₀ * R₀ ^ σ))) := by
  obtain ⟨C, c, σ, r₀, hc, hσ, ht⟩ := hshape 2 (by norm_num)
  obtain ⟨R₁, hR₁, hclose⟩ := direction_close_of_dyadic_excess (show (0 : ℝ) ≤ 4 by norm_num)
  let A := max C 0 / (1 - Real.exp (-(c * ((2 : ℝ) ^ σ - 1))))
  have hA : 0 ≤ A := div_nonneg (le_max_right _ _)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hc.le (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hσ.le))))))
  refine ⟨2 * A, c, σ, max R₁ r₀, hc, hσ, ?_⟩
  intro R hR n hn
  have hR' : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRone : 1 ≤ R := hR₁.trans hR'
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  let w : Pt 1 := n • e₁
  have hwNorm : ‖w‖ = n := by simp only [w, norm_smul, norm_e₁, Real.norm_eq_abs, abs_of_nonneg
  hnpos.le, mul_one]
  have hwLon : Pt.lon w = n := by simp [w]
  let E (z : Pt 1) (k : ℕ) := {ω | ∃ x ∈ closedBall z (2 * (R * 2 ^ k)),
    ∃ y ∈ closedBall z (2 * (R * 2 ^ k)),
      (R * 2 ^ k) ^ ((9 : ℝ) / 10) < |X.passTime ω x y - dist x y|}
  have hE (z : Pt 1) : X.P (⋃ k, E z k) ≤ ENNReal.ofReal (A * Real.exp (-(c * R ^ σ))) := by
    apply direction_measure_iUnion_dyadic X.P (le_max_right C 0) hc hσ hRone
    intro k
    have hk : r₀ ≤ R * (2 : ℝ) ^ k := ((le_max_right _ _).trans hR).trans
      (le_mul_of_one_le_right (zero_le_one.trans hRone) (one_le_pow₀ (by norm_num)))
    exact (ht _ hk z).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
  refine (measure_mono (t := (⋃ k, E 0 k) ∪ ⋃ k, E w k) ?_).trans ?_
  · intro ω hω
    by_contra hb
    obtain ⟨γ, hγ, t, ht, hbad⟩ := hω
    have hgood (z : Pt 1) (hz : ω ∉ ⋃ k, E z k) (k : ℕ)
        (x : Pt 1) (hx : x ∈ closedBall z (2 * (R * 2 ^ k)))
        (y : Pt 1) (hy : y ∈ closedBall z (2 * (R * 2 ^ k))) :
        |X.passTime ω x y - dist x y| ≤ (R * 2 ^ k) ^ ((9 : ℝ) / 10) :=
      le_of_not_gt fun h => hz (mem_iUnion.mpr ⟨k, x, hx, y, hy, h⟩)
    have hγ' : IsOneOptimal (X.ρ ω) univ 0 w γ :=
      ⟨hγ.1, hγ.2.1, fun _ _ => mem_univ _, by
        simpa [restrictedPassageTime, IsotropicVariance.passageTime] using hγ.2.2⟩
    have hforward (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (b : ℝ) (hab : b ∈ Icc a 1) :
        X.passTime ω 0 (γ.toFun a) + X.passTime ω (γ.toFun a) (γ.toFun b) ≤
          X.passTime ω 0 (γ.toFun b) + 1 := by
      simpa only [hγ.1] using ordered_passTime_defect X ω γ hγ' le_rfl ha.1 hab.1 hab.2
    have hnormLon {x z : Pt 1} (hd : dist x z = n) :
        n * Pt.lon (direction (x - z)) = Pt.lon x - Pt.lon z := by
      have hh := congrArg Pt.lon (norm_smul_direction (x - z))
      rwa [Pt.lon_smul, Pt.lon_sub, ← dist_eq_norm, hd] at hh
    rcases hbad with ⟨hr, hbad⟩ | ⟨hr, hbad⟩
    · have hlast : dist (γ.toFun 1) 0 = n := by rw [hγ.2.1, dist_zero_right, hwNorm]
      have hlastDir : 3 / 4 ≤ (1 : ℝ) * Pt.lon (direction (γ.toFun 1 - 0)) := by
        have h := hnormLon hlast
        have hcoord : Pt.lon (γ.toFun 1) - Pt.lon (0 : Pt 1) = n * 1 := by
          rw [hγ.2.1, hwLon, Pt.lon_zero, sub_zero, mul_one]
        have he : Pt.lon (direction (γ.toFun 1 - 0)) = 1 :=
          (mul_right_inj' hnpos.ne').mp (h.trans hcoord)
        rw [he]
        norm_num
      have hd := hclose R hR' γ.continuousOn (hlast.symm ▸ hnpos)
        (fun k a ha b hab _ h₁ h₂ => direction_free_excess hRone
          (hgood 0 (fun h => hb (Or.inl h))) hforward k ha hab h₁ h₂) t ht hr
      have hc' :=
        direction_lon_cone ((zero_lt_one.trans_le hRone).trans_le hr) (Or.inl rfl) hlastDir hd
      exact hbad.not_ge (by simpa only [one_mul, Pt.lon_zero, sub_zero] using hc')
    · let f : ℝ → Pt 1 := fun a => γ.toFun (1 - a)
      have hf1 : f 1 = 0 := by simpa only [f, sub_self] using hγ.1
      have hrev (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : 1 - a ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩
      have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
        γ.continuousOn.comp (continuous_const.sub continuous_id).continuousOn (fun a ha => hrev a
        ha)
      have hback (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (b : ℝ) (hab : b ∈ Icc a 1) :
          X.passTime ω w (f a) + X.passTime ω (f a) (f b) ≤ X.passTime ω w (f b) + 1 := by
        have h := ordered_passTime_defect X ω γ hγ' (sub_nonneg.mpr hab.2)
          (sub_le_sub_left hab.1 1) (sub_le_self 1 ha.1) le_rfl
        rw [hγ.2.1, Proofs.Profiles.passTime_comm ω (γ.toFun (1 - b)) w,
          Proofs.Profiles.passTime_comm ω (γ.toFun (1 - a)) w,
          Proofs.Profiles.passTime_comm ω (γ.toFun (1 - b)) (γ.toFun (1 - a)), add_comm] at h
        exact h
      have hlast : dist (f 1) w = n := by rw [hf1, dist_zero_left, hwNorm]
      have hlastDir : 3 / 4 ≤ (-1 : ℝ) * Pt.lon (direction (f 1 - w)) := by
        have h := hnormLon hlast
        have hcoord : Pt.lon (f 1) - Pt.lon w = n * (-1) := by
          rw [hf1, Pt.lon_zero, hwLon]
          ring
        have he : Pt.lon (direction (f 1 - w)) = -1 :=
          (mul_right_inj' hnpos.ne').mp (h.trans hcoord)
        rw [he]
        norm_num
      have heq : f (1 - t) = γ.toFun t := by dsimp only [f]; rw [sub_sub_cancel]
      have hr' : R ≤ dist (f (1 - t)) w := by rwa [heq]
      have hd := hclose R hR' hf (hlast.symm ▸ hnpos)
        (fun k a ha b hab _ h₁ h₂ => direction_free_excess hRone
          (hgood w (fun h => hb (Or.inr h))) hback k ha hab h₁ h₂) (1 - t) (hrev t ht) hr'
      have hc' :=
        direction_lon_cone ((zero_lt_one.trans_le hRone).trans_le hr') (Or.inr rfl) hlastDir hd
      rw [heq, hwLon] at hc'
      exact hbad.not_ge (by linarith only [hc'])
  · refine (measure_union_le _ _).trans ((add_le_add (hE 0) (hE w)).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hA (Real.exp_nonneg _)) (mul_nonneg hA (Real.exp_nonneg
    _))]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

end FPPFluctuations.Direction
