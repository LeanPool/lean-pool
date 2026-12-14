/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApGeom.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Backward comparison at the first superlinear radius, with a separate terminal comparison. -/

public section

open Filter InnerProductGeometry CurvatureVariance
open scoped Topology

namespace FPPLattice

theorem dirs_eventually_mul_rpow_le {C d a b : ℝ} (hd : 0 < d) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, C * x ^ (-b) ≤ d * x ^ (-a) := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (C / d),
    eventually_ge_atTop (1 : ℝ)] with x hₓ hx
  have hx₀ : 0 < x := by linarith
  calc
    _ ≤ (d * x ^ (b - a)) * x ^ (-b) :=
      mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using (div_le_iff₀ hd).mp hₓ)
        (Real.rpow_nonneg hx₀.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hx₀, show b - a + -b = -a by ring]

private theorem dirs_rpow_le_of_radius_ge {R s M b : ℝ} (_hR : 0 < R)
    (hs : 0 < s) (hM : 0 < M) (h : s ≤ M * R) (hb : 0 ≤ b) :
    R ^ (-b) ≤ M ^ b * s ^ (-b) := by
  have hdiv : s / M ≤ R := (div_le_iff₀ hM).mpr (by linarith only [h])
  calc
    _ ≤ (s / M) ^ (-b) := Real.rpow_le_rpow_of_nonpos (div_pos hs hM) hdiv (by linarith)
    _ = _ := by
      rw [Real.div_rpow hs.le hM.le, Real.rpow_neg hM.le, div_inv_eq_mul, mul_comm]

private theorem dirs_first_later_radius (x : ℕ → Pt 1) {n i : ℕ} (hi : i < n)
    (hstep : ∀ i < n, ‖x (i + 1) - x i‖ ≤ 1) {S : ℝ} (hS : ‖x i‖ < S) (hn : S ≤ ‖x n‖) :
    ∃ j, i < j ∧ j ≤ n ∧ S ≤ ‖x j‖ ∧ ‖x j‖ ≤ S + 1 := by
  let hit : ∃ j, i < j ∧ S ≤ ‖x j‖ := ⟨n, hi, hn⟩
  let j := Nat.find hit
  obtain ⟨hij, hj⟩ := Nat.find_spec hit
  have hjn := Nat.find_min' hit ⟨hi, hn⟩
  have hprev : ‖x (j - 1)‖ < S := by
    by_cases h : i = j - 1
    · rwa [← h]
    · have hnot := Nat.find_min (m := j - 1) hit (by omega)
      exact lt_of_not_ge (fun hge => hnot ⟨by omega, hge⟩)
  have hh := hstep (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hh
  exact ⟨j, hij, hjn, hj, by linarith only [hh, hprev, norm_le_norm_sub_add (x j) (x (j - 1))]⟩

/-- An angle update with a superlinear choice of later radius propagates the endpoint
direction to all sufficiently distant vertices. -/
theorem dirs_exists_induction_cutoff (t₀ a δ β K M F ε B : ℝ)
    (ha : 0 < a) (haδ : a < δ) (hδ : δ ≤ 1) (hβ : 0 < β)
    (hK : 0 < K) (hM : 1 ≤ M) (hF : 0 < F) (hε : 0 < ε) (hB : 0 < B) :
    ∃ η T : ℝ, 0 < η ∧ η < 1 / 10 ∧ 1 ≤ T ∧
      ∀ (x : ℕ → Pt 1) (n : ℕ) (l : ℝ), T ≤ l → l ≤ ‖x n‖ →
        (∀ i < n, ‖x (i + 1) - x i‖ ≤ 1) →
        (∀ i ≤ n, ‖x i‖ ≤ M * ‖x n‖) →
        angle (x n) (pt2 1 t₀) ≤ F * ‖x n‖ ^ (-β) →
        (∀ i j : ℕ, i < j → j ≤ n → l ≤ ‖x i‖ → l ≤ ‖x j‖ →
          angle (x j) (pt2 1 t₀) ≤ ε →
          angle (x i) (pt2 1 t₀) ≤ B *
            ((angle (x j) (pt2 1 t₀)) ^ δ + Real.sqrt (K * max ‖x i‖ ‖x j‖ ^ a / ‖x i‖))) →
        ∀ i ≤ n, l ≤ ‖x i‖ → angle (x i) (pt2 1 t₀) ≤ ‖x i‖ ^ (-η) := by
  have hδ₀ : 0 < δ := ha.trans haδ
  have hd : 1 / δ < 1 / a := one_div_lt_one_div_of_lt ha haδ
  let g := (1 / δ + 1 / a) / 2
  have hg₁ : 1 / δ < g := by dsimp [g]; linarith
  have hg₂ : g < 1 / a := by dsimp [g]; linarith
  have hgδ : 1 < g * δ := (div_lt_iff₀ hδ₀).mp hg₁
  have hga : g * a < 1 := (lt_div_iff₀ ha).mp hg₂
  have hg : 1 < g := by
    have h := mul_le_mul_of_nonneg_right hδ (show 0 ≤ g by positivity)
    linarith only [hgδ, h]
  let b := (1 - g * a) / 2
  have hb : 0 < b := by dsimp [b]; linarith
  let η := min (1 / 20) (min β (min b (β * δ)) / 2)
  have hη : 0 < η := lt_min (by norm_num)
    (div_pos (lt_min hβ (lt_min hb (mul_pos hβ hδ₀))) (by norm_num))
  have hηβ : η < β := by
    have := min_le_right (1 / 20 : ℝ) (min β (min b (β * δ)) / 2)
    linarith only [this, min_le_left β (min b (β * δ)), hβ]
  have hηb : η < b := by
    have := min_le_right (1 / 20 : ℝ) (min β (min b (β * δ)) / 2)
    linarith only [this, min_le_right β (min b (β * δ)), min_le_left b (β * δ), hb]
  have hηβδ : η < β * δ := by
    have := min_le_right (1 / 20 : ℝ) (min β (min b (β * δ)) / 2)
    linarith only [this, min_le_right β (min b (β * δ)), min_le_right b (β * δ), mul_pos hβ hδ₀]
  have hηgδ : η < g * δ * η := by nlinarith only [mul_lt_mul_of_pos_right hgδ hη]
  obtain ⟨T₁, h₁⟩ := eventually_atTop.mp (dirs_eventually_mul_rpow_le (C := F) (by norm_num : 0 < (1
  : ℝ)) hηβ)
  obtain ⟨T₂, h₂⟩ := eventually_atTop.mp (dirs_eventually_mul_rpow_le (C := 1) hε (show 0 < η from
  hη))
  obtain ⟨T₃, h₃⟩ := eventually_atTop.mp (dirs_eventually_mul_rpow_le (C := B)
    (by norm_num : (0 : ℝ) < 1 / 2) hηgδ)
  obtain ⟨T₄, h₄⟩ := eventually_atTop.mp (dirs_eventually_mul_rpow_le
    (C := B * (F ^ δ * M ^ (β * δ))) (by norm_num : (0 : ℝ) < 1 / 2) hηβδ)
  obtain ⟨T₅, h₅⟩ := eventually_atTop.mp (dirs_eventually_mul_rpow_le
    (C := B * Real.sqrt (K * (2 : ℝ) ^ a)) (by norm_num : (0 : ℝ) < 1 / 2) hηb)
  let T := max 2 (max T₁ (max T₂ (max T₃ (max T₄ T₅))))
  have hT : 2 ≤ T := le_max_left _ _
  have hT₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT₂ : T₂ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT₃ : T₃ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hT₄ : T₄ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hT₅ : T₅ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨η, T, hη, (min_le_left _ _).trans_lt (by norm_num), by linarith, ?_⟩
  intro x n l hl hn hstep hconf hfinal hcompare i hi hir
  let rad (i : ℕ) := ‖x i‖
  let ang (i : ℕ) := angle (x i) (pt2 1 t₀)
  have hterminal : ang n ≤ rad n ^ (-η) := by
    simpa only [one_mul] using hfinal.trans (h₁ (rad n) (hT₁.trans (hl.trans hn)))
  have hsmall (j : ℕ) (hj : l ≤ rad j) : rad j ^ (-η) ≤ ε := by
    simpa only [one_mul, neg_zero, Real.rpow_zero, mul_one] using h₂ (rad j) (hT₂.trans (hl.trans
    hj))
  have herror {s R : ℝ} (hs : l ≤ s) (hR : 0 ≤ R) (hRs : R ≤ 2 * s ^ g) :
      B * Real.sqrt (K * R ^ a / s) ≤ (1 / 2 : ℝ) * s ^ (-η) := by
    have hs₀ : 0 < s := by linarith only [hT, hl, hs]
    have hr := Real.rpow_le_rpow hR hRs ha.le
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hs₀.le _), ← Real.rpow_mul hs₀.le] at hr
    have hf : K * R ^ a / s ≤ (K * (2 : ℝ) ^ a) * s ^ (g * a - 1) := by
      calc
        _ ≤ K * ((2 : ℝ) ^ a * s ^ (g * a)) / s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hK.le) hs₀.le
        _ = _ := by rw [Real.rpow_sub hs₀, Real.rpow_one]; ring
    have hroot := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf) hB.le
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (s ^ (g * a - 1)),
      ← Real.rpow_mul hs₀.le, show (g * a - 1) * (1 / 2 : ℝ) = -b by dsimp [b]; ring,
      ← mul_assoc] at hroot
    exact hroot.trans (h₅ s (hT₅.trans (hl.trans hs)))
  suffices hh : ∀ m i : ℕ, n - i = m → i ≤ n → l ≤ rad i → ang i ≤ rad i ^ (-η) from
    hh _ _ rfl hi hir
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i hm hi hir
    by_cases hin : i = n
    · simpa only [hin] using hterminal
    have hin' : i < n := lt_of_le_of_ne hi hin
    have hs₂ : 2 ≤ rad i := hT.trans (hl.trans hir)
    have hs : 1 < rad i := by linarith
    have hgrow : rad i < rad i ^ g := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hs hg
    by_cases hreach : rad i ^ g ≤ rad n
    · obtain ⟨j, hij, hjn, hj, hj'⟩ := dirs_first_later_radius x hin' hstep hgrow hreach
      have hjr : l ≤ rad j := hir.trans (hgrow.le.trans hj)
      have hja := ih (n - j) (by omega) j rfl hjn hjr
      have hb₁ : B * ang j ^ δ ≤ (1 / 2 : ℝ) * rad i ^ (-η) := by
        have hle := (Real.rpow_le_rpow (angle_nonneg _ _) hja hδ₀.le).trans
          (Real.rpow_le_rpow
            (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by linarith) _) hj (by linarith))
            hδ₀.le)
        rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
          show g * -η * δ = -(g * δ * η) by ring] at hle
        exact (mul_le_mul_of_nonneg_left hle hB.le).trans (h₃ _ (hT₃.trans (hl.trans hir)))
      have hR : max (rad i) (rad j) ≤ 2 * rad i ^ g := by
        rw [max_eq_right (hgrow.le.trans hj)]
        linarith only [hj', show 1 ≤ rad i ^ g by linarith only [hs₂, hgrow]]
      have hb₂ := herror hir ((norm_nonneg (x i)).trans (le_max_left _ _)) hR
      change ang i ≤ _
      have h := hcompare i j hij hjn hir hjr (hja.trans (hsmall j hjr))
      change ang i ≤ B * (ang j ^ δ + _) at h
      rw [mul_add] at h
      linarith only [h, hb₁, hb₂]
    · have hb₁ : B * ang n ^ δ ≤ (1 / 2 : ℝ) * rad i ^ (-η) := by
        have hu := Real.rpow_le_rpow (angle_nonneg _ _) hfinal hδ₀.le
        rw [Real.mul_rpow hF.le (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), show -β * δ = -(β * δ) by ring] at hu
        have hrad := dirs_rpow_le_of_radius_ge (R := rad n) (s := rad i) (M := M)
          (by linarith only [hT, hl, hn]) (by linarith) (by positivity) (hconf i hi) (by positivity
          : 0 ≤ β * δ)
        calc
          _ ≤ B * (F ^ δ * rad n ^ (-(β * δ))) := mul_le_mul_of_nonneg_left hu hB.le
          _ ≤ (B * (F ^ δ * M ^ (β * δ))) * rad i ^ (-(β * δ)) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad (by positivity)) hB.le
          _ ≤ _ := h₄ _ (hT₄.trans (hl.trans hir))
      have hR : max (rad i) (rad n) ≤ 2 * rad i ^ g := by
        have hmax := max_le hgrow.le (le_of_not_ge hreach)
        linarith only [hmax, show 0 ≤ rad i ^ g by positivity]
      have hb₂ := herror hir ((norm_nonneg (x i)).trans (le_max_left _ _)) hR
      change ang i ≤ _
      have h := hcompare i n hin' le_rfl hir hn (hterminal.trans (hsmall n hn))
      change ang i ≤ B * (ang n ^ δ + _) at h
      rw [mul_add] at h
      linarith only [h, hb₁, hb₂]

end FPPLattice
