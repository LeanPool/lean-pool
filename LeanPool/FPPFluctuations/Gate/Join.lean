/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Locality
import LeanPool.FPPFluctuations.Gate.Join.Geometry
import LeanPool.FPPFluctuations.Gate.Coords
import LeanPool.FPPFluctuations.Strip.Metric

/-! # The approach from the contact to the offset segment -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

theorem join_of_regular (m M : ℝ) : ∀ K P : ℝ, 2 ≤ K → 20 ≤ P →
    ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    ∀ (Fr : Frame m M) (h ℓ H : ℝ) (p : ℤ × ℤ) (θ σ : ℝ),
      1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
      ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
      Regular Fr (label p) Λ ℓ δ H → σ ∈ ({-1, 1} : Finset ℝ) →
      ∀ Fr' : Frame m M, Fr'.n = Fr.n →
        (∀ x ∉ gateBox (label p) θ σ K P ℓ H, Fr'.σ x = Fr.σ x) →
        ∀ y ∈ offsetSeg (label p) θ σ K P ℓ H,
          Fr'.d (label p) y ≤ xi (label p) θ y + 2 * K ^ 2 * H / P + δ * H := by
  intro K P hK hP
  let L := P + 10 + 2 * K
  have hL : 0 < L := by dsimp [L]; linarith
  refine ⟨L, fun Λ hΛ => ⟨1, zero_lt_one, fun δ hδ =>
    ⟨min (1 / L) (1 / (16 * (K + 1)^2)),
      lt_min (one_div_pos.mpr hL) (one_div_pos.mpr (by positivity)), ?_⟩⟩⟩
  intro ε hε Fr h ℓ H p θ σ hh hhH hHℓ hleft hright hreg hσ Fr' hn hagree y hy
  have hεL : ε * L ≤ 1 :=
    (le_div_iff₀ hL).mp (hε.2.trans (min_le_left _ _))
  have hεK : ε * (16 * (K + 1)^2) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 16 * (K + 1)^2)).mp (hε.2.trans (min_le_right _ _))
  have hε₄ : ε ≤ 1 / 4 := by
    have hKsq : (1 : ℝ) ≤ (K + 1)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hKsq hε.1.le
    linarith only [hεK, hm]
  obtain ⟨hH, hℓ, hH₂, hHle, hw⟩ :=
    gate_scales_of_small hε.1 (by linarith) hh hhH hHℓ
  have hℓ₈ : 8 ≤ ℓ := by
    linarith only [hH₂, hHℓ, mul_le_mul_of_nonneg_right hε₄ hℓ.le]
  have hwℓ : Real.sqrt (ℓ * H) ≤ ℓ := Real.sqrt_le_iff.mpr
    ⟨hℓ.le, by nlinarith only [mul_le_mul_of_nonneg_left hHle hℓ.le]⟩
  have hδH : δ * H ≤ H := mul_le_of_le_one_left hH.le hδ.2
  let q := label p
  have hfaces₁ : L * ℓ ≤ Pt.lon q := by
    calc
      L * ℓ ≤ L * (ε * Pt.lon q) := mul_le_mul_of_nonneg_left hleft hL.le
      _ = (ε * L) * Pt.lon q := by ring
      _ ≤ Pt.lon q := mul_le_of_le_one_left (by nlinarith only [hleft, hℓ, hε.1]) hεL
  have hfaces₂ : L * ℓ ≤ Fr.n - Pt.lon q := by
    calc
      L * ℓ ≤ L * (ε * (Fr.n - Pt.lon q)) := mul_le_mul_of_nonneg_left hright hL.le
      _ = (ε * L) * (Fr.n - Pt.lon q) := by ring
      _ ≤ Fr.n - Pt.lon q := mul_le_of_le_one_left (by nlinarith only [hright, hℓ, hε.1]) hεL
  have hball (x : Pt 1) (hx : dist x q ≤ L * ℓ) : x ∈ closedBall q (2 * Λ * ℓ) := by
    apply hx.trans
    have hm := mul_le_mul_of_nonneg_right hΛ hℓ.le
    nlinarith only [hm, mul_nonneg hL.le hℓ.le]
  have hstrip (x : Pt 1) (hx : dist x q ≤ L * ℓ) : x ∈ strip Fr.n :=
    gate_mem_strip_of_dist (hx.trans hfaces₁) (hx.trans hfaces₂)
  have hq : dist q q ≤ L * ℓ := by rw [dist_self]; positivity
  change xi q θ y = (P - 2) * ℓ ∧
    |eta q θ y - σ * K * Real.sqrt (ℓ * H)| ≤ K * Real.sqrt (ℓ * H) / 2 at hy
  have hyη : |eta q θ y| ≤ 3 * K * Real.sqrt (ℓ * H) / 2 := by
    have hs := abs_sub_le (eta q θ y) (σ * K * Real.sqrt (ℓ * H)) 0
    rw [sub_zero, sub_zero, gate_abs_center_le hσ (by linarith) (Real.sqrt_nonneg _)] at hs
    linarith only [hs, hy.2]
  have hx₀ : 0 ≤ (P - 2) * ℓ := mul_nonneg (by linarith) hℓ.le
  have hyball : dist y q ≤ L * ℓ := by
    apply (gate_dist_le_abs_add_abs q θ y).trans
    rw [hy.1, abs_of_nonneg hx₀]
    have hm := mul_le_mul_of_nonneg_left hwℓ (show 0 ≤ K by linarith)
    dsimp [L]
    linarith only [hyη, hm, mul_nonneg (show 0 ≤ K by linarith) hℓ.le, hℓ]
  let E := 2 * K ^ 2 * H / P
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hysq : eta q θ y ^ 2 ≤ 9 * K ^ 2 * ℓ * H / 4 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) hyη 2
    rw [sq_abs] at hs
    calc
      _ ≤ (3 * K * Real.sqrt (ℓ * H) / 2) ^ 2 := hs
      _ = _ := by
        calc
          _ = 9 * K ^ 2 * (Real.sqrt (ℓ * H)) ^ 2 / 4 := by ring
          _ = _ := by rw [Real.sq_sqrt (mul_nonneg hℓ.le hH.le)]; ring
  have hcross : 9 * K ^ 2 * ℓ * H / 4 ≤ 2 * ((P - 2) * ℓ) * E := by
    dsimp [E]
    have hp : 0 < P := by linarith
    have hm := mul_nonneg (show 0 ≤ 7 * P - 32 by linarith)
      (mul_nonneg (mul_nonneg (sq_nonneg K) hℓ.le) hH.le)
    rw [show 2 * ((P - 2) * ℓ) * (2 * K ^ 2 * H / P) =
      (2 * ((P - 2) * ℓ) * (2 * K ^ 2 * H)) / P by ring]
    apply (le_div_iff₀ hp).mpr
    nlinarith only [hm]
  have hdy : dist q y ≤ (P - 2) * ℓ + E := by
    apply (pow_le_pow_iff_left₀ dist_nonneg (add_nonneg hx₀ hE) two_ne_zero).mp
    rw [dist_comm, dist_sq_eq_xi_eta q θ, xi_self, eta_self, sub_zero, sub_zero, hy.1]
    nlinarith only [hysq, hcross, sq_nonneg E]
  have hold := (abs_le.mp (hreg q (hball q hq) y (hball y hyball))).2
  have hcost : Fr.d q y ≤ (P - 2) * ℓ + E + δ * H := by linarith only [hold, hdy]
  rw [hy.1]
  apply le_trans ?_ hcost
  apply stripDist_le_of_detour Fr Fr' hn isClosed_cthickening hagree (hstrip q hq)
    (hstrip y hyball) hℓ
  intro z hz
  obtain ⟨hzξ, _, _⟩ := gateBox_coordinate_bounds hz.1 hσ (by linarith)
  obtain ⟨hzξ', hzη⟩ := gate_box_in_profile_region hz.1 hσ hK hP (by linarith) hw
  have hzball : dist z q ≤ L * ℓ := by
    apply (gate_dist_le_abs_add_abs q θ z).trans
    dsimp [L]
    have hm := mul_le_mul_of_nonneg_left hwℓ (show 0 ≤ 2 * K by linarith)
    linarith only [hzξ', hzη, hm]
  have hzold := (abs_le.mp (hreg q (hball q hq) z (hball z hzball))).1
  have hzdy : xi q θ z ≤ dist q z := by
    rw [dist_comm]
    exact (le_abs_self _).trans (gate_abs_xi_le_dist q θ z)
  have hznonneg : 0 ≤ Fr.d z y :=
    (mul_nonneg Fr.bounds.pos.le dist_nonneg).trans
      (mul_dist_le_stripDist Fr.bounds hz.2 (hstrip y hyball))
  have hEH : E ≤ K ^ 2 * H := by
    dsimp [E]
    apply (div_le_iff₀ (show 0 < P by linarith)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ P - 2 by linarith) (mul_nonneg (sq_nonneg K) hH.le)]
  have hsmall : (K ^ 2 + 2) * H ≤ ℓ / 16 := by
    have hk : K ^ 2 + 2 ≤ (K + 1) ^ 2 := by nlinarith
    have h₁ := mul_le_mul_of_nonneg_right hk hH.le
    have h₂ := mul_le_mul_of_nonneg_left hHℓ (sq_nonneg (K + 1))
    have h₃ := mul_le_mul_of_nonneg_right hεK hℓ.le
    nlinarith only [h₁, h₂, h₃]
  linarith only [hcost, hzξ, hzdy, hzold, hznonneg, hEH, hsmall, hδH, hℓ₈]

end FPPFluctuations.Gate
