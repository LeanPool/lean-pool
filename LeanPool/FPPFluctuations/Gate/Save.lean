/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Aff
import LeanPool.FPPFluctuations.Gate.Keep
import LeanPool.FPPFluctuations.Gate.Locality
import LeanPool.FPPFluctuations.Gate.Join.Geometry
import LeanPool.FPPFluctuations.Gate.Coords
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric

/-! # The terminal-time saving from a low crossing -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

theorem save_of_regular (m M : ℝ) : ∀ g : ℝ, 0 < g → ∀ K P : ℝ, 2 ≤ K → 20 ≤ P →
    ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ) (θ σ : ℝ),
      1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
      ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
      Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
      σ ∈ ({-1, 1} : Finset ℝ) →
      ∀ Fr' : Frame m M, Fr'.n = Fr.n → Fr'.a = Fr.a → Fr'.b = Fr.b →
        (∀ x ∉ gateBox (label p) θ σ K P ℓ H, Fr'.σ x = Fr.σ x) →
        Fr'.d (gateLo (label p) θ σ K P ℓ H) (gateHi (label p) θ σ K P ℓ H) ≤ ℓ - g * H →
        Fr'.U c ≤ Fr.U c - 3 * g * H / 4 := by
  intro g hg K P hK hP
  let γ := min 1 (min (K ^ 2 / (1000 * P)) (g / (64 * (1 + max M 0))))
  have hγ : 0 < γ := lt_min zero_lt_one (lt_min
    (div_pos (sq_pos_of_pos (by linarith)) (by linarith)) (div_pos hg (by positivity)))
  have hγ₁ : γ ≤ 1 := min_le_left _ _
  have hγg : γ * (64 * (1 + max M 0)) ≤ g :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  let L := P + 10 + 2 * K
  have hL : 0 < L := by dsimp [L]; linarith
  obtain ⟨Λ₀, hΛ₀⟩ := aff_box_of_regular m M K P γ (by linarith) hP hγ
  refine ⟨Λ₀, fun Λ hΛ => ?_⟩
  obtain ⟨δ₀, hδ₀, hΛδ⟩ := hΛ₀ Λ hΛ
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨ε₀, hε₀, hΛδε⟩ := hΛδ δ hδ
  refine ⟨min ε₀ (min (1 / 4) (min (1 / L) (min (γ / 2) (g / 8)))),
    lt_min hε₀ (lt_min (by norm_num) (lt_min (one_div_pos.mpr hL)
      (lt_min (by linarith) (by linarith)))), ?_⟩
  intro ε hε Fr h ℓ H c p θ σ hh hhH hHℓ hleft hright hp hreg htail hσ
    Fr' hn ha hb hagree hcross
  have he₀ := hε.2.trans (min_le_left _ _)
  have he := hε.2.trans (min_le_right _ _)
  have he₄ : ε ≤ 1 / 4 := he.trans (min_le_left _ _)
  have he' := he.trans (min_le_right _ _)
  have heL : ε * L ≤ 1 := (le_div_iff₀ hL).mp (he'.trans (min_le_left _ _))
  have he'' := he'.trans (min_le_right _ _)
  have heγ : ε ≤ γ / 2 := he''.trans (min_le_left _ _)
  have heg : ε ≤ g / 8 := he''.trans (min_le_right _ _)
  obtain ⟨hH, hℓ, hH₂, hHle, hw⟩ :=
    gate_scales_of_small hε.1 (by linarith) hh hhH hHℓ
  have hγH : 0 < γ * H := mul_pos hγ hH
  have hsep : 2 < 2 * γ * H := by
    linarith only [hh, hhH, mul_le_mul_of_nonneg_right heγ hH.le]
  have hγHℓ : 4 * γ * H ≤ ℓ := by
    linarith only [mul_le_of_le_one_left hH.le hγ₁, hHℓ,
      mul_le_mul_of_nonneg_right he₄ hℓ.le]
  have hwℓ : Real.sqrt (ℓ * H) ≤ ℓ := Real.sqrt_le_iff.mpr
    ⟨hℓ.le, by nlinarith only [mul_le_mul_of_nonneg_left hHle hℓ.le]⟩
  let q := label p
  let w := Real.sqrt (ℓ * H)
  let vLo := gatePt q θ (P * ℓ - 4 * γ * H) (σ * K * w)
  let vHi := gatePt q θ ((P + 1) * ℓ + 4 * γ * H) (σ * K * w)
  let zLo := gateLo q θ σ K P ℓ H
  let zHi := gateHi q θ σ K P ℓ H
  have hxLo : xi q θ vLo = P * ℓ - 4 * γ * H := xi_gatePt _ _ _ _
  have hxHi : xi q θ vHi = (P + 1) * ℓ + 4 * γ * H := xi_gatePt _ _ _ _
  have hxzLo : xi q θ zLo = P * ℓ := xi_gatePt _ _ _ _
  have hxzHi : xi q θ zHi = (P + 1) * ℓ := xi_gatePt _ _ _ _
  have hη (u : ℝ) : eta q θ (gatePt q θ u (σ * K * w)) = σ * K * w :=
    eta_gatePt _ _ _ _
  have hfaces₁ : L * ℓ ≤ Pt.lon q := by
    have hn₁ : 0 ≤ Pt.lon q := hp.1.1
    calc
      L * ℓ ≤ L * (ε * Pt.lon q) := mul_le_mul_of_nonneg_left hleft hL.le
      _ = (ε * L) * Pt.lon q := by ring
      _ ≤ Pt.lon q := mul_le_of_le_one_left hn₁ heL
  have hfaces₂ : L * ℓ ≤ Fr.n - Pt.lon q := by
    have hn₂ : 0 ≤ Fr.n - Pt.lon q := sub_nonneg.mpr hp.1.2
    calc
      L * ℓ ≤ L * (ε * (Fr.n - Pt.lon q)) := mul_le_mul_of_nonneg_left hright hL.le
      _ = (ε * L) * (Fr.n - Pt.lon q) := by ring
      _ ≤ Fr.n - Pt.lon q := mul_le_of_le_one_left hn₂ heL
  have hstrip (u : ℝ) (hu : |u| ≤ (P + 10) * ℓ) :
      gatePt q θ u (σ * K * w) ∈ strip Fr'.n := by
    rw [hn]
    have hd := gate_dist_le_abs_add_abs q θ (gatePt q θ u (σ * K * w))
    rw [xi_gatePt, hη, gate_abs_center_le hσ (by linarith) (Real.sqrt_nonneg _)] at hd
    have hm := mul_le_mul_of_nonneg_left hwℓ (show 0 ≤ K by linarith)
    have hm₀ := mul_nonneg (show 0 ≤ K by linarith) hℓ.le
    have hs : dist (gatePt q θ u (σ * K * w)) q ≤ L * ℓ := by
      dsimp [L]
      dsimp [w] at hd
      linarith only [hd, hu, hm, hm₀]
    exact gate_mem_strip_of_dist (hs.trans hfaces₁) (hs.trans hfaces₂)
  have hlong (u : ℝ) (hu₀ : ℓ ≤ u) (hu₁ : u ≤ (P + 2) * ℓ) :
      |u| ≤ (P + 10) * ℓ := by
    rw [abs_of_nonneg (hℓ.le.trans hu₀)]
    linarith only [hu₁, hℓ]
  have hPℓ : 20 * ℓ ≤ P * ℓ := mul_le_mul_of_nonneg_right hP hℓ.le
  have hvLo : |P * ℓ - 4 * γ * H| ≤ (P + 10) * ℓ :=
    hlong _ (by linarith only [hγHℓ, hPℓ, hℓ]) (by linarith only [hγH, hℓ])
  have hvHi : |(P + 1) * ℓ + 4 * γ * H| ≤ (P + 10) * ℓ :=
    hlong _ (by linarith only [hγH, hPℓ, hℓ]) (by linarith only [hγHℓ])
  have hzLo : |P * ℓ| ≤ (P + 10) * ℓ :=
    hlong _ (by linarith only [hPℓ, hℓ]) (by linarith only [hℓ])
  have hzHi : |(P + 1) * ℓ| ≤ (P + 10) * ℓ :=
    hlong _ (by linarith only [hPℓ, hℓ]) (by linarith only [hℓ])
  have hprofile := hΛδε ε ⟨hε.1, he₀⟩ Fr h ℓ H c p θ
    hh hhH hHℓ hleft hright hp hreg htail
  have hprofile_center (u : ℝ) (hu : |u| ≤ (P + 10) * ℓ) :=
    hprofile (gatePt q θ u (σ * K * w)) (by rwa [xi_gatePt]) (by
      rw [hη, gate_abs_center_le hσ (by linarith) (Real.sqrt_nonneg _)]
      nlinarith only [mul_nonneg (show 0 ≤ K by linarith) (Real.sqrt_nonneg (ℓ * H))])
  have hbox (z : Pt 1) (hz : z ∈ gateBox q θ σ K P ℓ H) :=
    have hhbox := gate_box_in_profile_region hz hσ hK hP (hH₂.trans hHle) hw
    hprofile z hhbox.1 hhbox.2
  let T₀ := Fr.D c q + P * ℓ - 2 - γ * H
  let T₁ := Fr.V q - (P + 1) * ℓ - 2 - γ * H
  have hDLo : Fr.D c vLo ≤ Fr.D c q + P * ℓ - 3 * γ * H := by
    have hs := (abs_le.mp (hprofile_center _ hvLo).2.2.1).2
    rw [hxLo] at hs
    linarith only [hs]
  have hVHi : Fr.V vHi ≤ Fr.V q - (P + 1) * ℓ - 3 * γ * H := by
    have hs := (abs_le.mp (hprofile_center _ hvHi).2.2.2).2
    rw [hxHi] at hs
    linarith only [hs]
  have hDLo' : Fr'.D c vLo = Fr.D c vLo := by
    refine (gate_arrival_of_agree Fr Fr' hn ha hb isClosed_cthickening hagree
      (T := T₀) ?_ ?_ (hn ▸ hstrip _ hvLo) ?_).1
    · intro z hz
      have hs := (abs_le.mp (hbox z hz.1).1).1
      have hξ := (gateBox_coordinate_bounds hz.1 hσ (by linarith)).1
      dsimp [T₀]
      linarith only [hs, hξ]
    · intro z hz
      have hs := (abs_le.mp (hbox z hz.1).2.1).1
      have hξ := (gateBox_coordinate_bounds hz.1 hσ (by linarith)).1
      dsimp [T₀]
      linarith only [hs, hξ]
    · dsimp [T₀]
      linarith only [hsep, hDLo]
  have hVHi' : Fr'.V vHi = Fr.V vHi := by
    refine (toTerminal_of_agree Fr Fr' hn isClosed_cthickening hagree (T₁ := T₁)
      ?_ (hn ▸ hstrip _ hvHi)).2 ?_
    · intro z hz
      have hs := (abs_le.mp (hbox z hz.1).2.2.2).1
      have hξ := (gateBox_coordinate_bounds hz.1 hσ (by linarith)).2.1
      dsimp [T₁]
      linarith only [hs, hξ]
    · dsimp [T₁]
      linarith only [hsep, hVHi]
  have hdLo : dist vLo zLo = 4 * γ * H := by
    apply (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).mp
    rw [dist_sq_eq_xi_eta q θ, hxLo, hxzLo]
    change _ + (eta q θ (gatePt q θ _ _) - eta q θ (gatePt q θ _ _))^2 = _
    rw [hη, hη]
    ring
  have hdHi : dist zHi vHi = 4 * γ * H := by
    apply (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).mp
    rw [dist_sq_eq_xi_eta q θ, hxzHi, hxHi]
    change _ + (eta q θ (gatePt q θ _ _) - eta q θ (gatePt q θ _ _))^2 = _
    rw [hη, hη]
    ring
  have hconnLo : Fr'.d vLo zLo ≤ M * (4 * γ * H) := by
    rw [← hdLo]
    exact stripDist_le_mul_dist Fr'.bounds (hstrip _ hvLo) (hstrip _ hzLo)
  have hconnHi : Fr'.d zHi vHi ≤ M * (4 * γ * H) := by
    rw [← hdHi]
    exact stripDist_le_mul_dist Fr'.bounds (hstrip _ hzHi) (hstrip _ hvHi)
  have hroute₀ : Fr'.D c zLo ≤ Fr'.D c vLo + Fr'.d vLo zLo :=
    Fr'.D_le_add c (hstrip _ hzLo) (hstrip _ hvLo)
  have hroute₁ : Fr'.D c zHi ≤ Fr'.D c zLo + Fr'.d zLo zHi :=
    Fr'.D_le_add c (hstrip _ hzHi) (hstrip _ hzLo)
  have hroute₂ : Fr'.V zHi ≤ Fr'.d zHi vHi + Fr'.V vHi :=
    toTerminal_le_add Fr'.bounds (hstrip _ hzHi) (hstrip _ hvHi)
  have hroute₃ : Fr'.U c ≤ Fr'.D c zHi + Fr'.V zHi := Fr'.U_le_D_add_V c (hstrip _ hzHi)
  have hnear : Fr.D c q + Fr.V q ≤ Fr.U c + h := hp.2.1
  change Fr'.d zLo zHi ≤ ℓ - g * H at hcross
  have hsaved : Fr'.U c ≤ Fr.U c + h - g * H + (2 + 8 * M) * γ * H := by
    rw [hDLo'] at hroute₀
    rw [hVHi'] at hroute₂
    linarith only [hroute₀, hroute₁, hroute₂, hroute₃, hconnLo, hconnHi, hcross,
      hDLo, hVHi, hnear, hγH]
  have hγM : (2 + 8 * M) * γ ≤ g / 8 := by
    have hmax := le_max_left M (0 : ℝ)
    have hm := mul_nonneg hγ.le (show 0 ≤ 6 + 8 * (max M 0 - M) by linarith)
    linarith only [hm, hγg]
  linarith only [hsaved, hhH, mul_le_mul_of_nonneg_right hγM hH.le,
    mul_le_mul_of_nonneg_right heg hH.le]

end FPPFluctuations.Gate
