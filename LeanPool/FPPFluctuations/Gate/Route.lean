/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Route.Costs
import LeanPool.FPPFluctuations.Gate.Route.Geometry
import LeanPool.FPPFluctuations.Gate.Curves
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import Mathlib.Tactic.Linarith

/-! # Access to the low crossing (growth.tex, l.622–645) -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

private theorem route_eta_error_le {C A Λ ℓ H η : ℝ} (hC : 0 ≤ C) (hΛ : 0 < Λ)
    (hℓ : 0 < ℓ) (hH : 0 ≤ H) (hA : C * A ^ 2 ≤ Λ)
    (hη : |η| ≤ A * Real.sqrt (ℓ * H)) : C * η ^ 2 / (Λ * ℓ) ≤ H := by
  have hs : η ^ 2 ≤ A ^ 2 * (ℓ * H) := by
    simpa only [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hℓ.le hH)] using
      pow_le_pow_left₀ (abs_nonneg _) hη 2
  apply (div_le_iff₀ (mul_pos hΛ hℓ)).2
  calc
    C * η ^ 2 ≤ C * (A ^ 2 * (ℓ * H)) := mul_le_mul_of_nonneg_left hs hC
    _ = (C * A ^ 2) * (ℓ * H) := by ring
    _ ≤ Λ * (ℓ * H) := mul_le_mul_of_nonneg_right hA (mul_nonneg hℓ.le hH)
    _ = H * (Λ * ℓ) := by ring

private theorem route_width_le_length {K ℓ H : ℝ} (hK : 0 ≤ K) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hscaled : 4 * K ^ 2 * H ≤ ℓ) : 2 * K * Real.sqrt (ℓ * H) ≤ ℓ := by
  apply (pow_le_pow_iff_left₀ (mul_nonneg (mul_nonneg (by norm_num) hK)
    (Real.sqrt_nonneg _)) hℓ.le two_ne_zero).1
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hℓ.le hH)]
  have hs := mul_le_mul_of_nonneg_left hscaled hℓ.le
  nlinarith only [hs]

private theorem route_good_total {m M g ϑ H c : ℝ} (Fr Fr' : Frame m M)
    (hg : 0 < g) (hϑ : ϑ < g / (100 * (1 + 2 * M))) (hH : 0 < H)
    (hlarge : 4 ≤ g * H) (hsave : Fr'.U c ≤ Fr.U c - 3 * g * H / 4)
    {T : ℝ} (hT : T ≤ Fr'.U c + (1 + 2 * M) * (ϑ * H) + 1) :
    T < Fr.U c := by
  have hM := Fr.bounds.upper_pos
  have hband := (lt_div_iff₀ (show 0 < 100 * (1 + 2 * M) by positivity)).1 hϑ
  have h1 := mul_lt_mul_of_pos_right hband hH
  have h2 := mul_pos hg hH
  nlinarith only [h1, h2, hlarge, hsave, hT]

private theorem route_from_profiles {m M : ℝ} (Fr Fr' : Frame m M) {c : ℝ}
    (γ : RectifiableCurve (Pt 1)) (i : Bool)
    {p : Pt 1} {θ σ K P ℓ H Λ δ C₂ B₂ : ℝ}
    (hn : Fr'.n = Fr.n) (h0 : γ.toFun 0 = source Fr i)
    (hterminal : γ.toFun 1 ∈ terminal Fr.n)
    (hstrip : ∀ s ∈ Icc (0 : ℝ) 1, γ.toFun s ∈ strip Fr.n)
    (hfast : startTime c i + curveCost Fr' γ < Fr.U c)
    (hp : p ∈ strip Fr.n)
    (hσ : σ ∈ ({-1, 1} : Finset ℝ))
    (hagree : ∀ x ∉ gateBox p θ σ K P ℓ H, Fr'.σ x = Fr.σ x)
    (hlower : ∀ x ∈ gateBox p θ σ K P ℓ H, ∀ y ∈ gateBox p θ σ K P ℓ H,
      dist x y - B₂ * H ≤ Fr'.d x y)
    (hreg : Regular Fr p Λ ℓ δ H)
    (hprofile : ∀ x : Pt 1, dist x p ≤ Λ * ℓ / 3 →
      |Fr.D c x - Fr.D c p - xi p θ x| + |Fr.V x - Fr.V p + xi p θ x| ≤
        C₂ * (H / (4 * C₂) + H / (4 * C₂) + eta p θ x ^ 2 / (Λ * ℓ)))
    (hprofile' : ∀ x : Pt 1, dist x p ≤ Λ * ℓ / 3 →
      |Fr.D c x - Fr.D c p - xi p θ x| ≤ C₂ * (2 * H + eta p θ x ^ 2 / (Λ * ℓ)))
    (hC₂ : 0 < C₂) (hB₂ : 1 ≤ B₂) (hK : 2 ≤ K) (hP : 20 ≤ P)
    (hΛ₀ : 3 * (P + 8) ≤ Λ) (hΛ₁ : 40 * C₂ ≤ Λ) (hΛ₂ : 80 * C₂ * K ^ 2 ≤ Λ)
    (hK₀ : 4 * (Real.sqrt (20 * (B₂ + 2 + 2 * C₂) + 2) + 2) ≤ K)
    (hδ : δ ≤ 1) (hℓ : 2 < ℓ) (hH : 0 < H)
    (hw : 2 ≤ Real.sqrt (ℓ * H)) (hKw : 2 * K * Real.sqrt (ℓ * H) ≤ ℓ)
    (hsmall : (B₂ + 2 + 2 * C₂ + 1) * H ≤ ℓ) (hface : 3 * Λ * ℓ ≤ Pt.lon p) :
    ∃ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ offsetSeg p θ σ K P ℓ H ∧
      startTime c i + arcCost Fr' γ t ≤ Fr.D c p + (P + 1) * ℓ + 2 + (B₂ + 1) * H := by
  let C₃ := B₂ + 2 + 2 * C₂
  let C₄ := Real.sqrt (20 * C₃ + 2)
  let w := Real.sqrt (ℓ * H)
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; linarith only [hB₂, hC₂]
  have hC₄ : 0 ≤ C₄ := Real.sqrt_nonneg _
  have hΛ : 0 < Λ := by linarith only [hP, hΛ₀]
  have hℓ₀ : 0 < ℓ := by linarith only [hℓ]
  have hΛℓ := mul_le_mul_of_nonneg_right hΛ₀ hℓ₀.le
  have hbulk : (P + 8) * ℓ ≤ Λ * ℓ / 3 := by linarith only [hΛℓ]
  have hball : Λ * ℓ / 3 ≤ 2 * Λ * ℓ := by
    linarith only [mul_nonneg hΛ.le hℓ₀.le]
  have hbox (x : Pt 1) (hx : x ∈ gateBox p θ σ K P ℓ H) :=
    route_gateBox_bounds hx hσ hK hP hℓ.le hw hKw
  have hboxdist (x : Pt 1) (hx : x ∈ gateBox p θ σ K P ℓ H) : dist x p ≤ Λ * ℓ / 3 :=
    (hbox x hx).2.2.2.2.trans (by linarith only [hbulk, hℓ])
  obtain ⟨a, ha, haz, hprefix, b, _, hbz, hcost⟩ :=
    route_exists_visit_cost_bounds Fr Fr' hn isClosed_cthickening hagree c i γ h0 hterminal hstrip
      hfast
  let z := γ.toFun a
  let z' := γ.toFun b
  have hV : Fr.V p - xi p θ z' - H ≤ Fr.V z' := by
    have haff := hprofile z' (hboxdist z' hbz)
    have hη := route_eta_error_le (show 0 ≤ 2 * C₂ by positivity) hΛ hℓ₀ hH.le
      (show (2 * C₂) * (2 * K) ^ 2 ≤ Λ by
        have hKsq := mul_nonneg hC₂.le (sq_nonneg K)
        nlinarith only [hKsq, hΛ₂]) (hbox z' hbz).2.2.2.1
    have hHid : C₂ * (H / (4 * C₂) + H / (4 * C₂)) = H / 2 := by
      field_simp
      norm_num
    have hη' : C₂ * (eta p θ z' ^ 2 / (Λ * ℓ)) ≤ H / 2 := by
      rw [mul_div_assoc] at hη
      linarith only [hη]
    have hV₁ := (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) haff)).1
    rw [mul_add, hHid] at hV₁
    linarith only [hV₁, hη']
  have hmid : xi p θ z' - xi p θ z - B₂ * H ≤ Fr'.d z z' := by
    have hdist := (le_abs_self _).trans (route_abs_xi_sub_le_dist p θ z' z)
    rw [dist_comm] at hdist
    exact (sub_le_sub_right hdist _).trans (hlower z haz z' hbz)
  have hentry : startTime c i + arcCost Fr' γ a ≤ Fr.D c p + xi p θ z + (B₂ + 1) * H := by
    have hU := Fr.U_le_D_add_V c hp
    change arcCost Fr' γ a + Fr'.d z z' + Fr.V z' ≤ curveCost Fr' γ at hcost
    linarith only [hfast, hU, hcost, hmid, hV]
  have hdev (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) (hd : dist (γ.toFun s) z ≤ 5 * ℓ) :
      dist z (γ.toFun s) - (xi p θ z - xi p θ (γ.toFun s)) ≤
        C₃ * H + C₂ * eta p θ (γ.toFun s) ^ 2 / (Λ * ℓ) := by
    let u := γ.toFun s
    have hu : dist u p ≤ Λ * ℓ / 3 := by
      have htri := dist_triangle u z p
      linarith only [htri, hd, (hbox z haz).2.2.2.2, hbulk]
    have hreg₁ := abs_le.mp (hreg u (mem_closedBall.mpr (hu.trans hball)) z
      (mem_closedBall.mpr ((hboxdist z haz).trans hball)))
    have hD := (abs_le.mp (hprofile' u hu)).1
    have hbound := hprefix s hs
    have hδH := mul_le_mul_of_nonneg_right hδ hH.le
    rw [dist_comm u z] at hreg₁
    change Fr.D c u + Fr.d u z ≤ startTime c i + arcCost Fr' γ a at hbound
    change dist z u - (xi p θ z - xi p θ u) ≤
      (B₂ + 2 + 2 * C₂) * H + C₂ * eta p θ u ^ 2 / (Λ * ℓ)
    rw [mul_div_assoc]
    rw [mul_add] at hD
    linarith only [hreg₁.1, hD, hbound, hentry, hδH]
  have hacross (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) (hd : dist (γ.toFun s) z ≤ 5 * ℓ) :
      |eta p θ (γ.toFun s) - eta p θ z| ≤ C₄ * w :=
    route_across_of_deviation hC₂ hC₃ hΛ hℓ₀ hH hΛ₁ hΛ₂ (hbox z haz).2.2.2.1
      ((dist_comm _ _).le.trans hd) (hdev s hs hd)
  have hback (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) (hd : dist (γ.toFun s) z = 5 * ℓ) :
      xi p θ (γ.toFun s) ≤ xi p θ z - 4 * ℓ := by
    let u := γ.toFun s
    have hη : |eta p θ u| ≤ 3 * K * w := by
      have htri := abs_add_le (eta p θ u - eta p θ z) (eta p θ z)
      rw [sub_add_cancel] at htri
      have hK' : C₄ ≤ K := by linarith only [hK₀, hC₄]
      have hprod := mul_le_mul_of_nonneg_right hK' (Real.sqrt_nonneg (ℓ * H))
      linarith only [htri, hacross s hs hd.le, (hbox z haz).2.2.2.1, hprod]
    have herr := route_eta_error_le hC₂.le hΛ hℓ₀ hH.le
      (show C₂ * (3 * K) ^ 2 ≤ Λ by
        have hKsq := mul_nonneg hC₂.le (sq_nonneg K)
        nlinarith only [hKsq, hΛ₂]) hη
    have hdeviation := hdev s hs hd.le
    rw [dist_comm z, hd] at hdeviation
    change (C₃ + 1) * H ≤ ℓ at hsmall
    linarith only [herr, hdeviation, hsmall]
  have hsource : 5 * ℓ < dist (γ.toFun 0) z := by
    have hl : Pt.lon (γ.toFun 0) = 0 := by
      rw [h0]
      cases i <;> rfl
    have hdist : Pt.lon p ≤ dist (γ.toFun 0) p :=
      Proofs.Labels.le_dist_of_lon_sub hp.1 (by rw [hl, sub_zero])
    have htri := dist_triangle (γ.toFun 0) z p
    have hPℓ : 20 * ℓ ≤ P * ℓ := mul_le_mul_of_nonneg_right hP hℓ₀.le
    linarith only [hface, hdist, htri, hΛℓ, (hbox z haz).2.2.2.2, hPℓ, hℓ]
  have hK' : 2 * (C₄ + 2) ≤ K := by linarith only [hK₀, hC₄]
  obtain ⟨t, ht, hoff⟩ := route_exists_offset γ ha hℓ hK' hw hsource
    (hbox z haz).1 (hbox z haz).2.1 (hbox z haz).2.2.1 hacross hback
  refine ⟨t, ⟨ht.1, ht.2.le.trans ha.2⟩, hoff, ?_⟩
  have hmono := arcCost_mono Fr' γ ht.2.le
  linarith only [hmono, hentry, (hbox z haz).2.1]

/-- Access to the offset segment, using the exact statements of the two sibling estimates. -/
theorem route_of_regular_of_aff_of_save (m M : ℝ)
    (haff : ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (Fr : Frame m M) (h ℓ H Λ δ c : ℝ) (p : ℤ × ℤ) (θ : ℝ),
      1 ≤ h → h ≤ ℓ → 1 ≤ Λ → Λ ≤ ℓ →
      3 * Λ * ℓ ≤ Pt.lon (label p) → 3 * Λ * ℓ ≤ Fr.n - Pt.lon (label p) →
      Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
      ∀ x : Pt 1, dist x (label p) ≤ Λ * ℓ / 3 →
        |Fr.A x - Fr.D c (label p) - xi (label p) θ x| +
            |Fr.V x - Fr.V (label p) + xi (label p) θ x| ≤
          C₂ * (h + δ * H + eta (label p) θ x ^ 2 / (Λ * ℓ)) ∧
        |Fr.B x + c - Fr.D c (label p) - xi (label p) θ x| +
            |Fr.V x - Fr.V (label p) + xi (label p) θ x| ≤
          C₂ * (h + δ * H + eta (label p) θ x ^ 2 / (Λ * ℓ)) ∧
        |Fr.D c x - Fr.D c (label p) - xi (label p) θ x| +
            |Fr.V x - Fr.V (label p) + xi (label p) θ x| ≤
          C₂ * (h + δ * H + eta (label p) θ x ^ 2 / (Λ * ℓ)))
    (hsave : ∀ g : ℝ, 0 < g → ∀ K P : ℝ, 2 ≤ K → 20 ≤ P →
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
        Fr'.U c ≤ Fr.U c - 3 * g * H / 4) : ∀ g ϑ B₂ : ℝ, 0 < g → 0 < ϑ →
    ϑ < g / (100 * (1 + 2 * M)) → 1 ≤ B₂ →
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ P : ℝ, 20 ≤ P →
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
        (∀ x ∈ gateBox (label p) θ σ K P ℓ H, ∀ y ∈ gateBox (label p) θ σ K P ℓ H,
          dist x y - B₂ * H ≤ Fr'.d x y) →
        ∀ (i : Bool) (γ : RectifiableCurve (Pt 1)), γ.toFun 0 = source Fr i →
          γ.toFun 1 ∈ terminal Fr.n → (∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) →
          startTime c i + curveCost Fr' γ ≤ Fr'.U c + (1 + 2 * M) * (ϑ * H) + 1 →
          ∃ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ offsetSeg (label p) θ σ K P ℓ H ∧
            startTime c i + arcCost Fr' γ t ≤
              Fr.D c (label p) + (P + 1) * ℓ + 2 + (B₂ + 1) * H := by
  obtain ⟨C₂, hC₂, haff⟩ := haff
  intro g ϑ B₂ hg _hϑ hband hB₂
  let C₃ := B₂ + 2 + 2 * C₂
  let C₄ := Real.sqrt (20 * C₃ + 2)
  refine ⟨max (4 * (C₄ + 2)) 2, ?_⟩
  intro K hK P hP
  obtain ⟨Λsave, hsave⟩ := hsave g hg K P (le_max_right _ _ |>.trans hK) hP
  refine ⟨max Λsave (max 1 (max (3 * (P + 8)) (max (40 * C₂) (80 * C₂ * K ^ 2)))), ?_⟩
  intro Λ hΛ
  simp only [max_le_iff] at hΛ
  obtain ⟨δsave, hδsave, hsave⟩ := hsave Λ hΛ.1
  refine ⟨min δsave (min 1 (1 / (4 * C₂))), by positivity, ?_⟩
  intro δ hδ
  have hδle := hδ.2
  simp only [le_min_iff] at hδle
  obtain ⟨εsave, hεsave, hsave⟩ := hsave δ ⟨hδ.1, hδle.1⟩
  have hK₂ : 2 ≤ K := (le_max_right _ _).trans hK
  have hK₀ : 4 * (C₄ + 2) ≤ K := (le_max_left _ _).trans hK
  have hΛ₁ : 1 ≤ Λ := hΛ.2.1
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ₁
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; linarith only [hB₂, hC₂]
  refine ⟨min εsave (min (1 / 3) (min (1 / (3 * Λ)) (min (1 / (4 * K ^ 2))
    (min (1 / (C₃ + 1)) (min (1 / (4 * C₂)) (g / 4)))))), by positivity, ?_⟩
  intro ε hε
  have hεle := hε.2
  simp only [le_min_iff] at hεle
  obtain ⟨hεs, hεthird, hεΛ, hεK, hεC₃, hεC₂, hεg⟩ := hεle
  intro Fr h ℓ H c p θ σ hh hhH hHℓ hleft hright hcontact hreg htail hσ Fr' hn ha hb
    hagree hlow hlower i γ h0 hterminal hstrip hnear
  have hε₀ := hε.1
  have hH : 0 < H := by
    by_contra! h
    linarith only [hh, hhH, mul_nonpos_of_nonneg_of_nonpos hε₀.le h]
  have hℓ : 0 < ℓ := by
    by_contra! h
    linarith only [hH, hHℓ, mul_nonpos_of_nonneg_of_nonpos hε₀.le h]
  have hH₃ : 3 ≤ H := by
    have := mul_le_mul_of_nonneg_right hεthird hH.le
    linarith only [this, hh, hhH]
  have hHℓ' : H ≤ ℓ := by
    have := mul_le_mul_of_nonneg_right hεthird hℓ.le
    linarith only [this, hHℓ, hℓ]
  have hw : 2 ≤ Real.sqrt (ℓ * H) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.sqrt_nonneg _) two_ne_zero).1
    rw [Real.sq_sqrt (mul_nonneg hℓ.le hH.le)]
    have hp := mul_le_mul hH₃ (hH₃.trans hHℓ') (by norm_num : (0 : ℝ) ≤ 3) hH.le
    nlinarith only [hp]
  have hKw : 2 * K * Real.sqrt (ℓ * H) ≤ ℓ := by
    apply route_width_le_length (by linarith only [hK₂]) hℓ hH.le
    have hεK' := (le_div_iff₀ (show 0 < 4 * K ^ 2 by positivity)).1 hεK
    calc
      4 * K ^ 2 * H ≤ 4 * K ^ 2 * (ε * ℓ) :=
        mul_le_mul_of_nonneg_left hHℓ (by positivity)
      _ = (ε * (4 * K ^ 2)) * ℓ := by ring
      _ ≤ ℓ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hεK' hℓ.le
  have hε₃Λ : ε * (3 * Λ) ≤ 1 := (le_div_iff₀ (by positivity)).1 hεΛ
  have hΛℓ : Λ ≤ ℓ := by
    have hεℓ := mul_le_mul_of_nonneg_left hHℓ' hε₀.le
    have hεΛ' : ε * Λ ≤ ε * ℓ := by linarith only [hε₃Λ, hh, hhH, hεℓ]
    exact le_of_mul_le_mul_left hεΛ' hε₀
  have hfaces (d : ℝ) (hd : ℓ ≤ ε * d) : 3 * Λ * ℓ ≤ d := by
    have hdpos : 0 ≤ d := by
      by_contra! h
      linarith only [hℓ, hd, mul_nonpos_of_nonneg_of_nonpos hε₀.le h.le]
    calc
      3 * Λ * ℓ ≤ (3 * Λ) * (ε * d) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (ε * (3 * Λ)) * d := by ring
      _ ≤ d := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hε₃Λ hdpos
  have hscale : (C₃ + 1) * H ≤ ℓ := by
    have ht := (le_div_iff₀ (show 0 < C₃ + 1 by positivity)).1 hεC₃
    calc
      _ ≤ (C₃ + 1) * (ε * ℓ) := mul_le_mul_of_nonneg_left hHℓ (by positivity)
      _ = (ε * (C₃ + 1)) * ℓ := by ring
      _ ≤ ℓ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht hℓ.le
  have hlarge : 4 ≤ g * H := by
    have := mul_le_mul_of_nonneg_right hεg hH.le
    linarith only [this, hh, hhH]
  have hsave' := hsave ε ⟨hε₀, hεs⟩ Fr h ℓ H c p θ σ hh hhH hHℓ hleft hright
    hcontact hreg htail hσ Fr' hn ha hb hagree hlow
  have hfast := route_good_total Fr Fr' hg hband hH hlarge hsave' hnear
  have hAff (x : Pt 1) (hx : dist x (label p) ≤ Λ * ℓ / 3) :=
    (haff Fr h ℓ H Λ δ c p θ hh (by
      have hhH' := mul_le_mul_of_nonneg_right hεthird hH.le
      linarith only [hhH, hhH', hHℓ', hH]) hΛ₁ hΛℓ (hfaces _ hleft) (hfaces _ hright)
      hcontact hreg htail x hx).2.2
  have hhsmall : h ≤ H / (4 * C₂) := by
    have := mul_le_mul_of_nonneg_right hεC₂ hH.le
    simpa only [one_div_mul_eq_div] using hhH.trans this
  have hδsmall : δ * H ≤ H / (4 * C₂) := by
    simpa only [one_div_mul_eq_div] using mul_le_mul_of_nonneg_right hδle.2.2 hH.le
  refine route_from_profiles Fr Fr' γ i hn h0 hterminal hstrip hfast hcontact.1 hσ hagree
    hlower hreg ?_ ?_ hC₂ hB₂ hK₂ hP hΛ.2.2.1 hΛ.2.2.2.1 hΛ.2.2.2.2 hK₀
    hδle.2.1 (by linarith only [hH₃, hHℓ']) hH hw hKw hscale (hfaces _ hleft)
  · intro x hx
    exact (hAff x hx).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add hhsmall hδsmall) _) hC₂.le)
  · intro x hx
    have hhH' := mul_le_mul_of_nonneg_right hεthird hH.le
    have hδH' := mul_le_mul_of_nonneg_right hδle.2.1 hH.le
    have hsum : h + δ * H ≤ 2 * H := by linarith only [hhH, hhH', hδH', hH]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((hAff x hx).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left hsum _) hC₂.le))

end FPPFluctuations.Gate
