/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.SmallEndpoints
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.SizeCases
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuity at a given tested radius, including the large-error case. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem compact_endpoint_growth {μ : PtNorm 1} {t r c uStar u₀ : ℝ} {L : ℕ}
    (hL₁ : (1 : ℝ) ≤ L) (hrpos : 0 < r) (hQ : 0 < scaleR μ r t) (hc : 0 < c)
    (hqpos : ∀ l : ℝ, 1 ≤ l → 0 < scaleR μ l t)
    (hgrowth : ∀ l s : ℝ, 1 ≤ l → l ≤ s →
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / l) * scaleR μ l t)
    (hscaleU : ∀ l : ℝ, (L : ℝ) ≤ l → scaleU μ l t ≤ uStar / 4) (hu₀ : u₀ ≤ uStar / 4) :
    let η := min (scaleR μ r t) (c * scaleR μ L t)
    0 < η ∧ (∀ l : ℝ, (L : ℝ) ≤ l → η ≤ scaleR μ l t) ∧
    (∀ l : ℝ, (L : ℝ) ≤ l → l ≤ r →
      (l / r) * scaleW μ r t ≤ scaleW μ l t ∧ scaleW μ l t ≤ (uStar / 2 - u₀) * l) ∧
    ∀ l : ℝ, (L : ℝ) ≤ l → scaleR μ (2 * l) t ≤ 2 * scaleR μ l t := by
  intro η
  let Q := scaleR μ r t
  have hη : 0 < η := lt_min hQ (mul_pos hc (hqpos _ hL₁))
  have hηQ (l : ℝ) (hl : (L : ℝ) ≤ l) : η ≤ scaleR μ l t := by
    have hh := Real.one_le_rpow ((one_le_div (zero_lt_one.trans_le hL₁)).mpr hl)
      (by norm_num : 0 ≤ (1 / 10 : ℝ))
    refine (min_le_right ..).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hh) (hqpos _ hL₁).le).trans
      (hgrowth L l hL₁ hl).1
  have hWidth (l : ℝ) (hl : (L : ℝ) ≤ l) (hlr : l ≤ r) :
      (l / r) * scaleW μ r t ≤ scaleW μ l t ∧ scaleW μ l t ≤ (uStar / 2 - u₀) * l := by
    have hlpos := zero_lt_one.trans_le (hL₁.trans hl)
    have hQsq' := pow_le_pow_left₀ hQ.le (hgrowth l r (hL₁.trans hl) hlr).2 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hQsq'
    constructor
    · change l / r * Q ^ 2 ≤ scaleR μ l t ^ 2
      have hh := mul_le_mul_of_nonneg_left hQsq' (show 0 ≤ l / r by positivity)
      rw [← mul_assoc, show l / r * (r / l) = 1 by field_simp [hrpos.ne', hlpos.ne'], one_mul] at hh
      exact hh
    · have hh := hscaleU l hl
      change scaleW μ l t / l ≤ uStar / 4 at hh
      refine ((div_le_iff₀ hlpos).mp hh).trans (mul_le_mul_of_nonneg_right ?_ hlpos.le)
      linarith only [hu₀]
  have hq2 (l : ℝ) (hl : (L : ℝ) ≤ l) : scaleR μ (2 * l) t ≤ 2 * scaleR μ l t := by
    have hlpos := zero_lt_one.trans_le (hL₁.trans hl)
    refine (hgrowth l (2 * l) (hL₁.trans hl) (by linarith)).2.trans ?_
    rw [mul_div_cancel_right₀ _ hlpos.ne']
    have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)).trans
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])
    exact mul_le_mul_of_nonneg_right hs (hqpos _ (hL₁.trans hl)).le
  exact ⟨hη, hηQ, hWidth, hq2⟩

private theorem compact_endpoint_loss {J Jc CI Krel ρ T M p CP ε' K γ : ℝ}
    (hJ : 0 ≤ J) (hJc : 0 < Jc) (hCI : 0 < CI) (hRel : 0 ≤ Krel) (hρ' : ρ < 1)
    (hT : 1 ≤ T) (hM : 0 ≤ M) (hMdef : M = J * T ^ 2) (hp₁ : 1 ≤ p)
    (hCP : 0 < CP) (he' : 0 < ε') (hK : 0 < K) :
    let Kspd := 2 * J * Jc + CI * (2 + 4 * Krel) / (1 - ρ)
    let Jloss := (((1 + ε') * CP * (2 + Kspd) ^ p + 2 * Krel) * K * (2 : ℝ) ^ (γ * p))
    let P := 2 * M * Jc + CI * (2 + 4 * (Krel * T ^ 2)) / (1 - ρ)
    (((1 + ε') * CP * (2 + P) ^ p + 2 * (Krel * T ^ 2)) * K * (2 : ℝ) ^ (γ * p)) ≤
      Jloss * T ^ (2 * p) := by
  intro Kspd Jloss P
  have hp' : 0 < p := zero_lt_one.trans_le hp₁
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hSpd : 0 ≤ Kspd := by
    have hden := sub_pos.mpr hρ'
    dsimp [Kspd]
    positivity
  have hTP : T ^ 2 ≤ T ^ (2 * p) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num; linarith)
  have hP : P ≤ Kspd * T ^ 2 := by
    dsimp [P, Kspd]
    rw [hMdef]
    have hden := sub_pos.mpr hρ'
    field_simp [hden.ne']
    nlinarith only [pow_le_pow_left₀ zero_le_one hT 2,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hT 2) hCI.le]
  have hpow : (2 + P) ^ p ≤ (2 + Kspd) ^ p * T ^ (2 * p) := by
    have hρ'₀ := sub_pos.mpr hρ'
    have hP₀ : 0 ≤ P := by dsimp [P]; positivity
    have hpp : 2 + P ≤ (2 + Kspd) * T ^ 2 := by
      linarith only [hP, pow_le_pow_left₀ zero_le_one hT 2]
    refine (Real.rpow_le_rpow (by positivity) hpp hp'.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 + Kspd) (sq_nonneg T),
      ← Real.rpow_natCast_mul hTp.le]
    norm_num
  have hloss : (((1 + ε') * CP * (2 + P) ^ p + 2 * (Krel * T ^ 2)) * K *
      (2 : ℝ) ^ (γ * p)) ≤ Jloss * T ^ (2 * p) := calc
    _ ≤ (((1 + ε') * CP * ((2 + Kspd) ^ p * T ^ (2 * p)) +
        2 * (Krel * T ^ (2 * p))) * K * (2 : ℝ) ^ (γ * p)) := by gcongr
    _ = _ := by dsimp [Jloss]; ring
  exact hloss

private theorem compact_endpoint_large_error {S S' BA B T Q v L r p k Jloss Ctot Kbound : ℝ}
    (hBA : 0 < BA) (hT : 1 ≤ T) (hQ : 0 < Q) (hBpos : 0 < B) (hrpos : 0 < r)
    (hL : 0 < L) (hv : 0 ≤ v) (hLk : L = k ^ (19 : ℕ)) (hk : 1 ≤ k)
    (hSize : r ≤ 4 * k ^ (21 : ℕ)) (hTP : T ^ 2 ≤ T ^ (2 * p))
    (hCoeff : Ctot * T ^ (2 * p) ≤ Kbound)
    (hCtot : Ctot = max (2 * Jloss) (max (2 * BA * (4 : ℝ) ^ (1 / 20 : ℝ))
      (2 * BA * B ^ (1 / 20 : ℝ))))
    (hdiff : |S' - S| ≤ 2 * BA * T * Q) :
    let Δ := v + L / r
    let δ := Δ ^ (1 / 20 : ℝ)
    k ≤ T ^ 2 ∨ 1 / B ≤ Δ → |S' - S| ≤ Kbound * δ * Q := by
  intro Δ δ hlarge
  have hΔ : 0 < Δ := add_pos_of_nonneg_of_pos hv (div_pos hL hrpos)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have finish (hh : |S' - S| ≤ Ctot * T ^ (2 * p) * δ * Q) : |S' - S| ≤ Kbound * δ * Q :=
    hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hδ) hQ.le)
  have large (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 2 * BA * C₀ ≤ Ctot)
      (hh : 1 ≤ C₀ * T * δ) : |S' - S| ≤ Kbound * δ * Q := by
    have hCtot₀ : 0 ≤ Ctot := (mul_nonneg (by positivity : 0 ≤ 2 * BA) hC₀).trans hC₁
    apply finish
    calc
      _ ≤ 2 * BA * T * Q := hdiff
      _ ≤ (2 * BA * T * Q) * (C₀ * T * δ) := le_mul_of_one_le_right (by positivity) hh
      _ = (2 * BA * C₀) * T ^ 2 * δ * Q := by ring
      _ ≤ _ := by gcongr
  rcases hlarge with hkT | hvlarge
  · exact large _ (by positivity) (hCtot ▸ le_trans (le_max_left ..) (le_max_right ..))
      (by simpa only [δ, Δ, hLk] using compact_large_error_factor hk hrpos hT hkT hv hSize)
  · have hh : 1 ≤ B ^ (1 / 20 : ℝ) * δ := by
      have hh' := Real.rpow_le_rpow (by positivity : 0 ≤ 1 / B) hvlarge
        (by norm_num : 0 ≤ (1 / 20 : ℝ))
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hBpos.le, Real.one_rpow] at hh'
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < B ^ (1 / 20 : ℝ))).mp hh'
    apply large _ (by positivity) (hCtot ▸ (le_max_right ..).trans (le_max_right ..))
    exact hh.trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hT) hδ)

private theorem compact_endpoint_cut_window {L : ℕ} {i' j' : ℤ} {B r Δ : ℝ}
    (hL : 1 ≤ L) (hBpos : 0 < B) (hB : 2 ≤ B) (hrpos : 0 < r)
    (hgap' : 1 / B ≤ ((j' : ℝ) - i') * L / r) (hvsmall : Δ < 1 / B) :
    let ll := ((j' : ℝ) - i') * L
    r / B ≤ ll ∧ i' < j' ∧ Δ < min 1 (ll / r) := by
  intro ll
  have hsep : r / B ≤ ll := by
    have hh : 1 / B ≤ ll / r := hgap'
    calc
      _ = 1 / B * r := by ring
      _ ≤ _ := (le_div_iff₀ hrpos).mp hh
  have hij : i' < j' := by
    by_contra! h
    have hh : (j' : ℝ) - i' ≤ 0 := sub_nonpos.mpr (by exact_mod_cast h)
    exact (div_pos hrpos hBpos).not_ge (hsep.trans (mul_nonpos_of_nonpos_of_nonneg hh (by
      positivity)))
  have hvsmall' : Δ < min 1 (ll / r) := lt_min (hvsmall.trans_le (by
    rw [div_le_one hBpos]; linarith)) (hvsmall.trans_le
      ((le_div_iff₀ hrpos).mpr (by rwa [show 1 / B * r = r / B by ring])))
  exact ⟨hsep, hij, hvsmall'⟩

/-- Assemble the absolute and local endpoint estimates at a tested radius. -/
theorem compact_endpoint_continuity_at_radius
    {μ : PtNorm 1} {t r H a₀ uStar ε' oB γ p CP c K Kglob Krel B₀ BA J Jc CI ρ u₀ gap M T Z CB k :
      ℝ}
    {L : ℕ} {i j : ℤ} {o : Vertex 1} {ω : Config 1}
    {E : ℝ → Vertex 1 → Vertex 1 → ℝ}
    (hL₂ : 2 ≤ L) (hLk : (L : ℝ) = k ^ (19 : ℕ)) (hk : 1 ≤ k)
    (hrpos : 0 < r) (hQ : 0 < scaleR μ r t) (hQsq : scaleR μ r t ^ 2 ≤ r)
    (hSize : r ≤ 4 * k ^ (21 : ℕ))
    (hT : 1 ≤ T) (hBpos : 0 < oB) (hB : 2 ≤ oB) (hBA : 0 < BA)
    (hK : 0 < K) (hCP : 0 < CP) (hp₁ : 1 ≤ p) (hγ : 0 < γ) (hγp : γ * p ≤ 1 / 20)
    (hJ : 0 ≤ J) (hRel : 0 ≤ Krel) (hGlob : 0 ≤ Kglob) (hJc : 0 < Jc) (hCI : 0 < CI)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (he' : 0 < ε') (he'₁ : ε' ≤ 1)
    (hU₀ : u₀ ≤ uStar / 2) (hgap : 0 < gap) (hG : 0 < (1 - ε') * gap)
    (hM : 0 ≤ M) (hMB : oB ≤ M) (hB₀ : 0 < B₀) (hB₀A : BA + 1 ≤ B₀)
    (hMdef : M = J * T ^ 2)
    (hkG : 4 * (B₀ + 3 * Kglob) / ((1 - ε') * gap) ≤ k)
    (hspan' : ((j : ℝ) - i) * L ≤ H * r)
    (htest : TestsWithError μ t L i j (H * r) a₀ (uStar / 2) ε' E ω)
    (hProfile : ∀ l : ℝ, (L : ℝ) ≤ l → ∀ v : ℝ, 0 ≤ profileK μ t l v ∧
      profileK μ t l v ≤ CP * (1 + |v| / scaleW μ l t) ^ p * scaleR μ l t)
    (hAngular : ∀ l v : ℝ, 0 < l → u₀ * l ≤ |v| → gap * l ≤ profileK μ t l v)
    (hWin : ∀ x : Vertex 1, |scaledU o r x| ≤ oB →
      i * L ≤ x.1 - L ∧ x.1 + L ≤ j * L)
    (hErrGlobal : ∀ l : ℝ, (L : ℝ) ≤ l → l ≤ H * r → ∀ x y : Vertex 1,
      |scaledY μ t o r x| ≤ M → |scaledY μ t o r y| ≤ M →
      E l x y ≤ Kglob * T ^ 2 * scaleR μ r t)
    (hErrRel : ∀ l : ℝ, (L : ℝ) ≤ l → ∀ x y : Vertex 1,
      |scaledY μ t o r x| ≤ M → |scaledY μ t o r y| ≤ M →
      E l x y ≤ Krel * T ^ 2 * (1 + r / l) ^ γ * scaleR μ l t)
    (hLower : ∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y), IsLayeredWalk L i j π →
      |scaledY μ t o r x| ≤ M → |scaledY μ t o r y| ≤ M →
        -(Kglob * T ^ 2 * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π)
    (hWcomp : ∀ l : ℝ, (L : ℝ) ≤ l → r / (2 * oB) ≤ l → scaleW μ r t ≤ Jc * scaleW μ l t)
    (hqpos : ∀ l : ℝ, 1 ≤ l → 0 < scaleR μ l t)
    (hqup : ∀ l : ℝ, 1 ≤ l → l ≤ H * r →
      scaleR μ l t ≤ K * (l / r) ^ (1 / 10 : ℝ) * scaleR μ r t)
    (hgrowth : ∀ l s : ℝ, 1 ≤ l → l ≤ s →
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / l) * scaleR μ l t)
    (hc : 0 < c)
    (hscaleU : ∀ l : ℝ, (L : ℝ) ≤ l → scaleU μ l t ≤ uStar / 4)
    (hu₀ : u₀ ≤ uStar / 4)
    (hIter : ∀ l : ℝ, (L : ℝ) ≤ l → ∀ w₁ w₂ A₁ A₂ e₁ e₂ e₃ η : ℝ,
      0 ≤ η → 0 ≤ e₁ → 0 ≤ e₂ → 0 ≤ e₃ → |w₁| ≤ u₀ * l → |w₂| ≤ u₀ * l →
      (1 - ε') * profileK μ t l w₁ - e₁ ≤ A₁ → (1 - ε') * profileK μ t l w₂ - e₂ ≤ A₂ →
      A₁ + A₂ ≤ (1 + ε') * profileK μ t (2 * l) (w₁ + w₂) + e₃ + η →
      |w₁| / scaleW μ l t ≤ ρ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
        CI * (1 + (η + e₁ + e₂ + e₃) / scaleR μ l t))
    (hHeight : ∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y), IsLayeredWalk L i j π →
      |scaledY μ t o r x| ≤ oB → |scaledY μ t o r y| ≤ oB →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B₀ * T * scaleR μ r t →
      ∀ z ∈ π.support, |scaledY μ t o r z| ≤ M) :
    let B := oB
    let Q := scaleR μ r t
    let Y := scaledY μ t o r
    let Kspd := 2 * J * Jc + CI * (2 + 4 * Krel) / (1 - ρ)
    let Jloss := (((1 + ε') * CP * (2 + Kspd) ^ p + 2 * Krel) * K * (2 : ℝ) ^ (γ * p))
    let Ctot := max (2 * Jloss) (max (2 * BA * (4 : ℝ) ^ (1 / 20 : ℝ))
      (2 * BA * B ^ (1 / 20 : ℝ)))
    Ctot * T ^ (2 * p) ≤ CB * (1 + Z) ^ CB →
    ∀ i' j' : ℤ, 1 / B ≤ ((j' - i') * L : ℝ) / r →
      (∀ y w : ℤ, (|scaledU o r (cutSite L i' y)| ≤ B ∧ |Y (cutSite L i' y)| ≤ B) →
        (|scaledU o r (cutSite L j' w)| ≤ B ∧ |Y (cutSite L j' w)| ≤ B) →
        ∃ V : ℝ, cutReduced μ t L ω i' j' y w = (V : EReal) ∧ |V| ≤ BA * T * Q) →
      ∀ y w : ℤ, (|scaledU o r (cutSite L i' y)| ≤ B ∧ |Y (cutSite L i' y)| ≤ B) →
        (|scaledU o r (cutSite L j' w)| ≤ B ∧ |Y (cutSite L j' w)| ≤ B) →
      ∀ y' w' : ℤ, (|scaledU o r (cutSite L i' y')| ≤ B ∧ |Y (cutSite L i' y')| ≤ B) →
        (|scaledU o r (cutSite L j' w')| ≤ B ∧ |Y (cutSite L j' w')| ≤ B) →
      ∀ v : ℝ, |Y (cutSite L i' y') - Y (cutSite L i' y)| ≤ v →
        |Y (cutSite L j' w') - Y (cutSite L j' w)| ≤ v →
      ∀ S S' : ℝ, cutReduced μ t L ω i' j' y w = (S : EReal) →
        cutReduced μ t L ω i' j' y' w' = (S' : EReal) →
        |S' - S| ≤ CB * (1 + Z) ^ CB * (v + L / r) ^ (1 / 20 : ℝ) * Q := by
  dsimp only
  let B := oB
  let Q := scaleR μ r t
  let Y := scaledY μ t o r
  let Kspd := 2 * J * Jc + CI * (2 + 4 * Krel) / (1 - ρ)
  let Jloss := (((1 + ε') * CP * (2 + Kspd) ^ p + 2 * Krel) * K * (2 : ℝ) ^ (γ * p))
  let Ctot := max (2 * Jloss) (max (2 * BA * (4 : ℝ) ^ (1 / 20 : ℝ))
    (2 * BA * B ^ (1 / 20 : ℝ)))
  let G := (1 - ε') * gap
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  intro hCoeff i' j' hgap' habs y w hy hw y' w' hy' hw' v hv₁ hv₂ S S' hS hS'
  have habs' (y w : ℤ)
      (hx : |scaledU o r (cutSite L i' y)| ≤ B ∧ |Y (cutSite L i' y)| ≤ B)
      (hy : |scaledU o r (cutSite L j' w)| ≤ B ∧ |Y (cutSite L j' w)| ≤ B) (V : ℝ)
      (hV : cutReduced μ t L ω i' j' y w = (V : EReal)) : |V| ≤ BA * T * Q := by
    obtain ⟨V', hV', hh⟩ := habs y w hx hy
    rwa [EReal.coe_injective (hV'.symm.trans hV)] at hh
  have hSabs := habs' y w hy hw S hS
  have hS'abs := habs' y' w' hy' hw' S' hS'
  let Δ := v + (L : ℝ) / r
  let δ := Δ ^ (1 / 20 : ℝ)
  have hv : 0 ≤ v := (abs_nonneg _).trans hv₁
  have hΔ : 0 < Δ := add_pos_of_nonneg_of_pos hv (div_pos (zero_lt_one.trans_le hL₁) hrpos)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hTP : T ^ 2 ≤ T ^ (2 * p) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num; linarith)
  have hT₂ : T ≤ T ^ 2 := by nlinarith only [mul_nonneg hTp.le (sub_nonneg.mpr hT)]
  change |S' - S| ≤ CB * (1 + Z) ^ CB * δ * Q
  have finish (hh : |S' - S| ≤ Ctot * T ^ (2 * p) * δ * Q) :
      |S' - S| ≤ CB * (1 + Z) ^ CB * δ * Q :=
    hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hδ) hQ.le)
  have hdiff : |S' - S| ≤ 2 * BA * T * Q := by
    linarith only [abs_sub S' S, hSabs, hS'abs]
  have large := compact_endpoint_large_error hBA hT hQ hBpos hrpos
    (zero_lt_one.trans_le hL₁) hv hLk hk hSize hTP hCoeff (rfl : Ctot = _) hdiff
  by_cases hkT : k ≤ T ^ 2
  · exact large (Or.inl hkT)
  by_cases hvsmall : Δ < 1 / B
  swap
  · exact large (Or.inr (le_of_not_gt hvsmall))
  obtain ⟨hsep, hij, hvsmall'⟩ := compact_endpoint_cut_window
    (by omega : 1 ≤ L) hBpos hB hrpos hgap' hvsmall
  let ll := ((j' : ℝ) - i') * L
  have hLZ : 0 < (L : ℤ) := by omega
  have hi : i ≤ i' := le_of_mul_le_mul_right ((hWin _ hy.1).1.trans (by
    change i' * (L : ℤ) - L ≤ i' * L
    omega)) hLZ
  have hj : j' ≤ j := le_of_mul_le_mul_right ((show j' * (L : ℤ) ≤
    (cutSite L j' w).1 + L by change j' * (L : ℤ) ≤ j' * L + L; omega).trans
      (hWin _ hw.1).2) hLZ
  let η := min Q (c * scaleR μ L t)
  obtain ⟨hη, hηQ, hWidth, hq2⟩ :=
    compact_endpoint_growth hL₁ hrpos hQ hc hqpos hgrowth hscaleU hu₀
  have hsmall' : (B₀ * T * Q) + 2 * (Kglob * T ^ 2 * Q) + Kglob * T ^ 2 * Q <
      (1 - ε') * gap * L := by
    have hh := compact_cost_small_vs_layer hk
      hQ.le (le_of_not_ge hkT) (by positivity : 0 < B₀ + 3 * Kglob) hG hkG hSize hQsq
    have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT₂ hB₀.le) hQ.le
    simpa only [G, hLk] using (show
      B₀ * T * Q + 2 * (Kglob * T ^ 2 * Q) + Kglob * T ^ 2 * Q < G * (k : ℝ) ^ 19 by
      linarith only [hh, hh'])
  have hOne {y w y' w' : ℤ}
      (hy : |scaledU o r (cutSite L i' y)| ≤ B ∧ |Y (cutSite L i' y)| ≤ B)
      (hw : |scaledU o r (cutSite L j' w)| ≤ B ∧ |Y (cutSite L j' w)| ≤ B)
      (hy' : |Y (cutSite L i' y')| ≤ B) (hw' : |Y (cutSite L j' w')| ≤ B)
      (hv₁ : |Y (cutSite L i' y') - Y (cutSite L i' y)| ≤ v)
      (hv₂ : |Y (cutSite L j' w') - Y (cutSite L j' w)| ≤ v)
      {S S₁ S₂ : ℝ} (hS : cutReduced μ t L ω i' j' y w = (S : EReal))
      (hS₁ : cutReduced μ t L ω i' j' y' w = (S₁ : EReal))
      (hS₂ : cutReduced μ t L ω i' j' y w' = (S₂ : EReal)) :
      S₁ - S ≤ Jloss * T ^ (2 * p) * δ * Q ∧ S₂ - S ≤ Jloss * T ^ (2 * p) * δ * Q := by
    have hb' (π : (latticeGraph 1).Walk (cutSite L i' y) (cutSite L j' w))
        (hπ : IsLayeredWalk L i' j' π) (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
          S + η) :
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B₀ * T * Q ∧
          ∀ x ∈ π.support, |Y x| ≤ M := by
      have hSbound := (le_abs_self S).trans (habs' y w hy hw S hS)
      have hcost' : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B₀ * T * Q := by
        have hηQ := min_le_left Q (c * scaleR μ L t)
        have hB := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB₀A hTp.le) hQ.le
        linarith only [hcost, hSbound, hηQ, hB, le_mul_of_one_le_left hQ.le hT]
      exact ⟨hcost', hHeight π (hπ.mono hi hj) hy.2 hw.2 hcost'⟩
    have hqpos' (l : ℝ) (hl : (L : ℝ) ≤ l) : 0 < scaleR μ l t := hqpos l (hL₁.trans hl)
    have hqup' (l : ℝ) (hl : (L : ℝ) ≤ l) (hl' : l ≤ H * r) :
        scaleR μ l t ≤ K * (l / r) ^ (1 / 10 : ℝ) * Q := hqup l (hL₁.trans hl) hl'
    have hTest' := compact_small_endpoint_changes hL₂ hrpos hQ
      (mul_nonneg hRel (sq_nonneg T)) hK.le hCP.le hM hJc.le he'.le (he'₁)
      hγ.le hp₁ hγp hη hρ hρ' hCI hU₀ hgap hsmall' hspan' htest
      hProfile hAngular
      (fun l hl hl' x y hx hy => ⟨hErrGlobal l hl hl' x y hx hy, hErrRel l hl x y hx hy⟩)
      hLower hqpos' hηQ hq2 hqup' hWidth (fun l hl w₁ w₂ A₁ A₂ e₁ e₂ e₃ =>
        hIter l hl w₁ w₂ A₁ A₂ e₁ e₂ e₃ η hη.le) hi hij hj
      (fun l hl hll => hWcomp l hl ((show r / (2 * B) ≤ ll / 2 by
        rw [show r / (2 * B) = (r / B) / 2 by ring]; exact div_le_div_of_nonneg_right hsep (by
          norm_num)).trans hll))
      hvsmall' (hy.2.trans hMB) (hw.2.trans hMB) (hy'.trans hMB) (hw'.trans hMB)
      hv₁ hv₂ hS hS₁ hS₂ hb'
    have hloss := compact_endpoint_loss (γ := γ) hJ hJc hCI hRel hρ' hT hM hMdef
      hp₁ hCP he' hK
    have hloss' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hloss hδ) hQ.le
    exact ⟨hTest'.1.trans hloss', hTest'.2.trans hloss'⟩
  obtain ⟨Sm, hSm, _⟩ := habs y' w hy' hw
  obtain ⟨Sn, hSn, _⟩ := habs y w' hy hw'
  have h₁ := (hOne hy hw hy'.2 hw'.2 hv₁ hv₂ hS hSm hSn).1
  have h₂ := (hOne hy' hw hy.2 hw'.2 (by rwa [abs_sub_comm]) hv₂ hSm hS hS').2
  have h₃ := (hOne hy' hw' hy.2 hw.2 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
    hS' hSn hSm).2
  have h₄ := (hOne hy' hw hy.2 hw.2 (by rwa [abs_sub_comm]) (by simpa using hv)
    hSm hS hSm).1
  apply finish
  have habs : |S' - S| ≤ 2 * Jloss * T ^ (2 * p) * δ * Q :=
    abs_le.mpr ⟨by linarith only [h₃, h₄], by linarith only [h₁, h₂]⟩
  exact habs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) hδ) hQ.le)

end FPPCurvature
