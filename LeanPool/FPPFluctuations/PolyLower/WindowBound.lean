/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.PolyLower.BadPaths
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.Approximation

/-! # Deterministic upper bounds for the total change in the window -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper IsotropicVariance.Infra
open IsotropicVariance.Paper.Proofs.Classical
open FPPFluctuations.Strip
open MeasureTheory Set Metric
open scoped ENNReal

namespace FPPFluctuations.PolyLower

universe u

/-- The exception where a one-optimal route leaves the transverse band. -/
def polyEscapeEvent (X : Setting.{u} 1) (n : ℝ) : Set X.Ω :=
  {ω | ∃ γ : RectifiableCurve (Pt 1), IsOneOptimal (X.ρ ω) univ 0 (n • e₁) γ ∧
    ∃ t ∈ Icc (0 : ℝ) 1, n ^ ((9 : ℝ) / 10) < |trv (γ.toFun t)|}

/-- The linear length bound for the old near-optimal curve. -/
def polyLengthFactor (m M : ℝ) : ℝ := (M + 1) / m

/-- The coefficient of `n/r` in the count of visited balls. -/
def polyVisitFactor (m M : ℝ) : ℝ := 43 ^ 2 * (10 * polyLengthFactor m M + 2)

/-- The coefficient of `r` in the gain from a close passage. -/
def polySaving (m M κ : ℝ) : ℝ := κ * (m / (2 * M))

/-- The coefficient of `r` in the upper bound at a bad center. -/
def polyBadCost (m M : ℝ) : ℝ := (M / m) * (4 * M + 1)

/-- The coefficient of `n` in the upper bound on the total change. -/
def polyWindowCost (m M κ δ : ℝ) : ℝ :=
  polySaving m M κ / 64 + 2 * δ * polyVisitFactor m M +
    (polyBadCost m M + polySaving m M κ) * polyVisitFactor m M

private theorem poly_curve_length_le (X : Setting.{u} 1)
    {m M ε n : ℝ} (hm : 0 < m) (hn : 1 ≤ n) (hε : ε ≤ 1) (ω : X.Ω)
    (hX : ∀ x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (γ : RectifiableCurve (Pt 1))
    (hNear : (γ.cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal ≤
      X.passTime ω 0 (n • e₁) + ε) :
    γ.length.toReal ≤ polyLengthFactor m M * n := by
  have hn0 := zero_le_one.trans hn
  have hDist : dist (0 : Pt 1) (n • e₁) = n := by
    rw [dist_zero_left, norm_smul, norm_e₁, mul_one, Real.norm_of_nonneg hn0]
  have hUpper : X.passTime ω 0 (n • e₁) ≤ M * dist 0 (n • e₁) :=
    (TimeConstant.passage_bounds hm.le hX _ _).2
  rw [hDist] at hUpper
  have hLower := ENNReal.toReal_mono (setting_curve_cost_ne_top X ω γ)
    (γ.mul_length_le_cost (fun x => ENNReal.ofReal_le_ofReal (hX x).1))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le] at hLower
  rw [polyLengthFactor, div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith only [hLower, hNear, hUpper, hε, hn]

private theorem poly_isOneOptimal_of_near (X : Setting.{u} 1) {n ε : ℝ}
    (ω : X.Ω) (γ : RectifiableCurve (Pt 1))
    (h0 : γ.toFun 0 = 0) (h1 : γ.toFun 1 = n • e₁) (hε : ε ≤ 1)
    (hNear : (γ.cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal ≤
      X.passTime ω 0 (n • e₁) + ε) :
    IsOneOptimal (X.ρ ω) univ 0 (n • e₁) γ := by
  refine ⟨h0, h1, fun _ _ => mem_univ _, ?_⟩
  have heq : restrictedPassageTime (X.ρ ω) univ 0 (n • e₁) = X.passTime ω 0 (n • e₁) := by
    simp [restrictedPassageTime, Setting.passTime, IsotropicVariance.passageTime]
  rw [heq, ← ENNReal.ofReal_toReal (setting_curve_cost_ne_top X ω γ)]
  exact ENNReal.ofReal_le_ofReal (hNear.trans (add_le_add le_rfl hε))

private theorem poly_sum_extend {α : Type*} (s : Finset α) (v : s → ℝ) (g : α → ℝ)
    (hg : ∀ i : s, v i = g i) : (∑ i, v i) = ∑ i ∈ s, g i := by
  calc
    _ = ∑ i : s, g i := Finset.sum_congr rfl fun i _ => hg i
    _ = _ := by rw [Finset.univ_eq_attach, Finset.sum_attach]

/-- The same comparison gives a global linear upper bound and a strictly
negative linear upper bound off the two exceptional events. -/
theorem sum_TRV_change_window_bounds (m M : ℝ) (X : Setting.{u} 1)
    (hm : 0 < m) (hM : 0 < M) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    {κ δ β r n : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ) (hr : 2 ≤ r) (hmr : 1 ≤ m * r / 4)
    (hn : 8 * r ≤ n)
    (hδsmall : 2 * δ * polyVisitFactor m M ≤ polySaving m M κ / 64)
    (hβsmall : β * (polyBadCost m M + polySaving m M κ) ≤ polySaving m M κ / 64)
    (B : GridIndex → Set X.Ω) (ω : X.Ω) (ω' : polyWindow (r / 10) n → X.Ω)
    (hBad : ∀ i, ω ∈ B i ↔ ω ∈ badCenter X (gridPoint (r / 10) i) (r + 2) (δ * r))
    (hAgree : ∀ i : polyWindow (r / 10) n, ∀ x ∉ closedBall (gridPoint (r / 10) i) (r + 2), X.ρ (ω'
    i) x = X.ρ ω x)
    (hFast : ∀ i : polyWindow (r / 10) n, ∀ x ∈ closedBall (gridPoint (r / 10) i) (r + 2),
      ∀ y ∈ closedBall (gridPoint (r / 10) i) (r + 2),
        X.passTime (ω' i) x y ≤ (1 - κ) * dist x y + δ * r) :
    let Y := ∑ i, (X.TRV n (ω' i) - X.TRV n ω)
    Y ≤ polyWindowCost m M κ δ * n ∧
      (ω ∉ polyEscapeEvent X n ∪ badCurveEvent B r (polyLengthFactor m M) β n →
        Y ≤ -(polySaving m M κ / 16) * n) := by
  classical
  let s := polyWindow (r / 10) n
  let A := polySaving m M κ
  let D := polyBadCost m M
  let L := polyLengthFactor m M
  let V := polyVisitFactor m M
  have hA : 0 < A := by dsimp only [A, polySaving]; positivity
  have hD : 0 ≤ D := by dsimp only [D, polyBadCost]; positivity
  have hL : 0 ≤ L := by dsimp only [L, polyLengthFactor]; positivity
  have hr0 : 0 < r := by linarith only [hr]
  have hn1 : 1 ≤ n := by linarith only [hn, hr]
  have hn0 := zero_lt_one.trans_le hn1
  let ε := min 1 (A * n / (64 * ((s.card : ℝ) + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεn : (s.card : ℝ) * ε ≤ (A / 64) * n := by
    have h := (le_div_iff₀ (show 0 < 64 * ((s.card : ℝ) + 1) by positivity)).mp
      (min_le_right 1 (A * n / (64 * ((s.card : ℝ) + 1))))
    nlinarith only [h, hε]
  obtain ⟨γ, h0, h1, hNear⟩ := exists_nearoptimal_curve X ω 0 (n • e₁) hε
  have hNear' : (γ.cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal ≤
      X.passTime ω (γ.toFun 0) (γ.toFun 1) + ε := by simpa only [h0, h1] using hNear
  have hLen := poly_curve_length_le X hm hn1 hε1 ω (hX ω) γ hNear
  have hOpt := poly_isOneOptimal_of_near X ω γ h0 h1 hε1 hNear
  let z := gridPoint (r / 10)
  let new (i : GridIndex) := if hi : i ∈ s then ω' ⟨i, hi⟩ else ω
  let S := s.filter (fun i => visitsBall γ (z i) (r + 2))
  let J := s.filter (fun i => closePassage γ (z i) r)
  let T := S.filter (fun i => ω ∈ B i)
  have hGood (i : GridIndex) (_hi : i ∈ s) (h : ω ∉ B i) (x : Pt 1)
      (hx : x ∈ closedBall (z i) (r + 2)) (y : Pt 1) (hy : y ∈ closedBall (z i) (r + 2)) :
      dist x y - δ * r ≤ X.passTime ω x y :=
    le_of_not_gt fun hxy => h ((hBad i).mpr ⟨x, hx, y, hy, hxy⟩)
  have hChange := sum_passage_change_le X hm hM hκ hδ hr hε1 (hε1.trans hmr) hX s z
    (fun i => ω ∈ B i) ω new γ hNear'
    (fun i hi => by simpa only [new, dite_eq_left hi] using hAgree ⟨i, hi⟩)
    (fun i hi => by simpa only [new, dite_eq_left hi] using hFast ⟨i, hi⟩) hGood
  change _ ≤ (s.card : ℝ) * ε + (S.card : ℝ) * (2 * δ * r) +
    (T.card : ℝ) * ((D + A) * r) - (J.card : ℝ) * (A * r) at hChange
  have hSum : (∑ i : s, (X.TRV n (ω' i) - X.TRV n ω)) =
      ∑ i ∈ s, (X.passTime (new i) (γ.toFun 0) (γ.toFun 1) - X.passTime ω (γ.toFun 0) (γ.toFun 1))
      := by
    apply poly_sum_extend
    intro i
    simp only [new, dite_eq_left i.property, h0, h1, Setting.TRV]
    rfl
  rw [← hSum] at hChange
  have hS : (S.card : ℝ) ≤ V * (n / r) := card_visited_le hr hL (by linarith only [hr, hn])
    γ h0 hLen s
  have hT : (T.card : ℝ) ≤ V * (n / r) :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hS
  have scale {a b : ℝ} {k : ℕ} (h : (k : ℝ) ≤ a * (n / r)) (hb : 0 ≤ b) :
      (k : ℝ) * (b * r) ≤ (b * a) * n := by
    refine (mul_le_mul_of_nonneg_right h (mul_nonneg hb hr0.le)).trans_eq ?_
    field_simp
  have hVisit := scale hS (show 0 ≤ 2 * δ by positivity)
  have hAllBad := scale hT (add_nonneg hD hA.le)
  change _ ≤ _ ∧ _
  refine ⟨?_, ?_⟩
  · have hJ : 0 ≤ (J.card : ℝ) * (A * r) := by positivity
    change _ ≤ (A / 64 + 2 * δ * V + (D + A) * V) * n
    linarith only [hChange, hεn, hVisit, hAllBad, hJ]
  · intro h
    have hEscape : ω ∉ polyEscapeEvent X n := fun he => h (Or.inl he)
    have hFew : ω ∉ badCurveEvent B r L β n := fun he => h (Or.inr he)
    have hT' : (T.card : ℝ) ≤ β * (n / r) := le_of_not_gt fun hCard => hFew
      ⟨γ, h0, hLen, T, fun i hi => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2,
        (Finset.mem_filter.mp hi).2⟩, hCard⟩
    have hClose : ∀ t ∈ Icc (0 : ℝ) 1, |trv (γ.toFun t)| ≤ n ^ ((9 : ℝ) / 10) :=
      fun t ht => le_of_not_gt fun he => hEscape ⟨γ, hOpt, t, ht, he⟩
    have hEnd : Pt.lon (γ.toFun 1) = n := by rw [h1, Pt.lon_smul, Pt.lon_e₁, mul_one]
    have hJnat : ⌊n / (4 * r)⌋₊ ≤ J.card := card_closePassage_ge hr hn0.le γ h0 hEnd hClose
    have hFloor := Nat.lt_floor_add_one (n / (4 * r))
    have h₈ : 2 ≤ n / (4 * r) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hn])
    have hJreal : n / (8 * r) ≤ (J.card : ℝ) := by
      have hCard : (⌊n / (4 * r)⌋₊ : ℝ) ≤ J.card := by exact_mod_cast hJnat
      have hId : n / (8 * r) = n / (4 * r) / 2 := by ring
      rw [hId]
      linarith only [hCard, hFloor, h₈]
    have hGain := mul_le_mul_of_nonneg_right hJreal (show 0 ≤ A * r by positivity)
    have hId : n / (8 * r) * (A * r) = (A / 8) * n := by field_simp
    rw [hId] at hGain
    have hβ' : (D + A) * β ≤ A / 64 := by
      rw [mul_comm]
      exact hβsmall
    have hBadSmall : (T.card : ℝ) * ((D + A) * r) ≤ (A / 64) * n :=
      (scale hT' (add_nonneg hD hA.le)).trans (mul_le_mul_of_nonneg_right hβ' hn0.le)
    have hVisitSmall : (S.card : ℝ) * (2 * δ * r) ≤ (A / 64) * n :=
      hVisit.trans (mul_le_mul_of_nonneg_right hδsmall hn0.le)
    change _ ≤ -(A / 16) * n
    linarith only [hChange, hεn, hVisitSmall, hBadSmall, hGain, mul_nonneg hA.le hn0.le]

end FPPFluctuations.PolyLower
