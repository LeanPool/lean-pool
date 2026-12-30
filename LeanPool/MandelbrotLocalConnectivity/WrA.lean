/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.JuliaWire
public import LeanPool.MandelbrotLocalConnectivity.RecordWire
public import LeanPool.MandelbrotLocalConnectivity.Top

/-! # The record theorems of [Jas26b] at weak records

[Jas26b, Theorems 1.2, 1.3] are about records `q_j > q_i` (`i < j`) of the denominators. The
proofs use only `q_i ≤ q_j`. Here are the theorems of the library that carry the record condition,
with `≤` in place of `<`
(suffix `W`); statements and proofs are otherwise those of `MLC/MultBound.lean`, `Top.lean`,
`FirstStep.lean`, `JuliaWire.lean`, `Crossing.lean`, `RecordWire.lean`, `Sibling21.lean`.

* `Wr.RecordW`: the size of a copy at a weak record; `Wr.sizeW`: from the two steps;
* `Wr.exists_limsup`: a bounded sequence has infinitely many weak records after finitely many
  terms are dropped;
* **`Wr.shrink_weak`**: a satellite nest with infinitely many weak records `≥ p₀` shrinks to a
  point. -/

@[expose] public section

namespace MLC.Bound
open Set Filter Topology Complex Metric
open scoped Real
open MLC.Lin
theorem first_step_exponentW {C Cs r₁ : ℝ} (hC : 0 ≤ C) (hCs : 1 ≤ Cs) (hr₁ : 0 < r₁) :
    ∃ A : ℝ, ∃ p₀ : ℕ, 0 ≤ A ∧ ∀ p : ℕ, p₀ ≤ p → ∀ k : ℕ, 1 ≤ k → k ≤ p → ∀ t : ℝ, |t| ≤ 1 / 2 →
      ((k : ℝ) < (p : ℝ) ^ (1 / (30 * Cs ^ 2)) ∨ (p : ℝ) ^ (-(1 / (30 * Cs ^ 2))) < |t|) →
      ∀ (μ : ℂ) (L Lm : ℝ), ‖μ - e t‖ ≤ (p : ℝ) ^ (-(1 / 4) : ℝ) / 2 →
      ‖μ - e t‖ ≤ Real.exp (C * (1 + L) / p) - 1 → ‖μ - e t‖ ≤ Real.exp (C * k * (1 + Lm) / p) - 1 →
      LengthBound p Cs (e t) μ L → ParentBound p Cs r₁ k μ Lm →
      ‖μ - e t‖ ≤ Real.exp (A * (p : ℝ) ^ (1 / 10 : ℝ) / p) - 1 := by
  have hpi := Real.pi_pos
  have hCs0 : 0 < Cs := by linarith
  obtain ⟨p₀, hp₀2, hp₀⟩ := exists_large_p hCs hr₁
  have h2C : (0 : ℝ) < 2 ^ Cs := by positivity
  refine ⟨C * (1 + 2 ^ Cs), p₀, by positivity, fun p hp k hk hkp t ht hcase μ L Lm hμ b1 b2 hL hLm
      => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := hp₀ p hp
  set θ := 1 / (30 * Cs ^ 2) with hθ
  set b := 1 / (10 * Cs) with hb
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hθb : θ < b := by
    rw [hθ, hb]; refine one_div_lt_one_div_of_lt (by positivity) ?_; nlinarith
  have hθ0 : 0 < θ := by positivity
  have hb1 : b ≤ 1 / 10 := by rw [hb]; refine one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hBpos : ∀ δ : ℝ, 0 < δ → 0 < Bd p δ := fun δ hδ => by unfold Bd; positivity
  -- comparison of powers of `B_δ`
  have hneg : ∀ {x B : ℝ}, 0 < B → B ≤ 2 * (p : ℝ) ^ x → B ^ Cs ≤ 2 ^ Cs * (p : ℝ) ^ (x * Cs) ∧
      2 ^ (-Cs) * (p : ℝ) ^ (-(x * Cs)) ≤ B ^ (-Cs) := by
    intro x B hB hBx
    have h1 : B ^ Cs ≤ 2 ^ Cs * (p : ℝ) ^ (x * Cs) := by
      rw [Real.rpow_mul hp0.le, ← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow hB.le hBx hCs0.le
    refine ⟨h1, ?_⟩
    rw [Real.rpow_neg hB.le, Real.rpow_neg (by norm_num), Real.rpow_neg hp0.le, ← mul_inv]
    exact inv_anti₀ (by positivity) h1
  -- from a bound of the exponent to the conclusion
  have hfin : ∀ x : ℝ, x ≤ C * (1 + 2 ^ Cs) * (p : ℝ) ^ (1 / 10 : ℝ) → ‖μ - e t‖ ≤ Real.exp (x /
      p) - 1 →
      ‖μ - e t‖ ≤ Real.exp (C * (1 + 2 ^ Cs) * (p : ℝ) ^ (1 / 10 : ℝ) / p) - 1 := fun x hx h =>
    h.trans (sub_le_sub_right (Real.exp_le_exp.2 (by gcongr)) 1)
  have hq1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
  rcases le_or_gt ((p : ℝ) ^ (-b)) |t| with hbt | hbt
  · -- the case `|t| ≥ p^{-b}`
    have hδ0 : 0 < (p : ℝ) ^ (-b) := by positivity
    have hB : Bd p ((p : ℝ) ^ (-b)) ≤ 2 * (p : ℝ) ^ b := by
      have h1 : (p : ℝ) ^ θ ≤ (p : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hp1 hθb.le
      have h2 : 1 / (p : ℝ) ^ (-b) = (p : ℝ) ^ b := by rw [Real.rpow_neg hp0.le, one_div, inv_inv]
      unfold Bd; rw [h2]; linarith
    have hbCs : b * Cs = 1 / 10 := by rw [hb]; field_simp
    obtain ⟨g1, g2⟩ := hneg (hBpos _ hδ0) hB
    rw [hbCs] at g1 g2
    have h3 := hL ((p : ℝ) ^ (-b)) (by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))
      (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith))
      ((hbt.trans (by linarith [abs_nonneg t])).trans (four_mul_le t ht))
      (hμ.trans_lt (e2.trans_le g2))
    refine hfin _ ?_ b1
    have h4 : 1 + L ≤ (1 + 2 ^ Cs) * (p : ℝ) ^ (1 / 10 : ℝ) := by nlinarith
    calc C * (1 + L) ≤ C * ((1 + 2 ^ Cs) * (p : ℝ) ^ (1 / 10 : ℝ)) := by gcongr
      _ = _ := by ring
  · -- the case `|t| < p^{-b}`
    have hk' : (k : ℝ) < (p : ℝ) ^ θ := by
      refine hcase.resolve_right fun h => ?_
      have : (p : ℝ) ^ (-b) ≤ (p : ℝ) ^ (-θ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      linarith
    have hLb : Lm ≤ 2 ^ Cs * (p : ℝ) ^ (θ * Cs) := by
      rcases hLm with h0 | h
      · rw [h0]; positivity
      · have h1 : ‖1 - μ‖ ≤ 8 * (p : ℝ) ^ (-b) := by
          have t1 := norm_sub_le_norm_sub_add_norm_sub 1 (e t) μ
          rw [norm_sub_rev (e t) μ] at t1
          have t2 : (p : ℝ) ^ (-(1 / 4) : ℝ) ≤ (p : ℝ) ^ (-b) :=
            Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
          have t3 : 2 * π * |t| ≤ 2 * π * (p : ℝ) ^ (-b) := by gcongr
          have t4 : 2 * π * (p : ℝ) ^ (-b) ≤ 7 * (p : ℝ) ^ (-b) := by
            gcongr; linarith [Real.pi_lt_d2]
          have t5 : 0 < (p : ℝ) ^ (-b) := by positivity
          linarith [norm_one_sub_e_le t]
        obtain ⟨t', Z, a1, a2, a3, a4⟩ := h (by rw [norm_sub_rev]; exact h1.trans_lt e3)
        have hk2 : (0 : ℝ) < k := by linarith
        have hB : Bd p (1 / k) ≤ 2 * (p : ℝ) ^ θ := by unfold Bd; rw [one_div_one_div]; linarith
        obtain ⟨g1, g2⟩ := hneg (hBpos _ (by positivity)) hB
        refine (a4 (1 / k) ?_ ?_ ?_ ?_).trans g1
        · exact one_div_le_one_div_of_le hk2 (by exact_mod_cast hkp)
        · rw [div_le_one hk2]; exact hk0
        · exact (a1.trans (by linarith [abs_nonneg t'])).trans (four_mul_le t' a2)
        · refine lt_of_lt_of_le (lt_of_le_of_lt ?_ e5) (le_trans (le_of_eq ?_) g2)
          · have hZ : ‖Z / k ^ 2‖ ≤ 16 * (p : ℝ) ^ (-b) := by
              rw [norm_div, norm_pow, Complex.norm_natCast]
              refine (div_le_self (norm_nonneg _) (one_le_pow₀ hk0)).trans ?_
              linarith
            have h5 := Complex.norm_exp_sub_one_le (x := Z / k ^ 2) (hZ.trans e4)
            rw [show e t' * exp (Z / k ^ 2) - e t' = e t' * (exp (Z / k ^ 2) - 1) by ring,
                norm_mul, norm_e,
              one_mul]
            linarith
          · congr 3; rw [hθ]; field_simp
    refine hfin _ ?_ b2
    have hs : 1 + Lm ≤ (1 + 2 ^ Cs) * (p : ℝ) ^ (θ * Cs) := by
      have : (1 : ℝ) ≤ (p : ℝ) ^ (θ * Cs) := Real.one_le_rpow hp1 (by positivity)
      nlinarith
    have hexp : θ + θ * Cs ≤ 1 / 10 := by
      have h1 : θ * Cs = 1 / (30 * Cs) := by rw [hθ]; field_simp
      have h2 : 1 / (30 * Cs) ≤ 1 / 30 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h3 : θ ≤ 1 / 30 := by rw [hθ]; exact
          one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    have h0 : (0 : ℝ) ≤ (1 + 2 ^ Cs) * (p : ℝ) ^ (θ * Cs) := by positivity
    calc C * k * (1 + Lm) ≤ C * k * ((1 + 2 ^ Cs) * (p : ℝ) ^ (θ * Cs)) := by gcongr
      _ ≤ C * (p : ℝ) ^ θ * ((1 + 2 ^ Cs) * (p : ℝ) ^ (θ * Cs)) := by gcongr
      _ = C * (1 + 2 ^ Cs) * (p : ℝ) ^ (θ + θ * Cs) := by rw [Real.rpow_add hp0]; ring
      _ ≤ C * (1 + 2 ^ Cs) * (p : ℝ) ^ (1 / 10 : ℝ) := by gcongr

end MLC.Bound

namespace MLC
open Set Filter Topology Metric
variable {T : TuningData} {rot : T.P → ℝ} {θ : ℝ}
/-- The first-step ray-crossing inequalities used in the wiggling argument. -/
def FirstStepW (T : TuningData) (rot : T.P → ℝ) (θ : ℝ) : Prop :=
  ∃ A C : ℝ, ∃ p₀ : ℕ, 0 ≤ A ∧ ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) →
    ∀ n, 1 ≤ n → p₀ ≤ T.period (l n) → (∀ k < n, T.period (l k) ≤ T.period (l n)) →
    (T.period (l (n - 1)) < (T.period (l n) : ℝ) ^ θ ∨ (T.period (l n) : ℝ) ^ (-θ) < |rot (l n)|) →
    ∀ ψ, Unif ψ (T.main (T.pre l n)) (T.center (T.pre l n)) →
    ∃ (μ Ψ : ℂ → ℂ) (ζ : ℂ), ContinuousOn μ (Subtype.val '' T.copy (T.pre l (n + 1))) ∧
      μ (T.root (T.pre l (n + 1))) = ζ ∧
      (∀ w ∈ closedBall ζ ((T.period (l n) : ℝ) ^ (-(1 / 4) : ℝ) / 2), DifferentiableAt ℂ Ψ w ∧
        ‖deriv Ψ w‖ ≤ C * ‖deriv ψ 0‖) ∧
      ∀ c ∈ connectedComponentIn {c ∈ Subtype.val '' T.copy (T.pre l (n + 1)) |
          ‖μ c - ζ‖ ≤ (T.period (l n) : ℝ) ^ (-(1 / 4) : ℝ) / 2} (T.root (T.pre l (n + 1))),
        c = Ψ (μ c) ∧ (c ≠ T.root (T.pre l (n + 1)) →
          ‖μ c - ζ‖ ≤ Real.exp (A * (T.period (l n) : ℝ) ^ (1 / 10 : ℝ) / T.period (l n)) - 1)

/-- The exponent estimate for transport through a tuning step. -/
def ExponentBoundW (T : TuningData) (rot : T.P → ℝ) (θ : ℝ) (μ : List T.P → T.P → ℂ → ℂ) : Prop :=
  ∃ A : ℝ, ∃ p₀ : ℕ, 0 ≤ A ∧ ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) →
    ∀ n, 1 ≤ n → p₀ ≤ T.period (l n) → (∀ k < n, T.period (l k) ≤ T.period (l n)) →
    (T.period (l (n - 1)) < (T.period (l n) : ℝ) ^ θ ∨ (T.period (l n) : ℝ) ^ (-θ) < |rot (l n)|) →
    ∀ c ∈ connectedComponentIn {c ∈ Subtype.val '' T.copy (T.pre l (n + 1)) |
        ‖μ (T.pre l n) (l n) c - Chart.e (rot (l n))‖ ≤ (T.period (l n) : ℝ) ^ (-(1 / 4) : ℝ) / 2}
            (T.root (T.pre l (n + 1))),
      c ≠ T.root (T.pre l (n + 1)) → ‖μ (T.pre l n) (l n) c - Chart.e (rot (l n))‖
        ≤ Real.exp (A * (T.period (l n) : ℝ) ^ (1 / 10 : ℝ) / T.period (l n)) - 1

theorem firstStep_of_chartsW {T : TuningData} {rot : T.P → ℝ} {θ κ : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) {ψ : List T.P → ℂ → ℂ} {μ : List T.P → T.P → ℂ → ℂ}
    {U : List T.P → T.P → Set ℂ} (S : SatCharts T rot κ ψ μ U)
    (h : ExponentBoundW T rot θ μ) : FirstStepW T rot θ :=
  by
  obtain ⟨C, p₀, -, hC⟩ := Chart.firstStep_chart koebe hκ
  obtain ⟨A, p₁, hA, hb⟩ := h
  refine ⟨A, C, max p₀ p₁, hA, fun l hl n hn hp hrec hor ψ₀ hψ₀ => ?_⟩
  have hw : ∀ i ∈ T.pre l n, T.satellite i :=
    by
    intro i hi
    obtain ⟨k, -, rfl⟩ : ∃ k, k < n ∧ l k = i := by simpa [TuningData.pre] using hi
    exact hl k
  have hpre : T.pre l (n + 1) = T.pre l n ++ [l n] := by
    simp [TuningData.pre, List.range_succ]
  have hr : T.root (T.pre l (n + 1)) = ψ (T.pre l n) (Chart.e (rot (l n))) := by
    rw [hpre]; exact S.root _ _ hw (hl n)
  rw [← S.image _ hw, ← S.center _ hw] at hψ₀
  obtain ⟨h1, h2, h3, h4⟩ :=
    hC (ψ (T.pre l n)) (rot (l n)) _ _ _ (S.chart _ hw) (S.sat _ _ hw (hl n)) ψ₀ hψ₀
      (T.period (l n)) ((le_max_left _ _).trans hp)
  rw [← hpre] at h1 h4
  rw [← hr] at h2 h4
  refine
    ⟨μ (T.pre l n) (l n), ψ (T.pre l n), Chart.e (rot (l n)), h1, h2, h3, fun c hc =>
      ⟨h4 c hc, fun hne => ?_⟩⟩
  exact hb l hl n hn ((le_max_right _ _).trans hp) hrec hor c hc hne

/-- The marked Julia-set and expansion data for the wiggling argument. -/
def JuliaInputsW (T : TuningData) (rot : T.P → ℝ) (Cs : ℝ) (μ : List T.P → T.P → ℂ → ℂ) : Prop :=
  ∃ r₁ : ℝ, ∃ p₀ : ℕ, 0 < r₁ ∧ ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) →
    ∀ n, 1 ≤ n → p₀ ≤ T.period (l n) → (∀ k < n, T.period (l k) ≤ T.period (l n)) →
    ∃ a : ℤ, rot (l n) = a / T.period (l n) ∧ |rot (l n)| ≤ 1 / 2 ∧
      ∀ c ∈ connectedComponentIn {c ∈ Subtype.val '' T.copy (T.pre l (n + 1)) |
          ‖μ (T.pre l n) (l n) c - Chart.e (rot (l n))‖ ≤ (T.period (l n) : ℝ) ^ (-(1 / 4) : ℝ)
              / 2} (T.root (T.pre l (n + 1))),
        c ≠ T.root (T.pre l (n + 1)) → ∃ L Lm : ℝ,
          Bound.SmallJulia (Bound.quad c (T.lvlPeriod l n)) 1 (T.period (l n)) a (μ (T.pre l n)
              (l n) c) L ∧
          Bound.SmallJulia (Bound.quad c (T.lvlPeriod l (n - 1))) (T.period (l (n - 1)))
              (T.period (l n)) a
            (μ (T.pre l n) (l n) c) Lm ∧
          Bound.LengthBound (T.period (l n)) Cs (Bound.e (rot (l n))) (μ (T.pre l n) (l n) c) L ∧
          Bound.ParentBound (T.period (l n)) Cs r₁ (T.period (l (n - 1))) (μ (T.pre l n) (l n) c) Lm

theorem exponentBoundW {T : TuningData} {rot : T.P → ℝ} {Cs : ℝ} (hCs : 1 ≤ Cs)
    {μ : List T.P → T.P → ℂ → ℂ} (h : JuliaInputsW T rot Cs μ) :
    ExponentBoundW T rot (theta Cs) μ :=
  by
  obtain ⟨r₁, p₁, hr₁, h⟩ := h
  obtain ⟨C, hC, h38⟩ := Bound.prop_3_8
  obtain ⟨A, p₂, hA, h13⟩ := Bound.first_step_exponentW hC hCs hr₁
  have he : Chart.e = Bound.e := rfl
  refine ⟨A, max p₁ p₂, hA, fun l hl n hn hp hr hcase c hc hne => ?_⟩
  obtain ⟨a, ht, ht2, hQ⟩ := h l hl n hn ((le_max_left _ _).trans hp) hr
  obtain ⟨L, Lm, s1, s2, b1, b2⟩ := hQ c hc hne
  have hμ := (connectedComponentIn_subset _ _ hc).2
  have hL0 : 0 ≤ L := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, ⟨h, -⟩, -⟩ := s1; exact h
  have hLm0 : 0 ≤ Lm := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, ⟨h, -⟩, -⟩ := s2; exact h
  obtain ⟨c1, c2⟩ :=
    h38 (Bound.quad c (T.lvlPeriod l n)) (Bound.quad c (T.lvlPeriod l (n - 1)))
      (T.period (l (n - 1))) (T.period (l n)) a (rot (l n)) (μ (T.pre l n) (l n) c) L Lm ht
      hL0 hLm0
  rw [he] at hμ ⊢
  exact
    h13 (T.period (l n)) ((le_max_right _ _).trans hp) (T.period (l (n - 1)))
      (by have := T.two_le_period (l (n - 1)); omega) (hr _ (by omega)) (rot (l n)) ht2
      hcase _ L Lm hμ (c1 (Or.inr s1)) (c2 (Or.inr s2)) b1 b2

end MLC

namespace MLC
open Set Filter Topology Metric Complex
open scoped Real
open MLC.SatFam
theorem juliaInputsW {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ)
    (hS : Near.Schottky) (hB : Vertex.BasinFact) (hP : AMap.ParabolicFact) {T : TuningData}
    [T.Quarter] {rot : T.P → ℝ} (L : SatLink T rot)
    (hhalf : ∀ i, T.satellite i → |rot i| ≤ 1 / 2) {ψ : List T.P → ℂ → ℂ}
    {μ : List T.P → T.P → ℂ → ℂ} {U : List T.P → T.P → Set ℂ} (S : SatCharts T rot κ ψ μ U)
    (hX :
      ∀ w i,
        (∀ j ∈ w, T.satellite j) →
          T.satellite i → ∃ X : SatAll.SatComp κ εF, IsSatComp T rot ψ w i X)
    {ℓ : List T.P → ℂ → ℝ} (J : SmallJulias T rot μ ℓ) {Cs : ℝ}
    (hl : LoopLengths T ψ ℓ Cs) : JuliaInputsW T rot Cs μ :=
  by
  obtain ⟨C₁, hC₁, HD⟩ := SatAll.exists_delaySat hS hB hP hκ hεF hFκ
  obtain ⟨C, p₁, -, hC⟩ := Chart.firstStep_chart koebe hκ
  obtain ⟨p₂, hp₂⟩ := hl
  have hC0 : 0 < C₁ := by linarith
  refine ⟨Chart.r₁ κ C₁, max p₁ p₂, Chart.r₁_pos hκ.1 hC0, fun l hsat n hn hp hrec => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpre : ∀ k, T.pre l (k + 1) = T.pre l k ++ [l k] := fun k => by
    simp [TuningData.pre, List.range_succ]
  have hw : ∀ k, ∀ i ∈ T.pre l k, T.satellite i := fun k i hi =>
    by
    obtain ⟨h, -, rfl⟩ : ∃ h, h < k ∧ l h = i := by simpa [TuningData.pre] using hi
    exact hsat h
  have hle : ∀ k ≤ m + 1, ∀ i ∈ T.pre l k, T.period i ≤ T.period (l (m + 1)) :=
    fun k hk i hi =>
    by
    obtain ⟨h, hh, rfl⟩ : ∃ h, h < k ∧ l h = i := by simpa [TuningData.pre] using hi
    exact (hrec h (by omega))
  have hp1 := (le_max_left _ _).trans hp
  have hp2 := (le_max_right _ _).trans hp
  set i := l (m + 1)
  set j := l m
  set v := T.pre l m
  have hwe : T.pre l (m + 1) = v ++ [j] := hpre m
  obtain ⟨a, ha, -⟩ := rot_eq L (hsat (m + 1))
  refine ⟨a, ha, hhalf _ (hsat _), fun c hc hne => ?_⟩
  simp only [Nat.add_sub_cancel]
  rw [hpre (m + 1), hwe] at hc hne
  rw [hwe]
  have hcm := connectedComponentIn_subset _ _ hc
  have hv := hw m
  have hvj : ∀ h ∈ v ++ [j], T.satellite h := hwe ▸ hw (m + 1)
  have hcM : c ∈ M := by obtain ⟨x, -, rfl⟩ := hcm.1; exact
      x.property
        -- the point is on the chart of `H`
  have hcψ : c = ψ (v ++ [j]) (μ (v ++ [j]) i c) :=
    by
    have h0 := S.image _ hvj
    have h1 := S.center _ hvj
    obtain ⟨Ψ₀, hΨ⟩ : ∃ Ψ₀, Unif Ψ₀ (ψ (v ++ [j]) '' ball 0 1) (ψ (v ++ [j]) 0) :=
      ⟨ψ (v ++ [j]), (S.chart _ hvj).diff.mono (ball_subset_ball (by linarith [hκ.1])),
        (S.chart _ hvj).inj, rfl, rfl⟩
    refine
      (hC _ (rot i) _ _ _ (S.chart _ hvj) (S.sat _ i hvj (hsat _)) Ψ₀ hΨ (T.period i)
                hp1).2.2.2
        c ?_
    rw [← S.root _ i hvj (hsat _)]; exact hc
  have hlv : ∀ k, T.lvlPeriod l k = T.wordPeriod (T.pre l k) := fun k =>
    (Prim.wordPeriod_pre' l k).symm
  rw [hlv, hlv, hwe]
  refine
    ⟨ℓ (v ++ [j]) c, ℓ v c, J.self _ i hvj (hsat _) a ha c hcm.1 hne,
      J.parent v j i hv (hsat _) (hsat _) a ha c hcm.1 hne, fun δ h1 h2 h3 h4 => ?_, ?_⟩
  · have h5 :=
      hp₂ (T.period i) hp2 (v ++ [j]) (by simp) hvj (hwe ▸ hle (m + 1) le_rfl) δ
        (Bound.e (rot i)) (μ (v ++ [j]) i c) h1 h2 (Bound.norm_e _) h3 h4
    rw [← hcψ] at h5
    exact
      h5 (copy_sub _ _ hcm.1)
        (ne_root hcm.1)
          -- the parent
  rcases eq_or_ne v [] with h0 | h0
  · left; rw [h0]; exact J.nil c hcM
  refine .inr fun hμ1 => ?_
  obtain ⟨X, e1, e2, e3, e4, e5⟩ := hX v j hv (hsat m)
  obtain ⟨ξ, Z, mm, W, A⟩ := (HD X.ψp X.ψ X.nm X.k X.ξ X.V X.core X.par X.comp X.wake).att
  have hk := A.two_le
  obtain ⟨t', h1, h2, h3⟩ := exists_angle hk A.prim
  have hr := Chart.r₁_le κ C₁
  have hrp := Chart.r₁_pos hκ.1 hC0
  have hZ := A.Z_le hC0 (μ := μ (v ++ [j]) i c) (hμ1.trans_le (by linarith [hr.2]))
  have h24 := A.eq_2_4 hκ hC0 hμ1
  rw [e1, e2, ← hcψ, h1] at h24
  refine ⟨t', Z (μ (v ++ [j]) i c), by rw [← e4]; exact h2, h3, hZ, fun δ d1 d2 d3 d4 => ?_⟩
  have hcv : c ∈ Subtype.val '' T.copy (v ++ [j]) := copy_sub _ _ hcm.1
  have h5 :=
    hp₂ (T.period i) hp2 v h0 hv (hle m (by omega)) δ (Bound.e t')
      (Bound.e t' * exp (Z (μ (v ++ [j]) i c) / (T.period j : ℂ) ^ 2)) d1 d2
      (Bound.norm_e _) d3 d4
  rw [← e4, h24] at h5
  exact h5 (copy_sub _ _ hcv) (ne_root hcv)

end MLC

namespace MLC.Crossing
open Set Filter Topology Metric Complex
open scoped Real unitInterval
/-- The ray and crossing records needed for the wiggling argument in parameter coordinates. -/
def RecordInputsW (T : TuningData) (rot : T.P → ℝ) (θ : ℝ) (Φ : ℂ → ℂ) : Prop :=
  ∃ C C₀ RT r₁ : ℝ,
    ∃ J₀ p₀ : ℕ,
      Consts C C₀ RT r₁ ∧
        ∀ l : ℕ → T.P,
          (∀ n, T.satellite (l n)) →
            ∀ n,
              1 ≤ n →
                p₀ ≤ T.period (l n) →
                  (∀ k < n, T.period (l k) ≤ T.period (l n)) →
                    (T.period (l n) : ℝ) ^ θ ≤ T.period (l (n - 1)) →
                      0 < rot (l n) →
                        rot (l n) ≤ (T.period (l n) : ℝ) ^ (-θ) →
                          ∀ ψ₀,
                            Unif ψ₀ (T.main (T.pre l n)) (T.center (T.pre l n)) →
                              ∃ (ψ μ : ℂ → ℂ) (ϑ₀ ϑ₁ γ : ℝ),
                                Inputs (T.main (T.pre l n)) (T.main (T.pre l (n - 1)))
                                  (Subtype.val '' T.copy (T.pre l (n + 1)))
                                  (T.root (T.pre l n)) (T.center (T.pre l n))
                                  (T.root (T.pre l (n + 1))) ‖deriv ψ₀ 0‖ ψ μ Φ (rot (l n))
                                  ϑ₀ ϑ₁ γ (T.lvlPeriod l n) (qp θ (T.period (l n))) C C₀ RT
                                  r₁ (Up (T.period (l n))) J₀

/-- The second-step ray-crossing conditions used in the wiggling argument. -/
def SecondStepW (T : TuningData) (rot : T.P → ℝ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ p₀ : ℕ, ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) →
    ∀ n, 1 ≤ n → p₀ ≤ T.period (l n) → (∀ k < n, T.period (l k) ≤ T.period (l n)) →
    (T.period (l n) : ℝ) ^ θ ≤ T.period (l (n - 1)) → |rot (l n)| ≤ (T.period (l n) : ℝ) ^ (-θ) →
    ∀ ψ, Unif ψ (T.main (T.pre l n)) (T.center (T.pre l n)) →
    ∀ x ∈ T.copy (T.pre l (n + 1)), ∀ y ∈ T.copy (T.pre l (n + 1)), ‖(x : ℂ) - y‖
      ≤ C * ‖deriv ψ 0‖ / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊

theorem secondStep_of_inputsW {T : TuningData} [T.Quarter] {rot : T.P → ℝ} {θ : ℝ} {Φ : ℂ → ℂ}
    (hM : IsPreconnected M)
    (hθ : 0 < θ) (R : RotFacts T rot) (hΦ : ExtMap Φ) (h : RecordInputsW T rot θ Φ) :
    SecondStepW T rot θ := by
  obtain ⟨C, C₀, RT, r₁, J₀, p₁, K, h⟩ := h
  obtain ⟨p₂, h2⟩ := exists_large K hθ J₀
  -- the case `0 < t`
  have key : ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) → ∀ n, 1 ≤ n → max p₁ p₂ ≤ T.period (l n) →
      (∀ k < n, T.period (l k) ≤ T.period (l n)) →
      (T.period (l n) : ℝ) ^ θ ≤ T.period (l (n - 1)) → 0 < rot (l n) →
      rot (l n) ≤ (T.period (l n) : ℝ) ^ (-θ) →
      ∀ ψ, Unif ψ (T.main (T.pre l n)) (T.center (T.pre l n)) →
      ∀ x ∈ T.copy (T.pre l (n + 1)), ∀ y ∈ T.copy (T.pre l (n + 1)), ‖(x : ℂ) - y‖
        ≤ 42 * π * C * ‖deriv ψ 0‖ / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ := by
    intro l hl n hn hp hr hk ht0 ht ψ₀ hψ₀ x hx y hy
    obtain ⟨ψ, μ, ϑ₀, ϑ₁, γ, S⟩ := h l hl n hn ((le_max_left _ _).trans hp) hr hk ht0 ht ψ₀ hψ₀
    have hH : IsPreconnected (T.main (T.pre l n)) := by
      rw [← hψ₀.image]
      exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ hψ₀.diff.continuousOn
    exact (S.prop_22_1 K (basic T hM l n) ((h2 _ ((le_max_right _ _).trans hp)).2 _ ht0 ht) hΦ hH
      (norm_nonneg _)).2 _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  refine ⟨42 * π * C, max p₁ p₂, fun l hl n hn hp hr hk ht ψ hψ x hx y hy => ?_⟩
  rcases lt_or_gt_of_ne (R.rot_ne _ (hl n)) with hneg | hpos
  · obtain ⟨κ, hκ⟩ := R.conj
    have hκ' := fun i x => (hκ i).2.2.2 x
    have hhalf : |rot (l n)| < 1 / 2 := ht.trans_lt (h2 _ ((le_max_right _ _).trans hp)).1
    have hrot : rot (κ (l n)) = -rot (l n) := (hκ (l n)).2.2.1 (hl n) hhalf
    have hper : ∀ i, T.period (κ i) = T.period i := fun i => (hκ i).1
    have hpre : ∀ m, T.pre (κ ∘ l) m = (T.pre l m).map κ := fun m => by simp [TuningData.pre]
    obtain ⟨ψ', hψ', hd⟩ := conj_unif hκ' hψ
    rw [abs_of_neg hneg] at ht
    have := key (κ ∘ l) (fun n => (hκ _).2.1 (hl n)) n hn (by simpa [hper] using hp)
      (by simpa [hper] using hr) (by simpa [hper] using hk)
        (by simp only [Function.comp_apply, hrot]; linarith)
      (by simp only [Function.comp_apply, hrot, hper]; exact ht) ψ' (by rw [hpre]; exact hψ')
      (conjM x) (by rw [hpre]; exact conj_mem_copy hκ' hx) (conjM y)
      (by rw [hpre]; exact conj_mem_copy hκ' hy)
    rw [hd] at this
    simp only [Function.comp_apply, hper] at this
    have e : ‖((conjM x : M) : ℂ) - (conjM y : M)‖ = ‖(x : ℂ) - y‖ := by
      change ‖starRingEnd ℂ (x : ℂ) - starRingEnd ℂ (y : ℂ)‖ = _
      rw [← map_sub, Complex.norm_conj]
    rwa [e] at this
  · exact key l hl n hn hp hr hk hpos ((le_abs_self _).trans ht) ψ hψ x hx y hy

end MLC.Crossing

namespace MLC.RecordWire
open Set Filter Topology Metric Complex Function
open scoped Real
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays MLC.SatFam
open MLC.Crossing (rayG rayPt coord ExtMap IsGreen Up qp cut)
theorem recordInputsW (hU : _root_.MLC.Cusp.Uniformization) (hU' : CuspUniformization)
    (hGB : GaussBonnet) (hS : Near.Schottky) (hL : LeauFatou) (hDH : Quad.Charts)
    (hSl : Moving.Slodkowski)
    (hB : BasinFact) (hP : ParabolicFact) (hJ : JordanFact) (hF : PortraitFacts) {r₁ : ℝ}
        (hr₁ : 0 < r₁) (hA : RootExt r₁) {T : TuningData} [T.Quarter] {rot : T.P → ℝ}
        (L : SatLink T rot) (F : SizeFacts T)
    (hM : IsPreconnected M) {Φ : ℂ → ℂ} (hΦ : ExtMap Φ) {Y : ℂ → ℂ → ℂ} (hY : Boe Y)
        (hYΦ : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z) (hPA : PortraitAngles Y) {A B : List T.P → ℕ}
    (Q : Param T rot Φ A B) (h113 : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ εF : ℝ, 0 < εF → εF ≤ κ →
        Prop113b Y κ εF) {θ : ℝ} (hθ : 0 < θ)
    (h215 : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), Prop215W T rot θ Φ A B κ) : Crossing.RecordInputsW T rot θ
        Φ := by
  have hpi := Real.pi_gt_three
  obtain ⟨κ, hκ, εF, hεF, hFκ, H⟩ := exists_satComps hU hU' hGB hS hL hDH hF hr₁ hA
  obtain ⟨ψ, hψ0, hW, hRX⟩ := H L
  have hR := fun w i hw hi => (hRX w i hw hi).1
  have hX := fun w i hw hi => (hRX w i hw hi).2
  obtain ⟨μ, V, hμ⟩ := exists_copyMult Q.copyWake hκ hW hR hX
  have hSC := hμ.satCharts F hW hR hM
  -- the constants
  obtain ⟨C', hC', hD⟩ := exists_delaySat hS hB hP hκ hεF hFκ
  obtain ⟨C₁, hC₁, hAt⟩ := exists_att hS hB hP hκ hεF hFκ
  obtain ⟨C₂, hC₂, h22, -⟩ := Chart.lemma_2_2 koebe hκ
  obtain ⟨ε₁, hε₁, HF⟩ := exists_full hS hSl hB hP hJ hL hU' hU hGB hκ hεF hFκ hY (h113 κ hκ εF
      hεF hFκ) hC'
  set ε := min ε₁ (κ / 2) with hεdef
  have hε : 0 < ε := lt_min hε₁ (by linarith [hκ.1])
  obtain ⟨Cδ, hCδ, 𝓒, hE, HF⟩ := HF ε hε (min_le_left _ _)
  have h0 : 0 < C₁ := by linarith
  obtain ⟨k₁, J₀, Cε, h164⟩ := Visits.lemma_16_4 (Λ := Real.log ε) hCδ hS (ε := π / 2)
      (by linarith) (by linarith)
  obtain ⟨k₂, K₀, hK₀, hcr⟩ := Full.crossing_fields hCδ hS hE hC₂ (Chart.C₀_pos h0)
      (Chart.RT_pos (κ := κ) h0)
  set C := C₂ + |Cε| + K₀ with hC
  have hCε := abs_nonneg Cε
  have K := consts hκ hC₁ (C := C) (by linarith)
  obtain ⟨p₁, hp₁⟩ := Crossing.exists_large K hθ J₀
  obtain ⟨p₂, hp₂⟩ := eventually_atTop.1 (((tendsto_rpow_atTop hθ).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop ((max k₁ k₂ : ℕ) : ℝ))
  obtain ⟨p₃, hp₃⟩ := h215 κ hκ
  refine ⟨C, Chart.C₀ C₁, Chart.RT κ C₁, Chart.r₁ κ C₁, J₀, max p₁ (max p₂ p₃), K,
      fun l hl n hn hp hlt hpow ht0 ht ψ₀ hψ₀ => ?_⟩
  simp only [max_le_iff] at hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpre : ∀ m, T.pre l (m + 1) = T.pre l m ++ [l m] := fun m => by simp [TuningData.pre,
      List.range_succ]
  have hmem : ∀ m, ∀ j ∈ T.pre l m, ∃ k < m, l k = j := fun m j hj => by simpa [TuningData.pre]
      using hj
  have hsat : ∀ m, ∀ j ∈ T.pre l m, T.satellite j := fun m j hj => by
    obtain ⟨k, -, rfl⟩ := hmem m j hj; exact hl k
  have hLg := (hp₁ _ hp.1).2 _ ht0 ht
  have hsib := hp₃ l hl (m + 1) hn hp.2.2 hlt hpow ht0 ht _ (hW _ (hsat _))
  rw [Nat.add_sub_cancel] at hpow ⊢
  -- the component
  obtain ⟨S, e1, e2, e3, e4, e5⟩ := hX (T.pre l m) (l m) (hsat m) (hl m)
  obtain ⟨φ, hφ⟩ := hPA S.core hκ
  have hper : S.k * S.nm = T.wordPeriod (T.pre l m ++ [l m]) := by rw [e3, e4,
      Prim.wordPeriod_snoc, mul_comm]
  have hch : Delay.Chain κ C' (T.period (l (m + 1))) S.ψ (S.k * S.nm) := by
    rw [hper, e2, ← hpre]
    refine chain_word hψ0 hX hD _ (hsat _) fun j hj => ?_
    obtain ⟨k, hk, rfl⟩ := hmem _ j hj
    exact (hlt k hk)
  obtain ⟨X, x1, x2, x3, x4, x5, x6⟩ := HF _ S φ hch (by rw [e4]; exact (hlt m (by omega))) hφ
  rw [hper] at x3
  rw [e2] at x2
  have hk : max k₁ k₂ ≤ X.k := by
    rw [x4, e4]
    have := (hp₂ _ hp.2.1).trans hpow
    exact_mod_cast this
  have hKC : K₀ ≤ C := by rw [hC]; linarith
  have hcr' := hcr C hKC X x1 ((le_max_right _ _).trans hk) Φ
  have hgr : ∀ J : ℕ, J₀ ≤ J → ∀ s : ℂ, ‖J * s‖ ≤ 3 * π / 2 → ∀ g, IsGreen (X.Y.ψ (exp s))
      g → g ≤ C * (2 : ℝ) ^ (-(J * X.n : ℝ)) := fun J hJ s hs g hg =>
    ((h164 X.Y ((le_max_left _ _).trans hk) J hJ s (by linarith)).2 g hg).trans
      (mul_le_mul_of_nonneg_right (by rw [hC]; linarith [le_abs_self Cε]) (by positivity))
  rw [← Prim.wordPeriod_pre' l (m + 1)] at hsib ⊢
  rw [hpre (m + 1)]
  rw [hpre m] at hsib hψ₀ ⊢
  exact ⟨_, _, _, _, _, inputs_of Q hΦ hκ hC₁ (by rw [hC]; linarith) hε (min_le_right _ _)
      hψ0 hW hSC hX hAt (fun ψ h => ⟨(h22 ψ h).1, fun μ hμ => ⟨((h22 ψ h).2.1 μ hμ).1,
      ((h22 ψ h).2.1 μ hμ).2.1⟩⟩)
    (hsat m) (hl m) (hl (m + 1)) hLg hψ₀ hYΦ X x2 x3 x5 (by rw [x6, e2]) hgr hcr' hsib⟩

end MLC.RecordWire

namespace MLC.Sib21
open Set Filter Topology Metric Complex Function
open scoped Real
open MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.SatFam MLC.RecordWire
open MLC.Crossing (rayG rayPt coord ExtMap qp Up)
open MLC.Near.Cyc (Disks InjDisks Entry)
variable {T : TuningData} {rot : T.P → ℝ} {R : ℂ → ℝ → ℝ → ℂ} {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ}
end MLC.Sib21

namespace MLC.Wr
open Set Filter Topology Metric
variable {T : TuningData} {rot : T.P → ℝ} {θ : ℝ}

/--
the size of the copy at a weak record `≥ p₀`: the field `record` of `SizeClaims` with `≤` in place
of `<`, for given constants
-/
def RecordW (T : TuningData) (rot : T.P → ℝ) (θ C : ℝ) (p₀ : ℕ) : Prop :=
  ∀ l : ℕ → T.P,
    (∀ n, T.satellite (l n)) →
      ∀ n,
        1 ≤ n →
          p₀ ≤ T.period (l n) →
            (∀ k < n, T.period (l k) ≤ T.period (l n)) →
              ∀ ψ,
                Unif ψ (T.main (T.pre l n)) (T.center (T.pre l n)) →
                  ((T.period (l (n - 1)) < (T.period (l n) : ℝ) ^ θ ∨
                        (T.period (l n) : ℝ) ^ (-θ) < |rot (l n)|) →
                      ∀ x ∈ T.copy (T.pre l (n + 1)),
                        ‖(x : ℂ) - T.root (T.pre l (n + 1))‖ ≤
                          (T.period (l n) : ℝ) ^ (-(1 / 5) : ℝ) * ‖deriv ψ 0‖) ∧
                    (((T.period (l n) : ℝ) ^ θ ≤ T.period (l (n - 1)) ∧
                        |rot (l n)| ≤ (T.period (l n) : ℝ) ^ (-θ)) →
                      ∀ x ∈ T.copy (T.pre l (n + 1)),
                        ∀ y ∈ T.copy (T.pre l (n + 1)),
                          ‖(x : ℂ) - y‖ ≤
                            C * ‖deriv ψ 0‖ / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊)

/-- [Jas26b, Theorems 1.2, 1.3] at weak records, from the two steps -/
theorem sizeW (hM : IsPreconnected M) (S1 : FirstStepW T rot θ)
    (S2 : Crossing.SecondStepW T rot θ) : ∃ C : ℝ, ∃ p₀ : ℕ, RecordW T rot θ C p₀ :=
  by
  obtain ⟨A, C, p₁, hA, h1⟩ := S1
  obtain ⟨C', p₂, h2⟩ := S2
  obtain ⟨p₃, -, h3⟩ := Record.first_step A C hA
  refine ⟨C', max (max p₁ p₂) p₃, fun l hl n hn hp hr ψ hψ => ⟨fun hcase x hx => ?_, ?_⟩⟩
  · obtain ⟨μ, Ψ, ζ, hμ, hμa, hΨ, hQ⟩ :=
      h1 l hl n hn ((le_max_left _ _).trans ((le_max_left _ _).trans hp)) hr hcase ψ hψ
    have :=
      h3 _ ((le_max_right _ _).trans hp) (Subtype.val '' T.copy (T.pre l (n + 1))) μ Ψ
        (T.root (T.pre l (n + 1))) ζ ‖deriv ψ 0‖ (norm_nonneg _) (T.isCompact_copy _)
        (T.isPreconnected_copy hM _) hμ ⟨_, ⟨_, rfl⟩, rfl⟩ hμa hΨ hQ (mem_image_of_mem _ hx)
    rwa [mem_closedBall_iff_norm] at this
  · rintro ⟨hc1, hc2⟩ x hx y hy
    exact
      h2 l hl n hn ((le_max_right _ _).trans ((le_max_left _ _).trans hp)) hr hc1 hc2 ψ hψ x
        hx y hy

/--
in a bounded sequence the largest value that is taken infinitely often is, from some place on, a
weak record
-/
lemma exists_limsup {q : ℕ → ℕ} {b : ℕ} (h : ∀ n, q n ≤ b) :
    ∃ Q r, (∀ n, r ≤ n → q n ≤ Q) ∧ ∃ᶠ n in atTop, q n = Q := by
  classical
  have h0 : ∃ Q, ∀ᶠ n in atTop, q n ≤ Q := ⟨b, Eventually.of_forall h⟩
  obtain ⟨r, hr⟩ := eventually_atTop.1 (Nat.find_spec h0)
  refine ⟨Nat.find h0, r, hr, fun hne => ?_⟩
  have h1 : ∀ᶠ n in atTop, q n < Nat.find h0 :=
    by
    filter_upwards [hne, eventually_ge_atTop r] with n h1 h2
    exact lt_of_le_of_ne (hr n h2) h1
  have hpos : 0 < Nat.find h0 := by obtain ⟨n, hn⟩ := h1.exists; omega
  exact Nat.find_min h0 (Nat.sub_lt hpos one_pos) (h1.mono fun n hn => by omega)


/-- weak records of size at least `p₀`, arbitrarily late, make the levels shrink -/
theorem shrink_weak (F : TuningFacts T) {θ C : ℝ} {p₀ : ℕ} (hθ : 0 < θ) (hrec : RecordW T rot θ C
    p₀) {l : ℕ → T.P}
    (hs : ∀ n, T.satellite (l n)) (hu : ∀ m, ∃ n, m ≤ n ∧ p₀ ≤ T.period (l n) ∧ ∀ k < n,
        T.period (l k) ≤ T.period (l n)) :
    ∀ ε > 0, ∃ n, ∀ x ∈ T.copy (T.pre l n), ∀ y ∈ T.copy (T.pre l n), ‖(x : ℂ) - y‖ ≤ ε := by
  intro ε hε
  choose ψ hψ using fun n => F.unif (T.pre l n)
  have ht := tendsto_level_radius F l hψ
  have ht2 : Tendsto (fun n => (2 + |C|) * ‖deriv (ψ n) 0‖) atTop (𝓝 0) := by
    simpa using ht.const_mul (2 + |C|)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht2.eventually (gt_mem_nhds hε))
  obtain ⟨n, hn, hp, hr⟩ := hu (max N 1)
  have hsmall := hN n ((le_max_left _ _).trans hn)
  obtain ⟨ha, hb⟩ := hrec l hs n ((le_max_right _ _).trans hn) hp hr (ψ n) (hψ n)
  set s := ‖deriv (ψ n) 0‖
  have hs0 : 0 ≤ s := norm_nonneg _
  have hp1 : (1 : ℝ) ≤ T.period (l n) := by
    have := T.two_le_period (l n); exact_mod_cast (by omega : 1 ≤ T.period (l n))
  have hCs : 0 ≤ |C| * s := by positivity
  refine ⟨n + 1, fun x hx y hy => ?_⟩
  by_cases hcase : (T.period (l (n - 1)) : ℝ) < (T.period (l n) : ℝ) ^ θ ∨
      (T.period (l n) : ℝ) ^ (-θ) < |rot (l n)|
  · have hle : (T.period (l n) : ℝ) ^ (-(1 / 5) : ℝ) * s ≤ s :=
      mul_le_of_le_one_left hs0 (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num))
    have h1 := (ha hcase x hx).trans hle
    have h2 := (ha hcase y hy).trans hle
    calc ‖(x : ℂ) - y‖ = ‖((x : ℂ) - T.root (T.pre l (n + 1))) - (y - T.root (T.pre l (n + 1)))‖
        := by
          congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ ε := by linarith
  · push Not at hcase
    refine (hb hcase x hx y hy).trans ?_
    have hfl : (1 : ℝ) ≤ ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ := by
      have : 1 ≤ ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ :=
        Nat.le_floor (by simpa using Real.one_le_rpow hp1 (by linarith))
      exact_mod_cast this
    calc C * s / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊
        ≤ |C| * s / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ := by gcongr; exact le_abs_self C
      _ ≤ |C| * s := div_le_self hCs hfl
      _ ≤ ε := by linarith


end MLC.Wr
