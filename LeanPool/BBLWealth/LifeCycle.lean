/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Upstream: https://github.com/alexisakira/BBL-lean
Commit: f4f821850156143ea9b523378f3431f5a2ceb331
-/

/-!
# The life-cycle problem and the bounds on the bequest function (Lemma 2.1)

An agent lives for `T` periods, earns the gross return `R` on wealth, and receives earnings
`y_t`. As in the paper, ages are indexed `t = 0, …, T - 1`, so that

* `a_0 = a`, `a_{t+1} = R a_t - d c_t + y_t`, and the bequest is `b = a_T`;
* utility is `∑_{t < T} β^t u(c_t) + β^{T-1} A e(b)`, where `u` and `e` are CRRA with
  curvatures `σ` and `μ` (logarithmic when the curvature is one);
* `q_t = d R^{T-1-t}`, `Y = ∑_{t<T} R^{T-1-t} y_t`, and
  `K = ∑_{t<T} q_t (A β^{T-1-t} q_t)^{-1/σ}`, which equals the paper's
  `A^{-1/σ} ∑ β^{-(T-1-t)/σ} q_t^{1-1/σ}` (`K_eq`).

The timing parameter `d` can be any number with `0 < d ≤ R`, which covers the paper's `d = 1`
and `d = R`.

## The standard part, taken as a hypothesis

The paper states without proof that the problem has a unique solution with strictly positive
consumption. Here a *bequest function* `g` is any function such that, for each `a > 0`, `g a` is
the bequest of a plan with `0 < c_t ≤ a_t` that is optimal among all such plans
(`IsBequestFunction`). Comparing only with strictly positive plans is weaker than optimality
in the paper's problem, so the results below apply to the paper's bequest function.

## Main results

* `bequest_bounds` (Lemma 2.1, (3)): `R^T a + Y - K b^θ ≤ b ≤ R^T a + Y`.
* `tendsto_bequest_div` (Lemma 2.1): `g(a)/a → R^T` as `a → ∞`.
-/

@[expose] public section

open Real Filter Topology Finset

namespace BBL

/-- CRRA utility with curvature `γ`: `c^{1-γ}/(1-γ)`, and `log c` when `γ = 1`. -/
noncomputable def crra (γ c : ℝ) : ℝ := if γ = 1 then Real.log c else c ^ (1 - γ) / (1 - γ)

lemma hasDerivAt_crra (γ : ℝ) {c : ℝ} (hc : 0 < c) : HasDerivAt (crra γ) (c ^ (-γ)) c := by
  by_cases h : γ = 1
  · have : crra γ = Real.log := by funext x; simp [crra, h]
    rw [this, h, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hc.ne'
  · have h1 : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have : crra γ = fun x => x ^ (1 - γ) / (1 - γ) := by funext x; simp [crra, h]
    rw [this]
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hc.ne')).div_const (1 - γ)
    convert hd using 1
    rw [mul_div_cancel_left₀ _ h1]
    congr 1
    ring

/-- The primitives of the life-cycle problem of one type. -/
structure LifeCycle where
  /-- Lifetime (number of periods). -/
  T : ℕ
  /-- Gross return on wealth. -/
  R : ℝ
  /-- Timing of consumption: `d = 1` (end of period) or `d = R` (beginning of period). -/
  d : ℝ
  /-- Earnings in period `t` (`t = 0, …, T - 1`). -/
  y : ℕ → ℝ
  /-- Discount factor. -/
  β : ℝ
  /-- Curvature of the utility of consumption. -/
  σ : ℝ
  /-- Curvature of the warm-glow utility of bequests. -/
  μ : ℝ
  /-- Weight of the bequest motive. -/
  A : ℝ

namespace LifeCycle

variable (P : LifeCycle)

/-- The maintained assumptions of the paper: `σ > μ > 0`, `R > 1`, `y_t > 0`, and `T ≥ 1`,
`β > 0`, `A > 0`, `0 < d ≤ R`. -/
structure Assumptions : Prop where
  one_le_T : 1 ≤ P.T
  one_lt_R : 1 < P.R
  d_pos : 0 < P.d
  d_le_R : P.d ≤ P.R
  y_pos : ∀ t < P.T, 0 < P.y t
  β_pos : 0 < P.β
  A_pos : 0 < P.A
  μ_pos : 0 < P.μ
  μ_lt_σ : P.μ < P.σ

/-- Wealth at the beginning of period `t` given initial wealth `a` and consumption `c`. -/
def wealth (a : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | t + 1 => P.R * wealth a c t - P.d * c t + P.y t

/-- The bequest `a_T`. -/
def bequest (a : ℝ) (c : ℕ → ℝ) : ℝ := P.wealth a c P.T

/-- Lifetime utility. -/
noncomputable def utility (a : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range P.T, P.β ^ t * crra P.σ (c t) + P.β ^ (P.T - 1) * (P.A * crra P.μ (P.bequest a c))

/-- A feasible plan with strictly positive consumption: `0 < c_t ≤ a_t` for `t < T`. -/
def IsPosFeasible (a : ℝ) (c : ℕ → ℝ) : Prop := ∀ t < P.T, 0 < c t ∧ c t ≤ P.wealth a c t

/-- `c` is feasible with positive consumption and is optimal among such plans. -/
def IsOptimal (a : ℝ) (c : ℕ → ℝ) : Prop :=
  P.IsPosFeasible a c ∧ ∀ c', P.IsPosFeasible a c' → P.utility a c' ≤ P.utility a c

/-- **Standard hypothesis.** `g a` is the bequest of an optimal plan with positive consumption,
for every `a > 0`. -/
def IsBequestFunction (g : ℝ → ℝ) : Prop :=
  ∀ a, 0 < a → ∃ c, P.IsOptimal a c ∧ g a = P.bequest a c

/-- Increase in the bequest from a unit reduction of consumption in period `t`. -/
def q (t : ℕ) : ℝ := P.d * P.R ^ (P.T - 1 - t)

/-- Lifetime earnings compounded to the end of life. -/
def Y : ℝ := ∑ t ∈ range P.T, P.R ^ (P.T - 1 - t) * P.y t

/-- `θ = μ / σ`. -/
noncomputable def θ : ℝ := P.μ / P.σ

/-- The constant `K` of (2). -/
noncomputable def K : ℝ := ∑ t ∈ range P.T, P.q t * (P.A * P.β ^ (P.T - 1 - t) * P.q t) ^ (-1 / P.σ)

/-- Lifetime gross return `G = R^T`. -/
def G : ℝ := P.R ^ P.T

variable {P}

namespace Assumptions

variable (hP : P.Assumptions)
include hP

lemma R_pos : 0 < P.R := lt_trans one_pos hP.one_lt_R
lemma σ_pos : 0 < P.σ := lt_trans hP.μ_pos hP.μ_lt_σ
lemma θ_pos : 0 < P.θ := div_pos hP.μ_pos hP.σ_pos
lemma θ_lt_one : P.θ < 1 := (div_lt_one hP.σ_pos).mpr hP.μ_lt_σ
lemma q_pos (t : ℕ) : 0 < P.q t := mul_pos hP.d_pos (pow_pos hP.R_pos _)
lemma one_lt_G : 1 < P.G := one_lt_pow₀ hP.one_lt_R (by have := hP.one_le_T; omega)
lemma G_pos : 0 < P.G := lt_trans one_pos hP.one_lt_G

lemma Y_pos : 0 < P.Y := by
  apply sum_pos
  · intro t ht
    exact mul_pos (pow_pos hP.R_pos _) (hP.y_pos t (mem_range.mp ht))
  · exact ⟨0, mem_range.mpr (by have := hP.one_le_T; omega)⟩

lemma K_pos : 0 < P.K := by
  apply sum_pos
  · intro t _
    exact mul_pos (hP.q_pos t)
      (rpow_pos_of_pos (mul_pos (mul_pos hP.A_pos (pow_pos hP.β_pos _)) (hP.q_pos t)) _)
  · exact ⟨0, mem_range.mpr (by have := hP.one_le_T; omega)⟩

/-- `K` agrees with the formula (2) of the paper. -/
lemma K_eq : P.K = P.A ^ (-1 / P.σ) *
    ∑ t ∈ range P.T, (P.β ^ (P.T - 1 - t)) ^ (-1 / P.σ) * P.q t ^ (1 - 1 / P.σ) := by
  rw [K, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have hA := hP.A_pos
  have hβ := pow_pos hP.β_pos (P.T - 1 - t)
  have hq := hP.q_pos t
  rw [mul_rpow (mul_pos hA hβ).le hq.le, mul_rpow hA.le hβ.le, sub_eq_add_neg, rpow_add hq,
    rpow_one, neg_div]
  ring

end Assumptions

/-! ### The budget identity -/

lemma wealth_eq (a : ℝ) (c : ℕ → ℝ) (s : ℕ) :
    P.wealth a c s = P.R ^ s * a + ∑ t ∈ range s, P.R ^ (s - 1 - t) * (P.y t - P.d * c t) := by
  induction s with
  | zero => simp [wealth]
  | succ s ih =>
    rw [wealth, ih, sum_range_succ, mul_add, mul_sum, pow_succ]
    have h : ∀ t ∈ range s, P.R * (P.R ^ (s - 1 - t) * (P.y t - P.d * c t)) =
        P.R ^ (s + 1 - 1 - t) * (P.y t - P.d * c t) := by
      intro t ht
      rw [mem_range] at ht
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    rw [sum_congr rfl h]
    have h0 : s + 1 - 1 - s = 0 := by omega
    rw [h0, pow_zero]
    ring

/-- The budget identity `b = R^T a + Y - ∑ q_t c_t`. -/
lemma bequest_eq (a : ℝ) (c : ℕ → ℝ) :
    P.bequest a c = P.G * a + P.Y - ∑ t ∈ range P.T, P.q t * c t := by
  rw [bequest, wealth_eq, G, Y, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  simp only [q]
  ring

/-- Wealth is antitone in consumption. -/
lemma wealth_le_wealth (hP : P.Assumptions) (a : ℝ) {c c' : ℕ → ℝ} (s : ℕ)
    (h : ∀ t < s, c' t ≤ c t) : P.wealth a c s ≤ P.wealth a c' s := by
  rw [wealth_eq, wealth_eq]
  have : ∀ t ∈ range s, P.R ^ (s - 1 - t) * (P.y t - P.d * c t) ≤
      P.R ^ (s - 1 - t) * (P.y t - P.d * c' t) := fun t ht =>
    mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (h t (mem_range.mp ht)) hP.d_pos.le) _)
      (pow_pos hP.R_pos _).le
  linarith [sum_le_sum this]

/-- Along a feasible plan, wealth is positive in every period up to `T`. -/
lemma wealth_pos (hP : P.Assumptions) {a : ℝ} (ha : 0 < a) {c : ℕ → ℝ}
    (hc : P.IsPosFeasible a c) : ∀ s ≤ P.T, 0 < P.wealth a c s := by
  intro s
  induction s with
  | zero => intro _; exact ha
  | succ s ih =>
    intro hs
    have hw := ih (by omega)
    have hcs := (hc s (by omega)).2
    have hy := hP.y_pos s (by omega)
    rw [wealth]
    have : P.d * c s ≤ P.R * P.wealth a c s :=
      le_trans (mul_le_mul_of_nonneg_left hcs hP.d_pos.le)
        (mul_le_mul_of_nonneg_right hP.d_le_R hw.le)
    linarith

lemma bequest_pos (hP : P.Assumptions) {a : ℝ} (ha : 0 < a) {c : ℕ → ℝ}
    (hc : P.IsPosFeasible a c) : 0 < P.bequest a c :=
  wealth_pos hP ha hc P.T le_rfl

/-! ### The first-order inequality -/

/-- Reduce consumption in period `t₀` by `ε`. -/
def perturb (c : ℕ → ℝ) (t₀ : ℕ) (ε : ℝ) : ℕ → ℝ := Function.update c t₀ (c t₀ - ε)

lemma perturb_le (c : ℕ → ℝ) (t₀ : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) :
    perturb c t₀ ε t ≤ c t := by
  unfold perturb
  rcases eq_or_ne t t₀ with rfl | h
  · simp; linarith
  · simp [h]

lemma isPosFeasible_perturb (hP : P.Assumptions) {a : ℝ} {c : ℕ → ℝ}
    (hc : P.IsPosFeasible a c) {t₀ : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hεc : ε < c t₀) :
    P.IsPosFeasible a (perturb c t₀ ε) := by
  intro t ht
  refine ⟨?_, ?_⟩
  · unfold perturb
    rcases eq_or_ne t t₀ with rfl | h
    · simpa only [Function.update_self] using sub_pos.mpr hεc
    · simpa only [Function.update_of_ne h] using (hc t ht).1
  · exact le_trans (perturb_le c t₀ hε t) (le_trans (hc t ht).2
      (wealth_le_wealth hP a t fun s _ => perturb_le c t₀ hε s))

lemma sum_perturb (f : ℕ → ℝ → ℝ) (c : ℕ → ℝ) {t₀ : ℕ} (ht₀ : t₀ < P.T) (ε : ℝ) :
    ∑ t ∈ range P.T, f t (perturb c t₀ ε t) - ∑ t ∈ range P.T, f t (c t) =
      f t₀ (c t₀ - ε) - f t₀ (c t₀) := by
  rw [← sum_sub_distrib, sum_eq_single t₀]
  · simp [perturb]
  · intro t _ h; simp [perturb, h]
  · intro h; exact absurd (mem_range.mpr ht₀) h

lemma bequest_perturb (c : ℕ → ℝ) (a : ℝ) {t₀ : ℕ} (ht₀ : t₀ < P.T) (ε : ℝ) :
    P.bequest a (perturb c t₀ ε) = P.bequest a c + ε * P.q t₀ := by
  rw [bequest_eq, bequest_eq]
  have := sum_perturb (P := P) (fun t x => P.q t * x) c ht₀ ε
  linarith

/-- The first-order inequality: `β^{T-1} q_t A b^{-μ} ≤ β^t c_t^{-σ}`. -/
lemma foc (hP : P.Assumptions) {a : ℝ} (ha : 0 < a) {c : ℕ → ℝ} (hc : P.IsOptimal a c)
    {t₀ : ℕ} (ht₀ : t₀ < P.T) :
    P.β ^ (P.T - 1) * (P.A * (P.q t₀ * P.bequest a c ^ (-P.μ))) ≤
      P.β ^ t₀ * c t₀ ^ (-P.σ) := by
  set b := P.bequest a c with hb_def
  set c₀ := c t₀ with hc₀_def
  have hc₀ : 0 < c₀ := (hc.1 t₀ ht₀).1
  have hb : 0 < b := bequest_pos hP ha hc.1
  set q₀ := P.q t₀
  -- the change in utility along the perturbation
  let φ : ℝ → ℝ := fun ε =>
    P.β ^ t₀ * crra P.σ (c₀ - ε) + P.β ^ (P.T - 1) * (P.A * crra P.μ (b + ε * q₀))
  have hφ : ∀ ε, 0 < ε → ε < c₀ → φ ε ≤ φ 0 := by
    intro ε hε hεc
    have hopt := hc.2 _ (isPosFeasible_perturb hP hc.1 hε.le hεc)
    have hs := sum_perturb (P := P) (fun t x => P.β ^ t * crra P.σ x) c ht₀ ε
    simp only [utility, bequest_perturb c a ht₀ ε] at hopt
    simp only [φ, sub_zero, zero_mul, add_zero]
    rw [← hb_def] at hopt
    linarith
  -- its derivative at `0`
  have hd1 : HasDerivAt (fun ε => crra P.σ (c₀ - ε)) (-(c₀ ^ (-P.σ))) 0 := by
    have h := hasDerivAt_crra P.σ hc₀
    rw [← sub_zero c₀] at h
    simpa using h.comp_const_sub c₀ 0
  have hd2 : HasDerivAt (fun ε => crra P.μ (b + ε * q₀)) (b ^ (-P.μ) * q₀) 0 := by
    have h := hasDerivAt_crra P.μ hb
    have hl : HasDerivAt (fun ε : ℝ => b + ε * q₀) q₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q₀).const_add b
    have h' : HasDerivAt (crra P.μ) (b ^ (-P.μ)) (b + 0 * q₀) := by simpa using h
    exact h'.comp 0 hl
  have hd : HasDerivAt φ (P.β ^ t₀ * -(c₀ ^ (-P.σ)) +
      P.β ^ (P.T - 1) * (P.A * (b ^ (-P.μ) * q₀))) 0 :=
    (hd1.const_mul _).add ((hd2.const_mul P.A).const_mul _)
  -- the derivative is nonpositive since `0` is a maximum on the right
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Set.Ioi 0)))
  rw [Set.sdiff_singleton_eq_self (by simp)] at hslope
  have hle : P.β ^ t₀ * -(c₀ ^ (-P.σ)) + P.β ^ (P.T - 1) * (P.A * (b ^ (-P.μ) * q₀)) ≤ 0 := by
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT hc₀] with ε hε
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hφ ε hε.1 hε.2]) (by linarith [hε.1])
  have hcomm : P.A * (q₀ * b ^ (-P.μ)) = P.A * (b ^ (-P.μ) * q₀) := by ring
  rw [hcomm]
  linarith

/-- The consumption bound `c_t ≤ (A β^{T-1-t} q_t)^{-1/σ} b^θ`. -/
lemma consumption_le (hP : P.Assumptions) {a : ℝ} (ha : 0 < a) {c : ℕ → ℝ}
    (hc : P.IsOptimal a c) {t : ℕ} (ht : t < P.T) :
    c t ≤ (P.A * P.β ^ (P.T - 1 - t) * P.q t) ^ (-1 / P.σ) * P.bequest a c ^ P.θ := by
  have hct : 0 < c t := (hc.1 t ht).1
  have hb := bequest_pos hP ha hc.1
  have hσ := hP.σ_pos
  set κ := P.A * P.β ^ (P.T - 1 - t) * P.q t with hκ
  have hκpos : 0 < κ := mul_pos (mul_pos hP.A_pos (pow_pos hP.β_pos _)) (hP.q_pos t)
  -- `κ b^{-μ} ≤ c^{-σ}`
  have h1 : κ * P.bequest a c ^ (-P.μ) ≤ c t ^ (-P.σ) := by
    have h := foc hP ha hc ht
    have hsplit : P.β ^ (P.T - 1) = P.β ^ t * P.β ^ (P.T - 1 - t) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit] at h
    have hβt := pow_pos hP.β_pos t
    have : P.β ^ t * (κ * P.bequest a c ^ (-P.μ)) ≤ P.β ^ t * c t ^ (-P.σ) := by
      rw [hκ]; linarith [h]
    exact le_of_mul_le_mul_left this hβt
  have hz : -1 / P.σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hσ.le
  have h2 := rpow_le_rpow_of_nonpos (mul_pos hκpos (rpow_pos_of_pos hb _)) h1 hz
  rwa [← rpow_mul hct.le, mul_rpow hκpos.le (rpow_pos_of_pos hb _).le, ← rpow_mul hb.le,
    show -P.σ * (-1 / P.σ) = 1 by field_simp [hσ.ne'], rpow_one,
    show -P.μ * (-1 / P.σ) = P.θ by rw [θ]; field_simp [hσ.ne']] at h2

/-- **Lemma 2.1**, the bounds (3): `R^T a + Y - K b^θ ≤ b ≤ R^T a + Y`. -/
theorem bequest_bounds (hP : P.Assumptions) {a : ℝ} (ha : 0 < a) {c : ℕ → ℝ}
    (hc : P.IsOptimal a c) :
    P.G * a + P.Y - P.K * P.bequest a c ^ P.θ ≤ P.bequest a c ∧
      P.bequest a c ≤ P.G * a + P.Y := by
  have hsum : ∑ t ∈ range P.T, P.q t * c t ≤ P.K * P.bequest a c ^ P.θ := by
    rw [K, sum_mul]
    refine sum_le_sum fun t ht => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (consumption_le hP ha hc (mem_range.mp ht)) (hP.q_pos t).le
  have hnn : 0 ≤ ∑ t ∈ range P.T, P.q t * c t :=
    sum_nonneg fun t ht => (mul_pos (hP.q_pos t) (hc.1 t (mem_range.mp ht)).1).le
  rw [bequest_eq] at *
  constructor <;> linarith

/-! ### The asymptotic slope -/

/-- If `0 < b(a)` and `G a + Y - K b(a)^θ ≤ b(a) ≤ G a + Y` for `a > 0`, then `b(a)/a → G`. -/
lemma tendsto_div_of_bounds {G Y K θ : ℝ} {b : ℝ → ℝ} (hG : 0 ≤ G) (hY : 0 ≤ Y) (hK : 0 ≤ K)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hb : ∀ a, 0 < a → 0 < b a ∧ G * a + Y - K * b a ^ θ ≤ b a ∧ b a ≤ G * a + Y) :
    Tendsto (fun a => b a / a) atTop (𝓝 G) := by
  have hY0 : Tendsto (fun a : ℝ => Y / a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hpow : Tendsto (fun a : ℝ => a ^ (θ - 1)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := 1 - θ) (by linarith)
    simpa [neg_sub] using this
  have hlow : Tendsto (fun a : ℝ => G + Y / a - K * (G + Y) ^ θ * a ^ (θ - 1)) atTop
      (𝓝 G) := by
    have := ((tendsto_const_nhds (x := G)).add hY0).sub (hpow.const_mul (K * (G + Y) ^ θ))
    simpa using this
  have hup : Tendsto (fun a : ℝ => G + Y / a) atTop (𝓝 G) := by
    simpa using (tendsto_const_nhds (x := G)).add hY0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with a ha
    have ha0 : 0 < a := by linarith
    obtain ⟨hb0, hlo, hhi⟩ := hb a ha0
    have hYa : Y ≤ Y * a := le_mul_of_one_le_right hY ha
    have hba : b a ≤ (G + Y) * a := by rw [add_mul]; linarith
    have hpw : b a ^ θ ≤ (G + Y) ^ θ * a ^ θ := by
      rw [← mul_rpow (by positivity) ha0.le]
      exact rpow_le_rpow hb0.le hba hθ0.le
    have e1 : (G * a + Y - K * b a ^ θ) / a ≤ b a / a := div_le_div_of_nonneg_right hlo ha0.le
    have e1' : (G * a + Y - K * b a ^ θ) / a = G + Y / a - K * b a ^ θ / a := by
      field_simp
    have e2 : K * b a ^ θ / a ≤ K * ((G + Y) ^ θ * a ^ θ) / a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpw hK) ha0.le
    have e3 : K * ((G + Y) ^ θ * a ^ θ) / a = K * (G + Y) ^ θ * a ^ (θ - 1) := by
      rw [rpow_sub_one ha0.ne']; ring
    linarith
  · filter_upwards [eventually_gt_atTop 0] with a ha0
    obtain ⟨_, _, hhi⟩ := hb a ha0
    rw [div_le_iff₀ ha0, add_mul, div_mul_cancel₀ _ ha0.ne']
    linarith

/-- **Lemma 2.1**, the asymptotic slope: `g(a)/a → R^T` as `a → ∞`. -/
theorem tendsto_bequest_div (hP : P.Assumptions) {g : ℝ → ℝ} (hg : P.IsBequestFunction g) :
    Tendsto (fun a => g a / a) atTop (𝓝 P.G) := by
  refine tendsto_div_of_bounds hP.G_pos.le hP.Y_pos.le hP.K_pos.le hP.θ_pos hP.θ_lt_one ?_
  intro a ha
  obtain ⟨c, hc, hgc⟩ := hg a ha
  rw [hgc]
  exact ⟨bequest_pos hP ha hc.1, bequest_bounds hP ha hc⟩

/-- The bounds (3) for a bequest function. -/
theorem bequest_bounds' (hP : P.Assumptions) {g : ℝ → ℝ} (hg : P.IsBequestFunction g)
    {a : ℝ} (ha : 0 < a) :
    0 < g a ∧ P.G * a + P.Y - P.K * g a ^ P.θ ≤ g a ∧ g a ≤ P.G * a + P.Y := by
  obtain ⟨c, hc, hgc⟩ := hg a ha
  rw [hgc]
  exact ⟨bequest_pos hP ha hc.1, bequest_bounds hP ha hc⟩

end LifeCycle

end BBL
