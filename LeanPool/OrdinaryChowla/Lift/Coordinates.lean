/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Reduce
public import LeanPool.OrdinaryChowla.Lift.Series
public import LeanPool.OrdinaryChowla.Lift.Raw
public import LeanPool.OrdinaryChowla.Lift.UniformPoly
public import LeanPool.OrdinaryChowla.Lift.Enlargement
public import LeanPool.OrdinaryChowla.Bipartition.Integer

/-! # Polynomial lifting in a fixed number of horizontal coordinates -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} {d b : ℕ} {Q h T : ℝ}

/-- Polynomial assembled from monomials of degrees up to `d`. -/
def intPoly (d : ℕ) (a : ℕ → ℤ) : ℤ[X] := ∑ i ∈ range (d + 1), mono i (a i)

theorem intPoly_degree (d : ℕ) (a : ℕ → ℤ) : (intPoly d a).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (mono_degree i (a i)).trans (Nat.le_of_lt_succ (mem_range.mp hi))

theorem intPoly_cast (d : ℕ) (a : ℕ → ℤ) :
    integerPart (intPoly d a) = series d (fun i => (a i : ℝ)) := by
  rw [integerPart, intPoly, ← coe_mapRingHom, _root_.map_sum]
  simp [coe_mapRingHom, series, mono]

theorem intPoly_eval (d : ℕ) (a : ℕ → ℤ) (t : ℝ) :
    (integerPart (intPoly d a)).eval t = rightEval d a t := by
  rw [intPoly_cast, series_eval]
  rfl

theorem rightEval_of_coeff {p : ℤ[X]} (hp : p.natDegree ≤ d) (t : ℝ) :
    rightEval d p.coeff t = (integerPart p).eval t := by
  have h : (integerPart p).natDegree ≤ d := natDegree_map_le.trans hp
  have hc : (integerPart p).coeff = fun i => (p.coeff i : ℝ) := by
    ext i
    simp [integerPart]
  rw [← eval_of_coeff h, hc]
  rfl

/-- Scalar polynomial formed by reading one coordinate of each coefficient. -/
def component (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) :=
  series d (fun j => v a j i)

theorem component_degree (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) :
    (component d v i a).natDegree ≤ d := series_degree _ _

theorem component_eval (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) (t : ℝ) :
    (component d v i a).eval t = vectorEval d (v a) t i := series_eval _ _ _

/-- Interpolation loss including the factor from rescaling the variable. -/
def inputCost (d : ℕ) := interpolation d * 2 ^ d

theorem inputCost_ge (d : ℕ) : 1 ≤ inputCost d :=
  one_le_mul_of_one_le_of_one_le (interpolation_ge d) (one_le_pow₀ (by norm_num))

theorem floor_error (t : ℝ) : |t - (⌊t⌋ : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one t]

/-- A bounded real polynomial on the common window has small translated coefficients
at the integral basepoint. The extra power of two pays for the shift. -/
theorem horizontal_near {p : ℝ[X]} {r : ℤ[X]} {u : ℝ}
    (hq : 0 < Q) (hh : 2 ≤ h / Q) (hp : p.natDegree ≤ d) (hr : r.natDegree ≤ d)
    (he : ∀ t : ℝ, |t - u| ≤ h / Q → |b * p.eval t - (integerPart r).eval t| ≤ T ^ 2)
    {i : ℕ} (hi : i ≤ d) :
    Near ((b : ℝ) * (taylor (⌊u⌋:ℝ) p).coeff i) (inputCost d * T ^ 2 * (Q / h) ^ i) := by
  let g := C (b : ℝ) * p - integerPart r
  have hd : g.natDegree ≤ d := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans hp) (natDegree_map_le.trans hr))
  have h0 : 0 < h := by linarith [(le_div_iff₀ hq).mp hh]
  have hg (t : ℝ) (ht : |t - (⌊u⌋:ℝ)| ≤ h / Q / 2) : |g.eval t| ≤ T ^ 2 := by
    have hu : |t - u| ≤ h / Q := by
      apply (abs_sub_le _ (⌊u⌋:ℝ) _).trans
      rw [abs_sub_comm (⌊u⌋:ℝ)]
      linarith [floor_error u]
    simpa only [g, Polynomial.eval_sub, eval_mul, eval_C] using he t hu
  have hm := translated_bound hd (by positivity) hg hi
  unfold g at hm
  rw [map_sub, taylor_mul, taylor_C, coeff_sub, coeff_C_mul, integer_taylor] at hm
  refine ⟨(taylor ⌊u⌋ r).coeff i, ?_⟩
  calc
    _ ≤ interpolation d * T ^ 2 / (h / Q / 2) ^ i := (le_div_iff₀ (by positivity)).mpr hm
    _ = (interpolation d * 2 ^ i) * T ^ 2 * (Q / h) ^ i := by
      rw [div_pow, div_pow, div_pow]
      field_simp
    _ ≤ _ := by
      have := zero_lt_one.trans_le (interpolation_ge d)
      unfold inputCost
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi)
          (by positivity)) (by positivity)) (by positivity)

variable [Fintype ι] {B : Bracket ι} {E : Edges α} {x : α → ℝ}
  {v : α → ℕ → ι → ℝ} {z : α → ℕ → ℝ}

theorem Raw.compatible (he : Raw B d b E x v z Q h T)
    (hq : 0 < Q) (hh : 2 ≤ h / Q) (hb : 0 < b) (hbt : (b : ℝ) ≤ T) (i : ι) :
    Compatible E x (component d v i) d b Q h (inputCost d * T ^ 2) := by
  intro a l p q hp
  obtain ⟨c, D, ⟨e⟩⟩ := he hp
  let u := h * x a / q
  refine ⟨⌊u⌋, ?_, ?_⟩
  · rw [abs_sub_comm]
    exact (floor_error u).trans (by linarith)
  intro j _ hj
  apply horizontal_near hq hh (edge_degree (component_degree d v i) _ _ _ _)
    (intPoly_degree d (fun j => c j i)) _ hj
  intro t ht
  rw [edge_eval, component_eval, component_eval, e.horizontal, intPoly_eval]
  simp only [Pi.add_apply, rightVector]
  have hT : 0 ≤ T := (Nat.cast_nonneg b).trans hbt
  calc
    _ = |(b : ℝ) * (e.e i).eval t| := by
      congr 1
      field_simp
      ring
    _ ≤ T ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg b), sq]
      exact mul_le_mul hbt (e.esmall t ht i) (abs_nonneg _) hT

end

section

open Filter ErdosGRH Chowla.PrimeTwist

variable {ι α : Type*} {I : Finset ι} {P : Finset ℕ} {d b₀ i n j : ℕ}
  {Y Q h K M T L a c N : ℝ}
  {E : Edges α} {x : α → ℝ} {v : α → ℕ → ι → ℝ} {S : Finset α}

/-- One denominator and one real parameter approximate the polynomial data on `S`. -/
def Coord (p : α → ℝ[X]) (x : α → ℝ) (S : Finset α) (d : ℕ) (Y h K : ℝ) : Prop :=
  ∃ (b : ℕ) (τ : ℝ), 0 < b ∧ (b : ℝ) ≤ K ∧ |τ| ≤ K * Y ^ (d + 1) ∧
    ∀ r ∈ S, Approx (p r) d b (h * x r) h τ K

/-- A common set carrying many edges admits the required approximation in every specified
coordinate. -/
def Coordinates (E : Edges α) (x : α → ℝ) (v : α → ℕ → ι → ℝ)
    (P : Finset ℕ) (I : Finset ι) (d : ℕ) (Y h K : ℝ) : Prop :=
  ∃ S : Finset α, Y * (P.card : ℝ) ^ 2 / K ≤ countEdges E S S ∧
    ∀ i ∈ I, Coord (component d v i) x S d Y h K

theorem Coord.restrict {p : α → ℝ[X]} {S' : Finset α}
    (hC : Coord p x S d Y h K) (hy : 0 ≤ Y) (hK : K ≤ M) (hs : S' ⊆ S) :
    Coord p x S' d Y h M := by
  obtain ⟨b, τ, hb, hb', ht, h⟩ := hC
  refine ⟨b, τ, hb, hb'.trans hK, ht.trans (mul_le_mul_of_nonneg_right hK (by positivity)), ?_⟩
  intro r hr
  obtain ⟨c, R, hR, he⟩ := h r (hs hr)
  exact ⟨c, R, hR, fun t ht => (he t ht).trans hK⟩

theorem add_coordinate [DecidableEq α] [DecidableEq ι] {i : ι} {K' : ℝ}
    (hy : 0 < Y) (hm : 0 < M) (hm' : M ≤ K') (hl : M * L ≤ K') (hK : K ≤ K')
    (hI : ∀ r ∈ I, Coord (component d v r) x S d Y h K)
    (hstep : Result (induced E S) x (component d v i) P d Y h L M) :
    Coordinates E x v P (insert i I) d Y h K' := by
  obtain ⟨V, b, τ, he, hb, hb', ht, hp⟩ := hstep
  rw [count_induced] at he
  refine ⟨V ∩ S, (div_le_div_of_nonneg_left (by positivity) hm hm').trans he, ?_⟩
  intro r hr
  rcases mem_insert.mp hr with rfl | hr
  · refine ⟨b, τ, hb, hb'.trans hm', ht.trans
      (mul_le_mul_of_nonneg_right hl (by positivity)), ?_⟩
    intro u hu
    obtain ⟨c, R, hR, hs⟩ := hp u (mem_inter.mp hu).1
    exact ⟨c, R, hR, fun t ht => (hs t ht).trans hl⟩
  exact (hI r hr).restrict hy.le hK inter_subset_right

theorem fixed_power (A : ℝ) : ∃ j : ℕ, ∀ T : ℝ, 2 ≤ T → A ≤ T ^ j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt A (by norm_num : (1 : ℝ)<2)
  exact ⟨j, fun _ ht => hj.le.trans (pow_le_pow_left₀ (by norm_num) ht j)⟩

theorem inverse_gap (hN : 1 ≤ N) (hT : 0 < T) (ht : T ≤ N ^ c) (hc : c * (n : ℝ) ≤ a) :
    N ^ (-a) ≤ 1 / T ^ n := by
  have hN' := zero_lt_one.trans_le hN
  rw [Real.rpow_neg hN'.le, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_left₀ hT.le ht n).trans (by
    rw [← Real.rpow_mul_natCast hN'.le]
    exact Real.rpow_le_rpow_of_exponent_le hN hc)

/-- Any fixed cost in T fits into a single Q by choosing a smaller exponent. -/
theorem eventually_power (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (j : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q →
    Q ^ 3 ≤ Y → ∀ T : ℝ, 2 ≤ T → T ≤ ((dyadicPrimes Q).card : ℝ) ^ c → A * T ^ j ≤ Q := by
  obtain ⟨hc, hc'⟩ := next_margin zero_lt_one j
  refine ⟨_, hc, ?_⟩
  filter_upwards [eventually_scale hGRH, eventually_counts hGRH (eventually_afford hc' hA)]
    with Y hs hy
  intro Q hlo hup T ht ht'
  have hy' := hs Q hlo hup
  have hT : 0 < T := by linarith
  have h2 := hy Q hlo hup (1 / T) Q (by positivity) hy'.qpos hy'.count (by
    rw [Real.rpow_neg hy'.npos.le, ← one_div]
    exact one_div_le_one_div_of_le hT ht')
  rwa [one_div, inv_pow, div_inv_eq_mul] at h2

theorem power_lower (hT : 2 ≤ T) (hn : 0 < n) : T ≤ T ^ n := by
  simpa using pow_le_pow_right₀ (by linarith : 1 ≤ T) hn

theorem decrease_gap (hN : 1 ≤ N) (hc : c ≤ a) (ht : T ≤ N ^ c) :
    T ≤ N ^ a := ht.trans (Real.rpow_le_rpow_of_exponent_le hN hc)

theorem transition_size {A : ℝ}
    (hT : 2 ≤ T) (hA : A * inputCost d ≤ T ^ j) (ha : 0 < A)
    (i n : ℕ) :
    let M := A / (1 / T ^ (i + 1)) ^ n
    let K := T ^ (i + j + (i + 1) * n + 2)
    0 < M ∧ M ≤ K ∧ M * (inputCost d * T ^ 2) ≤ K ∧ T ^ i ≤ K := by
  have ht : 1 ≤ T := by linarith
  have h0 := zero_lt_one.trans_le ht
  let M := A / (1 / T ^ (i + 1)) ^ n
  let K := T ^ (i + j + (i + 1) * n + 2)
  have hm : 0 < M := by unfold M; positivity
  have hl : 1 ≤ inputCost d * T ^ 2 := one_le_mul_of_one_le_of_one_le
    (inputCost_ge d) (one_le_pow₀ ht)
  have hmk : M * (inputCost d * T ^ 2) ≤ K := by
    unfold M K
    rw [one_div, inv_pow, div_inv_eq_mul, ← pow_mul, pow_add T (i + j + (i + 1) * n) 2,
      pow_add T (i + j) ((i + 1) * n),
      pow_add T i j]
    calc
      _ = (A * inputCost d) * T ^ ((i + 1) * n) * T ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (hA.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))) (by positivity))
        (by positivity)
  exact ⟨hm, (le_mul_of_one_le_right hm.le hl).trans hmk, hmk,
    pow_le_pow_right₀ ht (by omega)⟩

theorem induced_density [Fintype α] [DecidableEq α]
    (hp : Positions E x P Y Q) (ht : 2 ≤ T)
    (he : Y * (P.card : ℝ) ^ 2 / T ^ n ≤ countEdges E S S) :
    1 / T ^ (n + 1) * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤
      countEdges (induced E S) univ univ := by
  have h0 : 0 < T := by linarith
  have hsize : (Fintype.card α : ℝ) ≤ 2 * Y := by simpa using hp.card_bound univ
  apply le_trans _ (next_density hsize (by positivity) he)
  have hm : 2 * T ^ n ≤ T ^ (n + 1) := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  gcongr

theorem scale_height (hq : 1 ≤ Q) (hh : Q ^ 20 ≤ h) (hL : L ≤ Q) :
    Q ^ 5 * L ≤ h := by
  calc
    _ ≤ Q ^ 5 * Q := mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hq) _)
    _ = Q ^ 6 := by ring
    _ ≤ _ := (pow_le_pow_right₀ hq (show 6 ≤ 20 by decide)).trans hh

/-- Uniform coordinate approximation statement for `r` coordinates of degree at most `d`. -/
def Family.{u, v} (r d : ℕ) : Prop :=
  ∃ (j : ℕ) (a : ℝ), 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      ∀ {α : Type u} {ι : Type v} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {v : α → ℕ → ι → ℝ} {h T : ℝ} {b₀ : ℕ}
        (I : Finset ι), I.card = r → Positions E x (dyadicPrimes Q) Y Q → Balanced E →
        2 ≤ T → T ≤ ((dyadicPrimes Q).card : ℝ) ^ a → Q ^ 20 ≤ h →
        Y * ((dyadicPrimes Q).card : ℝ) ^ 2 ≤ T * countEdges E univ univ →
        0 < b₀ → (b₀ : ℝ) ≤ T →
        (∀ i : ι, Compatible E x (component d v i) d b₀ Q h (inputCost d * T ^ 2)) →
        Coordinates E x v (dyadicPrimes Q) I d Y h (T ^ j)

universe u v

theorem family_zero (d : ℕ) : Family.{u, v} 0 d := by
  refine ⟨1, 1, zero_lt_one, Eventually.of_forall ?_⟩
  intro Y Q _ _ α ι inst dec ne E x v h T b₀ I hI _ _ ht _ _ he _ _ _
  rw [Finset.card_eq_zero.mp hI]
  refine ⟨univ, ?_, by simp⟩
  rw [pow_one, div_le_iff₀' (by linarith : 0 < T)]
  exact he

theorem family_step (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    {r : ℕ} (ih : Family.{u, v} r d) : Family.{u, v} (r + 1) d := by
  obtain ⟨l, a, ha, hI⟩ := ih
  obtain ⟨A, n, b, hA, hb, hp⟩ := uniform_result.{u} hGRH d 1
  obtain ⟨j, hj⟩ := fixed_power (A * inputCost d)
  obtain ⟨c, hc, hcost⟩ := eventually_power hGRH 2
    (zero_lt_one.trans_le (inputCost_ge d))
  let e := min densityGap (b / ((l + 1 : ℕ) + 1 : ℝ))
  have hgap := next_margin hb (l + 1)
  let w := min a (min c e)
  refine ⟨l + j + (l + 1) * n + 2, w, lt_min ha (lt_min hc hgap.1), ?_⟩
  filter_upwards [hI, hp, hcost, eventually_scale hGRH] with Y hprev hstep hpow hs
  intro Q hlo hup α ι inst dec ne E x v h T b₀ I hcard hpos hsym ht hT hh he h₀ h₀' hf
  classical
  have hN : (1 : ℝ) ≤ (dyadicPrimes Q).card := by linarith [(hs Q hlo hup).n16]
  have hT' : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT'
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < I.card)
  have hc' : (I.erase i).card = r := by rw [card_erase_of_mem hi, hcard, Nat.add_sub_cancel]
  obtain ⟨S, hS, hcoord⟩ := hprev Q hlo hup (I.erase i) hc' hpos hsym ht
    (decrease_gap hN (show w ≤ a from min_le_left _ _) hT) hh he h₀ h₀' hf
  have hW : w ≤ min c e := min_le_right _ _
  have hL := hpow Q hlo hup T ht (decrease_gap hN (hW.trans (min_le_left _ _)) hT)
  have hδ := inverse_gap hN hT₀ (decrease_gap hN (hW.trans (min_le_right _ _)) hT)
    hgap.2.le
  have hδ' : 1 / T ^ (l + 1) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hT') (by positivity)
  have hden : (b₀ : ℝ) ≤ 1 / (1 / T ^ (l + 1)) ^ 1 := by
    rw [pow_one, one_div, one_div, inv_inv]
    exact h₀'.trans (power_lower ht (Nat.succ_pos _))
  have hcomp : Compatible (induced E S) x (component d v i) d b₀ Q h (inputCost d * T ^ 2) :=
    fun {_ _ _ _} h => hf i (mem_induced.mp h).2.2
  have hresult := hstep Q hlo hup (hpos.sub (induced_le E S)) (hsym.induced S)
    (one_le_mul_of_one_le_of_one_le (inputCost_ge d) (one_le_pow₀ hT'))
    (scale_height hpos.hQ hh hL) hδ hδ' (induced_density hpos ht hS) h₀ hden
    (component_degree d v i) hcomp
  obtain ⟨hm, hm', hL', hk⟩ := transition_size ht (hj T ht) (zero_lt_one.trans_le hA) l n
  rw [← insert_erase hi]
  exact add_coordinate hpos.ypos hm hm' hL' hk hcoord hresult

theorem family (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (r d : ℕ) : Family.{u, v} r d := by
  induction r with
  | zero => exact family_zero d
  | succ r ih => exact family_step hGRH ih

end

section

open Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} {Y Q h Z T M K τ x₀ : ℝ} {d b b₀ n r : ℕ}
  {p : ℝ[X]} {E : Edges α} {P : Finset ℕ} {x : α → ℝ} {v : α → ℕ → ι → ℝ}

/-- Coefficient after rounding the constant and clearing the rational polynomial denominator. -/
def roundedPart (b n : ℕ) (c : ℝ) (R : ℤ[X]) (j : ℕ) : ℤ :=
  (C ⌊(b : ℝ) * c⌋).coeff j + ((b / n : ℕ) : ℤ) * R.coeff j

theorem rounded_eval {R : ℤ[X]} (hd : R.natDegree ≤ d) (hn : 0 < n) (hbn : n ∣ b)
    (c t : ℝ) :
    rightEval d (roundedPart b n c R) t =
      (⌊(b : ℝ) * c⌋:ℝ) + b * ((integerPart R).eval t / n) := by
  unfold roundedPart
  rw [right_add, coefficient_clear hn hbn, rightEval_of_coeff hd,
    rightEval_of_coeff (p := C ⌊(b : ℝ) * c⌋) (by simp)]
  simp [integerPart]

theorem Approx.adjust (hp : Approx p d n (h * x₀) h τ M) (hd : p.natDegree ≤ d)
    (hh : 0 < h) (hz : 1 ≤ Z) (hy : 2 * Z ≤ Y) (hx : Y ≤ x₀)
    (hn : 0 < n) (hbn : n ∣ b) (hm : 0 < M) (ht : |τ| ≤ M * Y ^ (d + 1)) :
    ∃ R : ℕ → ℤ, ∀ t : ℝ, |t - h * x₀| ≤ Z * h →
      |(b : ℝ) * p.eval t - rightEval d R t - ((b : ℝ) * τ / Y) * Y * Real.log (t / (h * x₀))| ≤
        b * (windowFactor d Z * M) + 1 := by
  obtain ⟨c, R, hR, he⟩ := hp
  have h0 : 0 < Y := by linarith
  have he' (s : ℝ) (hs : |s - h * x₀| ≤ h) :
      |deviation (resid p c R n) τ (h * x₀) s| ≤ M := by
    rw [resid_formula]
    exact he s hs
  refine ⟨roundedPart b n c R, ?_⟩
  intro t hlt
  have her := enlarge_error (resid_degree c n hd hR) hh hz hy hx hm ht he' hlt
  rw [rounded_eval hR hn hbn, div_mul_cancel₀ _ h0.ne']
  have hie : (b : ℝ) * p.eval t -
      ((⌊(b : ℝ) * c⌋:ℝ) + b * ((integerPart R).eval t / n)) -
      (b : ℝ) * τ * Real.log (t / (h * x₀)) =
      b * deviation (resid p c R n) τ (h * x₀) t + ((b : ℝ) * c - ⌊(b : ℝ) * c⌋) := by
    rw [resid_formula]
    ring
  rw [hie]
  refine (abs_add_le _ _).trans (add_le_add ?_ (floor_error _))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left her (Nat.cast_nonneg _)

/-- The same integral polynomial subtraction works on every retained comparison. -/
def Aligned (E : Edges α) (P : Finset ℕ) (x : α → ℝ) (v : α → ℕ → ι → ℝ)
    (d b₀ : ℕ) (Y h Z K : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (R : α → ℕ → ι → ℤ) (W : ι → ℝ),
    0 < b ∧ (b : ℝ) ≤ K ∧ b₀ ∣ b ∧ Y * (P.card : ℝ) ^ 2 ≤ K * countEdges E S S ∧
    (∀ i, |W i| ≤ K * Y ^ d) ∧ ∀ a ∈ S, ∀ t : ℝ, |t - h * x a| ≤ Z * h →
    ∀ i : ι, |vectorEval (2 * d) (normalVector d b (v a) (R a)) t i -
      W i * Y * Real.log (t / (h * x a))| ≤ K

theorem common_denominator [Fintype ι] {n : ι → ℕ}
    (hb₀ : 0 < b₀) (hb₀' : (b₀ : ℝ) ≤ T) (hn : ∀ i, 0 < n i)
    (hn' : ∀ i, (n i : ℝ) ≤ M) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ T * M ^ (Fintype.card ι) ∧ b₀ ∣ b ∧ ∀ i, n i ∣ b := by
  have ht := (Nat.cast_nonneg b₀).trans hb₀'
  refine ⟨b₀ * ∏ i, n i, Nat.mul_pos hb₀ (prod_pos fun i _ => hn i), ?_,
    dvd_mul_right _ _, fun i => dvd_mul_of_dvd_right (dvd_prod_of_mem n (mem_univ i)) _⟩
  rw [Nat.cast_mul, Nat.cast_prod]
  refine mul_le_mul hb₀' ?_ (by positivity) ht
  simpa only [prod_const, card_univ] using
    (prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (n i))
      (fun i _ => hn' i))

theorem align_budget (hm : 1 ≤ M) (hz : 0 < Z)
    (hb : (b : ℝ) ≤ T * M ^ r) (hT : 1 ≤ T)
    (hk : (windowFactor d Z + 1) * (T * M ^ r * M) ≤ K) :
    M ≤ K ∧ (b : ℝ) ≤ K ∧ (b : ℝ) * M ≤ K ∧ b * (windowFactor d Z * M) + 1 ≤ K := by
  have hM := zero_lt_one.trans_le hm
  have h1 := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ (n := r) hm)
  have h2 := one_le_mul_of_one_le_of_one_le h1 hm
  have hw := window_pos d hz
  have h3 : T * M ^ r * M ≤ K :=
    (le_mul_of_one_le_left (zero_le_one.trans h2) (by linarith : 1 ≤ windowFactor d Z + 1)).trans hk
  refine ⟨(le_mul_of_one_le_left hM.le h1).trans h3,
    hb.trans ((le_mul_of_one_le_right (zero_le_one.trans h1) hm).trans h3),
    (mul_le_mul_of_nonneg_right hb hM.le).trans h3, ?_⟩
  apply le_trans _ hk
  linarith only [h2, mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ windowFactor d Z * M)]

theorem Coordinates.align [Fintype ι]
    (hc : Coordinates E x v P univ d Y h M) (hp : Positions E x P Y Q)
    (hh : 0 < h) (hz : 1 ≤ Z) (hy : 2 * Z ≤ Y) (hm : 1 ≤ M)
    (hb₀ : 0 < b₀) (hb₀' : (b₀ : ℝ) ≤ T) (ht : 1 ≤ T)
    (hk : (windowFactor d Z + 1) * (T * M ^ (Fintype.card ι) * M) ≤ K) :
    Aligned E P x v d b₀ Y h Z K := by
  obtain ⟨S, hS, hcoord⟩ := hc
  have hall : ∀ i, ∃ (n : ℕ) (τ : ℝ), 0 < n ∧ (n : ℝ) ≤ M ∧ |τ| ≤ M * Y ^ (d + 1) ∧
      ∀ a ∈ S, Approx (component d v i a) d n (h * x a) h τ M :=
    fun i => hcoord i (mem_univ i)
  choose n τ hn hn' hτ ha using hall
  obtain ⟨b, hb, hb', hd, hd'⟩ := common_denominator hb₀ hb₀' hn hn'
  obtain ⟨hmk, hbk, hbmk, hb'k⟩ := align_budget hm (zero_lt_one.trans_le hz) hb' ht hk
  have hM := zero_lt_one.trans_le hm
  have hY := hp.ypos
  have hadj (a : α) (i : ι) : ∃ r : ℕ → ℤ, a ∈ S → ∀ t : ℝ, |t - h * x a| ≤ Z * h →
      |(b : ℝ) * (component d v i a).eval t - rightEval d r t -
        (b * τ i / Y) * Y * Real.log (t / (h * x a))| ≤ K := by
    by_cases h : a ∈ S
    · obtain ⟨r, hr⟩ := (ha i a h).adjust (component_degree _ _ _ _) hh hz hy
        (hp.scale a).1 (hn i) (hd' i) hM (hτ i)
      exact ⟨r, fun _ t ht => (hr t ht).trans hb'k⟩
    exact ⟨0, fun ha => (h ha).elim⟩
  choose r hr using hadj
  refine ⟨S, b, (fun a j i => r a i j), (fun i => b * τ i / Y), hb, hbk, hd, ?_, ?_, ?_⟩
  · rw [div_le_iff₀' hM] at hS
    exact hS.trans (mul_le_mul_of_nonneg_right hmk (Nat.cast_nonneg _))
  · intro i
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg b), abs_of_pos hY, div_le_iff₀ hY]
    have h1 := mul_le_mul_of_nonneg_left (hτ i) (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    rw [← mul_assoc] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hbmk (by positivity : 0 ≤ Y ^ (d + 1))).trans_eq
      (by rw [pow_succ, mul_assoc]))
  intro a ha' t hlt i
  have hh' := hr a i ha' t hlt
  rw [component_eval] at hh'
  rw [normalVector_eval, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rightVector, Nat.cast_one,
    div_one]
  exact hh'

end

end Poly
end
end Chowla.Lift
