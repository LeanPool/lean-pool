/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.BooleanCubeProduct
public import LeanPool.OrdinaryChowla.Sieve.Scale
public import LeanPool.OrdinaryChowla.Sieve.Transfer
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing fixed powers of the prime majorization loss

The truncation parameter can be chosen before P, uniformly for all
larger scales, cyclic groups, and interval endpoints.
-/

@[expose] public section
noncomputable section

/-! ## Mixed moments of the block sieve on cyclic cubes -/

section

open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

/-- Boolean vertex of the cube of dimension `s`. -/
abbrev Vertex (s : ℕ) := Fin s → Bool

/-- Tuple of increments and a base point in the cyclic model. -/
abbrev Cube (N s : ℕ) := (Fin s → ZMod N) × ZMod N

variable {N Q s : ℕ}

/-- Evaluation at a cube vertex, as an additive homomorphism. -/
def vertex (N : ℕ) (ω : Vertex s) : Cube N s →+ ZMod N where
  toFun x := x.2 + cubeShift x.1 ω
  map_zero' := by simp [cubeShift]
  map_add' x y := by
    have h (i : Fin s) : (if ω i then x.1 i + y.1 i else 0) =
        (if ω i then x.1 i else 0) + (if ω i then y.1 i else 0) := by split <;> simp
    simp only [cubeShift, Prod.fst_add, Prod.snd_add, Pi.add_apply, h, sum_add_distrib]
    abel

lemma vertex_apply (ω : Vertex s) (x : Cube N s) :
    vertex N ω x = x.2 + cubeShift x.1 ω := rfl

lemma vertex_surj (ω : Vertex s) : Function.Surjective (vertex N ω) := by
  intro x
  exact ⟨(0, x), by simp [vertex_apply, cubeShift]⟩

private lemma step_one (i : Fin s) (a : ZMod N) (ω : Vertex s) :
    cubeShift (fun j => if j = i then a else 0) ω = if ω i then a else 0 := by
  unfold cubeShift
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma vertex_pair_surj (ω τ : Vertex s) (h : ω ≠ τ) :
    Function.Surjective ((vertex N ω).prod (vertex N τ)) := by
  intro z
  obtain ⟨i, hi⟩ : ∃ i, ω i ≠ τ i := not_forall.mp (fun h' => h (funext h'))
  cases ha : ω i <;> cases hb : τ i
  · exact (hi (ha.trans hb.symm)).elim
  · exact ⟨((fun j => if j = i then z.2 - z.1 else 0), z.1), by
      simp [AddMonoidHom.prod_apply, vertex_apply, step_one, ha, hb]⟩
  · exact ⟨((fun j => if j = i then z.1 - z.2 else 0), z.2), by
      simp [AddMonoidHom.prod_apply, vertex_apply, step_one, ha, hb]⟩
  · exact (hi (ha.trans hb.symm)).elim

variable {κ J : Type*} {q : κ → ℕ}

/-- The cylinder modulus only needs to bound each *step*. The loss
in shifting a vertex is at most the number of coordinates. -/
theorem cube_small_lifts [NeZero Q] (hq : ∀ p, 2 ≤ q p) (hd : ∀ p, q p ∣ Q)
    (N s : ℕ) : SmallLifts q univ (vertex (s := s) N) (vertex Q) (s + 1) := by
  intro T y
  let D := ∏ p ∈ T, q p
  have hD : 0 < D := prod_pos fun p _ => by have := hq p; omega
  let u (a : ZMod Q) := a.val % D
  have hu (a : ZMod Q) : u a ≤ D := (Nat.mod_lt _ hD).le
  let t : Cube N s := (fun i => (u (y.1 i) : ZMod N), (u y.2 : ZMod N))
  refine ⟨t, fun ω _ => ?_⟩
  let a := u y.2 + ∑ i, if ω i then u (y.1 i) else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · have hb : (∑ i, if ω i then u (y.1 i) else 0) ≤ s * D := by
      calc
        _ ≤ ∑ _ : Fin s, D := sum_le_sum fun i _ => by
          split
          · exact hu _
          · exact Nat.zero_le _
        _ = _ := by simp
    change u y.2 + _ ≤ (s + 1) * D
    rw [add_mul, one_mul]
    have := hu y.2
    omega
  · simp [a, vertex_apply, cubeShift, t]
  · intro p hp
    let C := ZMod.castHom (hd p) (ZMod (q p))
    have hres (z : ZMod Q) : (u z : ZMod (q p)) = C z := by
      simp only [u, C, ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [ZMod.natCast_eq_natCast_iff]
      exact Nat.mod_mod_of_dvd z.val (dvd_prod_of_mem q hp)
    rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := hd p)]
    change _ = C (vertex Q ω y)
    simp only [a, Nat.cast_add, hres, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, vertex_apply,
      cubeShift, map_add, map_sum, add_right_inj]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp

/-- Error at a subset of t vertices of an s-cube. -/
def cubeError [Fintype J] (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (N s t : ℕ) : ℝ :=
  6 * (2 : ℝ) ^ s * (s + 1) / N * expansionCost q B r t + modelError q B r t

variable [Fintype κ] [Fintype J] [NeZero N]

omit [Fintype κ] in
theorem cube_mixed [Finite κ] (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (S : Finset (Vertex s)) (lo hi : ℕ) :
    |(𝔼 x : Cube N s, window univ lo hi (vertex N) x *
        ∏ ω ∈ S, majorant q B r (vertex N ω x).val) -
      (𝔼 x : Cube N s, window univ lo hi (vertex N) x)| ≤ cubeError q B r N s S.card := by
  let _ := Fintype.ofFinite κ
  let Q := ∏ p, q p
  have : NeZero Q := ⟨(show 0 < Q from prod_pos fun p _ => by have := hq p; omega).ne'⟩
  have hd (p : κ) : q p ∣ Q := dvd_prod_of_mem q (mem_univ p)
  have h := (cube_small_lifts hq hd N s).mixed
    (fun i _ => vertex_surj i) (fun i _ => vertex_surj i)
    (fun i _ j _ => vertex_pair_surj i j) hq hc hd (subset_univ S) lo hi B r hdis
  simpa [cubeError, Vertex, Fintype.card_fun] using h

end Chowla.Sieve

end

/-! ## Gowers bounds for the centered sieve on an interval -/

section

open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

/-- Inclusion-exclusion on the set of tested forms. -/
theorem centered_moment {ι Ω : Type*} [Fintype Ω]
    (U : Finset ι) (hu : U.Nonempty) (w : Ω → ℝ) (f : Ω → ι → ℝ)
    {ε : ℝ} (h : ∀ S ⊆ U, |(𝔼 x, w x * ∏ i ∈ S, f x i) - 𝔼 x, w x| ≤ ε) :
    |𝔼 x, w x * ∏ i ∈ U, (f x i - 1)| ≤ (2 : ℝ) ^ U.card * ε := by
  classical
  have hz : (∑ T ∈ U.powerset, (-1 : ℝ) ^ T.card) = 0 := by
    have he := congrArg (fun z : ℤ => (z : ℝ))
      (sum_powerset_neg_one_pow_card_of_nonempty hu)
    push_cast at he
    exact he
  have he (x : Ω) :
      w x * ∏ i ∈ U, (f x i - 1) =
      ∑ T ∈ U.powerset, (-1 : ℝ) ^ T.card * (w x * ∏ i ∈ U \ T, f x i - w x) := by
    rw [prod_sub (f x) (fun _ => 1) U]
    simp only [prod_const_one, mul_one, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hz, zero_mul, sub_zero, mul_sum]
    exact sum_congr rfl fun T _ => by ring
  simp only [he]
  rw [expect_sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _T ∈ U.powerset, ε := by
      refine sum_le_sum fun T _ => ?_
      rw [← mul_expect, expect_sub_distrib, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
      exact h _ sdiff_subset
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powerset]; push_cast; rfl

variable {κ J : Type*} [Fintype J]

/-- The discrepancy is supported on the half-open interval in canonical
representatives. No comparison between its endpoints and N is required. -/
def centered (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) {N : ℕ} (z : ZMod N) : ℂ :=
  if z.val ∈ Ico lo hi then ((majorant q B r z.val - 1 : ℝ) : ℂ) else 0

private lemma conjugation_real (j : ℕ) (a : ℝ) :
    conjugationPower j (a : ℂ) = (a : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [conjugationPower, ih]

variable {N s : ℕ}

lemma centered_product (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) (x : Cube N s) :
    mixedCubeProduct (fun _ : Vertex s => centered q B r lo hi) x.1 x.2 =
      ((window univ lo hi (vertex N) x *
        ∏ ω, (majorant q B r (vertex N ω x).val - 1) : ℝ) : ℂ) := by
  unfold mixedCubeProduct window
  split
  next h =>
    rw [one_mul, Complex.ofReal_prod]
    refine prod_congr rfl fun ω hω => ?_
    change conjugationPower _ (centered q B r lo hi (vertex N ω x)) = _
    rw [centered, ite_eq_left (h ω hω), conjugation_real]
  next h =>
    rw [zero_mul, Complex.ofReal_zero]
    push Not at h
    obtain ⟨ω, hω, hn⟩ := h
    refine prod_eq_zero hω ?_
    change conjugationPower _ (centered q B r lo hi (vertex N ω x)) = _
    rw [centered, ite_eq_right hn, map_zero]

variable [NeZero N]

lemma centered_gowersMoment (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) (s N : ℕ) [NeZero N] :
    (gowersMoment s (centered q B r lo hi (N := N))).re =
      𝔼 x : Cube N s, window univ lo hi (vertex N) x *
        ∏ ω, (majorant q B r (vertex N ω x).val - 1) := by
  let f (x : Cube N s) := mixedCubeProduct
    (fun _ : Vertex s => centered q B r lo hi) x.1 x.2
  have he : gowersMoment s (centered q B r lo hi (N := N)) = 𝔼 x, f x := by
    rw [← mixedGowersMoment_const, mixedGowersMoment_eq_expect_cube]
    symm
    simpa using (Finset.expect_product' (univ : Finset (Fin s → ZMod N))
      (univ : Finset (ZMod N)) (fun h z => f (h, z)))
  rw [he, expect_re]
  exact expect_congr rfl fun x _ => by rw [show f x = _ from centered_product q B r lo hi x,
    Complex.ofReal_re]

variable [Fintype κ] {q : κ → ℕ}

omit [Fintype κ] in
/-- The only analytic parameter is an explicit upper bound for the
mixed-moment errors at the finitely many sizes t ≤ 2^s. -/
theorem gowers_bound [Finite κ] (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (lo hi : ℕ) (hs : 0 < s)
    {ε : ℝ} (he : ∀ t ≤ 2 ^ s, cubeError q B r N s t ≤ ε) :
    gowersNorm s (centered q B r lo hi (N := N)) ^ (2 ^ s) ≤ (2 : ℝ) ^ (2 ^ s : ℕ) * ε := by
  let _ := Fintype.ofFinite κ
  cases s with
  | zero => omega
  | succ s =>
    rw [gowersNorm_pow, centered_gowersMoment]
    have hcV : (univ : Finset (Vertex (s + 1))).card = 2 ^ (s + 1) := by
      simp [Vertex]
    refine (le_abs_self _).trans ?_
    conv_rhs => rw [← hcV]
    refine centered_moment univ univ_nonempty _
      (fun (x : Cube N (s + 1)) ω => majorant q B r (vertex N ω x).val) ?_
    intro S hS
    exact (cube_mixed (N := N) hq hc B r hdis S lo hi).trans
      (he S.card ((card_le_card hS).trans hcV.le))

end Chowla.Sieve

end

/-! ## An elementary prime majorant uniform in Gowers norms

For s,R > 0 take P ≥ 2^(R (26(R+1)2^s + 1)). The nonnegative
weight dominates log P at every prime above P after a polynomial
loss in R. Its centered restriction to any interval of canonical
representatives has s-th Gowers moment at most C(s) 2^(-R)
on every cyclic group of order N ≥ P.

All constants and thresholds are explicit. In applications one
squares a progression average before applying the majorant.
-/

section

open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

/-- Constant controlling the expansion of the sieve uniformity estimate. -/
def uniformityConstant (s : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 ^ s : ℕ) *
    (6 * (2 : ℝ) ^ s * (s + 1) + modelConstant (2 ^ s))

/-- Centered sieve weight restricted to the specified cyclic interval. -/
def fluctuation (s R P lo hi : ℕ) {N : ℕ} (z : ZMod N) : ℂ :=
  if z.val ∈ Ico lo hi then (weight s R P z.val : ℂ) - 1 else 0

variable {s R P N t : ℕ}

lemma fluctuation_eq (s R P lo hi : ℕ) {N : ℕ} :
    fluctuation s R P lo hi (N := N) =
    centered Subtype.val (bands R (height s R P)) (depth R (height s R P)) lo hi := by
  funext z
  simp [fluctuation, centered, weight, sieve]

lemma cubeError_le (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N) (ht : t ≤ 2 ^ s) :
    cubeError Subtype.val (bands R (height s R P)) (depth R (height s R P)) N s t ≤
    (6 * (2 : ℝ) ^ s * (s + 1) + modelConstant (2 ^ s)) * (2⁻¹ : ℝ) ^ R := by
  have hN' : 0 < N := lt_of_lt_of_le ((Nat.zero_lt_one.trans (threshold_gt s hR)).trans_le
    hP) hN
  unfold cubeError
  rw [add_mul]
  refine add_le_add ?_ (model_bound hR ht _)
  refine (mul_le_mul_of_nonneg_left (cost_at_scale hR hP hN ht) (by positivity)).trans ?_
  field_simp
  exact le_rfl

variable [NeZero N]

/-- Gowers uniformity with all parameters displayed. -/
theorem uniformity (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (lo hi : ℕ) :
    gowersNorm s (fluctuation s R P lo hi (N := N)) ^ (2 ^ s) ≤
      uniformityConstant s * (2⁻¹ : ℝ) ^ R := by
  rw [fluctuation_eq, uniformityConstant, mul_assoc]
  exact gowers_bound (fun p => (index_prime p).two_le) index_coprime _ _
    (bands_disjoint R (height s R P)) lo hi hs (fun _ ht => cubeError_le hR hP hN ht)

/-- A convenient threshold form without taking real roots. -/
theorem uniformity_le (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (lo hi : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : uniformityConstant s ≤ (2 : ℝ) ^ R * ε ^ (2 ^ s : ℕ)) :
    gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  refine le_of_pow_le_pow_left₀ (by positivity : (2 : ℕ) ^ s ≠ 0) hε
    ((uniformity hs hR hP hN lo hi).trans ?_)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact herr

/-- The full comparison certificate. The degree and constants are independent
of P, the ambient finite group, and the interval endpoints. -/
theorem prime_majorant (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N) :
    (∀ n, 0 ≤ weight s R P n) ∧
    (∀ n, n.Prime → P ≤ n → Real.log P ≤ loss s R * weight s R P n) ∧
    (∀ lo hi, gowersNorm s (fluctuation s R P lo hi (N := N)) ^ (2 ^ s) ≤
      uniformityConstant s * (2⁻¹ : ℝ) ^ R) :=
  ⟨weight_nonneg s R P, fun _ hp hn => prime_le_weight hR hP hp hn,
    uniformity hs hR hP hN⟩

end Chowla.Sieve

end

open Filter OAI.Erdos3
open scoped Topology

namespace Chowla.Sieve

/-- Absolute loss in the order-`s` sieve comparison. -/
def lossConstant (s : ℕ) : ℝ :=
  2 * (52 * (2 : ℝ) ^ s + 1) * Real.exp 10

lemma lossConstant_pos (s : ℕ) : 0 < lossConstant s := by unfold lossConstant; positivity

lemma uniformityConstant_nonneg (s : ℕ) : 0 ≤ uniformityConstant s := by
  have := localConstant_nonneg (2 ^ s)
  unfold uniformityConstant modelConstant
  positivity

lemma loss_le (s : ℕ) {R : ℕ} (hR : 0 < R) :
    loss s R ≤ lossConstant s * (R : ℝ) ^ 9 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl : (level s R : ℝ) ≤ (52 * (2 : ℝ) ^ s + 1) * R := by
    unfold level
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hR' (by positivity : 0 ≤ (2 : ℝ) ^ s)]
  unfold loss lossConstant
  calc
    _ ≤ 2 * ((52 * (2 : ℝ) ^ s + 1) * R) * (Real.exp 10 * (R : ℝ) ^ 8) := by gcongr
    _ = _ := by ring

variable {s R P N : ℕ}

/-- An explicit estimate after multiplying by any prescribed power of the loss. -/
theorem power_uniformity [NeZero N] (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hN : P ≤ N) (a lo hi : ℕ) :
    (loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N))) ^ (2 ^ s) ≤
      (lossConstant s ^ (a * 2 ^ s) * uniformityConstant s) *
        ((R : ℝ) ^ (9 * (a * 2 ^ s)) * (2⁻¹ : ℝ) ^ R) := by
  rw [mul_pow, ← pow_mul]
  have hn : 0 ≤ gowersNorm s (fluctuation s R P lo hi (N := N)) := by
    cases s with
    | zero => omega
    | succ s => exact gowersNorm_nonneg _ _
  have hc := lossConstant_pos s
  refine (mul_le_mul (pow_le_pow_left₀ (loss_pos s hR).le (loss_le s hR) (a * 2 ^ s))
    (uniformity hs hR hP hN lo hi) (pow_nonneg hn _) (by positivity)).trans ?_
  rw [mul_pow, ← pow_mul]
  exact le_of_eq (by ring)

/-- Fixed-order asymptotic form, with a uniform quantifier over all scales. -/
theorem eventually_power_uniformity (hs : 0 < s) (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ {P N : ℕ} [NeZero N],
      threshold s R ≤ P → P ≤ N → ∀ lo hi,
      loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  let C := lossConstant s ^ (a * 2 ^ s) * uniformityConstant s
  have hl : Tendsto (fun R : ℕ => C *
      ((R : ℝ) ^ (9 * (a * 2 ^ s)) * (2⁻¹ : ℝ) ^ R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (9 * (a * 2 ^ s))
        (by positivity : 0 ≤ (2⁻¹ : ℝ)) (by norm_num)).const_mul C
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds
    (pow_pos hε (2 ^ s : ℕ)))] with R hR he
  intro P N _ hP hN lo hi
  exact le_of_pow_le_pow_left₀ (by positivity : (2 : ℕ) ^ s ≠ 0) hε.le
    ((power_uniformity hs hR hP hN a lo hi).trans he.le)

theorem eventually_loss_uniformity (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ {P N : ℕ} [NeZero N],
      threshold s R ≤ P → P ≤ N → ∀ lo hi,
      loss s R * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  simpa only [pow_one] using eventually_power_uniformity hs 1 hε

end Chowla.Sieve
