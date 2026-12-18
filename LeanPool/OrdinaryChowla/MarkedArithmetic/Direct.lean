/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Cyclic
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Centered
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Collisions
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Direct -/

@[expose] public section
noncomputable section

/-! ## Cube -/

section

open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators
variable {s D M : ℕ} [NeZero D]

lemma conj_real (j : ℕ) (x : ℝ) : conjugationPower j x = (x : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [conjugationPower, ih]

lemma gowers_real (s : ℕ) (f : ZMod D → ℝ) :
    gowersNorm (s + 1) (fun x => (f x : ℂ)) ^ (2 ^ (s + 1)) =
      𝔼 h : Fin (s + 1) → ZMod D, 𝔼 x, ∏ ω : Vertex (s + 1), f (x + cubeShift h ω) := by
  rw [gowersNorm_pow, ← mixedGowersMoment_const, mixedGowersMoment_eq_expect_cube]
  simp only [mixedCubeProduct, conj_real, ← Complex.ofReal_prod, expect_re, Complex.ofReal_re]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N L : ℝ}

/-- Translate of the centered arithmetic weight. -/
def v (A : ι → Finset ℕ) (a : ℤ) (x : ℤ) : ℂ := centered A (a + x)

/-- Centered weight embedded in a cyclic group by zero extension beyond the interval. -/
def pad (A : ι → Finset ℕ) (M : ℕ) (a : ℤ) (x : ZMod D) : ℝ :=
  if x.val < M then centered A (a + x.val) else 0

lemma padded_v (A : ι → Finset ℕ) (M : ℕ) (a : ℤ) :
    Direct.padded D M (v A a) = (fun x : ZMod D => (pad A M a x : ℂ)) := by
  funext x
  unfold Direct.padded pad v
  split <;> simp

/-- Cost of expanding all centered factors of a cube. -/
def cubeCost (s K n : ℕ) (U H N L d : ℝ) :=
  2 ^ (2 ^ s) * budget (2 ^ s) K n U H N L d

omit [Fintype ι] [DecidableEq ι] in
lemma Data.cube_nonneg (h : Data A P U H N) (s K n : ℕ) (hL : 0 ≤ L)
    {d : ℝ} (hd : 0 ≤ d) : 0 ≤ cubeCost s K n U H N L d :=
  mul_nonneg (by positivity) (h.budget_nonneg _ _ _ hL hd)

omit [NeZero D] in
lemma val_diff (x y : ZMod D) (M : ℕ) (hx : x.val < M) (hy : y.val < M)
    (hM : (M : ℝ) ≤ Real.exp L) :
    (((x.val : ℤ) - y.val).natAbs : ℝ) ≤ Real.exp L :=
  le_trans (Nat.cast_le.mpr (show ((x.val : ℤ) - y.val).natAbs ≤ M by omega)) hM

lemma Data.cube_sum (h : Data A P U H N) {K : ℕ} (hK : 2 ^ s * Fintype.card ι ≤ K) (hL : 0 ≤ L)
    (hM : (M : ℝ) ≤ Real.exp L) (a : ℤ) (n : ℕ) (g : Fin s → ZMod D) (x : ZMod D) :
    (∑ t ∈ range n, ∏ ω : Vertex s, pad A M (a + t) (x + cubeShift g ω)) ≤
      cubeCost s K n U H N L P⁻¹ + collisions g * cubeCost s K n U H N L 1 := by
  have h0 := h.cube_nonneg s K n hL zero_le_one
  have h1 := h.cube_nonneg s K n hL (inv_nonneg.mpr (zero_le_one.trans h.ppos))
  have h2 := mul_nonneg (collisions_nonneg g) h0
  by_cases hall : ∀ ω : Vertex s, (x + cubeShift g ω).val < M
  · let z (ω : Vertex s) : ℤ := (x + cubeShift g ω).val
    have he : (∑ t ∈ range n, ∏ ω : Vertex s, pad A M (a + t) (x + cubeShift g ω)) =
        centeredSum A z a n := by simp only [pad, hall, ↓reduceIte, centeredSum, z]
    rw [he]
    apply (le_abs_self _).trans
    have hK' : Fintype.card (Vertex s × ι) ≤ K := by simpa using hK
    by_cases hi : Function.Injective (cubeShift g)
    · have hz : Function.Injective z := by
        intro i j hij
        apply hi
        apply add_left_cancel (a:=x)
        exact ZMod.val_injective _ (Int.ofNat_inj.mp hij)
      have hu := h.centered_distinct (card_vertex s).le hK' hL z hz
        (fun i j => val_diff _ _ M (hall i) (hall j) hM) a n
      rw [card_vertex] at hu
      exact hu.trans (le_add_of_nonneg_right h2)
    · have hu := h.centered_upper (R:=2 ^ s) hK' hL z a n
      rw [card_vertex] at hu
      exact hu.trans ((le_mul_of_one_le_left h0 (collision_one hi)).trans
        (le_add_of_nonneg_left h1))
  · push Not at hall
    obtain ⟨ω, hω⟩ := hall
    have he (t : ℕ) : (∏ i : Vertex s, pad A M (a + t) (x + cubeShift g i)) = 0 :=
      prod_eq_zero (mem_univ ω) (ite_eq_right (not_lt.mpr hω))
    simp only [he, sum_const_zero]
    exact add_nonneg h1 h2

/-- Expected power on a cyclic group. The exceptional term costs at most
the number of ordered vertex pairs divided by the group size. -/
def powerCost (s K n D : ℕ) (P U H N L : ℝ) :=
  cubeCost s K n U H N L P⁻¹ +
    ((2 : ℝ) ^ s * (2 ^ s * (D : ℝ)⁻¹)) * cubeCost s K n U H N L 1

theorem Data.gowers_sum (h : Data A P U H N) {K : ℕ}
    (hK : 2 ^ (s + 1) * Fintype.card ι ≤ K) (hL : 0 ≤ L) (hM : (M : ℝ) ≤ Real.exp L)
    (a : ℤ) (n D : ℕ) [NeZero D] :
    (∑ t ∈ range n, gowersNorm (s + 1) (Direct.padded D M (v A (a + t))) ^ (2 ^ (s + 1))) ≤
      powerCost (s + 1) K n D P U H N L := by
  simp only [padded_v, gowers_real, ← expect_sum_comm]
  let F (g : Fin (s + 1) → ZMod D) := cubeCost (s + 1) K n U H N L P⁻¹ +
    collisions g * cubeCost (s + 1) K n U H N L 1
  apply le_trans (b:=𝔼 g : Fin (s + 1) → ZMod D, F g)
  · apply expect_le_expect
    intro g _
    apply expect_le univ_nonempty
    intro x _
    exact h.cube_sum hK hL hM a n g x
  · unfold F powerCost
    rw [expect_add_distrib, Fintype.expect_const, ← expect_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (expect_collisions _ _) (h.cube_nonneg _ _ _ hL zero_le_one))

end Chowla.MarkedArithmetic

end

/-! ## Sliding -/

section

open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

/-- Local moment on one translated test interval. -/
def power (M k : ℕ) (v : ℤ → ℂ) : ℝ :=
  𝔼 x ∈ Ico 0 (M : ℤ), ‖v x‖^k

/-- Absolute correlation of the two words on the interval of length `M`. -/
def corr (M : ℕ) (v f : ℤ → ℂ) : ℝ :=
  ‖finiteCorrelation (Ico 0 (M : ℤ)) v f‖

lemma corr_le {M : ℕ} [NeZero M] (v f : ℤ → ℂ)
    (hf : ∀ x ∈ Ico 0 (M : ℤ), ‖f x‖ ≤ 1) {θ : ℝ} (hθ : 0 < θ) :
    corr M v f ≤ θ * power M 2 v + θ⁻¹ := by
  have hs : (Ico 0 (M : ℤ)).Nonempty :=
    ⟨0, mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  unfold corr power finiteCorrelation
  rw [mul_expect, ← expect_const hs θ⁻¹, ← expect_add_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  apply expect_le_expect
  intro x hx
  rw [norm_mul, norm_star]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hf x hx)).trans ?_
  apply le_of_mul_le_mul_left _ hθ
  rw [mul_add, mul_inv_cancel₀ hθ.ne']
  nlinarith only [sq_nonneg (θ * ‖v x‖-1 / 2)]

lemma scalar_markov {x b y z θ t r w : ℝ} (k : ℕ)
    (hb : 0 ≤ b) (ht : 0 < t) (hr : 0 < r) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hθ : 0 < θ) (h : x ≤ θ * w + θ⁻¹)
    (hdet : y ≤ t → b ≤ x → r ≤ z) :
    x ≤ b + θ * w + θ⁻¹ * (t⁻¹ * y + (r ^ k)⁻¹ * z ^ k) := by
  have ht' : 0 ≤ t⁻¹ * y := by positivity
  have hr' : 0 ≤ (r ^ k)⁻¹ * z ^ k := by positivity
  by_cases hbx : x ≤ b
  · exact hbx.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  have hone : 1 ≤ t⁻¹ * y + (r ^ k)⁻¹ * z ^ k := by
    by_cases hyt : y ≤ t
    · apply le_add_of_nonneg_of_le ht'
      rw [le_inv_mul_iff₀ (by positivity), mul_one]
      exact pow_le_pow_left₀ hr.le (hdet hyt (not_le.mp hbx).le) _
    · apply le_add_of_le_of_nonneg _ hr'
      rw [le_inv_mul_iff₀ ht, mul_one]
      exact (not_le.mp hyt).le
  exact h.trans (add_le_add (le_add_of_nonneg_left hb)
    (le_mul_of_one_le_right (by positivity) hone))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N L : ℝ} {M D s K n k : ℕ}

lemma power_nonneg (M k : ℕ) (f : ℤ → ℂ) : 0 ≤ power M k f :=
  expect_nonneg (fun _ _ => by positivity)

/-- Moment budget with the contribution of the constant term included. -/
def inputCost (i n k : ℕ) (U H N : ℝ) :=
  budget k (k * i) n U H N 0 1 + n

lemma Data.power_sum (h : Data A P U H N) (M : ℕ) [NeZero M]
    (k n : ℕ) (a : ℤ) :
    (∑ t ∈ range n, power M k (v A (a + t))) ≤ inputCost (Fintype.card ι) n k U H N := by
  unfold power
  rw [← expect_sum_comm]
  apply expect_le ⟨0, mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  intro x hx
  simp only [v, Complex.norm_real, Real.norm_eq_abs, add_right_comm a _ x]
  exact h.centered_pow k n (a + x)

/-- Detector implication required at one sliding interval. -/
def Detected (s D M k : ℕ) [NeZero D] (b t r : ℝ) (w f : ℤ → ℂ) : Prop :=
  (∀ x ∈ Ico 0 (M : ℤ), ‖f x‖ ≤ 1) ∧
    (power M k w ≤ t → b ≤ corr M w f → r ≤ gowersNorm (s + 1) (Direct.padded D M w))

/-- Error allowance for passing from the original interval to sliding windows. -/
def slideCost (s K i n D k : ℕ) (P U H N L b t r θ : ℝ) : ℝ :=
  n * b + θ * inputCost i n 2 U H N +
    θ⁻¹ * (t⁻¹ * inputCost i n k U H N +
      (r ^ (2 ^ (s + 1)))⁻¹ * powerCost (s + 1) K n D P U H N L)

variable [NeZero D] [NeZero M] {b t r θ : ℝ}

theorem Data.sliding (h : Data A P U H N) (hK : 2 ^ (s + 1) * Fintype.card ι ≤ K)
    (hL : 0 ≤ L) (hM : (M : ℝ) ≤ Real.exp L) (hb : 0 ≤ b) (ht : 0 < t)
    (hr : 0 < r) (hθ : 0 < θ) (a : ℤ) (f : ℕ → ℤ → ℂ)
    (hf : ∀ j ∈ range n, Detected s D M k b t r (v A (a + j)) (f j)) :
    (∑ j ∈ range n, corr M (v A (a + j)) (f j)) ≤
      slideCost s K (Fintype.card ι) n D k P U H N L b t r θ := by
  have hv (j : ℕ) (hj : j ∈ range n) := scalar_markov (2 ^ (s + 1)) hb ht hr
    (power_nonneg M k (v A (a + j))) (gowersNorm_nonneg s (Direct.padded D M (v A (a + j))))
    (power_nonneg M 2 (v A (a + j))) hθ (corr_le _ _ (hf j hj).1 hθ) (hf j hj).2
  apply (sum_le_sum hv).trans
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.power_sum M 2 n a) hθ.le))
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (h.power_sum M k n a) (by positivity))
        (mul_le_mul_of_nonneg_left (h.gowers_sum hK hL hM a n D) (by positivity)))
      (by positivity))

end Chowla.MarkedArithmetic

end

/-! ## Detector -/

section

open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

/-- A bounded cyclic witness restricted to an interval and multiplied by a periodic weight
of bounded mass. -/
def Allowed (d c M : ℕ) (p B : ℝ) (f : ℤ → ℂ) : Prop :=
  ∃ u : ℤ → ℂ, Direct.CyclicWitness d c p u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
  ∃ q : ℕ, ∃ _h : NeZero q, ∃ w : ZMod q → ℂ,
    (∀ j, ‖w j‖ ≤ 1) ∧ (∑ j, ‖w j‖) ≤ Real.exp B ∧
    ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧
      f = fun x => u x * finiteIndicator (Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q)

lemma detector (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p B : ℝ, 0 ≤ p →
      ∀ D M : ℕ, ∀ [NeZero D] [NeZero M], 2 * M ≤ D →
      ∀ A ε : ℝ, 1 ≤ A → 0 ≤ ε → ∀ k : ℕ,
      ∀ v f : ℤ → ℂ, Allowed d c M p B f →
      Detected d D M (2 ^ (d + 1) + k) (A * Real.exp (-p) + ε ^ (2 ^ (d + 1)))
        (ε ^ (2 ^ (d + 1)) * A ^ k) ((M : ℝ) / D * (A * Real.exp (-((p + C) ^ C + B)) - 2 * ε))
          v f := by
  obtain ⟨C, hC, hdet⟩ := Direct.exists_weighted_cyclic_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p B hp D M _ _ hMD A ε hA hε k v f hf
  obtain ⟨u, hu, hu', q, hq, w, hw, hw', a, b, hab, hb, rfl⟩ := hf
  refine ⟨?_, hdet p hp u hu hu' q w B hw hw' D M a b hMD hab hb v A ε k hA hε⟩
  intro x _
  rw [norm_mul, norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (hw _)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one _ x)).trans (hu' x))

end Chowla.MarkedArithmetic

end

open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real
open scoped BigOperators

/-- All quantitative assumptions in one finite, readily checked predicate.
The truncation cap is exp(p/2); the higher moment index k may grow. -/
structure Feasible (d C i K M D n k : ℕ) (p B P U H N L : ℝ) : Prop where
  dimension : 2 ^ (d + 1) * i ≤ K
  length : 2 * M ≤ D
  width : 0 ≤ L
  span : (M : ℝ) ≤ exp L
  sizes : Scales M D (2 ^ (d + 1)) k p ((p + C) ^ C + B)
  second : inputCost i n 2 U H N ≤ n * exp (p / 16)
  high : inputCost i n (2 ^ (d + 1) + k) U H N ≤ n * exp (p * k / 8)
  cube : powerCost (d + 1) K n D P U H N L ≤ n * exp (-4 * (↑(2 ^ (d + 1) : ℕ) : ℝ) *
    ((p + C) ^ C + B))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N : ℝ}

theorem Data.direct (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C (Fintype.card ι) K M D n k p B P U H N L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a + j)) (f j)) ≤ 5 * n * exp (-p / 16) := by
  obtain ⟨C, hC, hdet⟩ := detector d hd c
  refine ⟨C, hC, ?_⟩
  intro K M D n k _ _ p B L Hf a f hf
  let q := (p + C) ^ C + B
  have hp := Hf.sizes.p_pos
  have hA : 1 ≤ exp (p / 2) := one_le_exp_iff.mpr (by positivity)
  have hc (j : ℕ) (hj : j ∈ range n) :=
    hdet p B hp.le D M Hf.length _ (exp (-q)) hA (exp_pos _).le k
      (v A (a + j)) (f j) (hf j hj)
  apply (h.sliding Hf.dimension Hf.width Hf.span
    (by positivity) (by positivity) Hf.sizes.rpos (exp_pos (-p / 8)) a f hc).trans
  exact Hf.sizes.recombine (Nat.cast_nonneg n) Hf.second Hf.high Hf.cube

end Chowla.MarkedArithmetic
