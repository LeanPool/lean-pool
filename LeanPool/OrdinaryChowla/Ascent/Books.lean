/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ascent.Interface
public import LeanPool.OrdinaryChowla.Ascent.Iterate
public import LeanPool.OrdinaryChowla.Sample.Construction
public import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two compatible small dictionaries for composite and prime recovery -/

@[expose] public section
noncomputable section

/-! ## Starting the recursion at the supplied divisor dictionary -/

section

open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open scoped Topology
namespace Chowla.Ascent

variable {Q : ℕ} {ε U V : ℝ} {A : Finset ℕ}

/-- Initial periodic weight with the factorial period of the seed divisors. -/
def initialWeight (h : Sample.SeedWeights A U V ε Q) : Weight where
  M := (2 * Q).factorial
  pos := Nat.factorial_pos _
  W := fun z => Divisors.W A U V z
  nonneg := h.nonneg
  periodic := h.period
  invariant := h.invariant
  mass := fun u k => (h.average u k).2

/-- Initial state with block length `Q²`, averaging scale `Q` and the seed weight. -/
def start (h : Sample.SeedWeights A U V ε Q) (a : Code (Q ^ 2)) : State :=
  ⟨Q ^ 2, Q, initialWeight h, a⟩

theorem log_factorial (N : ℕ) (h : 0 < N) :
    Real.log (N.factorial : ℝ) ≤ (N : ℝ) ^ 2 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast h
  have hm := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos N))
    (Nat.cast_le.mpr (Nat.factorial_le_pow N))
  rw [Nat.cast_pow, Real.log_pow] at hm
  rw [sq]
  exact hm.trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)) hn.le)

theorem valid_start (hQ : Large Q) (h : Sample.SeedWeights A U V ε Q)
    (a : Code (Q ^ 2)) (ha : a.cost ≤ (Q : ℝ) ^ 2 * Sample.rho₀ Q / (V / Divisors.mass A)) :
    (start h a).Valid Q (V / Divisors.mass A) 0 := by
  have hbase := hQ.ranges.base
  have ht : Q ≤ Q ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  refine ⟨h.hQ, ht, by rw [pow_zero, pow_one]; exact ht, ?_, ?_, ?_, h.bound, ?_⟩
  · change ((Q ^ 2 : ℕ) : ℝ) ≤ _
    rw [zero_mul, Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by norm_num : (1 : ℝ) ≤ 2)) 2).trans hbase
  · rw [zero_mul]
    exact (log_factorial (2 * Q) (Nat.mul_pos (by decide) h.hQ)).trans (by
      push_cast; exact hbase)
  · intro p hp hd
    rw [zero_mul]
    have hl : p ≤ 2 * Q := hp.dvd_factorial.mp hd
    have hq : 1 ≤ 2 * (Q : ℝ) := by
      have hq' := hQ.q1
      linarith
    exact le_trans (by exact_mod_cast hl : (p : ℝ) ≤ 2 * (Q : ℝ))
      ((le_self_pow₀ hq (by decide : (2 : ℕ) ≠ 0)).trans hbase)
  · change a.cost ≤ (↑(Q ^ 2) : ℝ) * rho Q 0 / B Q _ 0
    rwa [rho_zero, B_zero, Nat.cast_pow]

theorem start_of_seed (u : Cut) (hQ : Large Q) (hs : Sample.Seed u 128 ε Q) :
    ∃ (A : Finset ℕ) (U V : ℝ) (h : Sample.SeedWeights A U V ε Q) (a : Code (Q ^ 2)),
      (start h a).Valid Q (V / Divisors.mass A) 0 ∧
      √((start h a).error u) ≤ e Q ε 0 := by
  obtain ⟨A, U, V, book, read, h, hm, hb, hc, hr⟩ := hs
  let a : Code (Q ^ 2) := ⟨book, read, hm, hb⟩
  refine ⟨A, U, V, h, a, valid_start hQ h a hc, ?_⟩
  rw [e]
  apply Real.sqrt_le_sqrt
  change risk u (128 * Q) (initialWeight h).W a ≤ ε / 128
  rw [Nat.mul_comm 128]
  by_contra! hbad
  let δ := risk u (Q * 128) (initialWeight h).W a - ε / 128
  have hd : 0 < δ := sub_pos.mpr hbad
  have he : risk u (Q * 128) (initialWeight h).W a ≤ (16 * δ + ε) / 128 := by
    refine le_of_tendsto (tendsto_err u (Q * 128) (initialWeight h).bdd a) ?_
    filter_upwards [eventually_fit u (2 * Q * 128) hd] with f hf
    rw [err_eq_risk]
    refine le_trans (div_le_div_of_nonneg_right (hr hf le_rfl) (by positivity)) ?_
    have hq := h.hQ
    exact le_of_eq (by push_cast; field_simp)
  unfold δ at hd he
  linarith only [hd, he]

end Chowla.Ascent

end

/-! ## Two compatible terminal collections from the same recursion -/

section

open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent

variable {Q : ℕ} {ε : ℝ} (s : Bins.Supply Q) (u : Cut)

theorem two_cuts {B₀ : ℝ} (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (z : State) (hv : z.Valid Q B₀ 0) (he : √(z.error u) ≤ e Q ε 0) :
    ∃ (y : Pre s → State) (x : Post s → Pre s → State),
      (∀ b, (y b).Valid Q B₀ (h Q)) ∧
      (∀ b, State.Across s z (y b) 0 (h Q) b) ∧
      √(∑ b, prior (s.block (h Q)) b * (y b).error u) ≤ e Q ε (h Q) ∧
      (∀ j b, (x j b).Valid Q B₀ (m Q)) ∧
      (∀ j b, State.Across s (y b) (x j b) (h Q) (m Q - h Q) j) ∧
      √(∑ j, prior (s.segment (h Q) (m Q - h Q)) j *
        ∑ b, prior (s.block (h Q)) b * (x j b).error u) ≤ e Q ε (m Q) := by
  obtain ⟨Y, hy, ha, hE⟩ := State.run s u (fun _ : Unit => 1) (fun _ => z)
    hQ hb hb' (j := 0) (l := h Q) (ε := ε) hQ.hm
    (fun _ => zero_le_one) (by simp) (fun _ => hv) (by simpa)
  let y : Pre s → State := fun b => Y b ()
  have hY (b) : (y b).Valid Q B₀ (h Q) := hy b ()
  have hE' : √(∑ b, prior (s.block (h Q)) b * (y b).error u) ≤ e Q ε (h Q) := by
    simp only [Fintype.sum_unique, one_mul] at hE
    exact hE
  obtain ⟨x, hx, ht, hE₂⟩ := State.run s u (prior (s.block (h Q))) y
    hQ hb hb' (l := m Q - h Q) (Nat.sub_add_cancel hQ.hm).le
    (StageBins.prior_nonneg _) (StageBins.prior_sum _) hY hE'
  rw [Nat.sub_add_cancel hQ.hm] at hx hE₂
  exact ⟨y, x, hY, (fun b => ha b ()), hE', hx, ht, hE₂⟩

end Chowla.Ascent

end

/-! ## Extracting actual dictionary words for a common fit -/

section

open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
open scoped Topology
namespace Chowla.Ascent

namespace State

variable (z : State) {h₁ : ℕ}

/-- Reindex a code after identifying its length arithmetically. -/
def code (h : z.H = h₁) : Code h₁ := h ▸ z.a

theorem code_cost (h : z.H = h₁) : (z.code h).cost = z.a.cost := by
  subst h₁
  rfl

theorem tendsto_code (u : Cut) (h : z.H = h₁)
    {t : ℕ} {W : ℕ → ℝ} (ht : z.T = t) (hw : ∀ n, z.w.W n = W n) :
    Tendsto (fun f => err u (128 * t) f W (z.code h)) (fits u : Filter Obs)
      (𝓝 (z.error u)) := by
  subst h₁ t
  rw [← funext hw]
  exact tendsto_err u _ z.w.bdd z.a

end State

theorem eventually_sq {u : Cut} {F : Obs → ℝ} {r e : ℝ}
    (ht : Tendsto F (fits u : Filter Obs) (𝓝 r)) (h : √r ≤ e) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ f in (fits u : Filter Obs), F f ≤ e ^ 2 + ξ := by
  have hr := (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h)).mp h
  exact (ht.eventually (gt_mem_nhds (hr.trans_lt (lt_add_of_pos_right _ hξ)))).mono
    (fun _ he => le_of_lt he)

end Chowla.Ascent

end

open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
open scoped Topology
namespace Chowla.Ascent

variable {Q : ℕ} {ε : ℝ} (s : Bins.Supply Q) (u : Cut)

/-- Run the paired-prime construction to the two specified cuts. -/
theorem books (hQ : Large Q) (hseed : Sample.Seed u 128 ε Q) :
    Nonempty (Books s u ε) := by
  obtain ⟨A, U, V, hs, a, hv, he⟩ := start_of_seed u hQ hseed
  obtain ⟨y, x, hy, ha, hE, hx, ht, hE₂⟩ := two_cuts s u hQ hs.capLo hs.capHi (start hs a) hv he
  have hyH (b) : (y b).H = H s b :=
    (ha b).height.trans (Nat.mul_comm _ _)
  have hyT (b) : (y b).T = T s b :=
    (ha b).time.trans (Nat.mul_comm _ _)
  have hyW (b n) : (y b).w.W n = old s A U V b n := (ha b).weight n
  have hxH (j b) : (x j b).H = P s j * H s b :=
    (ht j b).height.trans (congrArg (_ * ·) (hyH b))
  have hxT (j b) : (x j b).T = P s j * T s b :=
    (ht j b).time.trans (congrArg (_ * ·) (hyT b))
  have hxW (j b n) : (x j b).w.W n = total s A U V j b n :=
    (ht j b).weight n |>.trans (congrArg (· * _) (hyW b n))
  refine ⟨⟨A, U, V, hs, (fun b => (y b).code (hyH b)),
    (fun j b => (x j b).code (hxH j b)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro b
    exact (hy b).low.trans_eq (hyH b)
  · intro b
    rw [State.code_cost]
    simpa only [hyH b] using (hy b).cost
  · intro j b
    rw [State.code_cost]
    simpa only [hxH j b] using (hx j b).cost
  · intro ξ hξ
    refine eventually_sq ?_ hE hξ
    exact tendsto_finsetSum _ fun b _ =>
      ((y b).tendsto_code u (hyH b) (hyT b) (hyW b)).const_mul _
  · intro ξ hξ
    refine eventually_sq ?_ hE₂ hξ
    exact tendsto_finsetSum _ fun j _ =>
      (tendsto_finsetSum _ fun b _ =>
        ((x j b).tendsto_code u (hxH j b) (hxT j b) (hxW j b)).const_mul _).const_mul _

/-- Independent choices of slots are permitted at every sufficiently large scale. -/
theorem books_eventually (u : Cut) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, ∀ s : Bins.Supply Q, Nonempty (Books s u (ε Q)) := by
  obtain ⟨ε, hε, ht, he⟩ := Sample.seeds u 128
  refine ⟨ε, hε, ht, ?_⟩
  filter_upwards [he, large] with Q hseed hQ
  exact fun s => books s u hQ hseed

end Chowla.Ascent
