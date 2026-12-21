/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Tactic

/-! # Finite stationary coupling -/

@[expose] public section

namespace PathLaws

open Finset
open scoped Matrix

/-- A stationary law projects to a stationary law when the transition probabilities
under projection agree, as in the coupled-chain argument of Corwin–Hammond §6. -/
theorem stationary_marginal_of_compatible {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq A] (f : S → A) (P : S → S → ℝ) (Q : A → A → ℝ)
    (p : S → ℝ) (hstat : ∀ y, ∑ x, p x * P x y = p y)
    (hcompat : ∀ x a, ∑ y with f y = a, P x y = Q (f x) a) (a : A) :
    ∑ b, (∑ x with f x = b, p x) * Q b a = ∑ y with f y = a, p y := by
  classical
  -- Group the terms by their projected starting state.
  calc
    _ = ∑ x, p x * Q (f x) a := by
      rw [← Finset.sum_fiberwise Finset.univ f (fun x => p x * Q (f x) a)]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x, ∑ y with f y = a, p x * P x y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← hcompat x a, Finset.mul_sum]
    _ = ∑ y with f y = a, ∑ x, p x * P x y := by rw [Finset.sum_comm]
    _ = _ := by simp only [hstat]

/-- For a symmetric stochastic matrix, a maximum of a stationary vector is
shared by every positive neighbor (Corwin–Hammond §6). -/
theorem stationary_max_eq_of_pos {A : Type*} [Fintype A] [DecidableEq A]
    (Q : Matrix A A ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ A)
    (hsym : ∀ i j, Q i j = Q j i) (p : A → ℝ)
    (hstat : ∀ j, ∑ i, p i * Q i j = p j)
    (a b : A) (hmax : ∀ i, p i ≤ p a) (hedge : 0 < Q a b) : p b = p a := by
  -- The maximum is a weighted mean of all coordinates.
  have hz : ∑ i, Q a i * (p a - p i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Matrix.sum_row_of_mem_rowStochastic hQ a, one_mul]
    have hs := hstat a
    simp_rw [← hsym a, mul_comm (p _)] at hs
    linarith
  -- Every summand is nonnegative, so a positive edge forces equality.
  have hb := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ)
      (sub_nonneg.mpr (hmax i)))).1 hz b (Finset.mem_univ b)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (ne_of_gt hedge)) |>.symm

/-- A stationary probability for a connected symmetric stochastic matrix is
uniform (Corwin–Hammond §6). -/
theorem stationary_eq_uniform_of_connected {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (Q : Matrix A A ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ A)
    (hsym : ∀ i j, Q i j = Q j i)
    (hconn : ∀ i j, Relation.ReflTransGen (fun x y => 0 < Q x y) i j)
    (p : A → ℝ) (hstat : ∀ j, ∑ i, p i * Q i j = p j)
    (hmass : ∑ i, p i = 1) (a : A) : p a = (Fintype.card A : ℝ)⁻¹ := by
  classical
  -- Choose a maximum and propagate it along each positive-edge path.
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have hmax : ∀ i, p i ≤ p m := fun i => hm i (Finset.mem_univ i)
  have heq : ∀ i, p i = p m := by
    intro i
    have path := hconn m i
    induction path with
    | refl => rfl
    | @tail b c _ hedge ih =>
      have hb : ∀ j, p j ≤ p b := fun j => by rw [ih]; exact hmax j
      exact (stationary_max_eq_of_pos Q hQ hsym p hstat b c hb hedge).trans ih
  -- The mass-one condition determines the common coordinate.
  have hc : (Fintype.card A : ℝ) * p m = 1 := by
    simpa only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hmass
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [heq a]
  rw [← one_div]
  apply (eq_div_iff hn).2
  simpa [mul_comm] using hc

/-- A finite stochastic matrix has a stationary probability, obtained as a
subsequential limit of Cesàro averages (Corwin–Hammond §6). -/
theorem exists_stationary_probability {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S) :
    ∃ p : S → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      ∀ y, ∑ x, p x * P x y = p y := by
  classical
  -- Iterate an initial point mass; stochasticity preserves probability.
  let u : ℕ → S → ℝ := fun n => (fun v : S → ℝ => v ᵥ* P)^[n] (Pi.single (Classical.choice ‹Nonempty
    S›) 1)
  have hu : ∀ n, (∀ x, 0 ≤ u n x) ∧ (∑ x, u n x = 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro x
        simp only [u, Function.iterate_zero_apply, Pi.single_apply]
        exact ite_nonneg zero_le_one le_rfl
      · simp [u, Pi.single_apply]
    | succ n ih =>
      have hstep : u (n + 1) = u n ᵥ* P := by simp [u, Function.iterate_succ_apply']
      rw [hstep]
      constructor
      · exact Matrix.nonneg_vecMul_of_mem_rowStochastic hP ih.1
      · simpa [dotProduct] using Matrix.vecMul_dotProduct_one_eq_one_rowStochastic hP (by simpa
        [dotProduct] using ih.2)
  -- Every Cesàro average remains in the finite probability simplex.
  let avg : ℕ → S → ℝ := fun n x => (∑ k ∈ Finset.range (n+1), u k x) / (n+1 : ℝ)
  have havg : ∀ n, (∀ x, 0 ≤ avg n x) ∧ (∑ x, avg n x = 1) := by
    intro n
    constructor
    · intro x
      exact div_nonneg (Finset.sum_nonneg fun k _ => (hu k).1 x) (by positivity)
    · simp only [avg, ← Finset.sum_div, Finset.sum_comm, (hu _).2]
      simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  -- All averages lie in the compact coordinate cube.
  have hcube : ∀ n, avg n ∈ Set.Icc (0 : S → ℝ) 1 := by
    intro n
    constructor
    · exact (havg n).1
    · intro x
      simpa only [Pi.one_apply, (havg n).2] using
        (Finset.single_le_sum (fun y _ => (havg n).1 y) (Finset.mem_univ x))
  obtain ⟨p, hp, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hcube
  -- Pass the nonnegativity and total mass to the limit.
  have hpnon : ∀ x, 0 ≤ p x := hp.1
  have hcoord (x : S) : Filter.Tendsto (fun n => avg (φ n) x) Filter.atTop (nhds (p x)) :=
    (continuous_apply x).continuousAt.tendsto.comp hlim
  have hmass : ∑ x, p x = 1 := by
    have ht := tendsto_finsetSum Finset.univ (fun x _ => hcoord x)
    have ht1 : Filter.Tendsto (fun n => ∑ x, avg (φ n) x) Filter.atTop (nhds (1 : ℝ)) := by
      simpa only [(havg _).2] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ))
        Filter.atTop (nhds 1))
    exact tendsto_nhds_unique ht ht1
  refine ⟨p, hpnon, hmass, ?_⟩
  intro y
  -- The transition residual telescopes to the two endpoint probabilities.
  have hstep (k : ℕ) (z : S) : ∑ x, u k x * P x z = u (k + 1) z := by
    change (u k ᵥ* P) z = u (k + 1) z
    simp [u, Function.iterate_succ_apply']
  have hres (n : ℕ) : (∑ x, avg n x * P x y) - avg n y =
      (u (n + 1) y - u 0 y) / (n + 1 : ℝ) := by
    simp only [avg, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← sub_div]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [hstep]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub (fun k => u k y) (n + 1)
  -- Bound both endpoints and squeeze the residual by the reciprocal of the length.
  have hu_le (k : ℕ) (x : S) : u k x ≤ 1 := by
    simpa only [(hu k).2] using
      (Finset.single_le_sum (fun z _ => (hu k).1 z) (Finset.mem_univ x))
  have hzero : Filter.Tendsto (fun n : ℕ => (u (n+1) y - u 0 y) / (n+1 : ℝ))
      Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => 1 / (n+1 : ℝ))
    · intro n
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [abs_le]
      constructor <;> linarith [(hu (n+1)).1 y, hu_le (n+1) y, (hu 0).1 y, hu_le 0 y]
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- Pass the finite transition sums through the convergent subsequence.
  have hsub := hzero.comp hφ.tendsto_atTop
  have hleft : Filter.Tendsto (fun n => (∑ x, avg (φ n) x * P x y) - avg (φ n) y)
      Filter.atTop (nhds ((∑ x, p x * P x y) - p y)) :=
    (tendsto_finsetSum Finset.univ (fun x _ => (hcoord x).mul_const (P x y))).sub (hcoord y)
  have heq := tendsto_nhds_unique hleft (by simpa only [hres, Function.comp_def] using hsub)
  exact sub_eq_zero.mp heq

/-- A finite coupled transition with connected symmetric marginals has a
stationary probability with uniform marginals (Corwin–Hammond §6). -/
theorem exists_stationary_coupling {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    (S : Set (A × B)) [Fintype S] [Nonempty S] [DecidableEq S]
    (P : Matrix S S ℝ) (Q : Matrix A A ℝ) (R : Matrix B B ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hQ : Q ∈ Matrix.rowStochastic ℝ A) (hR : R ∈ Matrix.rowStochastic ℝ B)
    (hQsym : ∀ a b, Q a b = Q b a) (hRsym : ∀ a b, R a b = R b a)
    (hQconn : ∀ a b, Relation.ReflTransGen (fun x y => 0 < Q x y) a b)
    (hRconn : ∀ a b, Relation.ReflTransGen (fun x y => 0 < R x y) a b)
    (hQcompat : ∀ x a, ∑ y with y.val.1 = a, P x y = Q x.val.1 a)
    (hRcompat : ∀ x b, ∑ y with y.val.2 = b, P x y = R x.val.2 b) :
    ∃ p : S → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ y, ∑ x, p x * P x y = p y) ∧
      (∀ a, ∑ x with x.val.1 = a, p x = (Fintype.card A : ℝ)⁻¹) ∧
      (∀ b, ∑ x with x.val.2 = b, p x = (Fintype.card B : ℝ)⁻¹) := by
  classical
  -- Obtain a stationary probability for the coupled transition.
  obtain ⟨p, hp, hmass, hstat⟩ := exists_stationary_probability P hP
  refine ⟨p, hp, hmass, hstat, ?_, ?_⟩
  · -- The first projection is stationary, has mass one, and is therefore uniform.
    have hm : ∑ a : A, ∑ x with x.val.1 = a, p x = 1 := by
      rw [Finset.sum_fiberwise]
      exact hmass
    exact stationary_eq_uniform_of_connected Q hQ hQsym hQconn _
      (stationary_marginal_of_compatible (fun x : S => x.val.1) P Q p hstat hQcompat) hm
  · -- The same argument applies to the second projection.
    have hm : ∑ b : B, ∑ x with x.val.2 = b, p x = 1 := by
      rw [Finset.sum_fiberwise]
      exact hmass
    exact stationary_eq_uniform_of_connected R hR hRsym hRconn _
      (stationary_marginal_of_compatible (fun x : S => x.val.2) P R p hstat hRcompat) hm

end PathLaws
