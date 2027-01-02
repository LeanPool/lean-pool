/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.DTLTIProperties
public import LeanPool.SignalProcessingLib.Systems.FirstOrder

/-!
# Linear constant-coefficient difference equations

The finite-order recurrence relation `DifferenceEq N M a b x y` supports
homogeneous/particular decomposition, FIR reduction to finite convolution,
causal initial-rest solving with uniqueness, nonzero initial-state
counterexamples breaking linearity and time invariance, second-order
characteristic roots, Direct Form I/II equivalence, and the complex exponential
eigenfunction property.
-/

@[expose] public section

namespace SignalProcessingLib

section Definitions

variable {K : Type*} [Mul K] [AddCommMonoid K]

/-- Linear constant-coefficient difference equation of orders `N` and `M`. -/
def DifferenceEq (N M : ℕ) (a b : ℕ → K) (x y : DTSignal K) : Prop :=
  ∀ n : ℤ, ∑ k ∈ Finset.range (N + 1), a k * y (n - k) =
    ∑ k ∈ Finset.range (M + 1), b k * x (n - k)

end Definitions

section Decomposition

variable {K : Type*} [CommRing K] {N M : ℕ} {a b : ℕ → K} {x y z : DTSignal K}

theorem DifferenceEq.shifted (h : DifferenceEq N M a b x y) (d : ℤ) :
    DifferenceEq N M a b (shift d x) (shift d y) := by
  intro n
  simpa only [shift, sub_right_comm n _ d] using h (n - d)

theorem DifferenceEq.sub_solves_homogeneous (hy : DifferenceEq N M a b x y)
    (hz : DifferenceEq N M a b x z) : DifferenceEq N M a b 0 (y - z) := by
  intro n
  simp only [Pi.sub_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_sub,
    Finset.sum_sub_distrib, hy n, hz n, sub_self]

theorem DifferenceEq.add_homogeneous (hy : DifferenceEq N M a b x y)
    (hh : DifferenceEq N M a b 0 z) : DifferenceEq N M a b x (y + z) := by
  intro n
  have h1 := hy n
  have h2 := hh n
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h2
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]

theorem DifferenceEq.homogeneous_zero : DifferenceEq N M a b (0 : DTSignal K) 0 := by
  intro n
  simp

theorem DifferenceEq.homogeneous_add (hy : DifferenceEq N M a b 0 y)
    (hz : DifferenceEq N M a b 0 z) : DifferenceEq N M a b 0 (y + z) := by
  simpa only [zero_add] using hy.add_homogeneous hz

theorem DifferenceEq.homogeneous_smul (c : K) (hy : DifferenceEq N M a b 0 y) :
    DifferenceEq N M a b 0 (c • y) := by
  intro n
  have h1 := hy n
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1 ⊢
  calc
    ∑ k ∈ Finset.range (N + 1), a k * (c • y) (n - k)
      = ∑ k ∈ Finset.range (N + 1), c * (a k * y (n - k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
    _ = c * ∑ k ∈ Finset.range (N + 1), a k * y (n - k) := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [h1, mul_zero]

end Decomposition

section FIR

/-- An order `N = 0` difference equation with `a 0 = 1` is a finite convolution. -/
theorem differenceEq_fir_iff {K : Type*} [CommRing K] [TopologicalSpace K] [T2Space K]
    (M : ℕ) (b : ℕ → K) (x y : DTSignal K) :
    DifferenceEq 0 M (fun _ => 1) b x y ↔
      HasDTConv x (fun k : ℤ => if 0 ≤ k ∧ k ≤ (M : ℤ) then b k.toNat else 0) y := by
  let h : DTSignal K := fun k => if 0 ≤ k ∧ k ≤ (M : ℤ) then b k.toNat else 0
  have hconv : HasDTConv x h
      (fun n => ∑ k ∈ Finset.range (M + 1), b k * x (n - k)) := by
    intro n
    let s := Finset.Icc (n - (M : ℤ)) n
    have hz : ∀ m ∉ s, x m * h (n - m) = 0 := by
      intro m hm
      dsimp only [s] at hm
      rw [Finset.mem_Icc] at hm
      have hnot : ¬ (0 ≤ n - m ∧ n - m ≤ (M : ℤ)) := by omega
      dsimp only [h]
      rw [ite_eq_right hnot, mul_zero]
    have hsum : (∑ m ∈ s, x m * h (n - m)) = ∑ k ∈ Finset.range (M + 1), b k * x (n - k) := by
      refine Finset.sum_nbij (fun m => (n - m).toNat) ?_ ?_ ?_ ?_
      · intro m hm
        dsimp only [s] at hm
        rw [Finset.mem_Icc] at hm
        simp only [Finset.mem_range]
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        dsimp only [s] at hm₁ hm₂
        rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
        dsimp only at heq
        omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨n - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
        dsimp only
        omega
      · intro m hm
        dsimp only [s] at hm
        rw [Finset.mem_Icc] at hm
        have h1 : 0 ≤ n - m := by omega
        have h2 : n - m ≤ (M : ℤ) := by omega
        have hto : ((n - m).toNat : ℤ) = n - m := Int.toNat_of_nonneg h1
        have hv1 : h (n - m) = b (n - m).toNat := by
          dsimp only [h]
          exact ite_eq_left ⟨h1, h2⟩
        have hv2 : n - ((n - m).toNat : ℤ) = m := by omega
        rw [hv1, hv2, mul_comm]
    dsimp only
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hz
  constructor
  · intro hd n
    have he := hd n
    rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, sub_zero, one_mul] at he
    rw [he]
    exact hconv n
  · intro hy n
    have he := (hy n).unique (hconv n)
    rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, sub_zero, one_mul]
    exact he

end FIR

section InitialRest

variable {K : Type*} [Field K]

/-- Recursive core for the causal initial-rest solution on `n₀ + m`. -/
def initialRestNat (N M : ℕ) (a b : ℕ → K) (x : DTSignal K) (n₀ : ℤ) : ℕ → K
  | m =>
    (a 0)⁻¹ * ((∑ k ∈ Finset.range (M + 1), b k * x (n₀ + m - k)) -
      ∑ k ∈ Finset.range N, a (k + 1) *
        (if k + 1 ≤ m then initialRestNat N M a b x n₀ (m - (k + 1)) else 0))
termination_by m => m
decreasing_by
  omega

/-- Causal initial-rest solution starting from `y n = 0` for `n < n₀`. -/
def initialRestSol (N M : ℕ) (a b : ℕ → K) (x : DTSignal K) (n₀ : ℤ) (n : ℤ) : K :=
  if n₀ ≤ n then initialRestNat N M a b x n₀ (n - n₀).toNat else 0

theorem initialRestSol_zero_lt (N M : ℕ) (a b : ℕ → K) (x : DTSignal K) {n₀ n : ℤ}
    (hn : n < n₀) : initialRestSol N M a b x n₀ n = 0 := by
  simp [initialRestSol, not_le.mpr hn]

theorem initialRestSol_solves {N M : ℕ} {a b : ℕ → K} (ha0 : a 0 ≠ 0)
    {x : DTSignal K} {n₀ : ℤ} (hx : ∀ n < n₀, x n = 0) :
    DifferenceEq N M a b x (initialRestSol N M a b x n₀) := by
  intro n
  by_cases hn : n₀ ≤ n
  · let m := (n - n₀).toNat
    have hm : (m : ℤ) = n - n₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hn)
    have hsplit : (∑ k ∈ Finset.range (N + 1), a k * initialRestSol N M a b x n₀ (n - k)) =
        a 0 * initialRestNat N M a b x n₀ m +
          ∑ k ∈ Finset.range N, a (k + 1) *
            (if k + 1 ≤ m then initialRestNat N M a b x n₀ (m - (k + 1)) else 0) := by
      rw [Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · simp [initialRestSol, hn, m]
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        by_cases hk : k + 1 ≤ m
        · have hge : n₀ ≤ n - ((k : ℤ) + 1) := by omega
          have hto : (n - ((k : ℤ) + 1) - n₀).toNat = m - (k + 1) := by omega
          push_cast
          simp [initialRestSol, hge, hto, hk]
        · have hlt : n - ((k : ℤ) + 1) < n₀ := by omega
          push_cast
          simp [initialRestSol, not_le.mpr hlt, hk]
    have hdef : initialRestNat N M a b x n₀ m =
        (a 0)⁻¹ * ((∑ k ∈ Finset.range (M + 1), b k * x (n₀ + m - k)) -
          ∑ k ∈ Finset.range N, a (k + 1) *
            (if k + 1 ≤ m then initialRestNat N M a b x n₀ (m - (k + 1)) else 0)) := by
      conv_lhs => rw [initialRestNat]
    rw [hsplit, hdef, mul_inv_cancel_left₀ ha0, sub_add_cancel]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm, add_sub_cancel]
  · have hlt : n < n₀ := lt_of_not_ge hn
    have hlhs : ∑ k ∈ Finset.range (N + 1), a k * initialRestSol N M a b x n₀ (n - k) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [initialRestSol_zero_lt N M a b x (by omega : n - k < n₀), mul_zero]
    have hrhs : ∑ k ∈ Finset.range (M + 1), b k * x (n - k) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hx (n - k) (by omega : n - k < n₀), mul_zero]
    rw [hlhs, hrhs]

theorem initialRest_unique {N M : ℕ} {a b : ℕ → K} (ha0 : a 0 ≠ 0)
    {x y z : DTSignal K} {n₀ : ℤ}
    (hy : DifferenceEq N M a b x y) (hz : DifferenceEq N M a b x z)
    (hy₀ : ∀ n < n₀, y n = 0) (hz₀ : ∀ n < n₀, z n = 0) : y = z := by
  have hdiff : DifferenceEq N M a b 0 (y - z) := hy.sub_solves_homogeneous hz
  have hdiff₀ : ∀ n < n₀, (y - z) n = 0 := fun n hn => by simp [hy₀ n hn, hz₀ n hn]
  have hvanish : ∀ m : ℕ, ∀ n : ℤ, n = n₀ + m → (y - z) n = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n hn
      have he := hdiff n
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at he
      rw [Finset.sum_range_succ'] at he
      have htail : ∑ k ∈ Finset.range N, a (k + 1) * (y - z) (n - (k + 1 : ℕ)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkn : k + 1 ≤ m
        · rw [ih (m - (k + 1)) (by omega) (n - (k + 1 : ℕ)) (by omega), mul_zero]
        · rw [hdiff₀ (n - (k + 1 : ℕ)) (by omega), mul_zero]
      rw [htail, zero_add, Nat.cast_zero, sub_zero] at he
      exact (mul_eq_zero.mp he).resolve_left ha0
  funext n
  apply sub_eq_zero.mp
  by_cases hn : n₀ ≤ n
  · exact hvanish (n - n₀).toNat n (by omega)
  · exact hdiff₀ n (lt_of_not_ge hn)

theorem initialRestSol_causal {N M : ℕ} {a b : ℕ → K} (_ha0 : a 0 ≠ 0) (n₀ : ℤ)
    {x₁ x₂ : DTSignal K} (_hx₁ : ∀ n < n₀, x₁ n = 0) (_hx₂ : ∀ n < n₀, x₂ n = 0)
    {n : ℤ} (heq : ∀ k ≤ n, x₁ k = x₂ k) :
    initialRestSol N M a b x₁ n₀ n = initialRestSol N M a b x₂ n₀ n := by
  by_cases hn : n₀ ≤ n
  · have hind : ∀ m : ℕ, (m : ℤ) ≤ n - n₀ →
        initialRestNat N M a b x₁ n₀ m = initialRestNat N M a b x₂ n₀ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        conv_lhs => rw [initialRestNat]
        conv_rhs => rw [initialRestNat]
        apply congrArg (fun z : K => (a 0)⁻¹ * z)
        refine congrArg₂ (fun a b : K => a - b) ?_ ?_
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [heq (n₀ + m - k) (by omega)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkm : k + 1 ≤ m
          · simp only [hkm, ↓reduceIte]
            rw [ih (m - (k + 1)) (by omega) (by omega)]
          · simp [hkm]
    simp only [initialRestSol, hn, ↓reduceIte]
    exact hind (n - n₀).toNat (by omega)
  · simp [initialRestSol, hn]

theorem initialRestSol_shift {N M : ℕ} {a b : ℕ → K} (ha0 : a 0 ≠ 0)
    (x : DTSignal K) (n₀ d : ℤ) (hx : ∀ n < n₀, x n = 0) :
    shift d (initialRestSol N M a b x n₀) = initialRestSol N M a b (shift d x) (n₀ + d) := by
  refine initialRest_unique (N := N) (M := M) (b := b) (x := shift d x) (n₀ := n₀ + d)
    ha0 ?_ ?_ ?_ ?_
  · exact (initialRestSol_solves ha0 hx).shifted d
  · exact initialRestSol_solves ha0 fun n hn => by
      simp [shift, hx (n - d) (by omega)]
  · intro n hn
    simp [shift, initialRestSol_zero_lt N M a b x (by omega : n - d < n₀)]
  · intro n hn
    exact initialRestSol_zero_lt N M a b (shift d x) hn

end InitialRest

section NonzeroStateAndFirstOrder

/-- Fixed nonzero initial state `y (-1) = c` on `n ≥ 0` preserves incremental
linearity while breaking both linearity and time invariance (for `α ≠ 1`). -/
theorem nonzero_initial_state_breaks_lti (α c : ℝ) (hc : c ≠ 0) :
    ∃ S : System ℤ ℝ,
      (∀ x n, 0 ≤ n → S x n = α * S x (n - 1) + x n) ∧
      (∀ x, S x (-1) = c) ∧
      ¬ Linear S ∧
      (α ≠ 1 → ¬ TimeInvariant S) ∧
      IncrementallyLinear S := by
  let S : System ℤ ℝ := fun x n =>
    if 0 ≤ n then α ^ (n + 1).toNat * c +
      ∑ k ∈ Finset.range (n + 1).toNat, α ^ k * x (n - k) else c
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n hn
    rcases eq_or_lt_of_le hn with rfl | hpos
    · simp [S]
    · have h1 : 0 ≤ n - 1 := by omega
      have hto : (n + 1).toNat = (n - 1 + 1).toNat + 1 := by omega
      have hsum : (∑ k ∈ Finset.range ((n - 1 + 1).toNat + 1), α ^ k * x (n - k)) =
          x n + α * ∑ k ∈ Finset.range (n - 1 + 1).toNat, α ^ k * x (n - 1 - k) := by
        rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.cast_zero, sub_zero, add_comm,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ', Nat.cast_succ, show n - (k + 1 : ℤ) = n - 1 - k by ring]
        ring
      simp only [S, hn, h1, ↓reduceIte, hto, pow_succ', hsum]
      ring
  · intro x
    simp [S]
  · intro hl
    have hz := congrFun hl.map_zero (-1)
    dsimp only [S] at hz
    simp only [Pi.zero_apply, show ¬ (0 : ℤ) ≤ -1 by decide, ↓reduceIte] at hz
    exact hc hz
  · intro hα ht
    have he := congrFun (ht 1 0) 0
    simp only [S, shift, zero_sub] at he
    norm_num at he
    exact hc (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hα)) (by linarith))
  · let L : System ℤ ℝ := fun x n =>
      if 0 ≤ n then ∑ k ∈ Finset.range (n + 1).toNat, α ^ k * x (n - k) else 0
    refine ⟨L, ?_, ?_⟩
    · intro a₁ a₂ x y
      funext n
      by_cases hn : 0 ≤ n
      · simp only [L, hn, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · simp [L, hn]
    · intro x y
      funext n
      by_cases hn : 0 ≤ n
      · simp only [S, L, hn, ↓reduceIte, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
        ring
      · simp [S, L, hn]

/-- The causal first-order recurrence solution equals convolution with `β • rightGeometric α`. -/
theorem recurrence_initialRest_eq_conv {α β : ℝ} {x y : DTSignal ℝ} {n₀ : ℤ}
    (h : Recurrence α β x y) (hx : ∀ n < n₀, x n = 0) (hy : ∀ n < n₀, y n = 0) :
    HasDTConv x (β • rightGeometric α) y := by
  have hh0 : ∀ k < (0 : ℤ), rightGeometric α k = 0 := by
    intro k hk
    dsimp only [rightGeometric]
    exact ite_eq_right (not_le.mpr hk)
  have hconv := (hasDTConv_of_rightSided hx hh0).smul_right β
  have heq : (β • fun n => ∑ k ∈ Finset.Icc n₀ (n - 0), x k * rightGeometric α (n - k)) = y := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul]
    symm
    by_cases hn : n₀ ≤ n
    · have hu := h.unroll n (n - n₀ + 1).toNat
      have hsub : n - ((n - n₀ + 1).toNat : ℤ) = n₀ - 1 := by omega
      rw [hsub, hy (n₀ - 1) (by omega), mul_zero, zero_add] at hu
      rw [hu, sub_zero, Finset.mul_sum]
      refine Finset.sum_nbij (fun k : ℕ => n - (k : ℤ)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ heq'
        dsimp only at heq'
        omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨(n - j).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
          by dsimp only; omega⟩
      · intro k _
        rw [sub_sub_cancel]
        simp only [rightGeometric, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
        ring
    · have hlt : n < n₀ := lt_of_not_ge hn
      rw [hy n hlt, sub_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]
  rwa [heq] at hconv

end NonzeroStateAndFirstOrder

section SecondOrderAndDirectForm

/-- Distinct or repeated characteristic roots of a homogeneous 2nd-order difference equation. -/
theorem differenceEq_secondOrder_root {K : Type*} [Field K]
    (a b : ℕ → K) {r : K} (hr : r ≠ 0)
    (hchar : a 0 * r ^ 2 + a 1 * r + a 2 = 0) :
    DifferenceEq 2 0 a b 0 (fun n : ℤ => r ^ n) := by
  intro n
  simp only [Pi.zero_apply, mul_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero]
  let m : ℤ := n - 2
  have hn : n = m + 2 := by dsimp [m]; ring
  have hn1 : n - (1 : ℕ) = m + 1 := by dsimp [m]; ring
  have hn2 : n - (2 : ℕ) = m := by dsimp [m]
  rw [hn2, hn1, hn, zpow_add₀ hr, zpow_add₀ hr, show (r ^ (2 : ℤ)) = r ^ 2 by norm_cast,
    zpow_one r]
  calc
    a 0 * (r ^ m * r ^ 2) + a 1 * (r ^ m * r) + a 2 * r ^ m
      = r ^ m * (a 0 * r ^ 2 + a 1 * r + a 2) := by ring
    _ = 0 := by rw [hchar, mul_zero]

theorem differenceEq_secondOrder_repeated_root {K : Type*} [Field K]
    (a b : ℕ → K) {r : K} (hr : r ≠ 0)
    (hchar : a 0 * r ^ 2 + a 1 * r + a 2 = 0)
    (hderiv : 2 * a 0 * r + a 1 = 0) :
    DifferenceEq 2 0 a b 0 (fun n : ℤ => (n : K) * r ^ n) := by
  intro n
  simp only [Pi.zero_apply, mul_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero]
  let m : ℤ := n - 2
  have hn : n = m + 2 := by dsimp [m]; ring
  have hn1 : n - (1 : ℕ) = m + 1 := by dsimp [m]; ring
  have hn2 : n - (2 : ℕ) = m := by dsimp [m]
  rw [hn2, hn1, hn, zpow_add₀ hr, zpow_add₀ hr, show (r ^ (2 : ℤ)) = r ^ 2 by norm_cast,
    zpow_one r]
  push_cast
  calc
    a 0 * ((m + 2 : K) * (r ^ m * r ^ 2)) +
        a 1 * ((m + 1 : K) * (r ^ m * r)) +
        a 2 * ((m : K) * r ^ m)
      = r ^ m * ((m : K) * (a 0 * r ^ 2 + a 1 * r + a 2) +
          r * (2 * a 0 * r + a 1)) := by ring
    _ = 0 := by rw [hchar, hderiv, mul_zero, mul_zero, add_zero, mul_zero]

/-- Direct Form II state realization solves the full Direct Form I difference equation. -/
theorem directFormII_solves {K : Type*} [CommRing K]
    {N M : ℕ} {a b : ℕ → K} {x w y : DTSignal K}
    (hw : DifferenceEq N 0 a (fun _ => 1) x w)
    (hy : ∀ n, y n = ∑ j ∈ Finset.range (M + 1), b j * w (n - j)) :
    DifferenceEq N M a b x y := by
  intro n
  have hsum : (∑ k ∈ Finset.range (N + 1), a k * y (n - k)) =
      ∑ j ∈ Finset.range (M + 1), b j * ∑ k ∈ Finset.range (N + 1), a k * w (n - j - k) := by
    simp_rw [hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show n - (k : ℤ) - (j : ℤ) = n - j - k by ring]
    ring
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnj := hw (n - j)
  rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.sum_singleton,
    Nat.cast_zero, sub_zero, one_mul] at hnj
  rw [hnj]

end SecondOrderAndDirectForm

section Eigenfunction

/-- Complex exponential `z ^ n` is an eigenfunction of discrete-time convolution. -/
theorem hasDTConv_zpow_eigenfunction {K : Type*} [NormedField K]
    {h : DTSignal K} {z : K} (hz : z ≠ 0)
    (hs : Summable (fun k : ℤ => h k * z ^ (-k))) :
    HasDTConv (fun n : ℤ => z ^ n) h (fun n : ℤ => (∑' k : ℤ, h k * z ^ (-k)) * z ^ n) := by
  intro n
  apply HasDTConvAt.comm
  have he : (fun k : ℤ => h k * z ^ (n - k)) = fun k => (h k * z ^ (-k)) * z ^ n := by
    funext k
    rw [sub_eq_add_neg, zpow_add₀ hz, mul_assoc, mul_comm (z ^ n) (z ^ (-k)), ← mul_assoc]
  rw [HasDTConvAt, he]
  exact hs.hasSum.mul_right (z ^ n)

end Eigenfunction

end SignalProcessingLib
