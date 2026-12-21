/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200TerminalChain
public import LeanPool.ConservedThermalRegister.C200ShannonBracket

/-! # Expected description cost for truly unbounded signed block terminals -/

@[expose] public section

namespace C200.Coding
open Real Filter Set Finset C200.Entropy.Pulse C200.Physical
open scoped Topology ENNReal
noncomputable section

/-- Sum of the absolute values of both signed carry coordinates across all rows. -/
def sizeT (q : ℕ) (t : Fin q → Carry) : ℝ :=
  ∑ j, (|((t j).1 : ℝ)| + |((t j).2 : ℝ)|)

/-- Finite first absolute moment controls the entropy of any distribution of
true boundary terminals. No truncation, no finite-support hypothesis. -/
theorem terminal_entropy_le (q : ℕ) (p : (Fin q → Carry) → ℝ) (hp : ∀ t, 0 ≤ p t)
    (pn : HasSum p 1) (ps : Summable (fun t => p t * (-Real.log (p t)))) (M : ℝ)
    (moment : HasSum (fun t => p t * sizeT q t) M) {b : ℝ} (hb : 0 < b) :
    (∑' t, p t * (-Real.log (p t))) ≤
      (q : ℝ) * (2 * Real.log 2 + 4 * Real.log b + 8 / b) + (2 / b) * M :=
  by
  let r := terminalRef q
  let C := (q : ℝ) * (2 * Real.log 2 + 4 * Real.log b + 8 / b)
  have bud := ref_budget q
  have rs : Summable r := by
    simpa [r, ENNReal.toReal_ofReal (ref_pos q _).le] using
      ENNReal.summable_toReal (bud.trans_lt ENNReal.one_lt_top).ne
  have r1 : ∑' t, r t ≤ 1 :=
    by
    have hh := ENNReal.toReal_mono ENNReal.one_ne_top bud
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hh
    simpa only [r, fun t => ENNReal.toReal_ofReal (ref_pos q t).le, ENNReal.toReal_one] using
      hh
  have ra (t) : r t ≤ 1 := (rs.le_tsum t (fun i _ => (ref_pos _ i).le)).trans r1
  have pn' := pn.mul_right C
  have s := pn'.add (moment.mul_right (2 / b))
  have le (t) : p t * (-Real.log (r t)) ≤ p t * C + p t * sizeT q t * (2 / b) :=
    by
    have h := mul_le_mul_of_nonneg_left (terminal_ref_length q t hb) (hp t)
    change p t * (-Real.log (r t)) ≤ p t * (C + (2 / b) * sizeT q t) at h
    calc
      _ ≤ _ := h
      _ = _ := by ring
  have cs :=
    Summable.of_nonneg_of_le
      (fun t => mul_nonneg (hp t) (neg_nonneg.mpr (Real.log_nonpos (ref_pos _ _).le (ra t))))
      le s.summable
  have H := countable_code p r hp pn (ref_pos q) rs r1 ps cs
  have h := cs.tsum_le_tsum le s.summable
  rw [s.tsum_eq] at h
  exact H.trans (by simpa [C, mul_comm] using h)

/-- Replacing nonnegative real weights by their ENNReal versions retains the
exact finite expectation. -/
theorem ofReal_expectation {X : Type*} (p : X → ℝ≥0∞) (g : X → ℝ) (g0 : ∀ x, 0 ≤ g x)
    (h : (∑' x, p x * ENNReal.ofReal (g x)) ≠ ∞) :
    HasSum (fun x => (p x).toReal * g x) (∑' x, p x * ENNReal.ofReal (g x)).toReal :=
  by
  have a := ENNReal.hasSum_toReal h
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top h)] at a
  simpa only [ENNReal.toReal_mul, fun x => ENNReal.toReal_ofReal (g0 x)] using a

/-- Any single site marginal of an untruncated finite iid spatial block is
the true input law. Its test expectation is multiplied by exactly one. -/
theorem grid_one_coordinate {X : Type*} (w : X → ℝ≥0∞) (wn : ∑' x, w x = 1) (n : ℕ)
    (i : Fin n) (g : X → ℝ≥0∞) :
    (∑' x : Fin n → X, (∏ j, w (x j)) * g (x i)) = ∑' z, w z * g z := by
  classical
  let Q (j : Fin n) (z : X) := if j = i then w z * g z else w z
  have pt (x : Fin n → X) : (∏ j, Q j (x j)) = (∏ j, w (x j)) * g (x i) :=
    by
    have e (j) : Q j (x j) = w (x j) * (if j = i then g (x j) else 1) := by
      by_cases c : j = i <;> simp [Q, c]
    simp_rw [e]; rw [prod_mul_distrib]; simp
  rw [← tsum_congr pt, raw_grid_factor n Q]
  have k (j) : (∑' z, Q j z) = (if j = i then ∑' z, w z * g z else 1) := by
    by_cases e : j = i <;> simp [Q, e, wn]
  simp_rw [k]; simp

/-- If the raw thermal coordinate contains a linear signed read difference,
the native terminal size is bounded by the sum of its original raw digit costs. -/
theorem size_native {X : Type*} (q n : ℕ) (d : Fin q → X → ℤ) (x : Fin n → X) :
    sizeT q (nativeDescriptor q n d x).1 ≤
      4 * ∑ i : Fin n, ∑ j : Fin q, (|(d j (x i) : ℝ)| + 1) :=
  by
  have one (j) := terminal_l1 n (d j ∘ x)
  have su := sum_le_sum (s := univ) (fun j _ => one j)
  simpa only [sizeT, nativeDescriptor, Function.comp_apply, ← mul_sum,
    sum_comm (s := univ (α := Fin q)) (t := univ (α := Fin n))] using su

/-- Joint cost of one raw column, retaining correlation between different read rows. -/
def rawCost {X : Type*} (q : ℕ) (digit : Fin q → X → ℤ) (x : X) : ℝ :=
  ∑ j, (|(digit j x : ℝ)| + 1)

/-- The true signed terminal first moment grows at most linearly in block depth.
The individual raw column may have any countably supported distribution; no
independence of signed read differences is used. -/
theorem native_terminal_first {X : Type*} (q n : ℕ) (digit : Fin q → X → ℤ) (w : X → ℝ≥0∞)
    (wn : ∑' x, w x = 1) :
    let W := fun x : Fin n → X => ∏ i, w (x i)
    let B := nativeDescriptor q n digit
    let D := Physical.epush W B
    let m := fun t => ∑ a, D (t, a)
    let M := ∑' x, w x * ENNReal.ofReal (rawCost q digit x)
    (∑' t, m t * ENNReal.ofReal (sizeT q t)) ≤ 4 * n * M :=
  by
  let W := fun x : Fin n → X => ∏ i, w (x i)
  let B := nativeDescriptor q n digit
  let D := Physical.epush W B
  let cost := rawCost q digit
  let c := fun x => ENNReal.ofReal (cost x)
  have cpos (x : X) : 0 ≤ cost x := sum_nonneg (fun _ _ => by positivity)
  have sb (x : Fin n → X) : ENNReal.ofReal (sizeT q (B x).1) ≤ 4 * ∑ i, c (x i) :=
    by
    have z := ENNReal.ofReal_le_ofReal (size_native q n digit x)
    change _ ≤ ENNReal.ofReal (4 * ∑ i, cost (x i)) at z
    rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => cpos (x i)), ENNReal.ofReal_ofNat] at z
  have tab :
    (∑' t, (∑ a, D (t, a)) * ENNReal.ofReal (sizeT q t)) =
      ∑' z : (Fin q → Carry) × (Fin q → U3.G n), D z * ENNReal.ofReal (sizeT q z.1) :=
    by rw [tsum_prod']; simp only [tsum_fintype, sum_mul]
  have ex := Physical.epush_eval W B (fun z => ENNReal.ofReal (sizeT q z.1))
  have id (x : Fin n → X) : W x * (4 * ∑ i, c (x i)) = 4 * ∑ i, W x * c (x i) := by
    rw [← mul_sum]; ac_rfl
  have sw : (∑' x : Fin n → X, ∑ i, W x * c (x i)) = ∑ i, ∑' x : Fin n → X, W x * c (x i) :=
    Summable.tsum_finsetSum (fun (_ : Fin n) _ => CompleteLattice.summable)
  change (∑' t, (∑ a, D (t, a)) * ENNReal.ofReal (sizeT q t)) ≤ 4 * n * ∑' x, w x * c x
  rw [tab, ex]
  calc
    _ ≤ ∑' x, W x * (4 * ∑ i, c (x i)) := tsum_le_tsum (fun x => mul_le_mul_right (sb x) _)
    _ = _ := by
      simp_rw [id]; rw [ENNReal.tsum_mul_left, sw]
      simp only [W, fun i => grid_one_coordinate w wn n i c, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ac_rfl

end
end C200.Coding
