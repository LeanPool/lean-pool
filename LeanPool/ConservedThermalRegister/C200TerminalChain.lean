/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ThermalMoments
public import LeanPool.ConservedThermalRegister.CarryCode

/-! # True terminal-entropy cost at a fixed finite raw block -/

@[expose] public section

namespace C200.Coding
open Real Filter Set Finset
open scoped Topology ENNReal
noncomputable section

/-- The summability witness used to justify all countable entropy manipulations;
0 log 0 uses mathlib's value 0, but does not change the probability law. -/
theorem entropy_summable {X : Type*} (m c : X → ℝ)
    (hm : ∀ x, 0 ≤ m x) (hc : ∀ x, 0 ≤ c x) (c1 : ∀ x, c x ≤ 1)
    (hs : Summable fun x => m x * sqrt (c x)) :
    Summable fun x => m x * c x * (-Real.log (c x)) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (mul_nonneg (hm i) (hc i))
    (neg_nonneg.mpr (Real.log_nonpos (hc i) (c1 i)))) _ (hs.mul_left 4)
  intro i
  have g := EntropySlopes.score_majorant (s:=0) (hc i) (c1 i) (by norm_num)
  simp only [zero_mul,Real.exp_zero,mul_one] at g
  calc m i*c i*(-Real.log (c i)) = m i*(c i*(-Real.log (c i))) := by ring
       _ ≤ m i*(4*sqrt (c i)) := mul_le_mul_of_nonneg_left g (hm i)
       _ = _ := by ring

/-- Exact countable chain rule: joint entropy minus the conditional entropy is
the terminal entropy, regardless of the conditional phase probabilities at null
terminals. This is the width of the finite-block spatial-rate bracket. -/
theorem entropy_chain {T A : Type*} [Fintype A] (p : T × A → ℝ) (m : T → ℝ) (c : T → A → ℝ)
    (hm : ∀ t, 0 ≤ m t) (hc : ∀ t y, 0 ≤ c t y) (cn : ∀ t, ∑ y, c t y = 1)
    (fac : ∀ z : T × A, m z.1 * c z.1 z.2 = p z)
    (sj : Summable (fun z => p z * (-Real.log (p z))))
    (sc : Summable (fun z : T × A => m z.1 * c z.1 z.2 * (-Real.log (c z.1 z.2)))) :
    (∑' z, p z * (-Real.log (p z))) -
        (∑' z : T × A, m z.1 * c z.1 z.2 * (-Real.log (c z.1 z.2))) =
      ∑' t, m t * (-Real.log (m t)) :=
  by
  let f := fun z : T × A => m z.1 * c z.1 z.2 * (-Real.log (m z.1))
  have ez (z : T × A) :
    p z * (-Real.log (p z)) - m z.1 * c z.1 z.2 * (-Real.log (c z.1 z.2)) = f z :=
    by
    rw [← fac z]; dsimp [f]
    rcases (hm z.1).eq_or_lt with e | e
    · simp [← e]
    rcases (hc z.1 z.2).eq_or_lt with r | r
    · simp [← r]
    rw [Real.log_mul e.ne' r.ne']; ring
  have sf : Summable f := (sj.sub sc).congr ez
  have zt : (∑' z : T × A, f z) = ∑' t, m t * (-Real.log (m t)) :=
    by
    rw [sf.tsum_prod]; apply tsum_congr; intro t
    simp only [tsum_fintype, f]
    rw [← sum_mul, ← mul_sum, cn, mul_one]
  rw [← sj.tsum_sub sc, ← zt]; exact tsum_congr ez

/-- Gibbs inequality for countable probabilities against a positive subprobability
reference. Finite means (and hence the validity of each sum) are explicit. -/
theorem countable_code {X : Type*} (p r : X → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : HasSum p 1)
    (hr : ∀ x, 0 < r x) (rs : Summable r) (r1 : (∑' x, r x) ≤ 1)
    (hs : Summable (fun x => p x * (-Real.log (p x))))
    (cs : Summable (fun x => p x * (-Real.log (r x)))) :
    (∑' x, p x * (-Real.log (p x))) ≤ ∑' x, p x * (-Real.log (r x)) :=
  by
  have point (x) : p x * (-Real.log (p x)) ≤ p x * (-Real.log (r x)) + r x - p x :=
    by
    rcases (hp x).eq_or_lt with e | e
    · simp [← e, (hr x).le]
    · have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hr x) e)) e.le
      simp only [Real.log_div (hr x).ne' e.ne', mul_sub, mul_one] at a
      have k : p x * (r x / p x) = r x := by field_simp
      rw [k] at a; linarith
  have b := hs.tsum_le_tsum point ((cs.add rs).sub pn.summable)
  rw [(cs.add rs).tsum_sub pn.summable, cs.tsum_add rs, pn.tsum_eq] at b
  linarith

open C200.Entropy.Pulse

/-- A normalized subprobability reference for arbitrary integer carry vectors; no
truncation or enumeration of a bounded carry cube is needed. -/
def terminalRef (q : ℕ) (t : Fin q → Carry) : ℝ :=
  ∏ j, frame (t j).1 * frame (t j).2

/-- This reference has full support on the actual signed terminal vectors. -/
theorem ref_pos (q : ℕ) (t : Fin q → Carry) : 0 < terminalRef q t :=
  prod_pos fun _ _ => mul_pos (frame_pos _) (frame_pos _)

/-- Countable Kraft budget for every vector dimension. -/
theorem ref_budget (q : ℕ) : (∑' t : Fin q → Carry, ENNReal.ofReal (terminalRef q t)) ≤ 1 :=
  by
  have one : (∑' z, ENNReal.ofReal (frame z)) ≤ 1 :=
    by
    rw [tsum_eq_iSup_sum]; apply iSup_le
    intro s
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (frame_pos i).le)]
    simpa using ENNReal.ofReal_le_ofReal (frame_budget s)
  have pair : (∑' c : Carry, ENNReal.ofReal (frame c.1) * ENNReal.ofReal (frame c.2)) ≤ 1 :=
    by
    rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right]
    simpa using mul_le_mul' one one
  have eq (t : Fin q → Carry) :
    ENNReal.ofReal (terminalRef q t) =
      ∏ j, ENNReal.ofReal (frame (t j).1) * ENNReal.ofReal (frame (t j).2) :=
    by
    unfold terminalRef
    rw [ENNReal.ofReal_prod_of_nonneg
        (fun j _ => mul_nonneg (frame_pos _).le (frame_pos _).le)]
    simp only [fun j =>
        ENNReal.ofReal_mul (p := frame (t j).1) (q := frame (t j).2) (frame_pos _).le]
  simp_rw [eq]
  rw [raw_grid_factor q
      (fun _ (c : Carry) => ENNReal.ofReal (frame c.1) * ENNReal.ofReal (frame c.2))]
  simpa using pow_le_one₀ (n := q) (zero_le : (0 : ℝ≥0∞) ≤ _) pair

/-- The full-dimensional countable reference costs only logarithmically many nats
for a fixed number of rows and a linear first moment of the true terminal. -/
theorem terminal_ref_length (q : ℕ) (t : Fin q → Carry) {b : ℝ} (hb : 0 < b) :
    -Real.log (terminalRef q t) ≤
      (q : ℝ) * (2 * Real.log 2 + 4 * Real.log b + 8 / b) +
        (2 / b) * ∑ j : Fin q, (|((t j).1 : ℝ)| + |((t j).2 : ℝ)|) :=
  by
  have e :
    -Real.log (terminalRef q t) =
      ∑ j : Fin q, (-Real.log (frame (t j).1) - Real.log (frame (t j).2)) :=
    by
    unfold terminalRef
    rw [Real.log_prod (fun j _ => (mul_pos (frame_pos _) (frame_pos _)).ne'), ←
      sum_neg_distrib]
    apply sum_congr rfl; intro j _
    rw [Real.log_mul (frame_pos _).ne' (frame_pos _).ne']; ring
  let a := 2 * Real.log 2 + 4 * Real.log b + 8 / b
  have sc : (∑ _j : Fin q, a) = (q : ℝ) * a := by simp
  change _ ≤ (q : ℝ) * a + _
  rw [e, Finset.mul_sum, ← sc, ← sum_add_distrib]
  apply sum_le_sum; intro j _
  have a1 := frame_length (t j).1 hb
  have c := frame_length (t j).2 hb
  dsimp [a] at *
  ring_nf at *
  linarith

end
end C200.Coding
