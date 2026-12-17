/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200VarianceTick

/-! # Poincare Read -/

@[expose] public section
noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Jump
variable {X : Type*}

/-- Equilibrium squared positive discrepancy is at most ordinary variance when
the mean is the specified equilibrium mean. -/
theorem centered_positive (p : PMF X) (a : X → ℝ≥0∞) (ha : ∀ x, a x ≤ 1) :
    eavg p (fun x => (a x - eavg p a) ^ 2) ≤ ENNReal.ofReal (var p a) :=
  by
  let m := eavg p a
  let d (x : X) := ENNReal.ofReal (((a x).toReal - m.toReal) ^ 2)
  obtain ⟨hm, hM⟩ := moments_le p a ha
  have mf : m ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hm
  have mf2 := ne_top_of_le_ne_top ENNReal.one_ne_top hM
  have nn (x : X) := ne_top_of_le_ne_top ENNReal.one_ne_top (ha x)
  have pin (x : X) : (a x - m) ^ 2 ≤ d x :=
    by
    by_cases h : m ≤ a x
    · unfold d
      apply
        (ENNReal.toReal_le_toReal
            (ENNReal.pow_ne_top (ne_top_of_le_ne_top (nn x) tsub_le_self))
            ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le h (nn x),
        ENNReal.toReal_ofReal (sq_nonneg _)]
    · simp [tsub_eq_zero_of_le (le_of_not_ge h)]
  have moments : eavg p d + 2 * (m * m) = eavg p (fun x => a x ^ 2) + m ^ 2 := by
    calc
      _ = eavg p (fun x => d x + 2 * (m * a x)) := by rw [E_add, E_smul, E_smul]
      _ = eavg p (fun x => m ^ 2 + a x ^ 2) := by
        apply tsum_congr; intro x; dsimp only
        rw [show d x + 2 * (m * a x) = m ^ 2 + a x ^ 2 from sq_pair mf (nn x)]
      _ = _ := by rw [E_add, E_const _ p.tsum_coe, add_comm]
  have df : eavg p d ≠ ∞ :=
    ne_top_of_le_ne_top (b := eavg p (fun x => a x ^ 2) + m ^ 2) (by finiteness)
      (le_self_add.trans moments.le)
  have z := congrArg ENNReal.toReal moments
  rw [ENNReal.toReal_add df (show (2 : ℝ≥0∞) * (m * m) ≠ ∞ by finiteness),
    ENNReal.toReal_add mf2 (ENNReal.pow_ne_top mf)] at z
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_pow] at z
  have val : (eavg p d).toReal = var p a := by
    unfold var; change _ = _ - m.toReal ^ 2
    nlinarith
  calc
    _ ≤ eavg p d := tsum_le_tsum fun x => mul_le_mul_right (pin x) _
    _ = _ := by rw [← val, ENNReal.ofReal_toReal df]

/-- A geometric physical read bound follows directly from a uniform variational
gap on every bounded score. Proof iterates the actual lazy transition, preserving
the equilibrium mean at each stage. -/
theorem ticks_contract (p : PMF X) (K : X → PMF X) (sta : ∀ y, (∑' x, p x * K x y) = p y)
    (g c : ℝ≥0) (hc : (c : ℝ) = 1 - (g : ℝ) / 2)
    (gap : ∀ (h : X → ℝ≥0∞), (∀ x, h x ≤ 1) →
      (g : ℝ≥0∞) * Patch.spread p (fun x => (h x).toReal) ≤ jumpEnergy p K (fun x => (h x).toReal))
    (h : X → ℝ≥0∞) (hb : ∀ x, h x ≤ 1) (n : ℕ) :
    eavg p (fun x => rowDefect p (fun x y => steps (lazyK K) n x y) h x ^ 2) ≤ (c : ℝ≥0∞) ^ n := by
  let a (n:ℕ) (x:X) := eavg (steps (lazyK K) n x) h
  have ha (n:ℕ) (x:X) : a n x≤1:= (moments_le _ h hb).1
  have a0 : a 0=h := by classical funext x;simp [a,steps,eavg,PMF.pure_apply,ite_mul]
  have rec' (n:ℕ) : a (n+1)=fun x=>eavg (lazyK K x) (a n) := by
    funext x;unfold a;rw [steps_succ_left,bind_eavg]
  have mean (n:ℕ) : eavg p (a n)=eavg p h := by
    induction n with
    | zero=>rw [a0]
    | succ n ih=>rw [rec',E_stationary p (lazyK K) (lazy_stationary p K sta),ih]
  have dec (n:ℕ) : var p (a n)≤(c:ℝ)^n := by
    induction n with
    | zero=>
      rw [a0,pow_zero];unfold var
      have m:=ENNReal.toReal_mono ENNReal.one_ne_top (moments_le p h hb).2
      simp only [ENNReal.toReal_one] at m;nlinarith [sq_nonneg (eavg p h).toReal]
    | succ n ih=>
      rw [rec',pow_succ']
      exact (variational_tick p K sta g _ (ha n) (gap _ (ha n))).trans
        (by rw [← hc];exact mul_le_mul_of_nonneg_left ih c.coe_nonneg)
  calc
    _ = eavg p (fun x=>(a n x-eavg p (a n))^2) := by rw [mean];rfl
    _ ≤ _ := centered_positive p (a n) (ha n)
    _ ≤ ENNReal.ofReal ((c:ℝ)^n) := ENNReal.ofReal_le_ofReal (dec n)
    _ = _ := by rw [ENNReal.ofReal_pow c.coe_nonneg,ENNReal.ofReal_coe_nnreal]

/-- Full physical-time ordered-read residual for the lazy Poisson clock, now
derived from the variational kernel gap rather than assumed by the coding proof. -/
theorem poincare_read (p : PMF X) (K : X → PMF X) (sta : ∀ y, (∑' x, p x * K x y) = p y)
    (g c : ℝ≥0) (hc : (c : ℝ) = 1 - (g : ℝ) / 2)
    (gap :
      ∀ (h : X → ℝ≥0∞),
        (∀ x, h x ≤ 1) →
          (g : ℝ≥0∞) * Patch.spread p (fun x => (h x).toReal) ≤
            jumpEnergy p K (fun x => (h x).toReal))
    (h : X → ℝ≥0∞) (hb : ∀ x, h x ≤ 1) (rate t : ℝ≥0) :
    eavg p (fun x => rowDefect p (fun x y => heat (lazyK K) rate t x y) h x ^ 2) ≤
      ee (((rate * t : ℝ≥0) : ℝ) * ((c : ℝ) - 1)) :=
  heat_geometric_defect _ _ _ hb rate t c (ticks_contract p K sta g c hc gap h hb)

end C200.Physical.Jump
