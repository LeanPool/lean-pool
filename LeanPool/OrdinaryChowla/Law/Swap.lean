/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Covariance
public import LeanPool.OrdinaryChowla.Swap.Transport
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Replacing a prime divisor of the sampled integer -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open Chowla.Swap
variable {u : Cut} {a b B p q : ℕ} {f g : Obs} {δ ε : ℝ}

theorem I_prefix (u : Cut) (hab : a ≤ b) (hf : Bdd f) (h0 : ∀ X n, 0 ≤ f X n) :
    I u a f ≤ I u b f := by
  rw [← I_restrict u hab]
  have hh : Bdd (fun X n => if n ≤ a * X then f X n else 0) := by
    obtain ⟨C, hC⟩ := hf
    refine ⟨C, fun X n => ?_⟩
    dsimp only
    split
    · exact hC _ _
    rw [abs_zero]
    exact (abs_nonneg _).trans (hC X n)
  apply I_mono _ _ hh hf
  intro X n
  split
  · exact le_rfl
  exact h0 _ _

theorem L_prime {p : ℕ} (hp : p.Prime) : L p = -1 := by
  simp [L, ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime
    hp]

theorem Fit.dist_le (hf : Fit u b f δ) (hg : Fit u b g δ) (he : 0 ≤ ε)
    (hδ : 4 * b * δ ≤ ε ^ 2) :
    I u b (fun X n => |f X n - g X n|) ≤ ε := by
  have h := I_dist_sq_le u b hf.bound.bdd hg.bound.bdd
  have hm := mul_le_mul_of_nonneg_left (hf.sqerr_le hg) (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  exact le_of_sq_le_sq (by linarith only [h, hm, hδ]) he

theorem Fit.weaken (hf : Fit u b f δ) (hd : δ ≤ ε) : Fit u b f ε :=
  ⟨hf.ext, hf.bound, fun k hk => (hf.near k hk).trans (by linarith)⟩

/-- Change in the observation on replacing a factor `p` by `q`, extended by zero off
multiples of `p`. -/
def swapDiff (f : Obs) (p q : ℕ) : Obs :=
  fun X n => if p ∣ n then |f X n - f X (q * (n / p))| else 0

theorem Bdd.swapDiff (hf : Bdd f) (p q : ℕ) : Bdd (Law.swapDiff f p q) :=
  bdd_guard_dvd p (hf.sub (hf.comp (fun n => q * (n / p)))).abs

theorem Fit.swapDiff_le (hf : Fit u B f δ) (hp : p.Prime) (hq : q.Prime)
    (hpb : p * b ≤ B) (hqb : q * b ≤ B) (he : 0 ≤ ε) (hδ : 4 * b * δ ≤ ε ^ 2) :
    I u b (swapDiff f p q) ≤ ε := by
  have h := ((hf.restrict hpb).dilate hp.pos).dist_le
    ((hf.restrict hqb).dilate hq.pos) he hδ
  have ha : b ≤ p * b := Nat.le_mul_of_pos_left b hp.pos
  refine (I_prefix u ha (hf.bound.bdd.swapDiff p q) fun X n => ?_).trans ?_
  · simp only [swapDiff]
    split
    · exact abs_nonneg _
    exact le_rfl
  unfold swapDiff
  rw [I_dilate u b (fun X n => |f X n - f X (q * (n / p))|) hp.pos]
  simp only [L_prime hp, L_prime hq, neg_one_mul, neg_sub_neg] at h
  simpa only [Nat.mul_div_cancel_left _ hp.pos, abs_sub_comm] using h

/-- The predictor obtained by moving each available divisor to its match. -/
def substitute (s : Finset (ℕ × ℕ)) (f : Obs) : Obs :=
  fun X n => ∑ a ∈ s, if a.1 ∣ n then f X (a.2 * (n / a.1)) else 0

theorem Bdd.substitute (hf : Bdd f) (s : Finset (ℕ × ℕ)) :
    Bdd (Law.substitute s f) :=
  bdd_sum s (fun a X n => if a.1 ∣ n then f X (a.2 * (n / a.1)) else 0)
      fun _ _ => bdd_swap _ _ hf

theorem substitute_avoids {J E : Finset ℚ} (hf : Reads J f) (s : Finset (ℕ × ℕ))
    (h : ∀ a ∈ s, 0 < a.1 ∧ 0 < a.2 ∧ ∀ r ∈ J, (a.1 : ℚ) / a.2 * r ∉ E) :
    Exterior E (substitute s f) := by
  apply Exterior.sum s (F := fun a X n => if a.1 ∣ n then f X (a.2 * (n / a.1)) else 0)
  intro a ha
  obtain ⟨hp, hq, hav⟩ := h a ha
  apply (hf.swap hp hq).exterior
  rw [disjoint_left]
  intro x hx hk
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
  exact hav _ hr hk

/-- Count of pairs whose first coordinate divides the position. -/
def firstCount (s : Finset (ℕ × ℕ)) : Obs :=
  fun _ n => ∑ a ∈ s, if a.1 ∣ n then (1 : ℝ) else 0

theorem bdd_firstCount (s : Finset (ℕ × ℕ)) : Bdd (firstCount s) :=
  bdd_sum s (fun a _ n => if a.1 ∣ n then (1 : ℝ) else 0) (fun a _ => bdd_dvd a.1)

theorem substitute_point (s : Finset (ℕ × ℕ)) (f : Obs) (hg : UnitBound g)
    (μ : ℝ) (X n : ℕ) :
    |μ * g X n - substitute s f X n| ≤ |firstCount s X n - μ| +
      (∑ a ∈ s, swapDiff g a.1 a.2 X n) +
        substitute s (fun X n => |g X n - f X n|) X n := by
  have h₁ : |μ * g X n - firstCount s X n * g X n| ≤ |firstCount s X n - μ| := by
    rw [← sub_mul, abs_mul, abs_sub_comm μ]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg X n)
  apply (abs_sub_le _ (firstCount s X n * g X n) _).trans
  rw [add_assoc]
  apply add_le_add h₁
  simp only [firstCount, sum_mul, substitute, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  by_cases h : a.1 ∣ n
  · simp only [swapDiff, ite_eq_left h, one_mul]
    exact abs_sub_le _ _ _
  simp [swapDiff, h]

/-- No bound on the complexity of the predictor g is needed. -/
theorem I_substitute {A : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ A < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2})
    (hf : UnitBound f) (hg : Fit u B g δ) (hb : ∀ a ∈ s, a.2 * b ≤ B)
    (he : 0 ≤ ε) (hδ : 4 * b * δ ≤ ε ^ 2) :
    let μ := ∑ a ∈ s, (a.1 : ℝ)⁻¹
    I u b (fun X n => |μ * g X n - substitute s f X n|) ≤
      μ * I u (2 * b) (fun X n => |g X n - f X n|) + 5 * b*√μ + s.card * ε := by
  intro μ
  have h₁ := ((bdd_firstCount s).sub (bdd_const μ)).abs
  have h₂ := bdd_sum s (fun a => swapDiff g a.1 a.2) fun a _ =>
    hg.bound.bdd.swapDiff a.1 a.2
  have h₃ := (hg.bound.bdd.sub hf.bdd).abs.substitute s
  have h := I_mono u b (((bdd_const μ).mul hg.bound.bdd).sub (hf.bdd.substitute s)).abs
    ((h₁.add h₂).add h₃) (substitute_point s f hg.bound μ)
  rw [I_add _ _ (h₁.add h₂) h₃, I_add _ _ h₁ h₂,
    I_sum _ _ s (fun a => swapDiff g a.1 a.2) (fun a _ => hg.bound.bdd.swapDiff a.1 a.2)] at h
  have ha : I u b (fun X n => |firstCount s X n - μ|) ≤ b*√μ :=
    (pair_deviation_le u b s hs hd).1
  have hsum : (∑ a ∈ s, I u b (swapDiff g a.1 a.2)) ≤ s.card * ε := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro a hai
    obtain ⟨hp, hq, _, hpq, _⟩ := hs a hai
    exact hg.swapDiff_le hp hq
      ((Nat.mul_le_mul_right b hpq.le).trans (hb _ hai)) (hb _ hai) he hδ
  have hlen : ∀ X n, |(|g X n - f X n|)| ≤ 2 := by
    intro X n
    rw [abs_abs]
    exact (abs_sub _ _).trans (by linarith only [hf X n, hg.bound X n])
  have mass : (∑ a ∈ s, (a.2 : ℝ)⁻¹) ≤ μ :=
    pair_mass_le s fun a hai => ⟨(hs a hai).1.pos, (hs a hai).2.2.2.1.le⟩
  have hnn := I_nonneg u (2 * b) (hg.bound.bdd.sub hf.bdd).abs fun _ _ => abs_nonneg _
  have htr : I u b (substitute s (fun X n => |g X n - f X n|)) ≤
      μ * I u (2 * b) (fun X n => |g X n - f X n|) + 2 * b*√μ * 2 :=
    (I_swap_sum_le (f := fun X n => |g X n - f X n|) u b s hs hd hlen fun _ _ => abs_nonneg _).trans
      (add_le_add (mul_le_mul_of_nonneg_right mass hnn) le_rfl)
  linarith only [h, ha, hsum, htr]

end Chowla.Law
