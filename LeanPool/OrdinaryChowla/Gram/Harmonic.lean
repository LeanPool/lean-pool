/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Cross
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Four simultaneous removals on harmonic windows

Use one weight function dominated by the reciprocal masses for both
families. Uniform norm bounds on all finite windows avoid any assumptions
about summability outside the lower levels.
-/

@[expose] public section
noncomputable section

/-! ## A weighted Gram bound with simultaneous selection

Only the finite Cauchy inequality for linear combinations is required.
This applies to harmonic sums and to weighted laws, including degenerate
pairings. A failed uniform estimate supplies a single violating vector.
-/

section

open Finset
open scoped ComplexConjugate

namespace Chowla.Gram

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {U δ F ε : ℝ}

private lemma weighted_sq (hw : ∀ i ∈ s, 0 ≤ w i) (e : ι → ℝ) :
    (∑ i ∈ s, w i * e i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * e i ^ 2) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
  intro i _
  exact le_of_eq (by ring)

private lemma quadratic_bound {G : ι → ι → ℂ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hd : ∀ i ∈ s, w i * ‖G i i‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖G i j‖ ≤ δ)
    (e : ι → ℝ) (c : ι → ℂ) (hc : ∀ i ∈ s, ‖c i‖ = w i * e i) :
    ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * G i j‖ ≤
      (U + δ * ∑ i ∈ s, w i) * ∑ i ∈ s, w i * e i ^ 2 := by
  classical
  have hterm (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ‖c i * conj (c j) * G i j‖ ≤
        (if i = j then U * (w i * e i ^ 2) else 0) + δ * (‖c i‖ * ‖c j‖) := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      rw [hc i hi]
      calc
        _ = w i * ‖G i i‖ * (w i * e i ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hd i hi)
          (mul_nonneg (hw i hi) (sq_nonneg _))
    · rw [ite_eq_right he, zero_add, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (ho i hi j hj he) (by positivity)
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if i = j then U * (w i * e i ^ 2) else 0) +
        δ * (‖c i‖ * ‖c j‖)) :=
      (norm_sum_le _ _).trans <| sum_le_sum fun i hi =>
        (norm_sum_le _ _).trans <| sum_le_sum (hterm i hi)
    _ = U * (∑ i ∈ s, w i * e i ^ 2) + δ * (∑ i ∈ s, w i * e i) ^ 2 := by
      simp only [sum_add_distrib]
      congr 1
      · rw [mul_sum]
        exact sum_congr rfl fun i hi => by simp [hi]
      · rw [← sum_congr rfl hc, sq, sum_mul_sum]
        simp only [mul_sum]
    _ ≤ _ := by
      rw [add_mul, mul_assoc δ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (weighted_sq hw e) hδ)

/-- The weighted Bessel estimate. Diagonal entries may grow like the
reciprocal of the corresponding individual weight. -/
theorem bessel {g : ι → ℂ} {G : ι → ι → ℂ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (hd : ∀ i ∈ s, w i * ‖G i i‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖G i j‖ ≤ δ)
    (hs : ∀ c : ι → ℂ, ‖∑ i ∈ s, c i * g i‖ ^ 2 ≤
      F * ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * G i j‖) :
    (∑ i ∈ s, w i * ‖g i‖ ^ 2) ≤ F * (U + δ * ∑ i ∈ s, w i) := by
  let c : ι → ℂ := fun i => w i * conj (g i)
  have hnorm (i) (hi : i ∈ s) : ‖c i‖ = w i * ‖g i‖ := by
    unfold c
    rw [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (hw i hi)]
  let A := ∑ i ∈ s, w i * ‖g i‖^2
  have ha : 0 ≤ A := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hsum : ∑ i ∈ s, c i * g i = (A : ℂ) := by
    unfold A
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold c
    rw [mul_assoc, mul_comm (conj _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hq := quadratic_bound hw hδ hd ho (fun i => ‖g i‖) c hnorm
  have hb := (hs c).trans (mul_le_mul_of_nonneg_left hq hF)
  rw [hsum, Complex.norm_of_nonneg ha, ← mul_assoc F] at hb
  rcases ha.eq_or_lt with hz|hz
  · rw [show (∑ i ∈ s, w i * ‖g i‖^2) = 0 from hz.symm]
    exact mul_nonneg hF (add_nonneg hU (mul_nonneg hδ (sum_nonneg hw)))
  · rw [sq A] at hb
    exact le_of_mul_le_mul_right hb hz

/-- A witness to a small exceptional set, usable without assuming suprema
are attained. -/
def Control (s : Finset ι) (w : ι → ℝ) (ε B : ℝ) (Good : ι → Prop) : Prop :=
  ∃ e : ι → ℝ, (∀ i ∈ s, ¬Good i → ε ≤ e i) ∧ (∑ i ∈ s, w i * e i ^ 2) ≤ B

/-- Select one index where four uniform statements hold simultaneously. -/
theorem select_four {P Q R T : ι → Prop} {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hε : 0 ≤ ε)
    (hP : Control s w ε B P) (hQ : Control s w ε B Q)
    (hR : Control s w ε B R) (hT : Control s w ε B T)
    (h : 4 * B < (∑ i ∈ s, w i) * ε ^ 2) :
    ∃ i ∈ s, P i ∧ Q i ∧ R i ∧ T i := by
  obtain ⟨p, hp, hp'⟩ := hP
  obtain ⟨q, hq, hq'⟩ := hQ
  obtain ⟨r, hr, hr'⟩ := hR
  obtain ⟨t, ht, ht'⟩ := hT
  by_contra hn
  have he (i) (hi : i ∈ s) :
      ε ^ 2 ≤ p i ^ 2 + q i ^ 2 + r i ^ 2 + t i ^ 2 := by
    have a : ¬(P i ∧ Q i ∧ R i ∧ T i) := fun hh => hn ⟨i, hi, hh⟩
    rw [not_and_or, not_and_or, not_and_or] at a
    rcases a with h|h|h|h
    · linarith only [pow_le_pow_left₀ hε (hp i hi h) 2, sq_nonneg (q i),
        sq_nonneg (r i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (hq i hi h) 2, sq_nonneg (p i),
        sq_nonneg (r i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (hr i hi h) 2, sq_nonneg (q i),
        sq_nonneg (p i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (ht i hi h) 2, sq_nonneg (q i),
        sq_nonneg (r i), sq_nonneg (p i)]
  have hb := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hw i hi))
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hb
  linarith only [hb, hp', hq', hr', ht', h]

end Chowla.Gram

end

/-! ## Application of the Gram bound with finite arbitrary positive weights -/

section

open Finset
open scoped ComplexConjugate

namespace Chowla.Gram

variable {α ι : Type*} {S : Finset α} {μ : α → ℝ}

/-- A finite sesquilinear pairing, linear in the first variable. -/
def pair (S : Finset α) (μ : α → ℝ) (a b : α → ℂ) : ℂ :=
  ∑ n ∈ S, (μ n : ℂ) * a n * conj (b n)

lemma pair_symm (S : Finset α) (μ : α → ℝ) (a b : α → ℂ) :
    pair S μ a b = conj (pair S μ b a) := by
  simp only [pair, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  exact sum_congr rfl fun n _ => by ring

lemma norm_pair_self (hμ : ∀ n ∈ S, 0 ≤ μ n) (a : α → ℂ) :
    ‖pair S μ a a‖ = ∑ n ∈ S, μ n * ‖a n‖^2 := by
  have he : pair S μ a a = ((∑ n ∈ S, μ n * ‖a n‖^2 : ℝ) : ℂ) := by
    rw [pair, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [he, Complex.norm_of_nonneg (sum_nonneg fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _))]

lemma pair_sq (hμ : ∀ n ∈ S, 0 ≤ μ n) (a b : α → ℂ) :
    ‖pair S μ a b‖^2 ≤ ‖pair S μ b b‖ * ‖pair S μ a a‖ := by
  rw [norm_pair_self hμ, norm_pair_self hμ, pair]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _))
    (fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _)) ?_
  intro n hn
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (hμ n hn)]
  exact le_of_eq (by ring)

private lemma pair_sum (s : Finset ι) (c : ι → ℂ) (a : ι → α → ℂ) (b : α → ℂ) :
    pair S μ (fun n => ∑ i ∈ s, c i * a i n) b =
      ∑ i ∈ s, c i * pair S μ (a i) b := by
  simp only [pair, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {s : Finset ι} {w : ι → ℝ} {U δ F ε : ℝ}

/-- Synthesis for finite weights, valid even if some weights vanish. -/
theorem pair_bessel (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hμ : ∀ n ∈ S, 0 ≤ μ n)
    {f : α → ℂ} {a : ι → α → ℂ}
    (hf : (∑ n ∈ S, μ n * ‖f n‖ ^ 2) ≤ F)
    (hd : ∀ i ∈ s, w i * ‖pair S μ (a i) (a i)‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖pair S μ (a i) (a j)‖ ≤ δ) :
    (∑ i ∈ s, w i * ‖pair S μ f (a i)‖ ^ 2) ≤ F * (U + δ * ∑ i ∈ s, w i) := by
  have he (i : ι) : ‖pair S μ f (a i)‖ = ‖pair S μ (a i) f‖ := by
    rw [pair_symm, Complex.norm_conj]
  simp_rw [he]
  refine bessel (G := fun i j => pair S μ (a i) (a j)) hw hδ hF hU hd ho ?_
  intro c
  let v := fun n => ∑ i ∈ s, c i * a i n
  have hexp : pair S μ v v = ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * pair S μ (a i) (a j) := by
    rw [show pair S μ v v = _ from pair_sum s c a v]
    refine sum_congr rfl fun i _ => ?_
    rw [pair_symm, show pair S μ v (a i) = _ from pair_sum s c a (a i), map_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, ← pair_symm, mul_assoc]
  rw [← pair_sum, ← hexp]
  refine (pair_sq hμ v f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rwa [norm_pair_self hμ]

/-- A normalized test class can vary with the index. -/
theorem control_of_pair {Good : ι → Prop} {Valid : ι → (α → ℂ) → Prop}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hμ : ∀ n ∈ S, 0 ≤ μ n)
    {f : α → ℂ}
    (hf : (∑ n ∈ S, μ n * ‖f n‖ ^ 2) ≤ F)
    (hd : ∀ i ∈ s, ∀ a, Valid i a → w i * ‖pair S μ a a‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b, Valid i a → Valid j b → ‖pair S μ a b‖ ≤ δ)
    (hwit : ∀ i ∈ s, ∃ a, Valid i a ∧ (¬Good i → ε ≤ ‖pair S μ f a‖)) :
    Control s w ε (F * (U + δ * ∑ i ∈ s, w i)) Good := by
  classical
  have hall (i : ι) : ∃ a, i ∈ s → Valid i a ∧ (¬Good i → ε ≤ ‖pair S μ f a‖) := by
    by_cases h : i ∈ s
    · obtain ⟨a, ha⟩ := hwit i h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose a ha using hall
  exact ⟨fun i => ‖pair S μ f (a i)‖, fun i hi => (ha i hi).2,
    pair_bessel hw hδ hF hU hμ hf (fun i hi => hd i hi _ (ha i hi).1)
      (fun i hi j hj h => ho i hi j hj h _ _ (ha i hi).1 (ha j hj).1)⟩

end Chowla.Gram

end

open Finset
open scoped ComplexConjugate

namespace Chowla.Gram
open Levels Levels.Band Levels.Harmonic

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {f a b : Word} {X Y ε δ : ℝ} {h k : ℕ}

/-- Disjoint nonempty prime bands with size and weight bounds. -/
structure Bands (s : Finset ι) (P : ι → Finset ℕ) (w : ι → ℝ) : Prop where
  prime : ∀ i ∈ s, ∀ p ∈ P i, Nat.Prime p
  nonempty : ∀ i ∈ s, (P i).Nonempty
  small : ∀ i ∈ s, mass (P i) ≤ 1
  disjoint : Set.PairwiseDisjoint (↑s) P
  weight : ∀ i ∈ s, w i ≤ mass (P i)

/-- The real centered mark. -/
def gap (R : Finset ℕ) (n : ℕ) : ℝ := mark R n - 1

/-- Multiply a sequence pointwise by the gap associated to `R`. -/
def timesGap (R : Finset ℕ) (a : Word) : Word := fun n => a n * gap R n

/-- Off-diagonal harmonic estimate for products of two tests. -/
def OffDiagonal (W : Waves) (X : ℝ) (h : ℕ) (R T : Finset ℕ) (δ : ℝ) : Prop :=
  ∀ a b : Word, InWindow X 4 a → InWindow X 4 b →
    W.Aligned h 1 a → W.Aligned h 1 b →
    ‖ip (fun n => ((gap R n * gap T n : ℝ) : ℂ))
      (fun n => b n * conj (a n))‖ ≤ δ

/-- A complete common window for all the tests. -/
def window (X : ℝ) : Finset ℕ :=
  (Iic ⌈X * 16⌉₊).filter (fun n => X ≤ (n : ℝ) * 16 ∧ (n : ℝ) ≤ X * 16)

lemma mem_window {n : ℕ} : n ∈ window X ↔ X ≤ (n : ℝ) * 16 ∧ (n : ℝ) ≤ X * 16 := by
  rw [window, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_Iic.mpr (by exact_mod_cast h.2.trans (Nat.le_ceil _)), h⟩⟩

lemma window_bound (hx : 0 < X) : Window (window X) 256 where
  positive := by
    intro n hn
    have hl := (mem_window.mp hn).1
    by_contra! h
    have : n = 0 := Nat.eq_zero_of_le_zero h
    apply hx.not_ge
    simpa [this] using hl
  ratio := by
    intro n hn m hm
    have hr : (n : ℝ) ≤ 256 * m := by linarith [(mem_window.mp hn).2, (mem_window.mp hm).1]
    exact_mod_cast hr

lemma on_window (ha : InWindow X 4 a) (n : ℕ) (hn : n ∉ window X) : a n = 0 := by
  by_contra h
  apply hn
  rw [mem_window]
  have hh := ha n h
  norm_num at hh
  exact hh

lemma mark_nonneg (R : Finset ℕ) (n : ℕ) : 0 ≤ mark R n := by
  have hm : 0 ≤ mass R := sum_nonneg fun p _ => by positivity
  exact mul_nonneg (inv_nonneg.mpr hm) (sum_nonneg fun p _ => by split <;> norm_num)

/-- The diagonal estimate costs at most three times the elementary
multiplicative diameter bound. -/
lemma gap_square {S R : Finset ℕ} (hS : Window S 256) (hp : ∀ p ∈ R, Nat.Prime p)
    (hr : R.Nonempty) (hb : mass R ≤ 1) :
    mass R * (∑ n ∈ S, gap R n ^ 2 / (n : ℝ)) ≤ 768 := by
  have hm := mass_pos hp hr
  have hu := hS.second_moment hp
  have hh := hS.harmonic
  norm_num at hu hh
  simp only [← one_div] at hh
  calc
    _ ≤ mass R * ∑ n ∈ S, (mark R n ^ 2 / (n : ℝ) + 1 / (n : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) hm.le
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        (by unfold gap; linarith only [mark_nonneg R n]) (Nat.cast_nonneg _)
    _ ≤ mass R * ((mass R)⁻¹ ^ 2 * (256 * mass R * mass R + 256 * mass R) + 256) := by
      rw [sum_add_distrib]
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add hu hh) hm.le
    _ = 512 * mass R + 256 := by field_simp; ring
    _ ≤ 768 := by linarith

/-- Reciprocal weight for the harmonic average. -/
def harmonicWeight (n : ℕ) : ℝ := (n : ℝ)⁻¹

lemma harmonic_nonneg (n : ℕ) : 0 ≤ harmonicWeight n := inv_nonneg.mpr (Nat.cast_nonneg _)

lemma pair_timesGap (R : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) harmonicWeight f (timesGap R a) =
      ip (fun n => f n * ((mark R n : ℂ) - 1)) a := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap, gap, harmonicWeight, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sub, Complex.ofReal_one, map_mul, map_sub, map_one, Complex.conj_ofReal]
  ring

lemma pair_two_gaps (R T : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) harmonicWeight (timesGap R a) (timesGap T b) =
      ip (fun n => ((gap R n * gap T n : ℝ) : ℂ)) (fun n => b n * conj (a n)) := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap, harmonicWeight, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_mul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

lemma diagonal {R : Finset ℕ} {v : ℝ} (hx : 0 < X) (hh : 0 < h)
    (hp : ∀ p ∈ R, Nat.Prime p) (hr : R.Nonempty) (hb : mass R ≤ 1)
    (hv : v ≤ mass R) (ha : W.Aligned h 1 a) :
    v * ‖pair (window X) harmonicWeight (timesGap R a) (timesGap R a)‖ ≤ 768 := by
  apply le_trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  rw [norm_pair_self (fun n _ => harmonic_nonneg n)]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (mass_pos hp hr).le)
    (gap_square (window_bound hx) hp hr hb)
  intro n _
  rw [harmonicWeight, ← div_eq_inv_mul, timesGap, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha.bound hh n)))
    (Nat.cast_nonneg _)

/-- A gap-weighted sequence coming from an aligned word in the specified window. -/
def Valid (W : Waves) (R : Finset ℕ) (X : ℝ) (h : ℕ) (v : Word) : Prop :=
  ∃ a, InWindow X 4 a ∧ W.Aligned h 1 a ∧ v = timesGap R a

lemma witness (W : Waves) (R : Finset ℕ) (X ε : ℝ) (h : ℕ) (f : Word) :
    ∃ v, Valid W R X h v ∧
      (¬Removes W f R X h ε → ε ≤ ‖pair (window X) harmonicWeight f v‖) := by
  by_cases hr : Removes W f R X h ε
  · exact ⟨timesGap R 0, ⟨0, fun n hn => (hn rfl).elim,
      (Waves.Aligned.zero W h).mono zero_le_one, rfl⟩, fun h => (h hr).elim⟩
  · unfold Removes at hr
    push Not at hr
    obtain ⟨a, k, hk, hw, ha, hfail⟩ := hr
    have hk' : 0 < k := zero_lt_one.trans_le hk
    have hs := ha.scale (inv_nonneg.mpr hk'.le)
    rw [inv_mul_cancel₀ hk'.ne'] at hs
    refine ⟨timesGap R (k⁻¹ • a), ⟨_, hw.scale _, hs, rfl⟩, fun _ => ?_⟩
    rw [pair_timesGap R (hw.scale _), ip_real_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hk'.le), le_inv_mul_iff₀ hk']
    exact hfail.le

/-- Control the exceptional bands for one level and one family. -/
theorem harmonic_control (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (hx : 0 < X) (hh : 0 < h)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖ ^ 2 / (n : ℝ) ≤ 100)
    (hp : Bands s P w)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (P i) (P j) δ) :
    Control s w ε (100 * (768 + δ * ∑ i ∈ s, w i)) (fun i => Removes W f (P i) X h ε) := by
  refine control_of_pair (Valid := fun i => Valid W (P i) X h)
    (f := f) (S := window X) hw hδ (by norm_num) (by norm_num)
    (fun n _ => harmonic_nonneg n) ?_ ?_ ?_ (fun i _ => witness W (P i) X ε h f)
  · simpa only [harmonicWeight, ← div_eq_inv_mul] using hf _ (window_bound hx)
  · rintro i hi _ ⟨a, _, ha, rfl⟩
    exact diagonal hx hh (hp.prime i hi) (hp.nonempty i hi) (hp.small i hi) (hp.weight i hi) ha
  · rintro i hi j hj hne _ _ ⟨a, wa, ha, rfl⟩ ⟨b, wb, hb, rfl⟩
    rw [pair_two_gaps _ _ wa]
    exact ho i hi j hj hne a b wa wb ha hb

/-- Four estimates with a single index. No comparison factor between
the two masses is needed after taking a common lower weight. -/
theorem four_of_offdiag (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (he : 0 ≤ ε)
    (hx : 0 < X) (hh : 0 < h) (hy : 0 < Y) (hk : 0 < k)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖ ^ 2 / (n : ℝ) ≤ 100)
    (hp : Bands s P w) (hq : Bands s Q w)
    (opx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (P i) (P j) δ)
    (oqx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (Q i) (Q j) δ)
    (opy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Y k (P i) (P j) δ)
    (oqy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Y k (Q i) (Q j) δ)
    (hb : 4 * (100 * (768 + δ * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε ^ 2) :
    ∃ i ∈ s, Removes W f (P i) X h ε ∧ Removes W f (Q i) X h ε ∧
      Removes W f (P i) Y k ε ∧ Removes W f (Q i) Y k ε :=
  select_four hw he (harmonic_control hw hδ hx hh hf hp opx)
    (harmonic_control hw hδ hx hh hf hq oqx)
    (harmonic_control hw hδ hy hk hf hp opy) (harmonic_control hw hδ hy hk hf hq oqy) hb

end Chowla.Gram
