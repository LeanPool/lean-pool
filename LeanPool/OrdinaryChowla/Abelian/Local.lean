/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Abelian.Phase
public import LeanPool.OrdinaryChowla.Lift.PolyStatement
public import LeanPool.OrdinaryChowla.MarkedGraph.Graph
public import LeanPool.OrdinaryChowla.Archimedean.Estimate
import Mathlib.Tactic.Choose

/-! # From a synchronized polynomial to a logarithmic twist

The rational phase is periodic on all integers. After absorbing the
constant phase, the smooth part is removed by summation by parts with
a freely chosen right endpoint for each vertex.
-/

@[expose] public section
noncomputable section
open Finset Polynomial

namespace Chowla.Abelian

open Sieve (ePhase norm_ePhase)
open Lift.Poly (integerPart Local)
open MarkedGraph (score)
open Levels.Band (F mark)

variable {k h z l r b : ℕ} {B M T : ℝ} {P : ℝ[X]} {f : ℕ → ℂ}

/-- Angular frequency corresponding to `T` cycles per unit interval. -/
def frequency (T : ℝ) := 2 * Real.pi * T

lemma frequency_bound (T : ℝ) : |frequency T| ≤ 8 * |T| := by
  rw [frequency, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

lemma center_mem (h₁ : z ≤ l) (h₂ : l ≤ z + h) :
    |(l : ℝ) - z| ≤ 100 * h := by
  have hl : (z : ℝ) ≤ l := by exact_mod_cast h₁
  have hu : (l : ℝ) ≤ (z : ℝ) + h := by exact_mod_cast h₂
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith [Nat.cast_nonneg (α := ℝ) h]

lemma variation_local (hh : 0 < h) (hl : z ≤ l) (hr : r ≤ z + h)
    (hM : 0 ≤ M) (g : ℝ → ℝ)
    (hg : ∀ u v : ℝ, |u - z| ≤ 100 * h → |v - z| ≤ 100 * h →
      |g v - g u| ≤ M * |v - u| / (100 * h)) :
    ∑ i ∈ range (r - l), ‖ePhase (g (↑(l + (i + 1) : ℕ))) - ePhase (g (↑(l + i : ℕ)))‖ ≤ 8 * M := by
  have hp : 0 < (h : ℝ) := by positivity
  calc
    _ ≤ ∑ _i ∈ range (r - l), 8 * (M / (100 * h)) := by
      refine sum_le_sum fun i hi => (phase_lip _ _).trans ?_
      have hi' := mem_range.mp hi
      have hc := hg (l + i : ℕ) (l + (i + 1) : ℕ) (center_mem (by omega) (by omega))
        (center_mem (by omega) (by omega))
      rw [show (↑(l + (i + 1) : ℕ) : ℝ) - ↑(l + i : ℕ) = 1 by push_cast;ring, abs_one,
        mul_one] at hc
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = (↑(r - l : ℕ) : ℝ) * (8 * (M / (100 * h))) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (100 * h : ℝ) * (8 * (M / (100 * h))) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (show r - l ≤ 100 * h by omega)
    _ = _ := by field_simp

lemma local_identity (hz : 0 < z) (hn : z ≤ l) (c t : ℝ) (R : ℤ[X]) (g : ℝ → ℝ)
    (he : P.eval (l : ℝ) = c + (integerPart R).eval (l : ℝ) / b +
      t * Real.log ((l : ℝ) / z) + g l) :
    ePhase (P.eval (l : ℝ)) = ePhase (g l) *
      (ePhase (c - t * Real.log z) * ePhase ((integerPart R).eval (l : ℝ) / b)) *
      (l : ℂ) ^ (((frequency t) : ℂ) * Complex.I) := by
  have hl := hz.trans_le hn
  have h : P.eval (l : ℝ) = g l + (c - t * Real.log z) +
      (integerPart R).eval (l : ℝ) / b + t * Real.log l := by
    rw [he, Real.log_div (by positivity) (by positivity)]
    ring
  rw [h, phase_add, phase_add, phase_add, log_phase t hl, frequency]
  ring

/-- The initial interval and its period are both free to depend on the
vertex. Only the frequency of the resulting logarithmic twist is fixed. -/
theorem Test.local_score (hf : Test k h z B P f) (hz : 0 < z) (hh : 0 < h)
    (hb : 0 < b) (hM : 0 ≤ M)
    (hloc : Local P k b z (100 * h) T M) (S U : Finset ℕ) (j : ℕ) :
    ∃ (l r d : ℕ) (ψ : ℕ → ℂ), z ≤ l ∧ r ≤ z + h ∧ 0 < d ∧ (d : ℝ) ≤ B * b ∧
      Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ‖score S U j h z f‖ ≤ (1 + 8 * M) * ‖∑ n ∈ Ico l r,
        (F S (mark U) j n : ℂ) * ψ n * (n : ℂ) ^ (((frequency T) : ℂ) * Complex.I)‖ := by
  obtain ⟨l, r, d, hl, hlr, hr, hd, hdB, φ, hper, hu, he⟩ := hf.data
  obtain ⟨c, R, g, _, hdec, hg⟩ := hloc
  let ψ (n : ℕ) := φ n * (ePhase (c - T * Real.log z) *
    ePhase ((integerPart R).eval (n : ℝ) / b))
  let v (n : ℕ) := ePhase (g n)
  let a (n : ℕ) := (F S (mark U) j n : ℂ) * ψ n * (n : ℂ) ^ (((frequency T) : ℂ) * Complex.I)
  have hs : score S U j h z f = ∑ n ∈ Ico l r, v n * a n := by
    have hcut : score S U j h z f = ∑ n ∈ Ico l r, (F S (mark U) j n : ℂ) * f n := by
      symm
      refine sum_subset (Ico_subset_Ico hl hr) fun n _ hn => ?_
      rw [he, ite_eq_right hn, mul_zero]
    rw [hcut]
    refine sum_congr rfl fun n hn => ?_
    have h₁ := hl.trans (mem_Ico.mp hn).1
    have h₂ := (mem_Ico.mp hn).2.le.trans hr
    have hid := local_identity (P := P) (b := b) hz h₁ c T R g
      (hdec n (center_mem h₁ h₂)).1
    rw [he, ite_eq_left hn, hid]
    unfold v a ψ
    ring
  obtain ⟨r', _, hr', hp⟩ := prefix_interval a v hlr (fun n => (norm_ePhase _).le)
    (variation_local hh hl hr hM g hg)
  rw [← hs] at hp
  refine ⟨l, r', d * b, ψ, hl, hr'.trans hr, Nat.mul_pos hd hb, ?_, ?_, ?_, hp⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hdB (Nat.cast_nonneg _)
  · have h₁ := periodic_multiple hper (dvd_mul_right d b)
    have h₂ := periodic_multiple (periodic_rational R hb) (dvd_mul_left b d)
    intro n
    unfold ψ integerPart
    rw [h₁ n]
    exact congrArg (fun u => φ n * (ePhase (c - T * Real.log z) * u)) (h₂ n)
  · intro n
    simp only [ψ, norm_mul, norm_ePhase, mul_one]
    exact hu n

end Chowla.Abelian

end

/-! # Summing the synchronized local estimates on separated blocks -/

noncomputable section
open Finset Polynomial

namespace Chowla.Abelian
open MarkedGraph
open Lift (Edges Positions countEdges)
open Lift.Poly (LipschitzConclusion Local)
open Terminal (Scene rate)
open Levels (Word)
open Levels.Band (F mark)

variable {D : Scene} {V : Finset ℕ} {k s b : ℕ} {B M R T : ℝ}
  {P : V → ℝ[X]} {f : V → Word} {E : Edges V}

lemma count_vertices (hp : 0 < D.U.card)
    (hpos : Positions E (fun x => position D.h x.val) D.U D.Y D.Q)
    {S : Finset V} (he : D.Y * (D.U.card : ℝ) ^ 2 / M ≤ countEdges E S S) :
    D.Y / M ≤ S.card := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (D.U.card : ℝ) ^ 2)
  rw [div_mul_eq_mul_div]
  refine he.trans ?_
  rw [Lift.count_rows]
  calc
    _ ≤ ∑ _i ∈ S, (D.U.card : ℝ) ^ 2 :=
      sum_le_sum fun i _ => by exact_mod_cast hpos.labelling.row_le S i
    _ = _ := by simp

lemma blocks_subset {W : Finset ℕ} (hv : Blocks D.X D.h (fun x : V => x.val))
    (hw : W ⊆ V) : Blocks D.X D.h (fun x : W => x.val) := by
  let g : W → V := fun u => ⟨u.val, hw u.property⟩
  refine ⟨fun u => hv.extent (g u), fun u v huv => hv.sep (g u) (g v) ?_⟩
  exact fun he => huv (Subtype.ext (congrArg (fun i : V => i.val) he))

/-- A large common subgraph contradicts the Archimedean estimate once
the single scalar inequality on the loss is satisfied. -/
theorem synchronized_impossible
    (ha : Scale D.X D.h D.Q) (har : D.Archimedean s) (hp : 0 < D.U.card)
    (hv : Blocks D.X D.h (fun x : V => x.val))
    (hf : ∀ i, Test k D.h i.val B (P i) (f i))
    (hlarge : ∀ i, D.Large B i.val (f i))
    (hpos : Positions E (fun x => position D.h x.val) D.U D.Y D.Q)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hfreq : 8 * (M * R * D.Y ^ (k + 1)) ≤ (D.X : ℝ) ^ s)
    (hloss : 100 * B * M * (1 + 8 * (M * R)) < rate D.x s)
    (h : LipschitzConclusion E (fun x => position D.h x.val) P D.U k D.Y
      (100 * D.h) R M) : False := by
  obtain ⟨S, b, T, he, hb, hbM, hT, hloc⟩ := h
  let W := S.image fun i => i.val
  have hsub : W ⊆ V := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact i.property
  have hc : D.Y / M ≤ W.card := by
    rw [show W.card = S.card from card_image_of_injective S Subtype.val_injective]
    exact count_vertices hp hpos he
  have hperiod : B * M ≤ rate D.x s := by
    have h₁ := one_le_mul_of_one_le_of_one_le hM hR
    nlinarith only [hloss, h₁, one_le_mul_of_one_le_of_one_le hB hM,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ B * M by positivity)]
  have hdata : ∀ u ∈ W, ∃ (l r d : ℕ) (ψ : ℕ → ℂ),
      u ≤ l ∧ r ≤ u + D.h ∧ 0 < d ∧ (d : ℝ) ≤ rate D.x s ∧
      Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      (D.h : ℝ) ≤ B * (1 + 8 * (M * R)) * ‖∑ n ∈ Ico l r,
        (F D.S (mark D.U) D.j n : ℂ) * ψ n * (n : ℂ) ^ (((frequency T) : ℂ) * Complex.I)‖ := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    have hz := ha.xpos.trans_le (hv.extent i).1
    have hl : Local (P i) k b i.val (100 * D.h) T (M * R) := by
      have h' := hloc i hi
      have h₁ : 0 < (D.h : ℝ) := ha.hpos
      change Local (P i) k b ((100 * D.h : ℝ) * position D.h i.val) (100 * D.h) T (M * R) at h'
      rw [position, mul_div_cancel₀ _ (by positivity : (100 : ℝ) * D.h ≠ 0)] at h'
      exact h'
    obtain ⟨l, r, d, ψ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
      (hf i).local_score hz ha.pos hb (by positivity) hl D.S D.U D.j
    refine ⟨l, r, d, ψ, h₁, h₂, h₃, (h₄.trans
      (mul_le_mul_of_nonneg_left hbM (by positivity))).trans hperiod, h₅, h₆, ?_⟩
    rw [mul_assoc]
    exact (hlarge i).corr.trans (mul_le_mul_of_nonneg_left h₇ (by positivity))
  choose! l r q ψ h₁ h₂ h₃ h₄ h₅ h₆ h₇ using hdata
  have ht := (frequency_bound T).trans ((mul_le_mul_of_nonneg_left hT
    (by norm_num : (0 : ℝ) ≤ 8)).trans hfreq)
  have hu := har W (blocks_subset (D := D) hv hsub) (frequency T) ht l r q ψ
    (fun u hu => ⟨h₁ u hu, h₂ u hu⟩) (fun u hu => ⟨h₃ u hu, h₄ u hu⟩) h₅ h₆
  have hl := sum_le_sum h₇
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hl
  have hn : 0 < (D.h : ℝ) := ha.hpos
  have hX : 0 < (D.X : ℝ) := by exact_mod_cast ha.xpos
  have hend : (D.X : ℝ) / (100 * M) ≤ B * (1 + 8 * (M * R)) * (D.X / rate D.x s) := by
    calc
      _ = D.Y / M * (D.h : ℝ) := by rw [Scene.Y, height, position];field_simp
      _ ≤ W.card * (D.h : ℝ) := mul_le_mul_of_nonneg_right hc hn.le
      _ ≤ _ := hl.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (Terminal.rate_pos ..)] at hend
  linarith only [mul_lt_mul_of_pos_left hloss hX, hend]

end Chowla.Abelian
