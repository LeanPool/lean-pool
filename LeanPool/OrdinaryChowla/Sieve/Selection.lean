/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Endpoint
public import LeanPool.OrdinaryChowla.Progressions.Estimates.WeightedSummandCorrelation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Selecting one inverse-theorem witness per observed word

The witness family has at most one more member than the sliding
dictionary. A single marked bound valid for arbitrary finite families of
good tests gives the law's detection conclusion. This interface keeps
the test class independent of P and the dictionary. -/

@[expose] public section
noncomputable section
open Finset Filter OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {s : Finset ℕ} {P j : ℕ} {u : Cut} {δ κ : ℝ} {C : Obs}
  {D : Finset (Fin P → ℝ)} {Good : (ℤ → ℂ) → Prop}

/-- OAI finite correlations conjugate the test. -/
def sampleWave (P : ℕ) (U : ℤ → ℂ) (i : Fin P) : ℂ := star (U i.val)

theorem finiteCorrelation_word (P : ℕ) (C : Obs) (X n : ℕ) (U : ℤ → ℂ) :
    finiteCorrelation (Ico 0 (P : ℤ)) (fun x => (C X (n + x.toNat) : ℂ)) U =
      waveSum (sampleWave P U) (word P C X n) / (P : ℂ) := by
  rw [finiteCorrelation, expect_eq_sum_div_card]
  have hcard : (Ico 0 (P : ℤ)).card = P := by simp [Int.card_Ico]
  rw [hcard]
  congr 1
  symm
  unfold waveSum
  refine sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i _ i' _ he
    exact Fin.ext (by omega)
  · intro x hx
    obtain ⟨hl, hh⟩ := mem_Ico.mp hx
    exact ⟨⟨x.toNat, by omega⟩, mem_univ _, by simpa only using Int.toNat_of_nonneg hl⟩
  · intro i _
    simp [word, sampleWave]

/-- Qualitative inverse statement at a single interval length. -/
def InverseOn (j P : ℕ) (δ κ : ℝ) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ f : ℤ → ℂ, (∀ x ∈ Ico 0 (P : ℤ), ‖f x‖ ≤ 1) →
    δ < finiteSupportGowersNorm j (Ico 0 (P : ℤ)) f →
      ∃ U, Good U ∧ κ ≤ ‖finiteCorrelation (Ico 0 (P : ℤ)) f U‖

/-- Quantifiers over the family come after the length threshold in the
marked estimate. -/
def MarkedTests (u : Cut) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
    ∀ (d : ℕ) (U : Fin (d + 1) → ℤ → ℂ), (∀ i, Good (U i)) →
      I u (2 * P) (waveMax (fun i => sampleWave P (U i)) (markMean P)
        (fun _ n => L n)) ≤ η * P ^ 2

/-- Select only witnesses at observed words. In particular, arbitrary
extra members of the dictionary need no boundedness assumption. -/
theorem select_inverse_waves (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (hbase : ∃ U, Good U) (hinv : InverseOn j P δ κ Good) :
    ∃ U : Fin (D.card + 1) → ℤ → ℂ, (∀ i, Good (U i)) ∧
      ∀ X n, δ < wordNorm j P C X n →
        κ * P ≤ waveMax (fun i => sampleWave P (U i)) (fun _ _ => 1) C X n := by
  classical
  obtain ⟨U₀, h₀⟩ := hbase
  have each (v : D) : ∃ U, Good U ∧
      (∀ X n, word P C X n = v.val → δ < wordNorm j P C X n →
        κ * P ≤ ‖waveSum (sampleWave P U) v.val‖) := by
    by_cases hv : ∃ X n, word P C X n = v.val ∧ δ < wordNorm j P C X n
    · obtain ⟨X, n, heq, hlarge⟩ := hv
      let f (x : ℤ) := (C X (n + x.toNat) : ℂ)
      have hf : ∀ x ∈ Ico 0 (P : ℤ), ‖f x‖ ≤ 1 := by
        intro x _
        rw [show f x = (C X (n + x.toNat) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
        exact hC _ _
      obtain ⟨U, hU, hu⟩ := hinv f hf hlarge
      refine ⟨U, hU, fun _ _ _ _ => ?_⟩
      unfold f at hu
      rw [finiteCorrelation_word, heq, norm_div, Complex.norm_natCast] at hu
      exact (le_div_iff₀ (Nat.cast_pos.mpr hP)).mp hu
    · exact ⟨U₀, h₀, fun X n heq hh => False.elim (hv ⟨X, n, heq, hh⟩)⟩
  choose U hU hu using each
  let V : Fin (D.card + 1) → ℤ → ℂ := Fin.cons U₀ fun i => U (D.equivFin.symm i)
  refine ⟨V, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h₀
    | succ i => exact hU _
  intro X n hw
  let v : D := ⟨word P C X n, hD X n⟩
  have h := norm_waveSum_le_waveMax (fun i => sampleWave P (V i))
    (fun _ _ => 1) C X n (D.equivFin v).succ
  simp only [V, Fin.cons_succ, Equiv.symm_apply_apply, one_mul] at h
  exact (hu v X n rfl hw).trans h

/-- Inverse and marked bounds at each fixed complexity suffice. The
test class and correlation strength are fixed before the marked
tolerance and the lower cutoff on P. -/
theorem waveDetection_of_inverse
    (hall : ∀ δ : ℝ, 0 < δ → ∃ (κ : ℝ) (Good : (ℤ → ℂ) → Prop),
      0 < κ ∧ (∃ U, Good U) ∧ (∀ U, Good U → ∀ x, ‖U x‖ ≤ 1) ∧
      (∀ᶠ P : ℕ in atTop, InverseOn j P δ κ Good) ∧ MarkedTests u Good) :
    WaveDetection u j := by
  intro δ hδ
  obtain ⟨κ, G, hκ, hbase, hb, hinv, hm⟩ := hall δ hδ
  refine ⟨κ, hκ, fun η hη => ?_⟩
  filter_upwards [eventually_gt_atTop 0, hinv, hm η hη] with P hP hI hM
  intro C D hC hD
  obtain ⟨U, hU, hlarge⟩ := select_inverse_waves hP hC hD hbase hI
  refine ⟨D.card, fun i => sampleWave P (U i), ?_, hM D.card U hU, hlarge⟩
  intro i m
  simpa only [sampleWave, norm_star] using hb _ (hU i) (m.val : ℤ)

end Chowla.Sieve
