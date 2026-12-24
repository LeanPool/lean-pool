/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Lengths.Uniform
public import LeanPool.OrdinaryChowla.Paper.Local
public import LeanPool.OrdinaryChowla.Direct.Degree
public import LeanPool.OrdinaryChowla.Direct.Operations
public import LeanPool.OrdinaryChowla.Direct.Waves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Subintervals and nilsequence correlations on growing windows

The supremum is taken separately at each starting point. The native
complexity bounds include a unit bound on the observable and no bound on
the coefficients of the polynomial orbit. -/

@[expose] public section
noncomputable section
open Filter Finset OAI.Erdos3
open scoped Topology ComplexConjugate

namespace Chowla
open Direct Levels Levels.Harmonic Wave Ladder

/-- Maximal normalized sum on subintervals of a given window, with
an upper bound on the filtration degree and the log-complexity. -/
def nilPeak (s : ℕ) (q : ℝ) (u H : ℕ) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ a b t : ℕ, u ≤ a ∧ a ≤ b ∧ b ≤ u + H ∧ t ≤ s ∧
    ∃ v : ℤ → ℂ, NativeWord t q v ∧
      r = ‖∑ n ∈ Ico a b, (L n : ℂ) * v n‖}) / H

/-- Uniform decay in mean of the largest niltest correlation as the interval length grows. -/
def NilLengths : Prop :=
  ∀ (s : ℕ) (q ε : ℝ), 0 < ε → ∃ K : ℕ, ∀ X H : ℕ, K ≤ H → H ≤ X →
    (∑ u ∈ Ico X (2 * X), nilPeak s q u H) / (X : ℝ) < ε

namespace Paper.Lengths

/-- Here we only need closure under changes of parameter. The class
of words can include every observable, with no discretization. -/
def full (d : ℕ) (q : ℝ) : Source where
  tests := {u | NativeWord d (max 4 q) u}
  zero := NativeWord.const d (le_max_left ..) (z := 0) (by simp)
  bound := by
    intro u hu n
    exact NativeWord.bound hu n
  affine := by
    intro v a p _ hv
    change NativeWord d (max 4 q) (fun n => v (a + p * n))
    simpa only [add_comm] using NativeWord.affine hv (p : ℤ) a

theorem nilPeak_nonneg (s : ℕ) (q : ℝ) (u H : ℕ) :
    0 ≤ nilPeak s q u H := by
  apply div_nonneg _ (Nat.cast_nonneg H)
  apply Real.sSup_nonneg
  rintro r (rfl | ⟨a, b, t, _, _, _, _, v, _, rfl⟩)
  · exact le_rfl
  · exact norm_nonneg _

theorem nilPeak_le (s : ℕ) (q : ℝ) {u : ℕ} (hu : 0 < u) (H : ℕ) :
    nilPeak s q u H ≤ peak (full (s + 1) (raisedNiltestBudget q)).system u H / H := by
  let A := full (s + 1) (raisedNiltestBudget q)
  refine div_le_div_of_nonneg_right (csSup_le ⟨0, Set.mem_insert ..⟩ ?_) (Nat.cast_nonneg H)
  rintro r (rfl | ⟨a, b, t, ha, hab, hb, ht, v, hv, rfl⟩)
  · exact peak_nonneg ..
  have h : (fun n => star (v n)) ∈ A.tests :=
    ((hv.raiseStep (show t ≤ s + 1 by omega)).mono (le_max_right ..)).conj
  have hsum := peak_envelope A.system u H _ (A.mem_system (Source.mem_piece h))
    (a - 1) (b - 1) (by omega) (by omega)
  rw [show Ioc (a - 1) (b - 1) = Ico a b by ext n; simp only [mem_Ioc, mem_Ico]; omega] at hsum
  simpa [Levels.corr, plain, Complex.star_def] using hsum

end Paper.Lengths

open Paper.Lengths in
theorem AllLengths.nil_of_cycle (ha : AllLengths)
    (hcycle : ∀ d : ℕ, ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u, NativeWord d p u → CyclicWitness d c p u) : NilLengths := by
  intro s q ε hε
  let A := full (s + 1) (raisedNiltestBudget q)
  obtain ⟨c, _, hdet⟩ := hcycle (s + 1)
  obtain ⟨C, _, hd⟩ := exists_source_direct (s + 1) (by omega) c
  let p := max (max 4 (raisedNiltestBudget q)) (-Real.log (ε / 4))
  let δ := Real.exp (-p)
  let τ := Real.exp (-((p + C) ^ C))
  have hp : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 4).trans
    ((le_max_left ..).trans (le_max_left ..))
  have hδ : 0 < δ := Real.exp_pos _
  have hτ : 0 < τ := Real.exp_pos _
  have hle : δ ≤ ε / 4 := (Real.exp_le_exp.mpr
    (neg_le.mp (le_max_right (max 4 (raisedNiltestBudget q)) (-Real.log (ε / 4))))).trans_eq
      (Real.exp_log (by positivity))
  have hd' := hd p hp A (fun v hv => hdet p hp v (NativeWord.mono hv (le_max_left ..)))
  obtain ⟨K, hK⟩ := ha (s + 1 + 1) (by omega) (δ * τ) (mul_pos hδ hτ)
  refine ⟨K + 1, ?_⟩
  intro X H hH hx
  have hpos : 0 < H := by omega
  have hX := hpos.trans_le hx
  have hmean := Paper.dyadic_peak (by omega : 0 < s + 1 + 1) hpos hX hδ hτ (hd' H hpos)
    (hK X H (by omega) hx)
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sum_le_sum fun u hu => nilPeak_le s q (hX.trans_le (mem_Ico.mp hu).1) H)
    (Nat.cast_nonneg X)) ?_
  rw [← sum_div, div_div, mul_comm (H : ℝ)]
  exact hmean.trans_lt (by linarith)

theorem NilLengths.tendsto (ha : NilLengths) (s : ℕ) (q : ℝ)
    (H : ℕ → ℕ) (hg : Tendsto H atTop atTop) (hle : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ => (∑ u ∈ Ico X (2 * X), nilPeak s q u (H X)) / (X : ℝ))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := ha s q ε hε
  filter_upwards [hg.eventually (eventually_ge_atTop K), hle] with X hX hle'
  have hp : 0 ≤ (∑ u ∈ Ico X (2 * X), nilPeak s q u (H X)) / (X : ℝ) :=
    div_nonneg (sum_nonneg fun u _ => Paper.Lengths.nilPeak_nonneg ..) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact hK X _ hX hle'

end Chowla
