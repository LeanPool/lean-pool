/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.Moving
public import LeanPool.OrdinaryChowla.Law.Jensen
public import LeanPool.OrdinaryChowla.Law.Band
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From aligned harmonic tests to ordinary maximal means -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law

theorem prefix_of_upper_half (g : ℕ → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, 2 * X ≤ M → M ≤ 2 * X + 1 →
      (∑ x ∈ Ico X M, g x) ≤ K * X) :
    ∃ B : ℝ, ∀ M : ℕ, (∑ x ∈ range M, g x) ≤ B + K * M := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨∑ i ∈ range (2 * N), |g i|, fun M => ?_⟩
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hm : M ≤ 2 * N
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact (sum_le_sum fun i _ => le_abs_self _).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun _ _ _ => abs_nonneg _))
    let X := M / 2
    have h1 := ih X (by unfold X; omega)
    have h2 := hN X (by unfold X; omega) M (by unfold X; omega) (by unfold X; omega)
    have h3 : 2 * (X : ℝ) ≤ M := by exact_mod_cast (show 2 * X ≤ M by unfold X; omega)
    rw [← sum_range_add_sum_Ico g (show X ≤ M by unfold X; omega)]
    linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 hk]

theorem I_of_upper_half (u : Cut) (b : ℕ) (G : ℕ → ℝ) (hG : Bdd (fun _ n => G n))
    {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, 2 * X ≤ M → M ≤ 2 * X + 1 →
      (∑ x ∈ Ico X M, G (x + 1)) ≤ K * X) :
    Law.I u b (fun _ n => G n) ≤ K * b := by
  obtain ⟨B, hB⟩ := prefix_of_upper_half (fun x => G (x + 1)) hk h
  have hlim := ((tendsto_const_div_atTop_nhds_zero_nat B).mono_left u.large).add_const (K * b)
  rw [zero_add] at hlim
  refine le_of_tendsto_of_tendsto (tendsto_I u b hG) hlim ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hx
  simp only [raw]
  refine (div_le_div_of_nonneg_right (hB (b * X)) (Nat.cast_nonneg X)).trans ?_
  push_cast
  have : 0 < (X : ℝ) := by exact_mod_cast hx
  field_simp
  exact le_of_eq (by ring)

/-- The arithmetic weight used at the detection scale. -/
def weighted (P : ℕ) : Word := fun n => ↑(markMean P 0 n * L n)

/-- Maximum weighted Liouville correlation with the given family of prefix tests. -/
def scores {D : Type*} [Fintype D] [Nonempty D] (P : ℕ)
    (U : D → ℤ → ℂ) : ℕ → ℝ :=
  waveMax (fun d i => conj (U d (i : Fin P).val)) (markMean P) (fun _ n => L n) 0

variable {D : Type*} [Fintype D] [Nonempty D] {A : Source} {P : ℕ} {U : D → ℤ → ℂ}

theorem scores_realized (hU : ∀ d, U d ∈ A.tests) (x : ℕ) (P : ℕ) :
    ∃ w : Word, plant x P w ∈ A.system.atoms ∧
      ∑ i : Fin P, weighted P (x + i.val + 1) * conj (w i.val) = (scores P U (x + 1) : ℂ) := by
  let W : D → Fin P → ℂ := fun d i => conj (U d i.val)
  let a : Fin P → ℝ := waveWord (markMean P) (fun _ n => L n) 0 (x + 1)
  let d := waveIndex W a
  let z := waveSum (W d) a
  refine ⟨_, A.plant (hU d) (c := conj (alignPhase z)) (by simp) x P, ?_⟩
  change _ = (‖z‖:ℂ)
  rw [← alignPhase_mul z]
  conv_rhs => arg 2; unfold z waveSum
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  dsimp only [weighted, W, a, waveWord]
  rw [show x + i.val + 1 = x + 1 + i.val by omega, map_mul, starRingEnd_self_apply]
  ring

theorem scores_bdd (U : D → ℤ → ℂ) (P : ℕ) :
    Bdd fun _ n => scores P U n := by
  exact Bdd.waveMax (reads_markMean P).bdd unit_L.bdd (fun d (i : Fin P) => conj (U d i.val))

theorem scores_bound (hU : ∀ d, U d ∈ A.tests) (hP : 0 < P)
    (u : Cut) (b : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (hb : ∀ᶠ Z in atTop, best A.system (weighted P) Z P 1 ≤ ε) :
    Law.I u b (fun _ n => scores P U n) ≤ 6 * ε * P * b := by
  refine I_of_upper_half _ _ _ (scores_bdd U P) (by positivity) ?_
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 hb
  choose w hw hval using (fun x => scores_realized hU x P)
  filter_upwards [eventually_ge_atTop P, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop Z)] with X hX hX'
  intro M h1 h2
  have hs : ∀ x ∈ Ico X M, X ≤ x ∧ x < 2 * X + 1 := by
    intro x hx
    exact ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.trans_le h2⟩
  have h := moving_to_best (Ico X M) hX hP hs w (fun x _ => hw x) (weighted P)
  simp only [hval, ← Complex.ofReal_sum, Complex.ofReal_re] at h
  have hp : 0 ≤ (X : ℝ) := by positivity
  refine h.trans ((mul_le_mul_of_nonneg_left
    (hZ _ (by linarith : Z ≤ 3 * (X : ℝ) / 2)) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

/-- Vanishing uniformly over lengths tending to infinity, after the time limit. -/
def MarkedDecay (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℕ in atTop,
    ∀ᶠ Z : ℝ in atTop, best A.system (weighted P) Z P 1 ≤ ε

theorem MarkedDecay.maximal (h : MarkedDecay A) (u : Cut) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ P : ℕ in atTop,
    ∀ (d : ℕ) (U : Fin (d + 1) → ℤ → ℂ), (∀ i, U i ∈ A.tests) →
      Law.I u (2 * P) (fun _ n => scores P U n) ≤ η * P ^ 2 := by
  filter_upwards [h (η / 12) (by positivity), eventually_gt_atTop 0] with P hp hP
  intro d V hV
  refine (scores_bound hV hP u (2 * P) (by positivity) hp).trans ?_
  push_cast
  exact le_of_eq (by ring)

end Chowla.Wave
