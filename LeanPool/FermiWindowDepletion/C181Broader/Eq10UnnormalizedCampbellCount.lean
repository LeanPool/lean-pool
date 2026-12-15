/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! From ordered point tuples of one actual observed finite configuration to its
cardinality push-forward. The inputs use unnormalized, distinct point tuples
and the correlation determinant; they mention neither the count law, its
binomial moments, nor a spectral determinant or roof. -/
public section
noncomputable section
open MeasureTheory C182Fredholm

namespace C181Broader
namespace CampbellWindow

/-- Count ordered tuples with distinct physical points via *embeddings* into
the observed configuration, not assignments sampled with replacement. -/
def orderedTest {X : Type*} (S : Finset X) {n : ℕ} (g : (Fin n → X) → ℝ) : ℝ := by
  classical
  exact ∑ e : Fin n ↪ S, g (fun i => (e i).val)

/-- Counting ordered distinct observations includes a factor n!, including
at n=0 and n above the observation count. -/
theorem orderedTest_one {X : Type*} (S : Finset X) (n : ℕ) :
    orderedTest S (n := n) (fun _ => 1) = (n.factorial : ℝ) * (S.card.choose n : ℝ) := by
  classical
  simp only [orderedTest, Finset.sum_const, Finset.card_univ, nsmul_one,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- A window's defining unnormalized determinantal correlation identity on
bounded measurable test functions. Tests are evaluated on actual distinct
observations, and the reference measure is the physical window measure. -/
def IsOrderedDeterminantal {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (S : Ω → Finset X) (ν : Measure X) (K : X → X → ℂ) : Prop :=
  ∀ n : ℕ, ∀ g : (Fin n → X) → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
    Integrable (fun ω => orderedTest (S ω) g) P ∧
    (∫ ω, orderedTest (S ω) g ∂P) =
      ∫ p : Fin n → X, g p * (corr K p).re ∂Measure.pi (fun _ => ν)

/-- The resulting *actual* count admits the normalized fields used by the
coherent Fermi kernel analysis. The only probabilistic model assumption is
the ordered test-function correlation identity for the observed process. -/
theorem pushforward_choose {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (S : Ω → Finset X) (ν : Measure X) (K : X → X → ℂ)
    (hN : AEMeasurable (fun ω => (S ω).card) P)
    (h : IsOrderedDeterminantal P S ν K) (n : ℕ) :
    let ρ := Measure.map (fun ω => (S ω).card) P
    Integrable (fun k : ℕ => (k.choose n : ℝ)) ρ ∧
      (∫ k : ℕ, (k.choose n : ℝ) ∂ρ) = coefficient ν K n := by
  classical
  dsimp only
  let N := fun ω => (S ω).card
  let g := fun k : ℕ => (k.choose n : ℝ)
  have hg : AEStronglyMeasurable g (Measure.map N P) := (measurable_of_countable
    g).aestronglyMeasurable
  obtain ⟨hi, he⟩ := h n (fun _ => 1) measurable_const (fun _ => by norm_num)
  let f := fun ω => orderedTest (S ω) (n := n) (fun _ => 1)
  have fac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have scale (ω : Ω) : f ω / n.factorial = g (N ω) := by
    dsimp only [f, g, N]
    rw [orderedTest_one, mul_div_cancel_left₀ _ fac]
  have hi' : Integrable (fun ω => g (N ω)) P :=
    (hi.div_const (n.factorial : ℝ)).congr (Filter.Eventually.of_forall scale)
  constructor
  · exact (integrable_map_measure hg hN).mpr hi'
  · change (∫ k, g k ∂Measure.map N P) = _
    rw [integral_map hN hg]
    calc
      (∫ ω, g (N ω) ∂P) = ∫ ω, f ω / n.factorial ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω => (scale ω).symm)
      _ = (∫ ω, f ω ∂P) / n.factorial := integral_div _ _
      _ = coefficient ν K n := by
        dsimp only [f]
        rw [he]
        simp only [one_mul, coefficient]

end CampbellWindow
end C181Broader
