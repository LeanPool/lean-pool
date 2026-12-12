/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavin
public import TauCeti.Probability.McDiarmid.Basic

/-!
# McDiarmid's inequality for finite product weights

McDiarmid's bounded-differences inequality, in the language of the finite product weights of
`ProbabilityTheory.DiscreteMalliavin`: if changing the `a`-th coordinate changes `F` by at most
`d_a`, then `P(F - E F ≥ r) ≤ exp (-2 r² / ∑ a, d_a²)`. It is Tau Ceti's
`TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences`, applied to the product of the
laws `∑ y, p a y δ_y`; this file only transports it to `weight` and `expect`.

## Main results

* `ProbabilityTheory.DiscreteMalliavin.sum_weight_le_exp_of_bounded_differences`.

## References

* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics, London Math.
  Soc. Lecture Note Ser. 141 (1989), 148–188, doi:10.1017/CBO9781107359949.008.
-/

@[expose] public section

open Finset hiding expect

namespace ProbabilityTheory.DiscreteMalliavin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  {p : ∀ i, Ω i → ℝ}

/-- **McDiarmid's inequality** for finite product weights: if `|F(x^{a ← y}) - F(x)| ≤ d_a` for
all `a, x, y`, then `P(F - E F ≥ r) ≤ exp (-2 r² / ∑ a, d_a²)` for `r > 0`. -/
theorem sum_weight_le_exp_of_bounded_differences (hp : IsProbWeights p)
    {F : (∀ i, Ω i) → ℝ} {d : ι → ℝ} (hF : ∀ a x y, |F (Function.update x a y) - F x| ≤ d a)
    {r : ℝ} (hr : 0 < r) :
    ∑ x with r ≤ F x - expect p F, weight p x ≤ Real.exp (-2 * r ^ 2 / ∑ a, d a ^ 2) := by
  open MeasureTheory in
  let _ : ∀ i, MeasurableSpace (Ω i) := fun _ => ⊤
  have _ : ∀ i, DiscreteMeasurableSpace (Ω i) := fun _ => ⟨fun _ => trivial⟩
  let ν : ∀ i, Measure (Ω i) := fun i => ∑ y, ENNReal.ofReal (p i y) • Measure.dirac y
  have hν (i : ι) (y : Ω i) : ν i {y} = ENNReal.ofReal (p i y) := by
    classical
    simp [ν, Set.indicator_apply]
  have _ (i : ι) : IsProbabilityMeasure (ν i) :=
    ⟨by simp [ν, ← ENNReal.ofReal_sum_of_nonneg fun y _ => hp.nonneg i y, hp.sum_eq_one]⟩
  have _ (i : ι) : Nonempty (Ω i) := nonempty_of_isProbabilityMeasure (ν i)
  have hd (a : ι) : 0 ≤ d a := by
    let x : ∀ i, Ω i := Classical.arbitrary _
    simpa using hF a x (x a)
  have hP (x : ∀ i, Ω i) : (Measure.pi ν).real {x} = weight p x := by
    simp [measureReal_def, Measure.pi_singleton, hν, weight, hp.nonneg]
  have htail := (TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences ν F
    Measurable.of_discrete d fun i x x' hxx' => by
      simpa [Function.update_eq_iff.2 ⟨rfl, fun j hj => (hxx' j hj).symm⟩] using hF i x' (x i)
    ).measure_ge_le hr.le
  have hint : ∫ x, F x ∂Measure.pi ν = expect p F := by
    simp [integral_fintype .of_finite, hP, expect]
  rw [hint, show {x | r ≤ F x - expect p F} =
      ((univ.filter fun x => r ≤ F x - expect p F : Finset (∀ i, Ω i)) : Set (∀ i, Ω i)) by
    simp, ← sum_measureReal_singleton] at htail
  simp only [hP, TauCeti.Probability.coe_sum_toNNReal_sq_div_four hd] at htail
  refine htail.trans_eq (congrArg Real.exp ?_)
  simp only [div_pow, ← sum_div]
  rcases eq_or_ne (∑ a, d a ^ 2) 0 with h | h
  · simp [h]
  · field_simp

end ProbabilityTheory.DiscreteMalliavin
