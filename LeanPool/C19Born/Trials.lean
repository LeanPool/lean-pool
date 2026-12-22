/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Born.Dynamics

/-! # Counts under independent resets -/

@[expose] public section

noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

open Filter

/-- Explicit infinitely many different unit amplitudes. No law of sampling. -/
private def phase (n : ℕ) : ℂ :=
  (⟨n, 1⟩ : ℂ) / (⟨n, -1⟩ : ℂ)

private theorem phase_one (n : ℕ) : Complex.normSq (phase n) = 1 := by
  rw [phase, Complex.normSq_div]
  simp only [Complex.normSq_mk, mul_one, mul_neg, neg_neg, div_self_eq_one₀, ne_eq]
  positivity

private theorem phase_inj : Function.Injective phase := by
  intro n m e
  have den (k : ℕ) : (⟨k, -1⟩ : ℂ) ≠ 0 := by
    intro hz
    have := congrArg Complex.im hz
    norm_num at this
  have h := congrArg Complex.im ((div_eq_div_iff (den n) (den m)).mp e)
  simp only [Complex.mul_im, mul_neg_one, one_mul] at h
  have eq : (n : ℝ) = m := by linarith
  exact_mod_cast eq

/-- Even forbidding repeated phases cannot force equal counts. For any
fixed deterministic binary answer there is an injective stream of inputs
with identical answers. The stream is an adversarial counterexample. -/
theorem distinct_inputs (answer : ℂ → Bool) :
    ∃ z : ℕ → ℂ, Function.Injective z ∧ (∀ n, Complex.normSq (z n) = 1) ∧
      ∃ bit, ∀ n, answer (z n) = bit := by
  obtain ⟨bit, hi⟩ := Finite.exists_infinite_fiber (fun n => answer (phase n))
  let A := (fun n => answer (phase n)) ⁻¹' {bit}
  let : Infinite A := hi
  let f := Infinite.natEmbedding A
  refine ⟨fun n => phase (f n).val, ?_, fun n => phase_one _, bit, fun n => (f n).property⟩
  intro n m hm
  exact f.injective (Subtype.ext (phase_inj hm))

/-- Fraction of true records among the first n + 1 trials. -/
def rate (out : ℕ → Bool) (n : ℕ) : ℝ :=
  ((Finset.range (n + 1)).filter fun k => out k = true).card / ((n : ℝ) + 1)

theorem no_half {out : ℕ → Bool} {bit : Bool} (e : ∀ n, out n = bit) :
    ¬ Tendsto (rate out) atTop (nhds (1 / 2)) := by
  have he : rate out = fun _ => if bit then (1 : ℝ) else 0 := by
    funext n
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    cases bit <;> simp [rate, e, hp]
  rw [he]
  intro h
  have bad := tendsto_nhds_unique tendsto_const_nhds h
  cases bit <;> norm_num at bad

/-- The readout may see an entire free history and the detector may be
asymmetric. Only the preparation and readout protocols are held fixed.
This corollary of `Finite.exists_infinite_fiber` excludes a guarantee for every
sequence of independent resets. -/
theorem no_universal_half (h : ℝ) (p q : ℂ → Field)
    (read : (ℕ → Field) → Bool) :
    ∃ z : ℕ → ℂ, Function.Injective z ∧ (∀ n, Complex.normSq (z n) = 1) ∧
      (∀ n, FreelyEvolves h (run h (p (z n)) (q (z n)))) ∧
      ¬ Tendsto (rate fun n => read (run h (p (z n)) (q (z n)))) atTop (nhds (1 / 2)) := by
  obtain ⟨z, hi, hu, _, he⟩ := distinct_inputs (fun t => read (run h (p t) (q t)))
  exact ⟨z, hi, hu, fun n => free _ _ _, no_half he⟩

end C19Born
end
