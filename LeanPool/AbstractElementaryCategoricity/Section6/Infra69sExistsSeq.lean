/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
- result: Lemma 6.9 (uniform majority approximations), arbitrary working scheme
- step: long approximation sequences at any bounded query size
- excerpt: aec.tex 2701 "Let |v| ≤ σ and let τ ≥ ℵ_0 be bounded. At sufficiently closed levels
  there are approximation sequences for p = tp(v/A) at size τ, of every prescribed bounded infinite
  length κ."
- note: Section 6 is stated for a scheme C; the single-model form is
  `SingleModelData.exists_approximationSequence` / `infra_78_exists_seq_ge`. Used by
  `infra_610s_unique` and `infra_610s_tied_at`. The type is hosted at the level of A (aec.tex 2802
  "All objects and extensions in a displayed type are at one eligible level"). Interpretation, not
  a repair.
- proof: interpretation of the proof route: eventual.pdf p. 44 proves Lemma 6.9 by "the rich-order
  and padding constructions of Lemmas 5.5 and 5.4, present A on a padded dense order ... Lemma 6.5
  ... places p correctly at size τ" and copies of the clusters in κ disjoint convex regions; here
  instead Corollary 6.16 ("Approximate retractions") at the levels of the testing-closed tail
  (`infra_72_testing_tail`, which carries Corollary 6.16) that are limits of the tail (Convention
  5.3 refinement "{µ ∈ T: sup(T ∩ µ) = µ > 0}"), so that `σ⁺ < ν` for every bounded `σ`. The rows
  are images of `v` under a bounded subsequence of the approximate retractions
  (`General.retractionSequence`). Interpretation of the proof route, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 6.9 for a working scheme.** At the levels of an eligible subclass of `T5`, a bounded
type over a level-`ν` object, hosted at `ν`, has, for every `lam < ν`, an approximation sequence
at the size `τ = max lam ℵ₀` (so `lam ≤ τ < ν`) and length greater than `τ + ℵ₀`.

Interpretation (statement): aec.tex 2701 "approximation sequences for p = tp(v/A) at size τ" -- the
size is the prescribed one, `max lam ℵ₀` (an infinite size, "τ ≥ ℵ_0"); the exact size is needed by
Theorem 6.10's construction (eventual.pdf p. 45 "Use τ = c(σ) ... prescribe the majority answers on
every query of size at most τ"). -/
theorem infra_69s_exists_seq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν, ν ∈ T → ∀ (hν : ν ∈ W.eligible) {A : W.Object ν hν} (p : TupleOver K S W hν A),
        p.ν = ν → #p.idx < ν → ∀ lam, lam < ν →
        ∃ seq : ApproximationSequence p,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < ν ∧ seq.τ = max lam ℵ₀ := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨tail.T ∩ Lim tail.T, tail.subclass.lim, ?_⟩
  rintro ν ⟨hνT, hνL⟩ hν A ⟨ν', hν', H, i, hi, α, xs⟩ hp hα lam hlam
  dsimp at hp hα
  subst hp
  have hν0 : ℵ₀ < ν' := (tail.mem hνT).2.1
  let σ : Cardinal.{u} := max lam ℵ₀
  have hσ : ℵ₀ ≤ σ := le_max_right _ _
  have hσν : σ < ν' := max_lt hlam hν0
  -- `ν` is a limit of the tail: some tail member lies strictly between `σ` and `ν`.
  have hsucc : Order.succ σ < ν' := by
    by_contra hcon
    have hle : ν' ≤ Order.succ σ := not_lt.mp hcon
    have hub : sSup (tail.T ∩ Set.Iio ν') ≤ σ := by
      apply csSup_le'
      rintro t ⟨-, ht⟩
      exact Order.lt_succ_iff.mp ((Set.mem_Iio.mp ht).trans_le hle)
    exact absurd (hνL.1.symm.le.trans hub) (not_le.mpr hσν)
  obtain ⟨R⟩ := tail.retract hνT A H i hi
  obtain ⟨seq, hτ, hlen⟩ := General.retractionSequence hi xs R hσ hsucc hα
  refine ⟨seq, ?_, hlen, ?_, hτ⟩
  · rw [hτ]; exact le_max_left _ _
  · rw [hτ]; exact hσν

end
end AEC
