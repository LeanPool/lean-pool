/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.InfinitePi
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.IidExtensionAux

/-!
# Filling a target lattice with fresh draws (Lemma 6.3, `probability:thin-tails`)

Source: Part V, Section 6.2 ("Put the original values at their images. … Fill every unassigned
target site with an independent draw
from the common law. The resulting target lattice is iid"). Generic probability. Let `Y` be an iid
field on `ℤ²` (independent, one
common law) on `(Ω, P)`, `A ⊆ ℤ²` and `e` injective on `A`. There is an extension `(Ω', P')` of the
probability space (a measurable
`π : Ω' → Ω` with `P'.map π = P`) carrying an iid field `Y'` on `ℤ²`, with `Y' (e k) = Y k ∘ π` for
`k ∈ A` and the same law as `Y` as
a random element of `ℤ² → ℝ≥0`. (The extension is needed in general: the sites of `Y` may all be
used, e.g. if the groups cover `ℤ²`.)
Proof: `Ω' = Ω × Ω`, `P' = P ⊗ P`, `π = fst`; `Y' t = Y k ∘ fst` if `t = e k`, `k ∈ A`, and `Y t ∘
snd` otherwise; the
coordinates are distinct coordinates of the independent family `(Y k ∘ fst, Y k ∘ snd)`; independent
coordinates with equal marginals
have the law of `Y`.
Used by `thin_square_comparison`, to transfer the collection assumption (a statement on the law of
an iid field) to `Y'`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- An iid field on `ℤ²` can be re-laid along an injection, filling the free sites with fresh
independent draws (Part V, Section 6.2).
-/
theorem iid_extension.{v} (A : Set (ℤ × ℤ)) (e : ℤ × ℤ → ℤ × ℤ) (he : Set.InjOn e A)
    (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℤ × ℤ → Ω → ℝ≥0) (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y P)
    (hid : ∀ k k', IdentDistrib (Y k) (Y k') P P) :
    ∃ (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (π : Ω' → Ω) (Y' : ℤ × ℤ → Ω' → ℝ≥0),
      Measurable π ∧ P'.map π = P ∧ (∀ t, Measurable (Y' t)) ∧ iIndepFun Y' P' ∧
      (∀ t t', IdentDistrib (Y' t) (Y' t') P' P') ∧
      (∀ k ∈ A, Y' (e k) = fun ω' => Y k (π ω')) ∧
      P'.map (fun ω' t => Y' t ω') = P.map (fun ω t => Y t ω) := by
  classical
  have hY' : ∀ t, Measurable (IidExtensionAux.sumFam Y (IidExtensionAux.reindex A e t)) :=
    fun t => IidExtensionAux.measurable_sumFam hY _
  have hind' : iIndepFun (fun t => IidExtensionAux.sumFam Y (IidExtensionAux.reindex A e t))
      (P.prod P) :=
    (IidExtensionAux.iIndepFun_sumFam hind).precomp (IidExtensionAux.reindex_injective he)
  have hmarg : ∀ t, (P.prod P).map (IidExtensionAux.sumFam Y (IidExtensionAux.reindex A e t)) =
      P.map (Y (0, 0)) := fun t => IidExtensionAux.map_sumFam hY (0, 0) (fun k => hid k _) _
  refine ⟨Ω × Ω, inferInstance, P.prod P, inferInstance, Prod.fst,
    fun t => IidExtensionAux.sumFam Y (IidExtensionAux.reindex A e t), measurable_fst, ?_, hY',
      hind',
    fun t t' => ⟨(hY' t).aemeasurable, (hY' t').aemeasurable, by rw [hmarg t, hmarg t']⟩, ?_, ?_⟩
  · rw [Measure.map_fst_prod]
    simp
  · intro k hk
    simp [IidExtensionAux.reindex_of_mem he hk]
  · rw [hind'.map_fun_eq_infinitePi_map hY', hind.map_fun_eq_infinitePi_map hY]
    congr 1
    funext t
    rw [hmarg t, (hid t (0, 0)).map_eq]

end AhlbergHoffman.Strict.Improvement
