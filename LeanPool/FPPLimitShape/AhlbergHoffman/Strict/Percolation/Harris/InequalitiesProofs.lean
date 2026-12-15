/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justin Leder, Scott Armstrong, Ahmed Bou-Rabee
-/

/-
Adapted from
https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation
file percolation/Percolation/Literature/InequalitiesProofs.lean, used under the Apache License 2.0.
Ported to Lean modules and namespace `AhlbergHoffman.Strict.Percolation`.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.HarrisInequality
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.HarrisLocal
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.Inequalities

/-!
# Proofs of correlation inequalities for Bernoulli bond percolation

Proofs of the statements of `AhlbergHoffman.Strict.Percolation.Harris.Inequalities`.

* `harris_fkg_holds : harrisFkg` — the Harris–FKG inequality `P_p(A) P_p(B) ≤ P_p(A ∩ B)` for
  increasing measurable events under Bernoulli bond percolation `bondPercolation G p =
  setBer(G.edgeSet, p)` on an arbitrary simple graph (Grimmett, *Percolation* (1999), Thm. (2.4)(b);
  Harris (1960), Lemma 4.1). It is the general product-space Harris inequality
  `AhlbergHoffman.Strict.Percolation.infinitePi_harris` (file `HarrisInequality.lean`, following
Grimmett's proof)
  transported along the measurable order-embedding `q ↦ {e | q e} : (Sym2 V → Prop) → Set (Sym2 V)`
  through which Mathlib defines `ProbabilityTheory.setBernoulli`
(`ProbabilityTheory.setBernoulli_apply'`).
* `harris_fkg_lower` — the same inequality for decreasing (`IsLowerSet`) events, by passing to
  complements (Grimmett (1999), remark after Thm. (2.4)).
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Percolation

open MeasureTheory LatticeModels ProbabilityTheory unitInterval
open scoped LatticeModels

variable {V : Type*}

/-- **Harris–FKG inequality for events** (Harris, *Proc. Camb. Phil.
Soc.* 56 (1960), Lemma 4.1; Grimmett, *Percolation* (2nd ed., 1999), Thm. (2.4)(b), pp. 34–36).
Under Bernoulli bond percolation `P_p` on any simple graph `G` (any vertex type `V`), increasing
measurable events are positively correlated: `P_p(A) P_p(B) ≤ P_p(A ∩ B)`. Proof: `setBer(E, p)` is
the image of the product measure `⨂_e (p δ_{e ∈ E} + (1 - p) δ_False)` on `Sym2 V → Prop` under the
monotone measurable map `q ↦ {e | q e}`, so this is `infinitePi_harris` applied to the preimages.
[cite: GrimmettPercolation1999, Thm. 2.4] [cite: HarrisPCPS1960, Lemma 4.1] -/
theorem harris_fkg_holds : harrisFkg (V := V) := by
  intro G p A B hA hB hAm hBm
  let : LinearOrder Prop := Prop.linearOrder
  have hφ : Monotone (fun q : Sym2 V → Prop => {i | q i}) := fun q q' h i hi => h i hi
  have hφm : Measurable (fun q : Sym2 V → Prop => {i | q i}) := MeasurableEquiv.setOfPred.measurable
  have key : ∀ S : Set (BondConfig V), (bondPercolation G p).real S =
      (Measure.infinitePi fun i : Sym2 V =>
        toNNReal p • Measure.dirac (i ∈ G.edgeSet) + toNNReal (σ p) • Measure.dirac False).real
        ((fun q : Sym2 V → Prop => {i | q i}) ⁻¹' S) := fun S => by
    simp only [measureReal_def, bondPercolation, setBernoulli_apply', bernoulliMeasure_def]
  rw [key, key, key, Set.preimage_inter]
  exact infinitePi_harris _ (hA.preimage hφ) (hB.preimage hφ) (hφm hAm) (hφm hBm)

/-- **Harris–FKG for decreasing events** (Grimmett, *Percolation* (2nd ed., 1999), Thm. (2.4) and
the remark following it, p. 34: the inequality for decreasing events follows from the increasing
case since complements of decreasing events are increasing). Under Bernoulli bond percolation
`P_p` on any simple graph, decreasing measurable events are positively correlated:
`P_p(A) P_p(B) ≤ P_p(A ∩ B)`. Proof: apply `harris_fkg_holds` to `Aᶜ, Bᶜ` and use
`P(Aᶜ ∩ Bᶜ) = 1 - P(A) - P(B) + P(A ∩ B)`. [cite: GrimmettPercolation1999, Thm. 2.4] -/
theorem harris_fkg_lower (G : SimpleGraph V) (p : unitInterval) {A B : Set (BondConfig V)}
    (hA : IsLowerSet A) (hB : IsLowerSet B) (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    (bondPercolation G p).real A * (bondPercolation G p).real B ≤
      (bondPercolation G p).real (A ∩ B) := by
  have h := harris_fkg_holds G p hA.compl hB.compl hAm.compl hBm.compl
  rw [← Set.compl_union, probReal_compl_eq_one_sub hAm, probReal_compl_eq_one_sub hBm,
    probReal_compl_eq_one_sub (hAm.union hBm)] at h
  have hu := measureReal_union_add_inter hBm (μ := bondPercolation G p) (s := A)
  nlinarith [hu, h]

end AhlbergHoffman.Strict.Percolation
