/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.PresentationClause
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Lemma 6.1 for a working scheme: profiles of term lists over a parameter support

Vocabulary for `general_lemma_6_1_scheme` (aec.tex 2578, Lemma 6.1 "at every sufficiently closed
level greater than χ, there are at most χ diagrams of σ-tuples over a fixed parameter tuple of
length at most χ"). The count goes through the scheme's presentation (Definition 5.2(2) "Every
object at a level is isomorphic to a well-ordered presentation"; 5.2(3) "On term lists diagrams are
natural: they depend only on labels and the order and equality pattern of all positions used").
As at aec.tex 3642: "A profile records the labels of v, its ordered supports, and their
comparisons with the chosen representations of the projected parameters under consideration.
There are at most χ profiles over at most χ parameters."

* `orbPosCode P x`: the least element of `P` at or above `x` (if any) and whether `x ∈ P`; in a
  well-order this is the comparison of `x` with all of `P`.
* `orbPosN t a`: the `a`-th position of a term (a fixed default past its arity).
* `orbTermProfile P tm`: labels, position codes over `P`, and mutual order of the positions.
* `orbTermSupport tc`: the positions used by a term list.
* `orbTermList Pd hμ I hI tm`: the occurrences of the presentation named by a term list.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The comparison of a position with a set `P` of positions in a well-order: the least element
of `P` at or above it, and whether it lies in `P`. -/
noncomputable def orbPosCode {I : Type u} [LinearOrder I] [WellFoundedLT I] (P : Set I) (x : I) :
    Option P × Bool := by
  classical
  exact (if h : {p | p ∈ P ∧ x ≤ p}.Nonempty then
      some ⟨WellFounded.min wellFounded_lt _ h, (WellFounded.min_mem wellFounded_lt _ h).1⟩
    else none, decide (x ∈ P))

/-- The `a`-th position of a term, or a fixed default past its arity. -/
noncomputable def orbPosN {F : TermTemplate K S} (fs : F.FiniteSupport) {I : Type u} [LinearOrder I]
    [Nonempty I] (t : Σ v, SupportTerm (fs.Lab v) (fs.arity v) I) (a : ℕ) : I := by
  classical
  exact if h : a < fs.arity t.1 t.2.label then t.2.pos ⟨a, h⟩ else Classical.arbitrary I

/-- Profiles of `ι`-lists of terms over a set `P` of positions: labels, position codes, and the
mutual order of positions. -/
abbrev OrbProfile {F : TermTemplate K S} (fs : F.FiniteSupport) (ι : Type u) {I : Type u}
    (P : Set I) : Type u :=
  (ι → Σ v, fs.Lab v) × (ι × ℕ → Option P × Bool) × (ι × ℕ → ι × ℕ → Bool)

/-- The profile of a term list over `P`. -/
noncomputable def orbTermProfile {F : TermTemplate K S} (fs : F.FiniteSupport) {ι I : Type u}
    [LinearOrder I] [WellFoundedLT I] [Nonempty I] (P : Set I)
    (tm : ι → Σ v, SupportTerm (fs.Lab v) (fs.arity v) I) : OrbProfile fs ι P := by
  classical
  exact (fun i => ⟨(tm i).1, (tm i).2.label⟩, fun q => orbPosCode P (orbPosN fs (tm q.1) q.2),
    fun q r => decide (orbPosN fs (tm q.1) q.2 < orbPosN fs (tm r.1) r.2))

/-- The positions used by a term list. -/
def orbTermSupport {F : TermTemplate K S} {fs : F.FiniteSupport} {ρ I : Type u} [LinearOrder I]
    (tc : ρ → Σ v, SupportTerm (fs.Lab v) (fs.arity v) I) : Set I :=
  {x | ∃ k a, (tc k).2.pos a = x}

/-- The positions used by a term list, indexed. -/
def orbTermPositions {F : TermTemplate K S} {fs : F.FiniteSupport} {ι I : Type u} [LinearOrder I]
    (tx : ι → Σ v, SupportTerm (fs.Lab v) (fs.arity v) I) : Set I :=
  {x | ∃ i a, (tx i).2.pos a = x}

/-- The occurrences of a presentation named by a term list. -/
def orbTermList {W : WorkingScheme K S} (Pd : TermPresentationData W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I = μ) {α : Type u} (tm : α → Σ v, SupportTerm (Pd.fs.Lab v) (Pd.fs.arity v) I) :
    α → Occurrence K S (W.asSystem hμ (Pd.pres hμ I hI)) :=
  fun i => ⟨(tm i).1, Pd.e hμ I hI (tm i).1 (Pd.fs.realize (tm i).1 (tm i).2)⟩

end
end AEC
