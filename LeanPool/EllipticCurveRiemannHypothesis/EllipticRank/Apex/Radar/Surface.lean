/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Mist.Routing
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Weave.Chord
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Config.Basic

/-! # Inputs and outputs of a cabin -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

open scoped Classical in
/-- The prime `2`. -/
abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

open scoped Classical in
/-- Input bits and exterior bits. -/
structure Cabin (C : B.Coast) (α : Type) where
  /-- The input bits in `ZMod 2` for each wire of `A` and element of `α`. -/
  wire : A.Wire → α → ZMod 2
  /-- The exterior bits in `ZMod 2` for each entry, sea sector and element of `α`. -/
  echo : (j : B.F.Entry) → (k : C.sea j) → α → ZMod 2

namespace Cabin

variable (P : Cabin C α)

open scoped Classical in
/-- Literal raw-minus-exterior. -/
def air [Fintype A.Wire] (j : B.F.Entry) :=
  chord (B.joins j) P.wire - ∑ k, P.echo j k

variable {β : Type}

open scoped Classical in
/-- The cabin on `β` obtained from `P` by precomposing every wire and echo with `f`. -/
def comp (f : β → α) : Cabin C β where
  wire i := P.wire i ∘ f
  echo j k := P.echo j k ∘ f

open scoped Classical in
lemma air_comp [Fintype A.Wire] (f : β → α) (j) :
    (P.comp f).air j = P.air j ∘ f := by
  ext
  simp [air,chord,comp]

variable (K) [Fintype A.Wire]

open scoped Classical in
/-- The input configuration `∑ i, Config.record (S.core (B.depth i)) (P.wire i)`. -/
def In : Config S K α := ∑ i, Config.record (S.core (B.depth i)) (P.wire i)
open scoped Classical in
/-- The output configuration `∑ j, Config.record (S.core beat) (P.air j)`. -/
def Out : Config S K α := ∑ j, Config.record (S.core beat) (P.air j)

open scoped Classical in
@[simp] lemma good_In : (P.In K).Good := by simp [In]
open scoped Classical in
@[simp] lemma good_Out : (P.Out K).Good := by simp [Out]

variable (f : β → α)
open scoped Classical in
@[simp] lemma pull_In : Config.pull f (P.In K) = (P.comp f).In K := by
  simp [In,comp]
open scoped Classical in
@[simp] lemma pull_Out : Config.pull f (P.Out K) = (P.comp f).Out K := by
  simp [Out,air_comp]

end Cabin

namespace Coast
variable (C)

open scoped Classical in
/-- The sum type of ports: the wires of `A` together with the dependent pairs of entries and
elements of `C.sea j`. -/
abbrev Port := A.Wire ⊕ ((j : B.F.Entry) × (C.sea j : Type))

open scoped Classical in
/-- The sector of a port: `A.color i` for a wire `i` and `q.2` for an echo port `q`. -/
def color : C.Port → Sector ι
  | .inl i => A.color i
  | .inr q => q.2

end Coast

namespace Cabin
variable (P : Cabin C α)

open scoped Classical in
/-- The signal at a port: `P.wire i` for a wire `i` and `P.echo q.1 q.2` for an echo port `q`. -/
def send : C.Port → α → ZMod 2
  | .inl i => P.wire i
  | .inr q => P.echo q.1 q.2

open scoped Classical in
lemma send_comp {β : Type} (f : β → α) (q) : (P.comp f).send q = P.send q ∘ f := by
  cases q <;> rfl

open scoped Classical in
/-- Taps at zero and along faces to ensure halo confinement. -/
structure Shield (d : ℝ) (c : Config S K α) : Prop where
  held q : c.Holds (S.core 0) (P.send q)
  dry (q) : ∀ f ∈ (C.color q).faces,
    c.Holds (here a (dab (C.color q) d f)) (P.send q)

open scoped Classical in
/-- Extra taps to get approximate propagation via Hoist. -/
def Back (t : A.Wire → ℝ) (c : Config S K α) :=
  ∀ i, c.Holds (S.core (-(t i))) (P.wire i)

variable {P} {d : ℝ} {t : A.Wire → ℝ} {c x : Config S K α}

open scoped Classical in
lemma Shield.add (h : P.Shield d c) : P.Shield d (c+x) :=
  ⟨fun q => (h.held q).add,fun q f m => (h.dry q f m).add⟩

open scoped Classical in
lemma Back.add (h : P.Back t c) : P.Back t (c+x) :=
  fun i => (h i).add

open scoped Classical in
lemma Shield.air [Fintype A.Wire] (h : P.Shield d c) (j) :
    c.Holds (S.core 0) (P.air j) := by
  intro a b e
  have ew (i) : P.wire i a = P.wire i b := h.held (.inl i) e
  have ee (k) : P.echo j k a = P.echo j k b := h.held (.inr ⟨j,k⟩) e
  simp [Cabin.air,chord,ew,ee]

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
