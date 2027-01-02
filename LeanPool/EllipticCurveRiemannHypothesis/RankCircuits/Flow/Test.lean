/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Tests and reads

Ports, reads and tests of a flow, and what a test determines.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

/-- The available probe types, with their value groups. -/
structure Ports where
  /-- The type of probe labels. -/
  Label : Type 1
  /-- The value type of each probe label, carrying an additive commutative group. -/
  Val : Label → Type
  [group (p) : AddCommGroup (Val p)]

attribute [instance] Ports.group

/-- The kind of a read: an exact read valued in a type `A`, or a probe from the label type of the
ports `P`. -/
inductive Band (P : Ports)
  | exact (A : Type)
  | probe (p : P.Label)

/-- The value type of a band: `A` for an exact read, or the probe value type for a probe. -/
@[reducible] def Band.Val {P} : Band P → Type
  | .exact A => A
  | .probe p => P.Val p

/-- A read of the outcomes `Ω`: a depth, a band and a function from `Ω` to the band's values. -/
structure Read (P : Ports) (Ω : Type) where
  /-- The real depth of the read. -/
  depth : ℝ
  /-- The band of the read. -/
  band : Band P
  /-- The function from outcomes in `Ω` to the values of the band. -/
  fn : Ω → band.Val

/-- Test requests combined by multiset sum. -/
def Test (P : Ports) (Ω : Type) := Multiset (Read P Ω)

variable {P : Ports} {Ω X Y : Type}

/-- The exact read at depth `d` of the function `f`. -/
@[inline] def Read.exact {A : Type} (d : ℝ) (f : Ω → A) : Read P Ω :=
  ⟨d, .exact A, f⟩

/-- The probe read at depth `d` with label `p` and function `f`. -/
@[inline] def Read.probe (d : ℝ) (p : P.Label) (f : Ω → P.Val p) : Read P Ω :=
  ⟨d, .probe p, f⟩

/-- The read `r` precomposed with `f`. -/
@[inline] def Read.pull (r : Read P Ω) (f : X → Ω) : Read P X :=
  ⟨r.depth, r.band, r.fn ∘ f⟩

/-- The read `r` with its depth replaced by `h` of its depth. -/
@[inline] def Read.retime (r : Read P Ω) (h : ℝ → ℝ) : Read P Ω :=
  ⟨h r.depth, r.band, r.fn⟩

namespace Test

instance : AddCommMonoid (Test P Ω) := inferInstanceAs (AddCommMonoid (Multiset _))
instance : Membership (Read P Ω) (Test P Ω) := inferInstanceAs (Membership _ (Multiset _))
instance : Singleton (Read P Ω) (Test P Ω) := inferInstanceAs (Singleton _ (Multiset _))

/-- The multiset of reads making up a test. -/
def reads (T : Test P Ω) : Multiset (Read P Ω) := T

/-- The test consisting of the single exact read at depth `d` of `f`. -/
@[inline] def exact {A : Type} (d : ℝ) (f : Ω → A) : Test P Ω := {Read.exact d f}

/-- The test consisting of the single probe read at depth `d` with label `p` and function `f`. -/
@[inline] def probe (d : ℝ) (p : P.Label) (f : Ω → P.Val p) : Test P Ω :=
  {Read.probe d p f}

/-- The test `T` with every read precomposed with `f`. -/
def pull (T : Test P Ω) (f : X → Ω) : Test P X := T.reads.map (·.pull f)
/-- The test `T` with every read depth replaced by `h` of it. -/
def retime (T : Test P Ω) (h : ℝ → ℝ) : Test P Ω := T.reads.map (·.retime h)
/-- The test `T` with every read depth increased by `t`. -/
def shift (T : Test P Ω) (t : ℝ) : Test P Ω := T.retime (· + t)

/-- Every read of `T` has depth at most `d`. -/
def Bounded (T : Test P Ω) (d : ℝ) : Prop := ∀ r ∈ T, r.depth ≤ d

/-! Recoverability

Each test T generates:
* exact information at depth d, i.e. a relation by agreement on all exact
reads at depth ≥ d;
* probes known at d, formed by combining given probes and exact information
at depth ≥ d, allowing subtraction in each probe value group.
-/

/-- Outcomes `a` and `b` agree for `T` at depth `d`: every exact read of `T` at depth at least `d`
takes equal values on them. -/
def Agree (T : Test P Ω) (d : ℝ) (a b : Ω) : Prop :=
  ∀ ⦃e⦄, d ≤ e → ∀ ⦃A⦄ ⦃f : Ω → A⦄, Read.exact e f ∈ T → f a = f b

/-- The test `T` determines `f` at depth `d`: outcomes agreeing at depth `d` have equal `f` values.
-/
def Determines (T : Test P Ω) (d : ℝ) (f : Ω → X) : Prop :=
  ∀ ⦃a b⦄, T.Agree d a b → f a = f b

/-- The reads recoverable from `T`: determined reads, probes at lower depth than a given probe, and
differences of recoverable probes. -/
inductive Can (T : Test P Ω) : Read P Ω → Prop
  | determined {r} : T.Determines r.depth r.fn → Can T r
  | givenProbe {d e p f} : d ≤ e → Read.probe e p f ∈ T → Can T (.probe d p f)
  | subProbe {d p f g} :
      Can T (.probe d p f) → Can T (.probe d p g) → Can T (.probe d p (f - g))

instance : LE (Test P Ω) := ⟨fun S T ↦ ∀ ⦃r⦄, r ∈ S → T.Can r⟩

/-- A convenient intrinsic notion of additivity of tests. -/
def Additive [AddCommGroup X] (T : Test P X) : Prop :=
  T.pull (fun p : X × X ↦ p.1 - p.2) ≤ T.pull Prod.fst + T.pull Prod.snd

end Test
end OAI.NumberTheory.RankCircuits.Flow
