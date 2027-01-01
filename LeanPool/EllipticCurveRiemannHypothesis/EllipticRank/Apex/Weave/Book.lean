/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Weave.Chord
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Config.Basic

/-! # Books of tests -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

variable {P K α : Type} [NormedField P] [Field K]

namespace Sheet

section
variable {B : Type} (w : B → Word S P α)

open scoped Classical in
/-- The word obtained from a list of indices by adding the words `w i`, starting from the zero leaf.
-/
def series : List B → Word S P α
| [] => .leaf 0
| i::l => .add (w i) (series l)

open scoped Classical in
/-- The series of the words `w` over the list of elements of the finite set `s`. -/
def total (s : Finset B) := series w s.toList

open scoped Classical in
lemma total_all (H : (α → P) → Prop) (zero : H 0) (s : Finset B) :
    (total w s).All H ↔ ∀ i ∈ s, (w i).All H := by
  have all (l : List B) : (series w l).All H ↔ ∀ i ∈ l, (w i).All H := by
    induction l <;> simp [series,Word.All, *]
  simp [total,all]

open scoped Classical in
lemma read_total {A : Type*} [AddCommMonoid A] (r : Word S P α → A)
    (zero : r (.leaf 0) = 0)
    (add : ∀ x y, r (.add x y) = r x + r y)
    (s : Finset B) :
    r (total w s) = ∑ i ∈ s, r (w i) := by
  have e (l : List B) : r (series w l) = (l.map (r ∘ w)).sum := by
    induction l <;> simp [series, *]
  simp [total,e]
end

variable (L J) (f : I → α → P)

open scoped Classical in
/-- Dummy word containing all the leaves (and 0). -/
def readout := total (S := S) (fun i => .leaf (f i)) Finset.univ

open scoped Classical in
/-- The relation that the edge `j` joins the tags of `i` and `k`. -/
def edges (j : F.Entry) (i k : I) := J.edge j (L.tag i) (L.tag k)

open scoped Classical in
/-- Input at window U. -/
def old (i : I) : Word S P α := .cut C (L.U i) (L.win i).cell (.leaf (f i))

open scoped Classical in
/-- Quadratic readout (before output projection) on old inputs. -/
def song (j : F.Entry) : Word S P α :=
  total (fun p : I × I => .mul (old L f p.1) (old L f p.2))
    (pairs (edges J L j))

open scoped Classical in
/-- The test built from the window of `i` with the leaf `f i` and the degree `L.d`. -/
def full (i : I) : ATest S P α :=
  ⟨C,L.U i,L.win i,0,.leaf (f i),L.d,0⟩

open scoped Classical in
/-- The test with data `⟨C, J.Z j, J.out j, 0, song J L f j, J.h j.1, 0⟩` for the entry `j`. -/
def ask (j : F.Entry) : ATest S P α :=
  ⟨C,J.Z j,J.out j,0,song J L f j,J.h j.1,0⟩

open scoped Classical in
/-- Test the old inputs to threshold d. -/
def Full := Finset.univ.val.map (full L f)

open scoped Classical in
/-- Test quadratic readouts at output windows to thresholds h. -/
def Ask := Finset.univ.val.map (ask J L f)

open scoped Classical in
lemma readout_all (H : (α → P) → Prop) (zero : H 0) :
    (readout (S := S) f).All H ↔ ∀ i, H (f i) := by
  rw [readout,total_all _ H zero]
  simp [Word.All]

variable {f} {x : Config S K α}

variable (held : ∀ i, x.Holds (S.core 0) (f i))
include held

open scoped Classical in
lemma ask_held (j) : (ask J L f j).Held x :=
  (total_all _ _ (by intro _ _ _; rfl) _).mpr fun _ _ => ⟨held _,held _⟩

variable {ts : Multiset (ATest S P α)}

open scoped Classical in
omit [NormedField P] in
lemma full_valid (g : Valid x ts) : Valid x (ts + Full L f) := by
  refine ⟨g.config,fun t h => ?_⟩
  rcases Multiset.mem_add.mp h with m|m
  · exact g.held t m
  obtain ⟨i,-,rfl⟩ := Multiset.mem_map.mp m
  exact held i

open scoped Classical in
lemma ask_valid (g : Valid x ts) : Valid x (ts + Ask J L f) := by
  refine ⟨g.config,fun t h => ?_⟩
  rcases Multiset.mem_add.mp h with m|m
  · exact g.held t m
  obtain ⟨j,-,rfl⟩ := Multiset.mem_map.mp m
  exact ask_held J L held j

end Sheet
end OAI.NumberTheory.EllipticRank.Apex
