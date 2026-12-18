/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110
public import LeanPool.AbstractElementaryCategoricity.Section11.GLSchemeBase
public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section6.ApproximationSequence
public import LeanPool.AbstractElementaryCategoricity.Section5.PackageClauses

/-!
# Claim 11.10 at a positive number of axes — counting in the scheme `G_L`

aec.tex 4482 "Refine the levels using Proposition 11.7. All the one-dimensional calculus and
dominated-hull results are then available for G_L"; 4502 "Thus the 2^ε images of f lie in
different orbits over the fixed set of at most χ reserved coordinates. The parameter-orbit bound
of Lemma 6.1, applied to the working scheme, is χ at these arities, a contradiction."

**Interpretation, not a repair (Dec 8).** The orbits are the diagrams of the working scheme
`G_L` (Proposition 11.7, `GLSchemeBase`) over the reserved parameters: two images of `f` are in
one orbit when the lists `f_W ⌢ c` have equal `D`-diagrams in `U`. At one level this is the
orbit relation of structural isomorphisms (`WorkingScheme.diagram_iso`), and it is an
equivalence (`diagram_symm`, `diagram_trans`). The former relation used piece-preserving
automorphisms of one pointed system, which Lemma 6.1 does not count.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- Images of `f` (indexed by `ι`) in one object `U` of the scheme at level `μ`, over a reserved
parameter list of length at most `χ` (aec.tex 4498 "For each level η < ε reserve in U a finite
tuple c_η of coordinates ... Their total number is at most χ"). -/
structure OrbitFamily (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (sc : TreeScale μ) (ι : Type u) where
  /-- The common scheme object hosting the branch tuples and shared parameters. -/
  U : W.Object μ hμ
  /-- The type indexing the shared parameters. -/
  ρ : Type u
  /-- The occurrences shared by every branch comparison. -/
  param : ρ → Occurrence K S (W.asSystem hμ U)
  paramCard : #ρ ≤ sc.χ
  /-- The index type of the family of distinct branch orbits. -/
  Branch : Type u
  /-- The occurrences realizing the tuple for a chosen branch. -/
  image : Branch → ι → Occurrence K S (W.asSystem hμ U)

/-- A separated family larger than the diagram cover is impossible. Symmetry and transitivity of
`D`-diagrams turn the cover into an injection from the branches into a set of size at most `χ`. -/
theorem orbitFamily_overflow {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {sc : TreeScale μ} {ι : Type u} (F : OrbitFamily W hμ sc ι)
    (hcard : #F.Branch = (2 : Cardinal.{u}) ^ sc.ε)
    (hsep : ∀ b1 b2, b1 ≠ b2 →
      ¬ W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim (F.image b1) F.param)
        (Sum.elim (F.image b2) F.param))
    (hcov : ∃ reps : Set (ι → Occurrence K S (W.asSystem hμ F.U)), #reps ≤ sc.χ ∧
      ∀ xs, ∃ ys ∈ reps, W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim xs F.param)
        (Sum.elim ys F.param)) : False := by
  classical
  obtain ⟨reps, hreps, hcover⟩ := hcov
  let φ : F.Branch → reps := fun b =>
    ⟨Classical.choose (hcover (F.image b)), (Classical.choose_spec (hcover (F.image b))).1⟩
  have hinj : Function.Injective φ := by
    intro b1 b2 h
    have hb1 := (Classical.choose_spec (hcover (F.image b1))).2
    have hb2 := (Classical.choose_spec (hcover (F.image b2))).2
    have hr : Classical.choose (hcover (F.image b1)) = Classical.choose (hcover (F.image b2)) :=
      congrArg Subtype.val h
    rw [hr] at hb1
    by_contra hne
    exact hsep b1 b2 hne (W.diagram_trans F.U F.U F.U _ _ _ hb1 (W.diagram_symm F.U F.U _ _ hb2))
  have hle : (2 : Cardinal.{u}) ^ sc.ε ≤ sc.χ := by
    have hbr : #F.Branch ≤ #reps := Cardinal.mk_le_of_injective hinj
    rw [hcard] at hbr
    exact hbr.trans hreps
  exact not_lt_of_ge hle sc.tall

variable {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The levels `η < ε` of the binary tree (aec.tex 4490 "the binary tree of height ε"). -/
abbrev treeLevels {μ : Cardinal.{u}} (sc : TreeScale μ) : Type u := sc.ε.out

/-- The scheme occurrences of a finite labelled tuple of coordinates of an object of `G_L`. -/
def freshOcc {W : WorkingScheme K S} (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} (Y : W.Object μ hμ) {k : ℕ} (labs : Fin k → Finset (Fin n))
    (hlabs : ∀ i, labs i ∈ L) (b : ∀ i, ((Gb.G Y).vertex (labs i)).carrier) :
    ULift.{u} (Fin k) → Occurrence K S (W.asSystem hμ Y) :=
  fun i => (Gb.F Y).toOccurrence (⟨labs i.down, hlabs i.down, b i.down⟩ : Coordinate (Gb.G Y))

/-- A pointed geometric arrow is an arrow of Definition 11.1: the named pieces are witnessing
partitions (`IsPointed.piece_witnessing`) and the arrow carries pieces into pieces. -/
def GeometricArrow.toPointedSystemMap {X Y : GeometricSystem K n L} {PX : X.IsPointed D}
    {PY : Y.IsPointed D} (f : GeometricArrow K X Y) (hf : f.IsPointed PX PY) :
    PointedSystemMap PX PY where
  onVertex := f.onVertex
  onVertex_strong := f.onVertex_strong
  comm := f.comm
  pointed := hf
  extends_witness := ⟨X.piece, Y.piece, PX.piece_witnessing, PY.piece_witnessing, f.extends_piece⟩

end
end AEC
