/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.AlgebraicTopology.VanKampen.TransportGrid
import LeanPool.ExoticFourSphere.AlgebraicTopology.VanKampen.Functoriality

/-!
# Fundamental group of a star

A star of open sets with possible multiple edges to each satellite. The sets interpolating the
edges will be disjoint components of the intersections. We give the universal mapping property
in groups, with specified base paths (see
`ExoticFourSphere.AlgebraicTopology.VanKampen.UniversalProperty`).
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
namespace AlgebraicTopology.VanKampen

open Set
open MulAut (conj)
open scoped unitInterval Function
variable {X ι κ G : Type*} [TopologicalSpace X] [Group G]

/-- Data for star cover consisting of `U`, `V`, `E`, `center`, `sideBasepoint`. -/
structure StarCover (ι κ X : Type*) [TopologicalSpace X] where
  /-- U of `StarCover`, of type `Set X`. -/
  U : Set X
  /-- V of `StarCover`, of type `ι → Set X`. -/
  V : ι → Set X
  /-- E of `StarCover`, of type `ι → κ → Set X`. -/
  E : ι → κ → Set X
  /-- Center of `StarCover`, of type `U`. -/
  center : U
  /-- Side basepoint in the form `∀ i, V i`. -/
  sideBasepoint : ∀ i, V i
  /-- Overlap basepoint in the form `∀ i j, E i j`. -/
  overlapBasepoint : ∀ i j, E i j
  overlap_subset_left : ∀ i j, E i j ⊆ U
  overlap_subset_right : ∀ i j, E i j ⊆ V i
  common : ∀ {x i}, x ∈ U → x ∈ V i → ∃ j, x ∈ E i j
  cover : ∀ x, x ∈ U ∨ ∃ i, x ∈ V i
  disjoint_sides : Pairwise (Disjoint on V)
  disjoint_overlaps : ∀ i, Pairwise (Disjoint on (E i))
  openU : IsOpen U
  openV : ∀ i, IsOpen (V i)
  openE : ∀ i j, IsOpen (E i j)
  connU : PathConnectedSpace U
  connV : ∀ i, PathConnectedSpace (V i)
  connE : ∀ i j, PathConnectedSpace (E i j)
  /-- Preferred of `StarCover`, of type `κ`. -/
  preferred : κ
  /--
  Left path in the form
  `∀ i j, Arrow center (Set.inclusion (overlap_subset_left i j) (overlapBasepoint i j))`.
  -/
  leftPath : ∀ i j, Arrow center (Set.inclusion (overlap_subset_left i j) (overlapBasepoint i j))
  /-- A path in the side piece from its basepoint to the overlap basepoint. -/
  rightPath : ∀ i j, Arrow (sideBasepoint i) (Set.inclusion (overlap_subset_right i j)
    (overlapBasepoint i j))

namespace StarCover
attribute [instance] connU connV connE

variable (P : StarCover ι κ X)

/-- Abbreviation for `ContinuousMap.inclusion (P.overlap_subset_left i j)`. -/
abbrev leftInclusion (i j) := ContinuousMap.inclusion (P.overlap_subset_left i j)
/-- Abbreviation for `ContinuousMap.inclusion (P.overlap_subset_right i j)`. -/
abbrev rightInclusion (i j) := ContinuousMap.inclusion (P.overlap_subset_right i j)

/-- Abbreviation for `P.center.val`. -/
abbrev basepoint := P.center.val
/-- Abbreviation for `(P.sideBasepoint i).val`. -/
abbrev sidePoint (i) := (P.sideBasepoint i).val

/--
The connecting path is
`(P.leftPath i j).map (into P.U) ▷ ((P.rightPath i j).map (into (P.V i))).symm`.
-/
def connectingPath (i : ι) (j : κ) : Arrow P.basepoint (P.sidePoint i) :=
  (P.leftPath i j).map (into P.U) ▷ ((P.rightPath i j).map (into (P.V i))).symm

-- `connected` not an instance since P isn't determined by X
include P in
lemma connected : PathConnectedSpace X := by
  have join (x : X) : Joined P.basepoint x := by
    rcases P.cover x with hx | ⟨i, hi⟩
    · exact ⟨(PathConnectedSpace.somePath P.center ⟨x, hx⟩).map (into P.U).continuous⟩
    have vv : Arrow P.basepoint x := P.connectingPath i P.preferred ▷ Path.Homotopic.Quotient.map
      (Transport.normalizedPathClass (P.sideBasepoint i) ⟨x, hi⟩) (into (P.V i))
    exact ⟨(_root_.Quotient.out vv)⟩
  exact ⟨⟨P.basepoint⟩, fun x y => (join x).symm.trans (join y)⟩

/-- Abbreviation for `Loops P.U P.center`. -/
abbrev CenterGroup := Loops P.U P.center
/-- Abbreviation for `Loops (P.V i) (P.sideBasepoint i)`. -/
abbrev SideGroup (i) := Loops (P.V i) (P.sideBasepoint i)
/-- Abbreviation for `Loops (P.E i j) (P.overlapBasepoint i j)`. -/
abbrev OverlapGroup (i j) := Loops (P.E i j) (P.overlapBasepoint i j)

/-- The value of `mapBasedLoops (P.leftInclusion i j) (P.leftPath i j)`. -/
def left (i j) : P.OverlapGroup i j →* P.CenterGroup :=
    mapBasedLoops (P.leftInclusion i j) (P.leftPath i j)
/-- Right defined by `mapBasedLoops (P.rightInclusion i j) (P.rightPath i j)`. -/
def right (i j) : P.OverlapGroup i j →* P.SideGroup i :=
    mapBasedLoops (P.rightInclusion i j) (P.rightPath i j)

/-- From u defined by `mapBasedLoops (into P.U) (.refl P.basepoint)`. -/
def fromU : P.CenterGroup →* Loops X P.basepoint := mapBasedLoops (into P.U) (.refl P.basepoint)
/-- From v defined by `mapBasedLoops (into (P.V i)) (P.connectingPath i P.preferred)`. -/
def fromV (i) : P.SideGroup i →* Loops X P.basepoint :=
    mapBasedLoops (into (P.V i)) (P.connectingPath i P.preferred)

lemma bridge_map {i j} {x y : P.E i j} (p : Arrow x y) :
    (p.map (P.rightInclusion i j)).map (into (P.V i)) = (p.map (P.leftInclusion i j)).map (into
      P.U) := by
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]; rfl

/-- Go out on the given leg and back on the preferred one. -/
def stableLetter (i : ι) (j : κ) : Loops X P.basepoint :=
    toLoop (P.connectingPath i j ▷ (P.connectingPath i P.preferred).symm)

@[simp] lemma stableLetter_preferred (i) : P.stableLetter i P.preferred = 1
  := by simp [stableLetter]

lemma fromV_connectingPath (i j p) : conj (P.stableLetter i j) (P.fromV i p) = mapBasedLoops
    (into (P.V i)) (P.connectingPath i j) p := by
  apply toPathClass_injective P.basepoint
  let a := P.connectingPath i j
  let b := P.connectingPath i P.preferred
  let q : Arrow (P.sidePoint i) (P.sidePoint i) := (toPathClass p).map (into (P.V i))
  simp only [MulAut.conj_apply, toPathClass_mul, toPathClass_inv, toPathClass_toLoop,
    stableLetter, fromV]
  change ((a ▷ b.symm) ▷ (b ▷ q ▷ b.symm)) ▷ (a ▷ b.symm).symm = a ▷ q ▷ a.symm
  simp only [rev_trans, rev_rev,
    Path.Homotopic.Quotient.trans_assoc, left_cancelled]

lemma compat (i j p) : P.fromU (P.left i j p) = conj (P.stableLetter i j)
    (P.fromV i (P.right i j p)) := by
  rw [P.fromV_connectingPath]
  change ((mapBasedLoops (into P.U) (.refl P.basepoint)).comp (P.left i j)) p =
    ((mapBasedLoops (into (P.V i)) (P.connectingPath i j)).comp (P.right i j)) p
  let f := (into P.U).comp (P.leftInclusion i j)
  let a : Arrow P.basepoint (f (P.overlapBasepoint i j)) := (P.leftPath i j).map (into P.U)
  let b : Arrow (P.sidePoint i) (f (P.overlapBasepoint i j)) :=
    (P.rightPath i j).map (into (P.V i))
  have lhs : (mapBasedLoops (into P.U) (.refl P.basepoint)).comp (P.left i j) =
      mapBasedLoops f a :=
    (mapBasedLoops_comp (P.leftInclusion i j) (into P.U) (P.leftPath i j) (.refl P.basepoint)).trans
      (congrArg (mapBasedLoops f) (Path.Homotopic.Quotient.refl_trans a))
  have join : (a ▷ b.symm) ▷ b = a := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have rhs : (mapBasedLoops (into (P.V i)) (P.connectingPath i j)).comp (P.right i j) =
      mapBasedLoops f a :=
    (mapBasedLoops_comp (P.rightInclusion i j) (into (P.V i)) (P.rightPath i j)
      (P.connectingPath i j)).trans (congrArg (mapBasedLoops f) join)
  rw [lhs, rhs]

/-! Agreement of transports on overlaps. -/

lemma overlap_unique {i j j' x} (h : x ∈ P.E i j) (k : x ∈ P.E i j') : j = j' := by
  by_contra e
  exact Set.disjoint_left.mp (P.disjoint_overlaps i e) h k

lemma side_unique {i i' x} (h : x ∈ P.V i) (k : x ∈ P.V i') : i = i' := by
  by_contra e
  exact Set.disjoint_left.mp (P.disjoint_sides e) h k

lemma overlap_path (p : C(I, X)) {i} (u : ∀ t, p t ∈ P.U) (v : ∀ t, p t ∈ P.V i) :
    ∃ j, ∀ t, p t ∈ P.E i j := by
  obtain ⟨j, h⟩ := P.common (u 0) (v 0)
  let W (j : κ) := p ⁻¹' P.E i j
  have e : (W j)ᶜ = ⋃ j' : {j' // j ≠ j'}, W j'.val := by
    ext x; constructor
    · intro hx
      obtain ⟨j', k⟩ := P.common (u x) (v x)
      have ht : j ≠ j' := by rintro rfl; exact hx k
      exact mem_iUnion.mpr ⟨⟨j', ht⟩, k⟩
    · intro hx y
      obtain ⟨j', ht⟩ := mem_iUnion.mp hx
      exact j'.property (P.overlap_unique y ht)
  have cl : IsClopen (W j) := by
    refine ⟨isOpen_compl_iff.mp ?_, (P.openE _ _).preimage p.continuous⟩
    rw [e]; exact isOpen_iUnion (fun _ => (P.openE _ _).preimage p.continuous)
  have eq := cl.eq_univ (show (W j).Nonempty from ⟨0, h⟩)
  exact ⟨j, fun t => show t ∈ W j from eq.symm ▸ Set.mem_univ _⟩

/-- Transport agrees on an edge if its *whole pullback* to the overlap is equal (not just the one
basepointed homomorphism). -/
def AgreesOnOverlaps (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G) : Prop :=
  ∀ i j, S.pull (P.leftInclusion i j) = (T i).pull (P.rightInclusion i j)

-- apply TransportCover.descent via Option ι

/-- The central cover piece at none and the indexed side piece at some. -/
def piece : Option ι → Set X
  | none => P.U
  | some i => P.V i

/-- Choose the transport on the indicated central or side piece. -/
def localTransport (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G) :
    ∀ i : Option ι, Transport (P.piece i) G
  | none => S
  | some i => T i

lemma grid_agreesOnOverlaps (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G)
    (w : P.AgreesOnOverlaps S T) :
    VanKampen.AgreesOnOverlaps (P.localTransport S T) := by
  have st (i : ι) {a b : P.U} {c d : P.V i} (p : Path a b) (q : Path c d)
      (h : ∀ t, (p t).val = (q t).val) : S.path p = (T i).path q := by
    let R := p.map (into P.U).continuous
    have hv (t : I) : R.toContinuousMap t ∈ P.V i := by
      change (p t).val ∈ _; rw [h]; exact (q t).property
    obtain ⟨j, hj⟩ := P.overlap_path R.toContinuousMap (fun t => (p t).property) hv
    let r := restrictPath R (P.E i j) hj
    calc
      S.path p = (S.pull (P.leftInclusion i j)).path r := by
        rw [Transport.path_pull]; apply S.path_congr; intro; rfl
      _ = (T i).path q := by
        rw [w, Transport.path_pull]; apply (T i).path_congr; intro t; exact Subtype.ext (h t)
  rintro (_ | i) (_ | j) a b c d p q h
  · apply S.path_congr; exact fun t => Subtype.ext (h t)
  · exact st j p q h
  · exact (st i q p (fun t => (h t).symm)).symm
  · have eq : i = j := P.side_unique (show (p 0).val ∈ P.V i from (p 0).property) (by
      rw [h]; exact (q 0).property)
    subst j
    apply (T i).path_congr; exact fun t => Subtype.ext (h t)

lemma grid (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G) (w : P.AgreesOnOverlaps S T) :
    TransportCover (P.localTransport S T) where
  isOpen i := by cases i; exacts [P.openU, P.openV _]
  cover x := (P.cover x).elim (fun h => ⟨none, h⟩) (by rintro ⟨i, hi⟩; exact ⟨some i, hi⟩)
  agrees := P.grid_agreesOnOverlaps S T w

lemma transports_agree (S T : Transport X G)
    (u : S.pull (into P.U) = T.pull (into P.U))
    (v : ∀ i, S.pull (into (P.V i)) = T.pull (into (P.V i))) : S = T := by
  let U := T.pull (into P.U); let V (i : ι) := T.pull (into (P.V i))
  have w : P.AgreesOnOverlaps U V := by
    intro i j; apply Transport.ext; intro _ _ p; exact congrArg _ (P.bridge_map p).symm -- implicit
  apply (P.grid _ _ w).descent.unique
  · intro i; cases i; exacts [u, v _]
  · rintro (_ | i) <;> rfl

end StarCover
end AlgebraicTopology.VanKampen

end

end

end ExoticFourSphere
