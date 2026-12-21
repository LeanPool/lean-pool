/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.NamedRootScheme
public import LeanPool.AbstractElementaryCategoricity.Section9.CubeChain
public import LeanPool.AbstractElementaryCategoricity.Section9.Results
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclassFamily
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralProposition7Part5SchemeEmbed

/-! # Named chain seed -/

@[expose] public section

namespace AEC.NamedChain

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {D : MinimalData K}

/-- Root data belonging to the descriptor, not to the putative pair. `target` only
uses the pair at its own level and makes no demand that the target be dominated. -/
structure Seed (L : Levels D) (d : Descriptor D L.κ) where
  /-- The one-vertex working scheme carrying the named base. -/
  W : WorkingScheme K oneVertexShape
  /-- The stationary prescription assigning the named marks in the one-vertex scheme. -/
  r : StationaryPrescription K _ W
  /-- The zero cube from which the named chain starts. -/
  C : CubeScheme K 0
  /-- The marked prescription on the starting zero cube. -/
  p : StationaryPrescription K _ C.W
  marked : C.IsMarked
  iter : CubeScheme.IteratedIncrement W r 0 C p
  /-- The mark label assigned to each named point of the fixed base. -/
  nameLabel : D.M0.carrier → C.markData.Label
  /-- The copy of the named base included in each eligible zero-cube object. -/
  copy : ∀ {μ} {hμ : μ ∈ C.W.eligible} (X : C.W.Object μ hμ),
    Language.Embedding K.τ D.M0.carrier ((C.W.asSystem hμ X).obj ⟨∅⟩).carrier
  copy_strong : ∀ {μ} {hμ : μ ∈ C.W.eligible} (X : C.W.Object μ hμ), K.Strong (copy X)
  copy_mark : ∀ {μ} {hμ : μ ∈ C.W.eligible} (X : C.W.Object μ hμ) (a : D.M0.carrier),
    ∃ i, C.markData.lab X i = nameLabel a ∧ C.markData.dat X i = ⟨⟨∅⟩, copy X a⟩
  copy_arrow : ∀ {μ} {hμ : μ ∈ C.W.eligible} (X Y : C.W.Object μ hμ)
    (g : SystemArrow K _ (C.W.asSystem hμ X) (C.W.asSystem hμ Y)),
    C.W.permitted X Y g → (g.onVertex ⟨∅⟩).comp (copy X) = copy Y
  singleton : p.n = 1
  newEntry : r.AddsNewEntry
  target : ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier)
    (a : B.M.carrier), Matches L d A B f a → K.Strong f → f.comp A.copy = B.copy →
    (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
    ∀ {μ} {hμ : μ ∈ C.W.eligible}, Model.card A.M = μ → Model.card B.M = μ →
    ∀ X : C.W.Object μ hμ, ∃ (N : C.W.Object μ hμ)
      (g : SystemArrow K _ (C.W.asSystem hμ X) (C.W.asSystem hμ N))
      (hg : C.W.permitted X N g) (b : (p.assign hμ X).idx → Occurrence K _ (C.W.asSystem hμ N)),
      SameGaloisType (p.assign hμ X) (asTuple g hg b) (Equiv.refl _) (Equiv.refl _) ∧
      ∀ y, InPointSet D ((C.W.asSystem hμ N).obj ⟨∅⟩) (copy N) y →
        ∃ x, g.onVertex ⟨∅⟩ x = y

variable {L : Levels D} {d : Descriptor D L.κ}

/-- Iterate the marked increments from the zero cube equipped with its named base. -/
noncomputable abbrev Seed.chain (s : Seed L d) := CubeChain.ofZero s.C s.p s.marked s.iter

/-- Exactness and the one-step property must use the *same* chain at every depth. -/
def Exact (C : CubeScheme K n) (μ : Cardinal.{u}) (hμ : μ ∈ C.W.eligible) : Prop :=
  ∀ (J J' : C.W.Object μ hμ) (h : BoundaryMap K (C.faces hμ J) (C.faces hμ J')),
    IsBoundaryIso h → h.PreservesMarks C →
    ∃ g : SystemArrow K _ (C.W.asSystem hμ J) (C.W.asSystem hμ J'),
      C.W.IsStructIso J J' g ∧ ∀ (t : Set (Fin n)) (ht : IsProper t) x,
        g.onVertex ⟨t⟩ x = h.onFace ht x

/-- The existence of the designated next step in the named construction at the specified
cardinal. -/
def OneStep (s : Seed L d) (μ : Cardinal.{u}) : Prop :=
  ∀ (M : MarkedPair K _ s.C.W s.p), M.μ = μ →
    ∀ y, InPointSet D ((s.C.W.asSystem M.hμ M.Y).obj ⟨∅⟩) (s.copy M.Y) y →
      ∃ z, M.incl.onVertex ⟨∅⟩ z = y

theorem Seed.oneStep_levels (s : Seed L d) :
    ∃ T, EligibleSubclass s.C.W.eligible T ∧ ∀ μ ∈ T,
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier)
        (a : B.M.carrier), Matches L d A B f a → K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = μ → Model.card B.M = μ →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        OneStep s μ := by
  obtain ⟨T, hT, prime⟩ := general_proposition_7_5_scheme_embed s.C.W s.marked.package
    s.C.W.eligible s.marked.eligible
  refine ⟨T, hT, ?_⟩
  rintro μ hμ A B f a ha hf hc hA hB hP M rfl y hy
  obtain ⟨N, g, hg, b, ht, points⟩ := s.target A B f a ha hf hc hP hA hB M.X
  let t := s.p.assign M.hμ M.X
  let q := t.reindex M.realEq
  have : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (s.p.arity _ M.X)).symm
  have hidx := (Cardinal.lt_aleph0_of_finite M.bIdx).trans_le (s.C.W.eligible_infinite _ M.hμ)
  have hs : SameGaloisType q (asTuple M.incl M.incl_arrow M.b) (Equiv.refl _) (Equiv.refl _) :=
    M.realizes.symm.unswap_refl
  have ht' : SameGaloisType q (asTuple g hg (b ∘ M.realEq)) (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, k, j, hk, hj, hb, hv⟩ := ht
    exact ⟨ρ, hρ, top, k, j, hk, hj, hb, fun i => hv (M.realEq i)⟩
  obtain ⟨k, hk, hkg, _⟩ := prime _ hμ M.hμ M.X M.Y q M.incl M.incl_arrow M.b
    (s.p.assign_level _ _) hidx M.dominated hs _ M.hμ N g hg (b ∘ M.realEq) le_rfl ht'
  obtain ⟨z, hz⟩ := points _ (inPointSet_map D (k.onVertex ⟨∅⟩) (k.onVertex_strong _)
    (s.copy_arrow M.Y N k hk) hy)
  refine ⟨z, (k.onVertex ⟨∅⟩).injective ?_⟩
  exact (congrArg (fun (v : SystemArrow K (cubeShape 0) _ _) => v.onVertex ⟨∅⟩ z) hkg).trans hz

/-- One countable intersection per descriptor (7.5 and 9.8 at every depth), followed
by the small intersection over descriptors. `Option` also covers an empty family. -/
theorem uniform (L : Levels D)
    (seed : ∀ d : {d : Descriptor D L.κ // Anchored L d}, Seed L d.1) :
    ∃ μ ∈ L.T, ∀ d, (∀ n, ∃ hμ : μ ∈ ((seed d).chain.C n).W.eligible,
          Exact ((seed d).chain.C n) μ hμ) ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier)
        (a : B.M.carrier), Matches L d.1 A B f a → K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = μ → Model.card B.M = μ →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        OneStep (seed d) μ := by
  classical
  choose Te he ex using fun d n => theorem_9_8 K n ((seed d).chain.C n)
    ((seed d).chain.marked n) ((seed d).chain.iter n)
  choose Tp hp prime using fun d => (seed d).oneStep_levels
  let I := {d : Descriptor D L.κ // Anchored L d}
  let T : Option (I × ℕ) → Set Cardinal.{u}
    | none => L.T
    | some (d, n) => Te d n ∩ Tp d
  have h : ∀ i, EligibleSubclass Set.univ (T i) := by
    rintro (_ | ⟨d, n⟩)
    · exact ⟨Set.subset_univ _, L.eligible.2⟩
    · exact (show EligibleSubclass Set.univ _ from ⟨Set.subset_univ _, (he d n).2⟩).inter
        ⟨Set.subset_univ _, (hp d).2⟩
  obtain ⟨μ, _, hμ⟩ := (EligibleSubclass.iInter h).2.1 L.κ
  have H := Set.mem_iInter.mp hμ
  exact ⟨μ, H none, fun d => ⟨fun n => ⟨(he d n).1 (H (some (d,n))).1,
    ex d n μ (H (some (d,n))).1⟩, prime d μ (H (some (d,0))).2⟩⟩

end AEC.NamedChain
