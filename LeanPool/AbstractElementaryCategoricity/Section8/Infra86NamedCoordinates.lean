/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86PositionalCoverage
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86Presentation
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkPositionalGeneral
public import LeanPool.AbstractElementaryCategoricity.Section5.NamedWorkingScheme

/-! # Infra86 named coordinates -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {DD : DistinguishedData W} {source : Infra84TailData W P DD}
  {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
  (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
  (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)

/-- The mark coordinates of a canonical pair, read in the order of the assigned tuple. -/
noncomputable def Infra86Ready.canonicalCoordinates {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (i : ULift.{u} (Fin P.n)) : Occurrence K S (W.asSystem (ready.canonicalPair hR hμ).hμ
      (ready.canonicalPair hR hμ).Y) :=
  (ready.canonicalPair hR hμ).b
    (( (ready.canonicalPair hR hμ).realEq.trans
        (P.arity (ready.canonicalPair hR hμ).hμ (ready.canonicalPair hR hμ).X)).symm i.down)

/-- Regard a canonical mark coordinate as an occurrence of the upper copy in the doubled pair. -/
noncomputable def Infra86Ready.doubledCanonicalCoordinate {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (i : ULift.{u} (Fin P.n)) :
    Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled :=
  let x := ready.canonicalCoordinates hR hμ i
  ⟨Sum.inr x.1, x.2⟩

private theorem mapOcc_mark_chain {M N L : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N) (g : MarkedArrow K S W P N L) (i : M.bIdx) :
    g.onY.mapOcc (f.onY.mapOcc (M.b i)) = L.b (g.markMap (f.markMap i)) :=
  (congrArg g.onY.mapOcc (f.preserves_mark i)).trans (g.preserves_mark (f.markMap i))

/-- A carried canonical tuple and the target's positional tuple are one Galois type over the
target base, with the index equivalence made explicit. -/
private theorem infra86_carried_positional_type
    (M N : MarkedPair K S W P)
    (f : MarkedArrow K S W P M N) (σ : M.bIdx ≃ N.bIdx)
    (h : SameGaloisType
      (asTuple N.incl N.incl_arrow (fun i => N.b (f.markMap i)))
      (asTuple N.incl N.incl_arrow N.b) (Equiv.refl _) σ.symm) :
    SameGaloisType
      (asTuple N.incl N.incl_arrow (fun i => N.b (f.markMap i)))
      (asTuple N.incl N.incl_arrow N.b) σ (Equiv.refl _) := by
  have h' := infra_82_sgt_uncommon_iso_general h
  simpa [asTuple, Equiv.refl_trans, Equiv.symm_symm] using h'

/-- On a further eligible refinement, the raw diagrams of canonical mark coordinates agree.
The refinement simultaneously supports the positional type theorem and the pointed
isomorphism test; no equality of arbitrary mark maps is assumed. -/
theorem Infra86Ready.canonicalCoordinates_diagramEq
    [CategoricalUnbounded K]
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (hTA : P.TiedAlongGeneral) :
    ∃ Tcoord, ∃ _hcoord : EligibleSubclass W.eligible Tcoord,
      ∃ hcoordSub : Tcoord ⊆ T,
      ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ Tcoord) (hν : ν ∈ Tcoord),
        ready.diagramEq hR hW harr hiso
          (ι := ULift.{u} (Fin P.n))
          (hcoordSub hμ) (hcoordSub hν)
          (fun (i : ULift.{u} (Fin P.n)) => ready.doubledCanonicalCoordinate (hR := hR)
            (hμ := hcoordSub hμ) i)
          (fun (i : ULift.{u} (Fin P.n)) => ready.doubledCanonicalCoordinate (hR := hR)
            (hμ := hcoordSub hν) i) := by
  classical
  let hready : EligibleSubclass W.eligible T := ready.subclass.trans hR
  obtain ⟨Tpoint₀, hTpoint₀, hpointed⟩ :=
    infra_82_pointed_eligible W P hW harr hiso hcompIso hElig
  let Tpoint := Tpoint₀ ∩ T
  have hTpoint : EligibleSubclass W.eligible Tpoint := hTpoint₀.inter hready
  have hpointSub : Tpoint ⊆ T := fun _ h => h.2
  obtain ⟨Tamalg, hTamalg, hamalgSub, hap⟩ :=
    infra_82_amalgam_eligible W hW T hready
  obtain ⟨Tpos, hTpos, hpos⟩ :=
    infra_82_mark_positional_general W P hW hTA T hready
  have hposW : EligibleSubclass W.eligible Tpos := hTpos.trans hready
  let Tcoord := Tpos ∩ Tpoint ∩ Tamalg
  have hcoord : EligibleSubclass W.eligible Tcoord :=
    (hposW.inter hTpoint).inter hTamalg
  have hcoordSub : Tcoord ⊆ T := fun _ hμ => hpointSub hμ.1.2
  refine ⟨Tcoord, hcoord, hcoordSub, ?_⟩
  intro μ ν hμ hν
  obtain ⟨ρ, hsup, hρ⟩ := hcoord.2.1 (μ ⊔ ν)
  have hμρ : μ ≤ ρ := le_sup_left.trans hsup
  have hνρ : ν ≤ ρ := le_sup_right.trans hsup
  let hρT : ρ ∈ T := hpointSub hρ.1.2
  have liftCoord : ∀ {θ} (hθ : θ ∈ Tcoord) (hθρ : θ ≤ ρ),
      ready.diagramEq hR hW harr hiso (hcoordSub hθ) hρT
        (fun i => ready.doubledCanonicalCoordinate (hR := hR)
          (hμ := hcoordSub hθ) i)
        (fun i => ready.doubledCanonicalCoordinate (hR := hR)
          (hμ := hρT) i) := by
    intro θ hθ hθρ
    let hθT := hcoordSub hθ
    let A := ready.canonicalPair hR hθT
    let hρptAm : ρ ∈ Tpoint ∩ Tamalg := ⟨hρ.1.2, hρ.2⟩
    let hρT := hpointSub hρptAm.1
    let N := ready.canonicalPair hR hρT
    let f := ready.canonicalArrow hR hW harr hiso hθT hρT hθρ
    let σpos : A.bIdx ≃ N.bIdx :=
      A.realEq.trans
        (((P.arity A.hμ A.X).trans (P.arity N.hμ N.X).symm).trans N.realEq.symm)
    have hApos : A.μ ∈ Tpos := by
      rw [ready.canonicalPair_level hR hθT]
      exact hθ.1.1
    have hNpos : N.μ ∈ Tpos := by
      rw [ready.canonicalPair_level hR hρT]
      exact hρ.1.1
    have hposArrow := hpos A N f hApos hNpos (by
      rw [ready.canonicalPair_level hR hθT, ready.canonicalPair_level hR hρT]
      exact hθρ)
    have hposType := infra86_carried_positional_type A N f σpos hposArrow
    let qcarry := asTuple N.incl N.incl_arrow (fun i => N.b (f.markMap i))
    have hposAligned := infra_82_sgt_reindex_general hposType N.realEq
    have hreal :
        SameGaloisType qcarry (P.assign N.hμ N.X) (σpos.trans N.realEq)
          (Equiv.refl _) :=
        General.isolation_trans hW
          (hap N.μ (by rw [ready.canonicalPair_level hR hρT]; exact hρptAm.2))
          rfl rfl (P.assign_level N.hμ N.X) hposAligned N.realizes
    let qmark := asTuple N.incl N.incl_arrow N.b
    have hcarryMark :
        SameGaloisType qcarry qmark σpos (Equiv.refl _) := by
      have h := General.isolation_trans hW
        (hap N.μ (by rw [ready.canonicalPair_level hR hρT]; exact hρptAm.2))
        rfl (P.assign_level N.hμ N.X) rfl hreal (SameGaloisType.symm N.realizes)
      have h' := infra_82_sgt_uncommon_iso_general h
      have hcomp : (σpos.trans N.realEq).trans N.realEq.symm = σpos := by
        ext i
        simp
      rw [← hcomp]
      exact h'
    let lifted : MarkedPair K S W P := {
      μ := N.μ
      hμ := N.hμ
      X := N.X
      Y := N.Y
      incl := N.incl
      incl_arrow := N.incl_arrow
      bIdx := A.bIdx
      b := fun i => N.b (f.markMap i)
      realEq := σpos.trans N.realEq
      realizes := hreal
      dominated := fun cIdx c hc =>
        infra_82_isolated_reindex_mark_general N.incl N.incl_arrow f.markMap N.b c
          (N.dominated cIdx c hc)
    }
    have hliftρ : lifted.μ = ρ := by
      rw [show lifted.μ = N.μ by rfl, ready.canonicalPair_level hR hρT]
    have hgal :
        SameGaloisType
          (asTuple lifted.incl lifted.incl_arrow
            (Sum.elim (fun i : PEmpty.{u + 1} => i.elim) lifted.b))
          (markedJointOver lifted N (SystemArrow.refl (W.asSystem N.hμ N.X))
            (W.structural_iso N.X N.X (SystemArrow.refl (W.asSystem N.hμ N.X))
              (W.isStructIso_refl N.X))
            σpos (fun i : PEmpty.{u + 1} => i.elim))
          (Equiv.refl _) (Equiv.refl _) := by
      rcases hcarryMark with ⟨ρ', hρ', top, g₁, g₂, hg₁, hg₂, hcomm, hvalues⟩
      refine ⟨ρ', hρ', top, g₁, g₂, hg₁, hg₂, hcomm, ?_⟩
      intro i
      cases i with
      | inl z => cases z
      | inr j =>
          have hv := hvalues (σpos j)
          change g₁.mapOcc (N.b (f.markMap (σpos.symm (σpos j)))) =
            g₂.mapOcc (N.b (σpos j)) at hv
          rw [Equiv.symm_apply_apply] at hv
          change g₁.mapOcc (N.b (f.markMap j)) =
            g₂.mapOcc (N.b (σpos j))
          exact hv
    have hbase :
        ∀ i (x : Occurrence K S (W.asSystem lifted.hμ lifted.X)),
          (fun j : PEmpty.{u + 1} => j.elim) i = lifted.incl.mapOcc x →
            (fun j : PEmpty.{u + 1} => j.elim) i =
              N.incl.mapOcc ((SystemArrow.refl _).mapOcc x) := by
      intro i
      exact i.elim
    have hιempty : #(PEmpty.{u + 1}) < lifted.μ := by
      rw [mk_eq_zero]
      exact aleph0_pos.trans_le (W.eligible_infinite lifted.μ lifted.hμ)
    have htest := hpointed lifted N (SystemArrow.refl (W.asSystem N.hμ N.X))
      (by rw [hliftρ]; exact hρptAm.1.1)
      (by rw [ready.canonicalPair_level hR hρT]; exact hρptAm.1.1)
      (fun _ => Function.bijective_id) (W.structural_iso N.X N.X
        (SystemArrow.refl (W.asSystem N.hμ N.X)) (W.isStructIso_refl N.X))
      σpos (fun i : PEmpty.{u + 1} => i.elim) (fun i : PEmpty.{u + 1} => i.elim)
      hιempty
    obtain ⟨a, haXeq, haMap, haY, _⟩ := htest.2 ⟨hbase, hgal⟩
    let g : MarkedArrow K S W P N N := {
      onX := a.onX
      onY := a.onY
      onX_arrow := a.onX_arrow
      onY_arrow := a.onY_arrow
      comm := a.comm
      markMap := f.markMap.symm.trans σpos
      preserves_mark := by
        intro j
        have hv := a.preserves_mark (f.markMap.symm j)
        change a.onY.mapOcc (N.b (f.markMap (f.markMap.symm j))) =
          N.b (a.markMap (f.markMap.symm j)) at hv
        change a.onY.mapOcc (N.b j) = N.b (σpos (f.markMap.symm j))
        simpa only [Equiv.apply_symm_apply, haMap] using hv
    }
    have hσcoord (i : ULift.{u} (Fin P.n)) :
        σpos ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down) =
          (N.realEq.trans (P.arity N.hμ N.X)).symm i.down := by
      simp [σpos, Equiv.trans_assoc]
    have hUpperMap : ∀ i : ULift.{u} (Fin P.n),
        g.onY.mapOcc
            (N.toUpper (f.asDoubled.mapOcc
              (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i))) =
          N.toUpper
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i) := by
      intro i
      rw [f.toUpper_map]
      change g.onY.mapOcc
          (f.onY.mapOcc (A.b ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down))) =
        N.b ((N.realEq.trans (P.arity N.hμ N.X)).symm i.down)
      rw [mapOcc_mark_chain]
      simpa only [g, Equiv.trans_apply, Equiv.symm_apply_apply] using congrArg N.b (hσcoord i)
    have hOrbit :
        DoubledPairOrbitEq N N
          (fun i => f.asDoubled.mapOcc
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i))
          (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i) := by
      refine ⟨?_, ⟨g.markMap, g, rfl, ?_, ?_, hUpperMap⟩⟩
      · intro i
        have h := hUpperMap i
        rw [f.toUpper_map] at h
        change (Sum.inr (ready.canonicalCoordinates hR hθT i).1 : S.Vertex ⊕ S.Vertex) =
          Sum.inr (ready.canonicalCoordinates hR hρT i).1
        simpa only [MarkedPair.toUpper, Infra86Ready.doubledCanonicalCoordinate,
          Infra86Ready.canonicalCoordinates, SystemArrow.mapOcc_fst] using
            congrArg Sum.inr (congrArg Sigma.fst h)
      · intro v
        change Function.Bijective (a.onX.onVertex v)
        rw [haXeq]
        exact Function.bijective_id
      · intro v
        change Function.Bijective (a.onY.onVertex v)
        exact haY v
    have hι : #(ULift.{u} (Fin P.n)) < ρ :=
      (Cardinal.lt_aleph0_of_finite (ULift.{u} (Fin P.n))).trans_le
        (W.eligible_infinite ρ (hR.1 (ready.subclass.1 hρT)))
    apply ready.diagramEq_of_level hR hW harr hiso hθT hρT hρT
      (by simpa [ready.canonicalPair_level hR hρT] using hθρ) le_rfl
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i)
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i) hι
    simpa only [ready.canonicalArrow_refl hR hW harr hiso hρT, SystemArrow.mapOcc_refl] using hOrbit
  have hleft := liftCoord hμ hμρ
  have hright := liftCoord hν hνρ
  exact ready.diagramEq_trans hR hW harr hiso
    (hcoordSub hμ) hρT (hcoordSub hν)
    (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hcoordSub hμ) i)
    (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i)
    (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hcoordSub hν) i)
    hleft
    (ready.diagramEq_symm hR hW harr hiso (hcoordSub hν) hρT
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hcoordSub hν) i)
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i)
      hright)

/-- The eligible coordinate tail is a subclass of the template levels. -/
theorem infra86_coordinate_tail_subclass
   {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
   {W : WorkingScheme K S} {Tcoord T : Set Cardinal.{u}}
   (hcoord : EligibleSubclass W.eligible Tcoord) (hcoordSub : Tcoord ⊆ T)
   (μ0 : Cardinal.{u}) :
   EligibleSubclass T (eligibleTail Tcoord μ0) := by
 let hself : EligibleSubclass Tcoord Tcoord :=
   ⟨fun _ h => h, hcoord.2.1, hcoord.2.2⟩
 have htail := hself.tail μ0
 exact ⟨htail.1.trans hcoordSub, htail.2.1, htail.2.2⟩

/-- Pack the ordered coordinate diagram into Section 5's name-preserving working scheme. -/
noncomputable def Infra86Ready.namedCoordinateScheme
 {Tcoord : Set Cardinal.{u}}
   (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
   (hμ0 : μ0 ∈ Tcoord) (hcoordSub : Tcoord ⊆ T) :
   WorkingScheme K S.doubled :=
 let raw := ready.workingScheme hR hW harr hiso
 let Tnamed := eligibleTail Tcoord μ0
 let hTnamed := infra86_coordinate_tail_subclass hcoord hcoordSub μ0
 let root : raw.Object μ0 (hcoordSub hμ0) := PUnit.unit
 raw.namedWorkingScheme root (ready.doubledCanonicalCoordinate hR (hcoordSub hμ0))
   Tnamed hTnamed
   ((Cardinal.lt_aleph0_of_finite (ULift.{u} (Fin P.n))).trans_le
     (W.eligible_infinite μ0 (hcoord.1 hμ0)))
   (fun _μ hμ => hμ.2)
   (fun μ hμ => raw.eligible_infinite μ (hTnamed.1 hμ))

/-- Every level above the root in the coordinate tail has its canonical named realization. -/
noncomputable def Infra86Ready.namedCanonicalObject
 {Tcoord : Set Cardinal.{u}}
   (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
   (hμ0 : μ0 ∈ Tcoord) (hcoordSub : Tcoord ⊆ T)
   (hcoords :
     ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ Tcoord) (hν : ν ∈ Tcoord),
       ready.diagramEq hR hW harr hiso (hcoordSub hμ) (hcoordSub hν)
         (fun i => ready.doubledCanonicalCoordinate hR (hcoordSub hμ) i)
         (fun i => ready.doubledCanonicalCoordinate hR (hcoordSub hν) i))
   {μ : Cardinal.{u}} (hμ : μ ∈ eligibleTail Tcoord μ0) :
   WorkingScheme.NamedObject (ready.workingScheme hR hW harr hiso)
     PUnit.unit (ready.doubledCanonicalCoordinate hR (hcoordSub hμ0)) μ
     ((infra86_coordinate_tail_subclass hcoord hcoordSub μ0).1 hμ) where
 base := PUnit.unit
 names := fun i =>
   ready.doubledCanonicalCoordinate hR
     (hcoordSub hμ.1) i
 realizes :=
   hcoords hμ0 hμ.1

/-- The positional scheme itself is a working package with the Section 5 fixed-prefix
template. Changing the template does not change its named objects, arrows or diagrams. -/
theorem Infra86Ready.namedCoordinate_package
    [CategoricalUnbounded K] {Tcoord : Set Cardinal.{u}}
    (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
    (hμ0 : μ0 ∈ Tcoord) (hsub : Tcoord ⊆ T) :
    let V := ready.namedCoordinateScheme hR hW harr hiso hcoord hμ0 hsub
    ∃ (I₀ : Type u) (_ : LinearOrder I₀) (_ : Nonempty I₀),
      IsWorkingPackage (V.withTemplate (V.template.withFixedSupport I₀)) := by
  intro V
  let raw := ready.workingScheme hR hW harr hiso
  have hw : IsWorkingPackage raw :=
    ⟨ready.hasChainUnions hR hW harr hiso, ready.hasMixedDownward hR hW harr hiso,
      ready.isSaturated hR hW harr hiso, ready.satisfiesExhaustion hR hW harr hiso,
      ready.hasTermPresentations hR hW harr hiso⟩
  let root : raw.Object μ0 (hsub hμ0) := PUnit.unit
  let c := ready.doubledCanonicalCoordinate hR (hsub hμ0)
  let ht := infra86_coordinate_tail_subclass hcoord hsub μ0
  have hb := (Cardinal.lt_aleph0_of_finite (ULift.{u} (Fin P.n))).trans_le
    (W.eligible_infinite μ0 (hcoord.1 hμ0))
  have hinf (μ) (hμ : μ ∈ eligibleTail Tcoord μ0) := raw.eligible_infinite μ (ht.1 hμ)
  obtain ⟨I, lo, ne, pres⟩ := raw.hasTermPresentations_named hw root c _ ht hb
    (fun _ h => h.2) hinf
  have core : IsWorkingPackageCore V := raw.isWorkingPackageCore_namedWorkingScheme hw
    root c _ ht hb (fun _ h => h.2) hinf
  exact ⟨I, lo, ne, isWorkingPackage_of_core (V.isWorkingPackageCore_withTemplate _ core) pres⟩

/-- On the canonical named objects, permission is exactly the existence of a marked arrow
with the prescribed position map. Even with repeated values we can *choose* this map; it
need not be the map of every raw arrow inducing the same doubled system arrow. -/
theorem Infra86Ready.namedCanonical_permitted_iff
    [CategoricalUnbounded K] {Tcoord : Set Cardinal.{u}}
    (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
    (hμ0 : μ0 ∈ Tcoord) (hsub : Tcoord ⊆ T)
    (hcoords : ∀ {μ ν} (hμ : μ ∈ Tcoord) (hν : ν ∈ Tcoord),
      ready.diagramEq hR hW harr hiso (hsub hμ) (hsub hν)
        (ready.doubledCanonicalCoordinate hR (hsub hμ))
        (ready.doubledCanonicalCoordinate hR (hsub hν)))
    {μ ν} (hμ : μ ∈ eligibleTail Tcoord μ0) (hν : ν ∈ eligibleTail Tcoord μ0)
    (f : SystemArrow K S.doubled (ready.canonicalPair hR (hsub hμ.1)).asDoubled
      (ready.canonicalPair hR (hsub hν.1)).asDoubled) :
    let M := ready.canonicalPair hR (hsub hμ.1)
    let N := ready.canonicalPair hR (hsub hν.1)
    let obj := fun {κ} (hκ : κ ∈ eligibleTail Tcoord μ0) =>
      ready.namedCanonicalObject hR hW harr hiso hcoord hμ0 hsub hcoords hκ
    WorkingScheme.NamedPermitted (obj hμ) (obj hν) f ↔
      ∃ a : MarkedArrow K S W P M N, a.asDoubled = f ∧
        a.markMap = (M.realEq.trans (P.arity M.hμ M.X)).trans
          (N.realEq.trans (P.arity N.hμ N.X)).symm := by
  intro M N obj
  let eM := M.realEq.trans (P.arity M.hμ M.X)
  let eN := N.realEq.trans (P.arity N.hμ N.X)
  let up (Q : MarkedPair K S W P) (o : Occurrence K S (W.asSystem Q.hμ Q.Y)) :
      Occurrence K S.doubled Q.asDoubled := ⟨Sum.inr o.1, o.2⟩
  constructor
  · rintro ⟨⟨a, rfl⟩, hn⟩
    have hmark (i : M.bIdx) : a.onY.mapOcc (M.b i) = N.b (eN.symm (eM i)) := by
      have h := congrArg N.toUpper (hn ⟨eM i⟩).symm
      change a.onY.mapOcc (M.b (eM.symm (eM i))) = N.b (eN.symm (eM i)) at h
      simpa only [Equiv.symm_apply_apply] using h
    exact ⟨{ a with markMap := eM.trans eN.symm, preserves_mark := hmark }, rfl, rfl⟩
  · rintro ⟨a, rfl, ha⟩
    refine ⟨⟨a, rfl⟩, fun i => ?_⟩
    have h := a.preserves_mark (eM.symm i.down)
    change a.onY.mapOcc (M.b (eM.symm i.down)) = N.b (a.markMap (eM.symm i.down)) at h
    change a.markMap = eM.trans eN.symm at ha
    rw [ha, Equiv.trans_apply, Equiv.apply_symm_apply] at h
    exact congrArg (up N) h.symm

/-- Choose one chart to the canonical pair for each named realization. In these charts,
even mixed permitted arrows are precisely the positional marked arrows. The charts are
chosen before the arrow, so the same chart works for every arrow incident to an object. -/
theorem Infra86Ready.namedCoordinate_charts
    [CategoricalUnbounded K] {Tcoord : Set Cardinal.{u}}
    (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
    (hμ0 : μ0 ∈ Tcoord) (hsub : Tcoord ⊆ T)
    (hcoords : ∀ {μ ν} (hμ : μ ∈ Tcoord) (hν : ν ∈ Tcoord),
      ready.diagramEq hR hW harr hiso (hsub hμ) (hsub hν)
        (ready.doubledCanonicalCoordinate hR (hsub hμ))
        (ready.doubledCanonicalCoordinate hR (hsub hν))) :
    let V := ready.namedCoordinateScheme hR hW harr hiso hcoord hμ0 hsub
    let can := fun {μ} (hμ : μ ∈ V.eligible) =>
      ready.namedCanonicalObject hR hW harr hiso hcoord hμ0 hsub hcoords hμ
    ∃ chart : ∀ {μ} (hμ : μ ∈ V.eligible) (X : V.Object μ hμ),
        SystemArrow K S.doubled (V.asSystem hμ X) (V.asSystem hμ (can hμ)),
      (∀ μ (hμ : μ ∈ V.eligible) X, V.IsStructIso X (can hμ) (chart hμ X)) ∧
      ∀ {μ ν} (hμ : μ ∈ V.eligible) (hν : ν ∈ V.eligible)
        (X : V.Object μ hμ) (Y : V.Object ν hν) (f : SystemArrow K _
          (V.asSystem hμ X) (V.asSystem hν Y)),
        let M := ready.canonicalPair hR (hsub hμ.1)
        let N := ready.canonicalPair hR (hsub hν.1)
        V.permitted X Y f ↔ ∃ a : MarkedArrow K S W P M N,
          a.markMap = (M.realEq.trans (P.arity M.hμ M.X)).trans
            (N.realEq.trans (P.arity N.hμ N.X)).symm ∧
          (chart hμ X).comp a.asDoubled = f.comp (chart hν Y) := by
  intro V can
  have charts {μ} (hμ : μ ∈ V.eligible) (X : V.Object μ hμ) :
      ∃ c : SystemArrow K _ (V.asSystem hμ X) (V.asSystem hμ (can hμ)),
        V.IsStructIso X (can hμ) c := by
    have hb := (Cardinal.lt_aleph0_of_finite (ULift.{u} (Fin P.n))).trans_le
      (V.eligible_infinite μ hμ)
    obtain ⟨c, hc, _⟩ := WorkingScheme.exists_namedPermitted_iso X (can hμ) hb
    exact ⟨c, hc⟩
  let chart {μ} (hμ : μ ∈ V.eligible) (X : V.Object μ hμ) := (charts hμ X).choose
  have hc {μ} (hμ : μ ∈ V.eligible) (X : V.Object μ hμ) :
      V.IsStructIso X (can hμ) (chart hμ X) := (charts hμ X).choose_spec
  refine ⟨fun hμ X => chart hμ X, fun _ hμ X => hc hμ X, ?_⟩
  intro μ ν hμ hν X Y f M N
  let c := chart hμ X
  let d := chart hν Y
  have pc := V.structural_iso X (can hμ) c (hc hμ X)
  have pd := V.structural_iso Y (can hν) d (hc hν Y)
  have bc := V.isStructIso_bijective X (can hμ) c (hc hμ X)
  let inv := infra79sInvArrow c bc
  have pi : V.permitted (can hμ) X inv := by
    apply V.coherent inv (SystemArrow.refl _) c (V.structural_iso _ _ _ (V.isStructIso_refl _)) pc
    intro v
    ext x
    exact infra_79s_invArrow_right c bc v x
  have law := ready.namedCanonical_permitted_iff hR hW harr hiso hcoord hμ0 hsub hcoords hμ hν
  constructor
  · intro hf
    let g := inv.comp (f.comp d)
    obtain ⟨a, ha, he⟩ := (law g).mp (V.comp _ _ pi (V.comp _ _ hf pd))
    refine ⟨a, he, ?_⟩
    rw [ha]
    apply SystemArrow.ext
    intro v
    ext x
    change d.onVertex v (f.onVertex v (inv.onVertex v (c.onVertex v x))) =
      d.onVertex v (f.onVertex v x)
    rw [infra_79s_invArrow_left c bc]
  · rintro ⟨a, he, hs⟩
    have pa : V.permitted (hμ := hμ) (hν := hν) (can hμ) (can hν) a.asDoubled :=
      (law _).mpr ⟨a, rfl, he⟩
    apply V.coherent f (c.comp a.asDoubled) d (V.comp _ _ pc pa) pd
    intro v
    exact congrArg (fun z => z.onVertex v) hs.symm

end
end AEC
