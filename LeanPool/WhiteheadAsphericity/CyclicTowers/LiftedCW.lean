/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Vasily Ionin
-/
-- Modified by Lean Pool for this import.
/-
Adapted from OpenAI, https://github.com/openai/math
revision 0a7d702ba75db81ba09de7600adeefcd637588c1
  lean/OAI/AlgebraicTopology/CWComplex/Cover.lean
  lean/OAI/AlgebraicTopology/CWComplex/CoverTopology.lean
Apache License 2.0, see LICENSE distributed with this project.

Modifications for this project: combined the characteristic disk and CW lifting
arguments, reduced imports, adapted to Lean 4.31.0-rc2, used the contractible-domain
lifting lemma in place of local path connectedness for disks, and added the
inverse image subcomplex and application to covering transfer.
-/

module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import TauCeti.Topology.CWComplex.Classical.Covering

/-! Lifting relative CW structures, their cells and subcomplexes along a covering map. -/

@[expose] public section

namespace OAI
noncomputable section
open Set Metric Topology

namespace EilenbergGanea.CoverTopology
variable {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
variable {p : E → X} (cov : IsCoveringMap p)

include cov

/-- A contractible domain admits based covering lifts without a separate
local path-connectivity hypothesis: lift a contraction and reverse its base path. -/
theorem existsUnique_lift_contractible [ContractibleSpace A]
    (f : C(A, X)) (a₀ : A) (e₀ : E) (he : p e₀ = f a₀) :
    ∃! g : C(A,E), g a₀ = e₀ ∧ p ∘ g = f := by
  obtain ⟨a,⟨H⟩⟩ := id_nullhomotopic A
  let β : C(unitInterval,X) := f.comp (H.evalAt a₀).toContinuousMap
  have hβ : β 0 = p e₀ := by
    change f ((H.evalAt a₀) 0) = p e₀
    rw [Path.source]
    exact he.symm
  let β' := cov.liftPath β e₀ hβ
  let e := β' 1
  have he' : p e = f a := by
    have h := congrFun (cov.liftPath_lifts β e₀ hβ) 1
    change p e = β 1 at h
    change p e = f ((H.evalAt a₀) 1) at h
    rw [(H.evalAt a₀).target] at h
    exact h
  let B : C(unitInterval × A,X) := f.comp H.symm.toContinuousMap
  have hB : ∀ z, B (0,z) = p ((ContinuousMap.const A e) z) := by
    intro z
    change f (H.symm (0,z)) = p e
    simpa only [ContinuousMap.Homotopy.apply_zero,ContinuousMap.const_apply] using he'.symm
  let L := cov.liftHomotopy B (ContinuousMap.const A e) hB
  let g : C(A,E) := L.comp ⟨fun z => (1,z),by fun_prop⟩
  have hg : p ∘ g = f := by
    ext z
    change p (g z) = f z
    have h := congrFun (cov.liftHomotopy_lifts B (ContinuousMap.const A e) hB) (1,z)
    change p (g z) = f (H.symm (1,z)) at h
    simpa only [ContinuousMap.Homotopy.apply_one,ContinuousMap.id_apply] using h
  have hbase : g a₀ = e₀ := by
    let k : C(unitInterval,E) := L.comp ⟨fun t => (t,a₀),by fun_prop⟩
    let k' : C(unitInterval,E) := β'.comp ⟨unitInterval.symm,unitInterval.symmHomeomorph.continuous⟩
    have hk : (k : unitInterval → E) = k' := cov.eq_of_comp_eq k.continuous k'.continuous (by
      ext t
      change p (L (t,a₀)) = p (β' (unitInterval.symm t))
      rw [show p (L (t,a₀)) = B (t,a₀) from
        congrFun (cov.liftHomotopy_lifts B (ContinuousMap.const A e) hB) (t,a₀)]
      rw [show p (β' (unitInterval.symm t)) = β (unitInterval.symm t) from
        congrFun (cov.liftPath_lifts β e₀ hβ) (unitInterval.symm t)]
      rfl) 0 (by
        change L (0,a₀) = β' (unitInterval.symm 0)
        rw [unitInterval.symm_zero]
        exact cov.liftHomotopy_zero B (ContinuousMap.const A e) hB a₀)
    have h := congrFun hk 1
    change g a₀ = β' (unitInterval.symm 1) at h
    rw [unitInterval.symm_one] at h
    exact h.trans (cov.liftPath_zero β e₀ hβ)
  refine ⟨g,⟨hbase,hg⟩,?_⟩
  intro k hk
  apply DFunLike.ext'
  exact cov.eq_of_comp_eq k.continuous g.continuous (hk.2.trans hg.symm) a₀
    (hk.1.trans hbase.symm)

end EilenbergGanea.CoverTopology

namespace EilenbergGanea.CWCover

/-- The closed unit disk in the coordinate space of a cell. -/
abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1

/-- The origin of the characteristic disk. -/
def diskCenter (n : ℕ) : Disk n := ⟨0,mem_closedBall_self zero_le_one⟩

instance diskContractible (n : ℕ) : ContractibleSpace (Disk n) :=
  contractibleSpace_closedBall (by norm_num)

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] {p : E → X}

/-- An index for a cell of the specified dimension in the base CW complex. -/
abbrev Cell (n : ℕ) := Topology.RelCWComplex.cell (univ : Set X) n

/-- The characteristic map of a base cell restricted to its closed disk. -/
def characteristic {n : ℕ} (i : Cell (X := X) n) : C(Disk n,X) :=
  ⟨fun z => Topology.RelCWComplex.map n i z.val,
    continuousOn_iff_continuous_domRestrict.mp (Topology.RelCWComplex.continuousOn n i)⟩

/-- A base cell together with a lift of its disk center. -/
abbrev LiftedCell (n : ℕ) := Σ i : Cell (X := X) n, {e : E // p e = characteristic i (diskCenter n)}

variable (cov : IsCoveringMap p)

/-- Lift the characteristic map using the specified lift of its center. -/
noncomputable def cellLift {n : ℕ} (c : LiftedCell (p := p) n) : C(Disk n,E) :=
  (EilenbergGanea.CoverTopology.existsUnique_lift_contractible cov (characteristic c.1)
    (diskCenter n) c.2.val c.2.property).exists.choose

@[simp] theorem cellLift_center {n : ℕ} (c : LiftedCell (p := p) n) :
    cellLift cov c (diskCenter n) = c.2.val :=
  (EilenbergGanea.CoverTopology.existsUnique_lift_contractible cov (characteristic c.1)
    (diskCenter n) c.2.val c.2.property).exists.choose_spec.1

theorem cellLift_project {n : ℕ} (c : LiftedCell (p := p) n) (z : Disk n) :
    p (cellLift cov c z) = characteristic c.1 z :=
  congrFun (EilenbergGanea.CoverTopology.existsUnique_lift_contractible cov (characteristic c.1)
    (diskCenter n) c.2.val c.2.property).exists.choose_spec.2 z

/-- The image of the interior of the disk under the lifted characteristic map. -/
def liftedOpenCell {n : ℕ} (c : LiftedCell (p := p) n) : Set E :=
  cellLift cov c '' {z : Disk n | z.val ∈ ball 0 1}

theorem cellLift_injOn {n : ℕ} (c : LiftedCell (p := p) n) :
    InjOn (cellLift cov c) {z : Disk n | z.val ∈ ball 0 1} := by
  intro z hz w hw he
  apply Subtype.ext
  apply (Topology.RelCWComplex.map n c.1).injOn
  · rwa [Topology.RelCWComplex.source_eq]
  · rwa [Topology.RelCWComplex.source_eq]
  · have h := congrArg p he
    rw [cellLift_project cov c z,cellLift_project cov c w] at h
    exact h

theorem projection_liftedOpenCell {n : ℕ} (c : LiftedCell (p := p) n) :
    p '' liftedOpenCell cov c = Topology.RelCWComplex.openCell n c.1 := by
  ext x
  constructor
  · rintro ⟨e,⟨z,hz,rfl⟩,rfl⟩
    rw [cellLift_project cov c z]
    exact ⟨z.val,hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    let z' : Disk n := ⟨z,ball_subset_closedBall hz⟩
    exact ⟨cellLift cov c z',⟨z',hz,rfl⟩,cellLift_project cov c z'⟩

theorem cellLift_unique {n : ℕ} {c d : LiftedCell (p := p) n}
    (hi : c.1 = d.1) (z : Disk n) (hz : cellLift cov c z = cellLift cov d z) : c = d := by
  have he : (cellLift cov c : Disk n → E) = cellLift cov d :=
    cov.eq_of_comp_eq (cellLift cov c).continuous (cellLift cov d).continuous
      (by ext t; simp only [Function.comp_apply,cellLift_project,hi]) z hz
  have hc : c.2.val = d.2.val := by
    simpa only [cellLift_center] using congrFun he (diskCenter n)
  rcases c with ⟨i,e,he⟩
  rcases d with ⟨j,f,hf⟩
  dsimp at hi hc
  cases hi
  cases hc
  rfl

/-- Every point over a characteristic disk is hit by exactly one lift of that
disk with the specified base cell. -/
theorem exists_cellLift_through {n : ℕ} (i : Cell (X := X) n) (z : Disk n)
    (e : E) (he : p e = characteristic i z) :
    ∃ c : LiftedCell (p := p) n, c.1 = i ∧ cellLift cov c z = e := by
  obtain ⟨f,hfz,hfp⟩ := (EilenbergGanea.CoverTopology.existsUnique_lift_contractible cov
    (characteristic i) z e he).exists
  let c : LiftedCell (p := p) n := ⟨i,f (diskCenter n),congrFun hfp (diskCenter n)⟩
  refine ⟨c,rfl,?_⟩
  have hf : (cellLift cov c : Disk n → E) = f :=
    cov.eq_of_comp_eq (cellLift cov c).continuous f.continuous
      (by ext w; rw [Function.comp_apply,cellLift_project cov c w]; exact (congrFun hfp w).symm)
      (diskCenter n) (cellLift_center cov c)
  rw [hf]
  exact hfz


end EilenbergGanea.CWCover

namespace EilenbergGanea.CWCover

universe u
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] [T2Space X] {p : E → X} (cov : IsCoveringMap p)

/-- The pinned covering-space CW structure on the preimage of the entire base. -/
@[instance_reducible] def cwComplex : CWComplex (univ : Set E) :=
  TauCeti.cwComplexPreimage (univ : Set X) cov

/-- Index a cell of the covering space by its base cell and its lifted center. -/
def liftedCellEquiv (n : ℕ) :
    letI := cwComplex cov
    RelCWComplex.cell (univ : Set E) n ≃ LiftedCell (p := p) n :=
  TauCeti.cellPreimageEquiv (univ : Set X) cov n

/-- The characteristic chart of the lifted cell. -/
def liftedMap {n : ℕ} (c : LiftedCell (p := p) n) : PartialEquiv (Fin n → ℝ) E :=
  letI := cwComplex cov
  RelCWComplex.map n ((liftedCellEquiv cov n).symm c)

theorem liftedMap_cell {n : ℕ} (c : letI := cwComplex cov; RelCWComplex.cell (univ : Set E) n) :
    letI := cwComplex cov
    liftedMap cov (liftedCellEquiv cov n c) = RelCWComplex.map n c := by
  simp only [liftedMap, Equiv.symm_apply_apply]

/-- Both characteristic disks are lifts through the same point over the center. -/
theorem liftedMap_disk {n : ℕ} (c : LiftedCell (p := p) n) (z : Disk n) :
    liftedMap cov c z.val = cellLift cov c z := by
  let := cwComplex cov
  let chart : C(Disk n, E) := ⟨fun w => liftedMap cov c w.val,
    continuousOn_iff_continuous_domRestrict.mp
      (RelCWComplex.continuousOn n ((liftedCellEquiv cov n).symm c))⟩
  have same : (chart : Disk n → E) = cellLift cov c :=
    cov.eq_of_comp_eq chart.continuous (cellLift cov c).continuous
      (funext fun w => (TauCeti.apply_map_cellPreimageEquiv_symm (univ : Set X) cov c
        w.property).trans (cellLift_project cov c w).symm)
      (diskCenter n) ((TauCeti.map_cellPreimageEquiv_symm_zero (univ : Set X) cov c).trans
        (cellLift_center cov c).symm)
  exact congrFun same z

@[simp] theorem liftedMap_image_ball {n : ℕ} (c : LiftedCell (p := p) n) :
    liftedMap cov c '' ball 0 1 = liftedOpenCell cov c := by
  ext e
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,ball_subset_closedBall hz⟩,hz,(liftedMap_disk cov c _).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.val,hz,liftedMap_disk cov c z⟩

end EilenbergGanea.CWCover

namespace EilenbergGanea.CWCover

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] [T2Space X] {p : E → X} (cov : IsCoveringMap p)

/-- The disjoint union of characteristic disks over all dimensions and cells. -/
abbrev CellDisks (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  Σ c : (Σ n, RelCWComplex.cell (univ : Set X) n), Disk c.1

/-- Evaluate the characteristic map on each summand of the disk union. -/
def characteristicSum : CellDisks X → X := fun c => characteristic c.1.2 c.2

omit [T2Space X] in
theorem characteristicSum_continuous : Continuous (characteristicSum (X := X)) :=
  continuous_sigma fun c => (characteristic (X := X) c.2).continuous

omit [T2Space X] in
theorem characteristicSum_surjective : Function.Surjective (characteristicSum (X := X)) := by
  intro x
  have hx : x ∈ ⋃ (n : ℕ) (i : RelCWComplex.cell (univ : Set X) n),
      RelCWComplex.closedCell n i := by rw [CWComplex.union]; trivial
  obtain ⟨n,i,z,hz,rfl⟩ := by simpa only [Set.mem_iUnion,RelCWComplex.closedCell,Set.mem_image]
    using hx
  exact ⟨⟨⟨n,i⟩,⟨z,hz⟩⟩,rfl⟩

/-- The ordinary CW topology is exactly the quotient topology of the disjoint
union of its closed characteristic disks. -/
theorem characteristicSum_quotient : IsQuotientMap (characteristicSum (X := X)) := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨characteristicSum_surjective,fun A => ⟨fun h => h.preimage
    characteristicSum_continuous,?_⟩⟩
  intro hA
  apply (CWComplex.closed (univ : Set X) A (Set.subset_univ A)).mpr
  intro n i
  have hD : IsClosed ((characteristic (X := X) i) ⁻¹' A) :=
    hA.preimage (continuous_sigmaMk (i := (⟨n,i⟩ : Σ n, RelCWComplex.cell (univ : Set X) n)))
  have hcompact : IsCompact ((characteristic (X := X) i) ⁻¹' A) := hD.isCompact
  have he : characteristic i '' (characteristic i ⁻¹' A) = A ∩ RelCWComplex.closedCell n i := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,z.val,z.property,rfl⟩
    · rintro ⟨hx,z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,hx,rfl⟩
  rw [← he]
  exact (hcompact.image (characteristic i).continuous).isClosed

include cov in
omit [CWComplex (univ : Set X)] in
/-- The total space of an ordinary covering of a Hausdorff space is Hausdorff;
no Hausdorff hypothesis is added to the source's definition of K(G,1). -/
theorem t2Space : T2Space E := by
  refine ⟨fun e f hne => ?_⟩
  by_cases h : p e = p f
  · exact cov.isSeparatedMap e f h hne
  · obtain ⟨U,V,hU,hV,he,hf,hd⟩ := t2_separation h
    exact ⟨p ⁻¹' U,p ⁻¹' V,hU.preimage cov.continuous,hV.preimage cov.continuous,
      he,hf,hd.preimage p⟩

end EilenbergGanea.CWCover

namespace EilenbergGanea.CWCover

variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] [T2Space X] {p : E → X} (cov : IsCoveringMap p)

/-- Covering lifts preserve the literal absence of cells in each dimension. -/
theorem cwComplex_cell_isEmpty (n : ℕ) [IsEmpty (Topology.CWComplex.cell (univ : Set X) n)] :
    @IsEmpty (@Topology.CWComplex.cell E _ (univ : Set E) (cwComplex cov) n) := by
  exact ⟨fun c => isEmptyElim (liftedCellEquiv cov n c).1⟩

/-- No cardinality restriction is made in this dimension comparison. -/
theorem cwComplex_dimension_le (d : ℕ)
    (h : ∀ n, d < n → IsEmpty (Topology.CWComplex.cell (univ : Set X) n)) :
    ∀ n, d < n → @IsEmpty (@Topology.CWComplex.cell E _ (univ : Set E) (cwComplex cov) n) := by
  intro n hn
  let := h n hn
  exact cwComplex_cell_isEmpty cov n

end EilenbergGanea.CWCover
end
end OAI


namespace CyclicTowers.Topology
noncomputable section
open Set _root_.Topology OAI.EilenbergGanea.CWCover
universe u

variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
  [CWComplex (Set.univ : Set X)] [T2Space X] {p : E → X}

/-- In the lifted CW structure the inverse image of a subcomplex consists of
precisely the lifts of the selected base cells. -/
def liftedSubcomplex (hp : IsCoveringMap p) (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    letI := cwComplex hp
    CWComplex.Subcomplex (Set.univ : Set E) := by
  letI := cwComplex hp
  let J := fun n => {c : RelCWComplex.cell (univ : Set E) n |
    (liftedCellEquiv hp n c).1 ∈ S.I n}
  refine { carrier := p ⁻¹' (S : Set X)
           I := J
           closed' := S.closed'.preimage hp.continuous
           union' := ?_ }
  rw [Set.empty_union]
  have hS : ⋃ n, ⋃ i : S.I n, RelCWComplex.openCell (C := Set.univ) n i.val = (S : Set X) :=
    CWComplex.Subcomplex.union
  ext e
  change e ∈ (⋃ n, ⋃ j : J n, RelCWComplex.map n j.val '' Metric.ball 0 1) ↔ p e ∈ (S : Set X)
  rw [← hS]
  constructor
  · intro h
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨j,h⟩ := Set.mem_iUnion.mp h
    let i := liftedCellEquiv hp n j.val
    have hu : p e ∈ RelCWComplex.openCell n i.1 := by
      rw [← projection_liftedOpenCell hp i, ← liftedMap_image_ball, liftedMap_cell]
      exact ⟨e,h,rfl⟩
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨⟨i.1,j.property⟩,hu⟩⟩
  · intro h
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨j,z,hz,he⟩ := Set.mem_iUnion.mp h
    let w : Disk n := ⟨z,Metric.ball_subset_closedBall hz⟩
    obtain ⟨c,hc,hw⟩ := exists_cellLift_through hp j.val w e he.symm
    let d := (liftedCellEquiv hp n).symm c
    have hJ : d ∈ J n := by
      change (liftedCellEquiv hp n ((liftedCellEquiv hp n).symm c)).1 ∈ S.I n
      rw [Equiv.apply_symm_apply, hc]
      exact j.property
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr
      ⟨⟨d,hJ⟩, z,hz, (liftedMap_disk hp c w).trans hw⟩⟩

/-- Transfer the geometric conclusions from the constructed lifted CW
subcomplex along a surjective contractible covering of the ambient complex. -/
theorem corollary_of_contractible_cover (hp : IsCoveringMap p) (hs : Function.Surjective p)
    [ContractibleSpace E] (hd : DimLETwo (Set.univ : Set X))
    (S : CWComplex.Subcomplex (Set.univ : Set X)) (h : SubcomplexOfContractibleInputs.{u}) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker := by
  let : T2Space E := t2Space hp
  let := cwComplex hp
  have he : DimLETwo (Set.univ : Set E) := cwComplex_dimension_le hp 2 hd
  exact corollary_1_2 hp hs he S (liftedSubcomplex hp S) rfl h

end
end CyclicTowers.Topology
