/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Vasily Ionin
-/
/-
Adapted from OpenAI, https://github.com/openai/math
revision 0a7d702ba75db81ba09de7600adeefcd637588c1
  lean/OAI/AlgebraicTopology/CWComplex/Cover.lean
  lean/OAI/AlgebraicTopology/CWComplex/CoverTopology.lean
Apache License 2.0, see LICENSE distributed with this project.

Modifications for this project: combined the characteristic disk and CW lifting
arguments, reduced imports, adapted to Lean 4.31.0-rc2, used the contractible-domain
lifting lemma in place of local path connectedness for disks, and added the
inverse image subcomplex and application to Corollary 1.2.
-/

module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Topology
public import Mathlib.Analysis.Normed.Module.Convex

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
def diskCenter (n : ℕ) : Disk n := ⟨0,by simp⟩

instance diskContractible (n : ℕ) : ContractibleSpace (Disk n) :=
  contractibleSpace_closedBall (by norm_num)

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] {p : E → X} (cov : IsCoveringMap p)

/-- An index for a cell of the specified dimension in the base CW complex. -/
abbrev Cell (n : ℕ) := Topology.RelCWComplex.cell (univ : Set X) n

/-- The characteristic map of a base cell restricted to its closed disk. -/
def characteristic {n : ℕ} (i : Cell (X := X) n) : C(Disk n,X) :=
  ⟨fun z => Topology.RelCWComplex.map n i z.val,
    continuousOn_iff_continuous_domRestrict.mp (Topology.RelCWComplex.continuousOn n i)⟩

/-- A base cell together with a lift of its disk center. -/
abbrev LiftedCell (n : ℕ) := Σ i : Cell (X := X) n, {e : E // p e = characteristic i (diskCenter n)}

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

end EilenbergGanea.CWCover

namespace EilenbergGanea.CWCover
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] [T2Space X]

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

variable {p : E → X} (cov : IsCoveringMap p)

omit [T2Space X] in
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


/-- The pulled-back weak topology can be proved before constructing the
lifted CW structure: openness is detected by the actual lifted disks. -/
theorem isOpen_of_cellLift_preimages {A : Set E}
    (hA : ∀ n (c : LiftedCell (p := p) n), IsOpen (cellLift cov c ⁻¹' A)) : IsOpen A := by
  apply isOpen_iff_mem_nhds.mpr
  intro e he
  let s := cov.isLocalHomeomorph.localInverseAt e
  let B : Set X := s.source ∩ s ⁻¹' A
  have hp (x : E) : s.symm x = p x := congrFun (cov.isLocalHomeomorph.localInverseAt_symm e) x
  have hB : IsOpen B := by
    apply characteristicSum_quotient.isOpen_preimage.mp
    rw [isOpen_sigma_iff]
    rintro ⟨n,i⟩
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change characteristic i z ∈ B at hz
    obtain ⟨c,hci,hcz⟩ := exists_cellLift_through cov i z (s (characteristic i z))
      (cov.isLocalHomeomorph.apply_localInverseAt_of_mem hz.1)
    let W := cellLift cov c ⁻¹' A ∩ cellLift cov c ⁻¹' s.target
    have hW : IsOpen W := (hA n c).inter (s.open_target.preimage (cellLift cov c).continuous)
    have hzW : z ∈ W := by
      change cellLift cov c z ∈ A ∧ cellLift cov c z ∈ s.target
      rw [hcz]
      exact ⟨hz.2,s.map_source hz.1⟩
    apply Filter.mem_of_superset (hW.mem_nhds hzW)
    intro w hw
    have hw₁ : s.symm (cellLift cov c w) = characteristic i w := by
      rw [hp,cellLift_project cov c w,hci]
    have hw₂ : s (characteristic i w) = cellLift cov c w := by
      rw [← hw₁]
      exact s.right_inv hw.2
    change characteristic i w ∈ s.source ∧ s (characteristic i w) ∈ A
    constructor
    · rw [← hw₁]; exact s.map_target hw.2
    · rw [hw₂]; exact hw.1
  have hU : IsOpen (s.target ∩ p ⁻¹' B) := s.open_target.inter (hB.preimage cov.continuous)
  have heU : e ∈ s.target ∩ p ⁻¹' B := by
    refine ⟨cov.isLocalHomeomorph.self_mem_localInverseAt_target,?_,?_⟩
    · exact cov.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    · change s (p e) ∈ A
      simpa only [s,cov.isLocalHomeomorph.localInverseAt_apply_self] using he
  apply Filter.mem_of_superset (hU.mem_nhds heU)
  rintro x ⟨hx,hxB⟩
  have hx' : s (p x) = x := by rw [← hp]; exact s.right_inv hx
  exact hx' ▸ hxB.2

theorem isOpen_iff_cellLift_preimages {A : Set E} :
    IsOpen A ↔ ∀ n (c : LiftedCell (p := p) n), IsOpen (cellLift cov c ⁻¹' A) :=
  ⟨fun h _ c => h.preimage (cellLift cov c).continuous,isOpen_of_cellLift_preimages cov⟩

end EilenbergGanea.CWCover

namespace EilenbergGanea.CWCover
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] {p : E → X} (cov : IsCoveringMap p)

/-- Extend the genuine lifted characteristic disk outside its domain only so
that it can be used in Mathlib's ordinary `PartialEquiv` CW convention. -/
def liftedMapFun {n : ℕ} (c : LiftedCell (p := p) n) (z : Fin n → ℝ) : E :=
  open scoped Classical in
  if h : z ∈ closedBall 0 1 then cellLift cov c ⟨z,h⟩ else c.2.val

theorem liftedMapFun_disk {n : ℕ} (c : LiftedCell (p := p) n) (z : Disk n) :
    liftedMapFun cov c z.val = cellLift cov c z := by
  simp only [liftedMapFun,dite_eq_left z.property]

theorem liftedMapFun_continuousOn {n : ℕ} (c : LiftedCell (p := p) n) :
    ContinuousOn (liftedMapFun cov c) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert! (cellLift cov c).continuous using 1
  ext z
  exact liftedMapFun_disk cov c z

/-- The real inverse chart is obtained by projecting to the ordinary base
chart. It is not chosen by an abstract set-theoretic inverse. -/
def liftedMap {n : ℕ} (c : LiftedCell (p := p) n) : PartialEquiv (Fin n → ℝ) E where
  toFun := liftedMapFun cov c
  invFun := fun e => (RelCWComplex.map n c.1).symm (p e)
  source := ball 0 1
  target := liftedOpenCell cov c
  map_source' := by
    intro z hz
    let z' : Disk n := ⟨z,ball_subset_closedBall hz⟩
    exact ⟨z',hz,(liftedMapFun_disk cov c z').symm⟩
  map_target' := by
    rintro e ⟨z,hz,rfl⟩
    rw [cellLift_project cov c z]
    change (RelCWComplex.map n c.1).symm (RelCWComplex.map n c.1 z.val) ∈ ball 0 1
    rw [(RelCWComplex.map n c.1).left_inv (by rwa [RelCWComplex.source_eq])]
    exact hz
  left_inv' := by
    intro z hz
    let z' : Disk n := ⟨z,ball_subset_closedBall hz⟩
    rw [show liftedMapFun cov c z = cellLift cov c z' from liftedMapFun_disk cov c z']
    rw [cellLift_project cov c z']
    exact (RelCWComplex.map n c.1).left_inv (by rwa [RelCWComplex.source_eq])
  right_inv' := by
    rintro e ⟨z,hz,rfl⟩
    rw [cellLift_project cov c z]
    change liftedMapFun cov c ((RelCWComplex.map n c.1).symm
      (RelCWComplex.map n c.1 z.val)) = _
    rw [(RelCWComplex.map n c.1).left_inv (by rwa [RelCWComplex.source_eq])]
    exact liftedMapFun_disk cov c z

@[simp] theorem liftedMap_source {n : ℕ} (c : LiftedCell (p := p) n) :
    (liftedMap cov c).source = ball 0 1 := rfl

@[simp] theorem liftedMap_target {n : ℕ} (c : LiftedCell (p := p) n) :
    (liftedMap cov c).target = liftedOpenCell cov c := rfl

theorem liftedMap_continuousOn_symm {n : ℕ} (c : LiftedCell (p := p) n) :
    ContinuousOn (liftedMap cov c).symm (liftedMap cov c).target := by
  apply (RelCWComplex.continuousOn_symm n c.1).comp cov.continuous.continuousOn
  intro e he
  rcases he with ⟨z,hz,rfl⟩
  rw [cellLift_project cov c z]
  apply (RelCWComplex.map n c.1).map_source
  rwa [RelCWComplex.source_eq]

theorem liftedOpenCells_disjoint {n m : ℕ} (c : LiftedCell (p := p) n)
    (d : LiftedCell (p := p) m) (hne : (⟨n, c⟩ : Σ k, LiftedCell (p := p) k) ≠ ⟨m, d⟩) :
    Disjoint (liftedOpenCell cov c) (liftedOpenCell cov d) := by
  apply Set.disjoint_left.mpr
  rintro e ⟨z,hz,he⟩ ⟨w,hw,he'⟩
  have hbase : (⟨n,c.1⟩ : Σ k, Cell (X := X) k) = ⟨m,d.1⟩ := by
    by_contra h
    apply Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne h)
      (show p e ∈ RelCWComplex.openCell n c.1 from ?_)
      (show p e ∈ RelCWComplex.openCell m d.1 from ?_)
    · rw [← he,cellLift_project cov c z]; exact ⟨z.val,hz,rfl⟩
    · rw [← he',cellLift_project cov d w]; exact ⟨w.val,hw,rfl⟩
  have hnm : n = m := congrArg Sigma.fst hbase
  subst m
  have hci : c.1 = d.1 := by simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using hbase
  have hzw : z = w := by
    apply Subtype.ext
    apply (RelCWComplex.map n c.1).injOn
    · rwa [RelCWComplex.source_eq]
    · rwa [RelCWComplex.source_eq]
    · have h := congrArg p (he.trans he'.symm)
      rw [cellLift_project cov c z,cellLift_project cov d w] at h
      change RelCWComplex.map n c.1 z.val = RelCWComplex.map n d.1 w.val at h
      simpa only [hci] using h
  subst w
  have hcd : c = d := cellLift_unique cov hci z (he.trans he'.symm)
  exact hne (congrArg (fun c => Sigma.mk n c) hcd)

include cov in
omit [CWComplex (univ : Set X)] in
/-- The total space of an ordinary covering of a Hausdorff space is Hausdorff;
no Hausdorff hypothesis is added to the source's definition of K(G,1). -/
theorem t2Space [T2Space X] : T2Space E := by
  refine ⟨fun e f hne => ?_⟩
  by_cases h : p e = p f
  · exact cov.isSeparatedMap e f h hne
  · obtain ⟨U,V,hU,hV,he,hf,hd⟩ := t2_separation h
    exact ⟨p ⁻¹' U,p ⁻¹' V,hU.preimage cov.continuous,hV.preimage cov.continuous,
      he,hf,hd.preimage p⟩

end EilenbergGanea.CWCover

namespace EilenbergGanea.CWCover
open scoped unitInterval
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] {p : E → X} (cov : IsCoveringMap p)

/-- The continuous linear contraction of the characteristic disk to its center. -/
def diskContraction (n : ℕ) : C(unitInterval × Disk n,Disk n) where
  toFun tz := ⟨(1 - (tz.1 : ℝ)) • tz.2.val,
    (convex_closedBall (0 : Fin n → ℝ) 1).smul_mem_of_zero_mem (by simp) tz.2.property
      ⟨sub_nonneg.mpr tz.1.property.2,by linarith [tz.1.property.1]⟩⟩
  continuous_toFun := (by fun_prop : Continuous (fun tz : unitInterval × Disk n =>
    (1 - (tz.1 : ℝ)) • tz.2.val)).subtype_mk _

@[simp] theorem diskContraction_zero (n : ℕ) (z : Disk n) : diskContraction n (0,z) = z := by
  apply Subtype.ext
  simp [diskContraction]

@[simp] theorem diskContraction_one (n : ℕ) (z : Disk n) :
    diskContraction n (1,z) = diskCenter n := by
  apply Subtype.ext
  simp [diskContraction,diskCenter]

/-- The covering space pulled back along the characteristic disk. -/
abbrev CellPullback {n : ℕ} (i : Cell (X := X) n) :=
  {ez : E × Disk n // p ez.1 = characteristic i ez.2}

/-- The homotopy on the pullback obtained by contracting its disk coordinate. -/
def cellPullbackHomotopy {n : ℕ} (i : Cell (X := X) n) :
    C(unitInterval × CellPullback (p := p) i,X) :=
  (characteristic i).comp ((diskContraction n).comp
    ⟨fun tz => (tz.1,tz.2.val.2),by fun_prop⟩)

/-- Project a point of the pullback to its point upstairs in the original cover. -/
def cellPullbackStart {n : ℕ} (i : Cell (X := X) n) : C(CellPullback (p := p) i,E) :=
  ⟨fun ez => ez.val.1,by fun_prop⟩

theorem cellPullbackHomotopy_zero {n : ℕ} (i : Cell (X := X) n) (ez : CellPullback (p := p) i) :
    cellPullbackHomotopy i (0,ez) = p (cellPullbackStart i ez) := by
  change characteristic i (diskContraction n (0,ez.val.2)) = p ez.val.1
  rw [diskContraction_zero]
  exact ez.property.symm

/-- Transport a point in the pullback to a point above the disk center. -/
def cellEndpoint {n : ℕ} (i : Cell (X := X) n) : C(CellPullback (p := p) i,E) :=
  (cov.liftHomotopy (cellPullbackHomotopy i) (cellPullbackStart i)
    (cellPullbackHomotopy_zero i)).comp ⟨fun ez => (1,ez),by fun_prop⟩

theorem cellEndpoint_project {n : ℕ} (i : Cell (X := X) n)
    (ez : CellPullback (p := p) i) :
    p (cellEndpoint cov i ez) = characteristic i (diskCenter n) := by
  have h := congrFun (cov.liftHomotopy_lifts (cellPullbackHomotopy i)
    (cellPullbackStart i) (cellPullbackHomotopy_zero i)) (1,ez)
  change p (cellEndpoint cov i ez) = characteristic i (diskContraction n (1,ez.val.2)) at h
  simpa only [diskContraction_one] using h

/-- The sheet-coordinate of a point on a lifted characteristic disk is
continuous, including along the disk's nonembedded attaching boundary. -/
def cellSheet {n : ℕ} (i : Cell (X := X) n) :
    C(CellPullback (p := p) i,{e : E // p e = characteristic i (diskCenter n)}) where
  toFun ez := ⟨cellEndpoint cov i ez,cellEndpoint_project cov i ez⟩
  continuous_toFun := (cellEndpoint cov i).continuous.subtype_mk _

/-- Sheet coordinates identify the actual origin of the unique lifted disk. -/
theorem cellSheet_lift {n : ℕ} (c : LiftedCell (p := p) n) (z : Disk n) :
    cellSheet cov c.1 ⟨(cellLift cov c z,z),cellLift_project cov c z⟩ = c.2 := by
  let ez : CellPullback (p := p) c.1 := ⟨(cellLift cov c z,z),cellLift_project cov c z⟩
  let f : C(unitInterval,E) := (cellLift cov c).comp
    ((diskContraction n).comp ⟨fun t => (t,z),by fun_prop⟩)
  let g : C(unitInterval,E) := (cov.liftHomotopy (cellPullbackHomotopy c.1)
    (cellPullbackStart c.1) (cellPullbackHomotopy_zero c.1)).comp
      ⟨fun t => (t,ez),by fun_prop⟩
  have he : (f : unitInterval → E) = g := cov.eq_of_comp_eq f.continuous g.continuous (by
    ext t
    change p (cellLift cov c (diskContraction n (t,z))) =
      p (cov.liftHomotopy (cellPullbackHomotopy c.1) (cellPullbackStart c.1)
        (cellPullbackHomotopy_zero c.1) (t,ez))
    rw [cellLift_project cov c]
    exact (congrFun (cov.liftHomotopy_lifts (cellPullbackHomotopy c.1)
      (cellPullbackStart c.1) (cellPullbackHomotopy_zero c.1)) (t,ez)).symm) 0 (by
    change cellLift cov c (diskContraction n (0,z)) =
      cov.liftHomotopy (cellPullbackHomotopy c.1) (cellPullbackStart c.1)
        (cellPullbackHomotopy_zero c.1) (0,ez)
    rw [diskContraction_zero,cov.liftHomotopy_zero]
    rfl)
  apply Subtype.ext
  change g 1 = c.2.val
  rw [← he]
  change cellLift cov c (diskContraction n (1,z)) = c.2.val
  rw [diskContraction_one,cellLift_center]

end EilenbergGanea.CWCover

namespace EilenbergGanea.CWCover
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] {p : E → X} (cov : IsCoveringMap p)
variable [T2Space X]

/-- A compact subset meets only finitely many sheets over each fixed closed
characteristic disk. Boundary points are included; the cell need not be regular. -/
theorem finite_touchingSheets {n : ℕ} (i : Cell (X := X) n) {K : Set E} (hK : IsCompact K) :
    {y : {e : E // p e = characteristic i (diskCenter n)} |
      ∃ z : Disk n, cellLift cov ⟨i,y⟩ z ∈ K}.Finite := by
  let S : Set (CellPullback (p := p) i) := {ez | ez.val.1 ∈ K}
  have hS : IsCompact S := by
    apply Subtype.isCompact_iff.mpr
    have he : Subtype.val '' S = (K ×ˢ Set.univ) ∩
        {ez : E × Disk n | p ez.1 = characteristic i ez.2} := by
      ext ez
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨⟨hw,trivial⟩,w.property⟩
      · rintro ⟨⟨hK,_⟩,he⟩
        exact ⟨⟨ez,he⟩,hK,rfl⟩
    rw [he]
    exact (hK.prod isCompact_univ).inter_right
      (isClosed_eq (cov.continuous.comp continuous_fst)
        ((characteristic i).continuous.comp continuous_snd))
  let : DiscreteTopology {e : E // p e = characteristic i (diskCenter n)} :=
    (cov (characteristic i (diskCenter n))).1
  have hfin : (cellSheet cov i '' S).Finite :=
    isCompact_iff_finite.mp (hS.image (cellSheet cov i).continuous)
  apply hfin.subset
  rintro y ⟨z,hz⟩
  refine ⟨⟨(cellLift cov ⟨i,y⟩ z,z),cellLift_project cov ⟨i,y⟩ z⟩,hz,?_⟩
  exact cellSheet_lift cov ⟨i,y⟩ z

end EilenbergGanea.CWCover


namespace EilenbergGanea.CWCover
universe u
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] [T2Space X]
variable {p : E → X} (cov : IsCoveringMap p)

omit [T2Space X] in
@[simp] theorem liftedMap_image_disk {n : ℕ} (c : LiftedCell (p := p) n) :
    liftedMap cov c '' closedBall 0 1 = Set.range (cellLift cov c) := by
  ext e
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,(liftedMapFun_disk cov c ⟨z,hz⟩).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,z.property,liftedMapFun_disk cov c z⟩

omit [T2Space X] in
@[simp] theorem liftedMap_image_ball {n : ℕ} (c : LiftedCell (p := p) n) :
    liftedMap cov c '' ball 0 1 = liftedOpenCell cov c :=
  (liftedMap cov c).image_source_eq_target

/-- Compactness of the lifted boundary supplies the actual closure-finiteness
axiom, without assuming a locally finite or finite-cell classifying complex. -/
theorem lifted_mapsTo (n : ℕ) (c : LiftedCell (p := p) n) :
    ∃ J : Π m, Finset (LiftedCell (p := p) m),
      MapsTo (liftedMap cov c) (sphere 0 1)
        (⋃ (m < n) (j ∈ J m), liftedMap cov j '' closedBall 0 1) := by
  classical
  let K : Set E := liftedMap cov c '' sphere 0 1
  have hK : IsCompact K := (isCompact_sphere (0 : Fin n → ℝ) 1).image_of_continuousOn
    ((liftedMapFun_continuousOn cov c).mono sphere_subset_closedBall)
  obtain ⟨I,hI⟩ := CWComplex.mapsTo' n c.1
  let J (m : ℕ) : Finset (LiftedCell (p := p) m) := (I m).biUnion (fun i =>
    (finite_touchingSheets cov i hK).toFinset.image (fun y => ⟨i,y⟩))
  refine ⟨J,?_⟩
  intro z hz
  have hb := hI hz
  obtain ⟨m,hm,i,hi,w,hw,he⟩ := by
    simpa only [Set.mem_iUnion,Set.mem_image] using hb
  have he' : p (liftedMap cov c z) = characteristic i ⟨w,hw⟩ := by
    change p (liftedMapFun cov c z) = _
    have hzD : z ∈ closedBall (0 : Fin n → ℝ) 1 :=
      mem_closedBall.mpr (mem_sphere.mp hz).le
    rw [liftedMapFun_disk cov c ⟨z,hzD⟩]
    exact (cellLift_project cov c ⟨z,hzD⟩).trans he.symm
  obtain ⟨d,hdi,hdw⟩ := exists_cellLift_through cov i ⟨w,hw⟩ (liftedMap cov c z) he'
  have hdJ : d ∈ J m := by
    rcases d with ⟨j,y⟩
    dsimp at hdi
    subst j
    apply Finset.mem_biUnion.mpr
    refine ⟨i,hi,Finset.mem_image.mpr ⟨y,?_,rfl⟩⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨w,hw⟩,hdw ▸ ⟨z,hz,rfl⟩⟩
  exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨hm,Set.mem_iUnion.mpr
    ⟨d,Set.mem_iUnion.mpr ⟨hdJ,w,hw,(liftedMapFun_disk cov d ⟨w,hw⟩).trans hdw⟩⟩⟩⟩

/-- Every ordinary CW structure lifts through any covering, with exactly the
actual sheets times the base cells as cell indices. -/
@[instance_reducible] def cwComplex : CWComplex (univ : Set E) where
  cell := LiftedCell (p := p)
  map := fun _ c => liftedMap cov c
  source_eq := fun _ _ => rfl
  continuousOn := fun _ c => liftedMapFun_continuousOn cov c
  continuousOn_symm := fun _ c => liftedMap_continuousOn_symm cov c
  pairwiseDisjoint' := by
    intro a _ b _ hab
    simpa only [liftedMap_image_ball] using liftedOpenCells_disjoint cov a.2 b.2 hab
  mapsTo' := lifted_mapsTo cov
  closed' := by
    intro A _ hA
    apply isOpen_compl_iff.mp
    apply isOpen_of_cellLift_preimages cov
    intro n c
    have h := (hA n c).preimage (cellLift cov c).continuous
    have he : cellLift cov c ⁻¹' (A ∩ liftedMap cov c '' closedBall 0 1) =
        cellLift cov c ⁻¹' A := by
      rw [liftedMap_image_disk,Set.preimage_inter]
      simp only [Set.preimage_range,Set.inter_univ]
    rw [he] at h
    exact h.isOpen_compl
  union' := by
    apply Set.eq_univ_of_forall
    intro e
    obtain ⟨⟨⟨n,i⟩,z⟩,hz⟩ := characteristicSum_surjective (p e)
    obtain ⟨c,_,hc⟩ := exists_cellLift_through cov i z e hz.symm
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨c,z.val,z.property,
      (liftedMapFun_disk cov c z).trans hc⟩⟩

end EilenbergGanea.CWCover


namespace EilenbergGanea.CWCover
universe u
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] [T2Space X]
variable {p : E → X} (cov : IsCoveringMap p)

/-- Covering lifts preserve the literal absence of cells in each dimension. -/
theorem cwComplex_cell_isEmpty (n : ℕ) [IsEmpty (Topology.CWComplex.cell (univ : Set X) n)] :
    @IsEmpty (@Topology.CWComplex.cell E _ (univ : Set E) (cwComplex cov) n) := by
  change IsEmpty (LiftedCell (p := p) n)
  infer_instance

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
  let J := fun n => {c : LiftedCell (p := p) n | c.1 ∈ S.I n}
  refine { carrier := p ⁻¹' (S : Set X)
           I := J
           closed' := S.closed'.preimage hp.continuous
           union' := ?_ }
  rw [Set.empty_union]
  have hS : ⋃ n, ⋃ i : S.I n, RelCWComplex.openCell (C := Set.univ) n i.val = (S : Set X) :=
    CWComplex.Subcomplex.union
  ext e
  change e ∈ (⋃ n, ⋃ j : J n, liftedMap hp j.val '' Metric.ball 0 1) ↔ p e ∈ (S : Set X)
  rw [← hS]
  constructor
  · intro h
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨j,h⟩ := Set.mem_iUnion.mp h
    have hu : p e ∈ RelCWComplex.openCell n j.val.1 := by
      rw [← projection_liftedOpenCell hp j.val]
      exact ⟨e, (liftedMap_image_ball hp j.val) ▸ h, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨⟨j.val.1,j.property⟩,hu⟩⟩
  · intro h
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨j,z,hz,he⟩ := Set.mem_iUnion.mp h
    let w : Disk n := ⟨z,Metric.ball_subset_closedBall hz⟩
    obtain ⟨c,hc,hw⟩ := exists_cellLift_through hp j.val w e he.symm
    have hJ : c ∈ J n := by
      change c.1 ∈ S.I n
      rw [hc]
      exact j.property
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr
      ⟨⟨c,hJ⟩, z,hz, (liftedMapFun_disk hp c w).trans hw⟩⟩

/-- Conditional Corollary 1.2 with the lifted CW structure constructed here.
Only the base has an input CW structure. The supplied surjective covering with
contractible total space witnesses asphericity of the ambient complex. -/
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
