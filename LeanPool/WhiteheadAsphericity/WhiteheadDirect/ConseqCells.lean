/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCube
public import LeanPool.WhiteheadAsphericity.CyclicTowers.DiskPort

/-!
# Extending a contraction one dimension at a time

If a map on the lower skeleton has already been homotoped to a constant,
extend that homotopy across every disk. What remains on a disk is constant
on its boundary, so the corresponding homotopy group is precisely the
obstruction. The quotient topology of the attachment allows any number
of cells in one dimension.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Topology.Homotopy
noncomputable section
namespace WhiteheadDirect.Cells
universe u v
variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

open TwoSphere in
/-- Contract a disk map relative to its whole boundary, using the
cubical definition of homotopy groups. This includes dimension zero. -/
theorem disk_relative (y : Y) (hp : Subsingleton (π_ n Y y))
    (f : C(Disk n, Y)) (hb : ∀ z : Disk n, ‖z.val‖ = 1 → f z = y) :
    f.HomotopicRel (ContinuousMap.const _ y) {z | ‖z.val‖ = 1} := by
  let g : Ω^ (Fin n) Y y := ⟨f.comp pack, fun z hz => hb (pack z)
    (by simpa only [mem_sphere, dist_zero_right] using pack_rim hz)⟩
  have hh : GenLoop.Homotopic g GenLoop.const :=
    Quotient.exact (hp.elim (⟦g⟧ : π_ n Y y) ⟦GenLoop.const⟧)
  obtain ⟨H⟩ := hh
  refine ⟨{ toFun := fun p => H (p.1, unpack p.2)
            continuous_toFun := H.continuous.comp
              (continuous_fst.prodMk (unpack.continuous.comp continuous_snd))
            map_zero_left := ?_
            map_one_left := fun z => H.apply_one (unpack z)
            prop' := ?_ }⟩
  · intro z
    exact (H.apply_zero (unpack z)).trans (congrArg f (pack_unpack z))
  · intro t z hz
    have hr : z.val ∈ sphere 0 1 := by rw [mem_sphere,dist_zero_right]; exact hz
    exact (H.eq_fst t (unpack_rim hr)).trans (congrArg f (pack_unpack z))

open CyclicTowers.DiskHEP in
/-- The attaching map obtained by restricting the characteristic disk to its boundary. -/
def attach (a : Attachment X J n) (j : J) : C(Boundary n,a.lower) :=
  ⟨fun b => ⟨a.chart j (boundaryInclusion n b), a.boundary _ _ (by
      change ‖b.val‖ = 1
      simpa only [mem_sphere,dist_zero_right] using b.property)⟩,
    ((a.chart j).continuous.comp (boundaryInclusion n).continuous).subtype_mk _⟩

/-- Fill the cylinder on a single disk. The prescribed tracks on its
boundary are followed by a stationary second half. -/
theorem disk_step (a : Attachment X J n) (j : J) (f : C(X, Y)) (y : Y)
    (hp : Subsingleton (π_ n Y y))
    (H : (f.comp (incl a.lower)).Homotopy (ContinuousMap.const _ y)) :
    ∃ K : (f.comp (a.chart j)).Homotopy (ContinuousMap.const _ y),
      ∀ (t : I) (z : Disk n) (hz : ‖z.val‖ = 1), K (t,z) =
        (H.trans (.refl _)) (t,⟨a.chart j z, a.boundary j z hz⟩) := by
  let d := f.comp (a.chart j)
  let wall : C(I × CyclicTowers.DiskHEP.Boundary n,Y) :=
    ⟨fun p => H (p.1, attach a j p.2), H.continuous.comp
      (continuous_fst.prodMk ((attach a j).continuous.comp continuous_snd))⟩
  have hz : ∀ b, wall (0,b) = d (CyclicTowers.DiskHEP.boundaryInclusion n b) :=
    fun b => H.apply_zero (attach a j b)
  let ext := CyclicTowers.DiskHEP.extend d wall hz
  let g : C(Disk n,Y) := ⟨fun z => ext (1,z),ext.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  let L : d.Homotopy g :=
    { toFun := ext
      continuous_toFun := ext.continuous
      map_zero_left := CyclicTowers.DiskHEP.extend_zero d wall hz
      map_one_left := fun _ => rfl }
  have side (t : I) (z : Disk n) (hz' : ‖z.val‖ = 1) :
      L (t,z) = H (t,⟨a.chart j z, a.boundary j z hz'⟩) :=
    CyclicTowers.DiskHEP.extend_side d wall hz t
      ⟨z.val,by rw [mem_sphere, dist_zero_right]; exact hz'⟩
  have last (z : Disk n) (hz' : ‖z.val‖ = 1) : g z = y :=
    (side 1 z hz').trans (H.apply_one _)
  obtain ⟨R⟩ := disk_relative y hp g last
  refine ⟨L.trans R.toHomotopy, ?_⟩
  intro t z hz'
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split
  · exact side _ z hz'
  · exact (R.eq_fst _ (show z ∈ {w : Disk n | ‖w.val‖ = 1} from hz')).trans (last z hz')

/-- Compatible data on the skeleton and disks descend through the actual
CW attachment, with no compactness condition on the whole space. -/
theorem glue (a : Attachment X J n) (l : C(a.lower, Y)) (d : J → C(Disk n, Y))
    (h : ∀ j (z : Disk n) (hz : ‖z.val‖ = 1),
      d j z = l ⟨a.chart j z, a.boundary j z hz⟩) :
    ∃ g : C(X,Y), (∀ x : a.lower, g x.val = l x) ∧ ∀ j z, g (a.chart j z) = d j z := by
  let u : C(a.Rep,Y) :=
    ⟨Sum.elim l (fun p => d p.1 p.2),
      continuous_sum_dom.mpr ⟨l.continuous, continuous_sigma fun j => (d j).continuous⟩⟩
  let q : C(a.Rep,X) := ⟨a.q,a.quotient.continuous⟩
  have hq : IsQuotientMap q := a.quotient
  have low (p : a.Rep) (hp : a.q p ∈ a.lower) : u p = l ⟨a.q p,hp⟩ := by
    rcases p with x | ⟨j,z⟩
    · rfl
    · have he := (a.radius_eq_one_iff _).mpr hp
      change a.radius (a.chart j z) = 1 at he
      rw [a.radius_chart] at he
      exact h j z he
  have hf : Function.FactorsThrough u q := by
    intro p r he
    change a.q p = a.q r at he
    by_cases hp : a.q p ∈ a.lower
    · have hr : a.q r ∈ a.lower := he ▸ hp
      exact (low p hp).trans ((congrArg l (Subtype.ext he)).trans (low r hr).symm)
    have hr : a.q r ∉ a.lower := he ▸ hp
    rcases p with x | ⟨j,z⟩
    · exact (hp x.property).elim
    rcases r with x | ⟨k,w⟩
    · exact (hr x.property).elim
    have hz := lt_of_le_of_ne (Attachment.disk_norm_le z) (fun h => hp (a.boundary j z h))
    have hw := lt_of_le_of_ne (Attachment.disk_norm_le w) (fun h => hr (a.boundary k w h))
    obtain ⟨rfl,rfl⟩ := a.disjoint j k z w hz hw he
    rfl
  exact ⟨hq.lift u hf,
    fun x => DFunLike.congr_fun (hq.lift_comp u hf) (.inl x),
    fun j z => DFunLike.congr_fun (hq.lift_comp u hf) (.inr ⟨j,z⟩)⟩

/-- Extend across all cells of the given dimension by gluing maps into
the path space. The shortened lower homotopy is common to all disks. -/
theorem attachment_step (a : Attachment X J n) (f : C(X, Y)) (y : Y)
    (hp : Subsingleton (π_ n Y y))
    (h : (f.comp (incl a.lower)).Homotopic (ContinuousMap.const _ y)) :
    f.Homotopic (ContinuousMap.const _ y) := by
  obtain ⟨H⟩ := h
  choose K hk using fun j => disk_step a j f y hp H
  let L := H.trans (.refl _)
  let l := (L.toContinuousMap.comp ContinuousMap.prodSwap).curry
  let d (j : J) := ((K j).toContinuousMap.comp ContinuousMap.prodSwap).curry
  obtain ⟨g,hl,hd⟩ := glue a l d
    (fun j z hz => ContinuousMap.ext fun t => hk j t z hz)
  let A := g.uncurry.comp ContinuousMap.prodSwap
  refine ⟨{ toFun := A
            continuous_toFun := A.continuous
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    rcases p with w | ⟨j,z⟩
    · exact (DFunLike.congr_fun (hl w) 0).trans (L.apply_zero w)
    · exact (DFunLike.congr_fun (hd j z) 0).trans ((K j).apply_zero z)
  · intro x
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    rcases p with w | ⟨j,z⟩
    · exact (DFunLike.congr_fun (hl w) 1).trans (L.apply_one w)
    · exact (DFunLike.congr_fun (hd j z) 1).trans ((K j).apply_one z)

theorem contract_from_stage (m : ℕ) (A : Stage.{u})
    (hd : ∀ k : ℕ, m < k → IsEmpty (RelCWComplex.cell A.carrier k))
    (f : C(A.carrier,Y)) (y : Y) (hp : ∀ k : ℕ, k ≤ m → Subsingleton (π_ k Y y)) :
    f.Homotopic (ContinuousMap.const _ y) := by
  induction m generalizing A with
  | zero =>
    let := A.internal
    apply attachment_step (actualAttachment 0 hd) f y (hp 0 le_rfl)
    have he : f.comp (incl (actualAttachment 0 hd).lower) = ContinuousMap.const _ y := by
      apply ContinuousMap.ext
      intro z
      have hh : z.val ∈ (CWComplex.skeletonLT (univ : Set A.carrier) 0 : Set A.carrier) :=
        z.property
      rw [CWComplex.skeletonLT_zero_eq_empty] at hh
      exact False.elim hh
    exact he ▸ ContinuousMap.Homotopic.refl _
  | succ m ih =>
    let := A.internal
    apply attachment_step (actualAttachment (m+1) hd) f y (hp _ le_rfl)
    let S := CWComplex.skeletonLT (univ : Set A.carrier) (↑(m+1 : ℕ))
    let B := subspaceStage (E := A.carrier) A.dim S
    refine ih B ?_ _ (fun k hk => hp k (Nat.le_succ_of_le hk))
    intro k hk
    constructor
    intro i
    have hi : i.val ∈ (CWComplex.skeletonLT (univ : Set A.carrier) (↑(m+1 : ℕ))).I k := i.property
    have hi' := (Set.ext_iff.mp
      (RelCWComplex.skeletonLT_I (univ : Set A.carrier) (↑(m+1 : ℕ)) k) i.val).mp hi
    have hlt : (k : ℕ∞) < ↑(m+1 : ℕ) := hi'
    exact (not_lt.mpr (show (↑(m+1 : ℕ) : ℕ∞) ≤ k by exact_mod_cast Nat.succ_le_of_lt hk)) hlt

/-- A path connected two-dimensional CW complex with trivial first and
second homotopy groups at one point contracts by explicit disk extensions. -/
theorem contractible [PathConnectedSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (x : X)
    (h1 : Subsingleton (π_ 1 X x)) (h2 : Subsingleton (π_ 2 X x)) : ContractibleSpace X := by
  let A : Stage := { ambient := X, carrier := univ, dim := hd }
  let f : C(A.carrier,X) := incl univ
  have hp (k : ℕ) (hk : k ≤ 2) : Subsingleton (π_ k X x) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton
    · exact h1
    · exact h2
  have hh := contract_from_stage 2 A hd f x hp
  let e : C(X,A.carrier) := ⟨fun z => ⟨z,trivial⟩,continuous_id.subtype_mk _⟩
  exact (contractible_iff_id_nullhomotopic X).mpr ⟨x,hh.comp (.refl e)⟩

end WhiteheadDirect.Cells
