/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.DiskPort
public import LeanPool.WhiteheadAsphericity.CyclicTowers.CWStage
public import LeanPool.WhiteheadAsphericity.CyclicTowers.Pullback
/-! Homotopy extension along the stages of a relative CW complex. -/

@[expose] public section

open Set Topology Metric
open scoped unitInterval

/-!
# Homotopy extension for finite relative CW structures

Apply disk homotopy extension at every cell and glue the resulting maps
into the space of paths along the relative skeleta. The finite relative CW
structure supplies the homotopy-extension input for `Restoration`, which
records the fiber hypotheses of the Lean pullback construction.
-/

namespace CyclicTowers.CWStage

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem disk_step {n : ℕ} (f : C(Disk n, Y)) (h : C(Boundary n, C(I, Y)))
    (zero : ∀ b, h b 0 = f (DiskHEP.boundaryInclusion n b)) :
    ∃ k : C(Disk n,C(I,Y)), (∀ v, k v 0 = f v) ∧
      (∀ b, k (DiskHEP.boundaryInclusion n b) = h b) := by
  let side := h.uncurry.comp ContinuousMap.prodSwap
  let K := DiskHEP.extend f side zero
  refine ⟨(K.comp ContinuousMap.prodSwap).curry,DiskHEP.extend_zero f side zero,?_⟩
  intro b
  apply ContinuousMap.ext
  intro t
  exact DiskHEP.extend_side f side zero t b

variable [T2Space X] [CompactSpace X]

theorem skeleton_extension (C : Set X) {D : Set X}
    [RelCWComplex C D] [RelCWComplex.FiniteType C] (f : C(X, Y))
    (h : C(I × D, Y)) (zero : ∀ d, h (0, d) = f d.val) (n : ℕ) :
    ∃ g : C(Skel C n,C(I,Y)), (∀ x, g x 0 = f x.val) ∧
      ∀ (x : Skel C n) (hx : x.val ∈ D) (t : I), g x t = h (t,⟨x.val,hx⟩) := by
  induction n with
  | zero =>
    have inc : Skel C 0 ⊆ D := by
      unfold Skel
      rw [Nat.cast_zero,RelCWComplex.skeletonLT_zero_eq_base]
    let r : C(Skel C 0,D) := ⟨fun x => ⟨x.val,inc x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
    exact ⟨(h.comp ContinuousMap.prodSwap).curry.comp r,
      fun x => zero (r x),fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨g,g0,gb⟩ := ih
    let disk (i : RelCWComplex.cell C n) : C(Disk n,Y) :=
      ⟨fun v => f (charSkel n i v).val,
        f.continuous.comp (continuous_subtype_val.comp (charSkel n i).continuous)⟩
    let wall (i : RelCWComplex.cell C n) := g.comp (boundarySkel n i)
    have compat (i : RelCWComplex.cell C n) (b : Boundary n) :
        wall i b 0 = disk i (DiskHEP.boundaryInclusion n b) := g0 (boundarySkel n i b)
    choose k k0 kb using fun i => disk_step (disk i) (wall i) (compat i)
    have glue (i : RelCWComplex.cell C n) (b : Boundary n) :
        k i ⟨b,sphere_subset_closedBall b.2⟩ = g (boundarySkel n i b) := kb i b
    refine ⟨extendSkel n g k glue,?_,?_⟩
    · intro x
      obtain ⟨a,rfl⟩ := stageQuot_surjective n x
      rcases a with y|⟨i,v⟩
      · exact (DFunLike.congr_fun (extendSkel_prior n g k glue y) 0).trans (g0 y)
      · exact (DFunLike.congr_fun (extendSkel_disk n g k glue i v) 0).trans (k0 i v)
    · intro x hx t
      let y : Skel C n := ⟨x.val, (RelCWComplex.skeletonLT C n).base_subset hx⟩
      exact (DFunLike.congr_fun (extendSkel_prior n g k glue y) t).trans (gb y hx t)

omit [CompactSpace X] in
/-- The finite-dimensional hypothesis supplies an actual stage containing
all cells. This includes the case of no relative cells. -/
theorem final_stage (C : Set X) {D : Set X} [RelCWComplex C D]
    [fin : RelCWComplex.FiniteDimensional C] : ∃ n : ℕ, C ⊆ Skel C n := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp
    fin.eventually_isEmpty_cell
  refine ⟨n,?_⟩
  intro x hx
  have huu : D ∪ ⋃ m, ⋃ i : RelCWComplex.cell C m, RelCWComplex.closedCell m i = C :=
    RelCWComplex.union
  rw [← huu] at hx
  rcases hx with hx|hx
  · exact (RelCWComplex.skeletonLT C n).base_subset hx
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  have lt : m+1 ≤ n := by
    by_contra! h
    exact (hn m (by omega)).false i
  have le : (m : ℕ∞) + 1 ≤ n := by exact_mod_cast lt
  exact RelCWComplex.skeletonLT_mono le (RelCWComplex.closedCell_subset_skeletonLT m i hi)

/-- Homotopy extension for an arbitrary target and a compact Hausdorff
source carrying a finite relative CW structure with base D. -/
theorem homotopy_extension {D : Set X} [RelCWComplex (univ : Set X) D]
    [RelCWComplex.Finite (univ : Set X)] (f : C(X, Y))
    (h : C(I × D, Y)) (zero : ∀ d, h (0, d) = f d.val) :
    ∃ H : C(I × X,Y), (∀ x, H (0,x) = f x) ∧ ∀ t (d : D), H (t,d.val) = h (t,d) := by
  obtain ⟨n,hn⟩ := final_stage (univ : Set X)
  let r : C(X, Skel (univ : Set X) n) :=
    ⟨fun x => ⟨x,hn (mem_univ x)⟩,continuous_id.subtype_mk _⟩
  obtain ⟨g,g0,gb⟩ := skeleton_extension univ f h zero n
  exact ⟨(g.comp r).uncurry.comp ContinuousMap.prodSwap,fun x => g0 (r x),
    fun t d => gb (r d.val) d.property t⟩

end CyclicTowers.CWStage

namespace CyclicTowers.Pullback.Restoration

variable {Y Z B W : Type*}
  [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace W]
  [CompactSpace W] [T2Space W] [T2Space Y] [T2Space Z]
  {q : C(Y, B)} {s : C(Z, B)} {b : B} {r : C(W, Y)} {p : C(W, Z)}
  [RelCWComplex (univ : Set W) {w | s (p w) = b}] [RelCWComplex.Finite (univ : Set W)]

/-- The finite relative CW version of `Restoration.homotopy_equiv`. -/
theorem homotopy_equiv_cw (R : Restoration q s b r p) (ca : ContractibleSpace (Fiber q b)) :
    ∃ e : ContinuousMap.HomotopyEquiv W Z, e.toFun = p := by
  apply R.homotopy_equiv _ ca
  exact fun h h0 => CWStage.homotopy_extension (D := {w | s (p w) = b})
    (ContinuousMap.id W) h h0

theorem contractible_cw (R : Restoration q s b r p)
    (ca : ContractibleSpace (Fiber q b)) [ContractibleSpace Z] : ContractibleSpace W := by
  obtain ⟨e,_⟩ := R.homotopy_equiv_cw ca
  exact e.contractibleSpace

end CyclicTowers.Pullback.Restoration
