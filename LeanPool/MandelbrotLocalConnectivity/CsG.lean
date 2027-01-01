/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CsF
public import LeanPool.MandelbrotLocalConnectivity.CsB

/-!
# The scales, and lifts of gaps, for the frame of a tower

GENERATED from `closed_part` in `MLC/SurfaceTrimD.lean` and section 13 of `MLC/SurfaceTrimE.lean`
by `notes-review/tests/count/gen_cs.py`, except `FineS` and `exists_fineS`.
`FineS` has no field about the primary disks: in the tower the counted part of a lift starts at
its LAST visit to a primary disk. What mentions the leaves (`triv_low`, the walk) is not here.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S isOpen_S S_mono)
open MLC.Surf.Strips (exists_min Vt_mono Vt_sub_Vc Vc_sub_Vt convex_S)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ}

/--
The scales of the construction: `t₀` for the fixed collars, `η` for the errors, `t` for the thin
disks. Compare `Surf.Fine`.
-/
structure FineS (R : FrameS F x₀ K n) (U : Set ℂ) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ)
    (t₀ η t : ℝ) : Prop where
  thin : ThinS R U h P t₀
  pos : 0 < t
  le_η : 2 * t ≤ η
  η_le : 4 * η ≤ t₀
  /-- preimages of the disks in the annular covers are low or high -/
  sep : ∀ i j, ∀ z ∈ S (h i), P i z ∈ Vt (K 0) P (2 * t) j → z.im < η ∨ h i - η < z.im

variable [NeZero p] {R : FrameS F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

namespace StripsS
variable (T : StripsS R U h P)
include T

lemma exists_fineS {t₀ : ℝ} (H : ThinS R U h P t₀) {η : ℝ} (hη : 0 < η) (hη' : 4 * η ≤ t₀) :
    ∃ t, FineS R U h P t₀ η t :=
  by
  obtain ⟨t₁, ht₁, h1⟩ := T.sep hη
  refine
    ⟨min t₁ η / 2, H, by positivity, by linarith [min_le_right t₁ η], hη',
      fun i j z hz h5 => h1 i j z hz (Vt_mono ?_ j h5)⟩
  linarith [min_le_left t₁ η]

omit T [NeZero p] in
/-- the part of a disk of the frame over a compact subset of `B_i` is closed -/
lemma closed_part (Y : R.Disk) {C : Set ℂ} (hC : IsCompact C) (hCW : C ⊆ R.W Y.val.1) :
    IsClosed (Y.val.2 ∩ ft F 0 n ⁻¹' C) :=
  by
  have hg : Continuous (ft F 0 n) := ft_cont' R.dbl 0 n
  refine isClosed_of_closure_subset fun y hy => ?_
  have h3 : y ∈ ft F 0 n ⁻¹' C :=
    (hC.isClosed.preimage hg).closure_subset (closure_mono inter_subset_right hy)
  refine ⟨?_, h3⟩
  have h4 : IsOpen (connectedComponentIn (ft F 0 n ⁻¹' R.W Y.val.1) y) :=
    ((R.nbds.cell _).isOpen.preimage hg).connectedComponentIn
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hy _ h4 (mem_connectedComponentIn (hCW h3))
  obtain ⟨u, hu, h1⟩ := Y.property
  have h5 : Y.val.2 = connectedComponentIn (ft F 0 n ⁻¹' R.W Y.val.1) w := by
    have h6 := hw'.1; rw [← h1] at h6 ⊢; exact connectedComponentIn_eq h6
  rw [h5, ← connectedComponentIn_eq hw]; exact mem_connectedComponentIn (hCW h3)

omit [NeZero p] in
/-- Lifts through the universal covering `P i`. -/
lemma lift_P {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (i : ZMod p)
    {J : Set E'} (hJ : Convex ℝ J) (hJo : IsOpen J) {γ : E' → ℂ} (hγ : ContinuousOn γ J)
    (hm : ∀ y ∈ J, γ y ∈ U \ ⋃ j, K 0 j) {c : E'} (hc : c ∈ J) {z : ℂ} (hz : z ∈ S (h i))
    (hzc : P i z = γ c) :
    ∃ φ : E' → ℂ,
      ContinuousOn φ J ∧ (∀ y ∈ J, φ y ∈ S (h i)) ∧ (∀ y ∈ J, P i (φ y) = γ y) ∧ φ c = z :=
  by
  classical
  obtain ⟨hm', hcov⟩ := (T.cov i).cover
  obtain ⟨G, h1, h2⟩ :=
    exists_lift₀ hcov hJ hJo
      ⟨fun y : J => (⟨γ y, hm y y.property⟩ : ↥(U \ ⋃ j, K 0 j)),
        (continuousOn_iff_continuous_domRestrict.1 hγ).subtype_mk _⟩
      ⟨c, hc⟩ (e := ⟨z, hz⟩) (Subtype.ext hzc)
  refine
    ⟨fun y => if hy : y ∈ J then (G ⟨y, hy⟩).val else z, ?_, fun y hy => ?_, fun y hy => ?_,
      ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact
      (continuous_subtypeVal.comp G.continuous).congr fun y => by simp [Set.domRestrict]
  · simp only [hy, dite_true]; exact (G ⟨y, hy⟩).property
  · simp only [hy, dite_true]; exact congrArg Subtype.val (h2 ⟨y, hy⟩)
  · simp [hc, h1]

omit [NeZero p] in
lemma P_unique {A : Type*} [TopologicalSpace A] (i : ZMod p) {s : Set A}
    (hs : IsPreconnected s) {φ ψ : A → ℂ} (hφ : ContinuousOn φ s) (hψ : ContinuousOn ψ s)
    (hφm : ∀ y ∈ s, φ y ∈ S (h i)) (hψm : ∀ y ∈ s, ψ y ∈ S (h i))
    (he : ∀ y ∈ s, P i (φ y) = P i (ψ y)) {c : A} (hc : c ∈ s) (h0 : φ c = ψ c) :
    EqOn φ ψ s := by
  obtain ⟨hm', hcov⟩ := (T.cov i).cover
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  have h3 :=
    hcov.eq_of_comp_eq (g₁ := fun y : s => (⟨φ y, hφm y y.property⟩ : S (h i))) (g₂ := fun y : s =>
      ⟨ψ y, hψm y y.property⟩) ((continuousOn_iff_continuous_domRestrict.1 hφ).subtype_mk _)
      ((continuousOn_iff_continuous_domRestrict.1 hψ).subtype_mk _)
      (by funext y; exact Subtype.ext (he y y.property)) ⟨c, hc⟩ (Subtype.ext h0)
  exact fun y hy => congrArg Subtype.val (congrFun h3 ⟨y, hy⟩)

end StripsS

omit [NeZero p] in
lemma disk_over (Y : R.Disk) {z : ℂ} (hz : z ∈ Y.val.2) : ft F 0 n z ∈ R.W Y.val.1 := by
  obtain ⟨u, hu, h1⟩ := Y.property; rw [← h1] at hz;
  exact (connectedComponentIn_subset _ _ hz : z ∈ ft F 0 n ⁻¹' R.W Y.val.1)

omit [NeZero p] in
lemma disk_open (Y : R.Disk) : IsOpen Y.val.2 := by
  obtain ⟨u, hu, h1⟩ := Y.property; rw [← h1]
  exact ((R.nbds.cell _).isOpen.preimage (ft_cont' R.dbl 0 n)).connectedComponentIn

omit [NeZero p] in
lemma disk_comp (Y : R.Disk) {z : ℂ} (hz : z ∈ Y.val.2) :
    Y.val.2 = connectedComponentIn (ft F 0 n ⁻¹' R.W Y.val.1) z :=
  by
  obtain ⟨u, hu, h1⟩ := Y.property
  have h2 := hz
  rw [← h1] at h2
  exact h1.symm.trans (connectedComponentIn_eq h2)

omit [NeZero p] in
/-- Disks that share a point coincide. -/
lemma disk_unique {Y Y' : R.Disk} {z : ℂ} (h1 : z ∈ Y.val.2) (h2 : z ∈ Y'.val.2) : Y = Y' := by
  have h3 : Y.val.1 = Y'.val.1 := by
    by_contra hne; exact disjoint_left.1 (R.nbds.disj _ _ hne) (disk_over Y h1) (disk_over Y' h2)
  refine Subtype.ext (Prod.ext h3 ?_)
  rw [disk_comp Y h1, disk_comp Y' h2, h3]

section Gaps
variable (T : StripsS R U h P) {t₀ η t : ℝ} (H : FineS R U h P t₀ η t)
include T H

omit [NeZero p] T in
lemma FineS.Vc_sub (j : ZMod p) : Vc (K 0) P t j ⊆ R.W j ∩ U :=
  (Strips.Vc_sub_Vt (by linarith [H.le_η, H.η_le, H.pos]) j).trans (H.thin.sub j)

omit [NeZero p] T in
/-- a point is in some closed thin disk iff its image is -/
lemma inDisk_iff {z : ℂ} : (∃ Y, InDiskS R P t Y z) ↔ ft F 0 n z ∈ ⋃ j, Vc (K 0) P t j := by
  constructor
  · rintro ⟨Y, -, h2⟩; exact mem_iUnion.2 ⟨_, h2⟩
  · intro h1
    obtain ⟨j, h1⟩ := mem_iUnion.1 h1
    have h2 := (H.Vc_sub j h1).1
    exact ⟨R.disk j z h2, mem_connectedComponentIn (F := ft F 0 n ⁻¹' R.W j) h2, h1⟩

omit [NeZero p] T H in
lemma mem_base {z : ℂ} (h1 : ft F 0 n z ∈ U) (h2 : ∀ Y, ¬InDiskS R P t Y z)
    (H : FineS R U h P t₀ η t) : ft F 0 n z ∈ U \ ⋃ j, K 0 j :=
  by
  refine ⟨h1, fun h3 => ?_⟩
  obtain ⟨j, h3⟩ := mem_iUnion.1 h3
  obtain ⟨Y, hY⟩ := (inDisk_iff H).2 (mem_iUnion.2 ⟨j, .inl h3⟩)
  exact h2 Y hY

omit [NeZero p] in
/-- An end of a gap lies on the boundary circle of its disk. -/
lemma bdry (C : CoversS R h P t₀) {γ : ℝ → ℂ} {y₀ : ℝ} (hγ : ContinuousAt γ y₀) {Y : R.Disk}
    (hY : InDiskS R P t Y (γ y₀)) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 y₀)
    (hfree : ∀ᶠ y in l, ∀ Y', ¬InDiskS R P t Y' (γ y)) :
    ∃ z ∈ S (h Y.val.1), z.im = t ∧ C.Q Y z = γ y₀ :=
  by
  have ht := H.pos
  have h1 := H.le_η
  have h2 := H.η_le
  have hS0 : S t₀ ⊆ S (h Y.val.1) := S_mono (by linarith [H.thin.lt Y.val.1, H.thin.pos])
  have hnot : ft F 0 n (γ y₀) ∉ Vt (K 0) P t Y.val.1 := fun h3 =>
    by
    have ho : IsOpen (Y.val.2 ∩ ft F 0 n ⁻¹' Vt (K 0) P t Y.val.1) :=
      (disk_open Y).inter
        (((T.cov _).collar.nhd t ht (by linarith [H.thin.lt Y.val.1])).preimage
          (ft_cont' R.dbl 0 n))
    obtain ⟨y, hy, hy'⟩ :=
      (hfree.and (hl (hγ.eventually_mem (ho.mem_nhds ⟨hY.1, h3⟩)))).exists
    exact hy Y ⟨hy'.1, Strips.Vt_sub_Vc _ hy'.2⟩
  have hT : γ y₀ ∉ TnS F K n := fun h3 =>
    hnot (.inl ((R.nbds.inter Y.val.1).subset ⟨disk_over Y hY.1, h3⟩))
  have h4 : γ y₀ ∈ C.Q Y '' S t₀ := by
    rw [C.low Y t₀ H.thin.pos le_rfl]; exact ⟨⟨hY.1, Strips.Vc_sub_Vt (by linarith) _ hY.2⟩, hT⟩
  obtain ⟨z, hz, h5⟩ := h4
  have h6 : P Y.val.1 z = ft F 0 n (γ y₀) := by rw [← h5, C.g_Q Y z (hS0 hz)]
  have h7 := ((T.low_c H.thin (by linarith) hz).1 (h6 ▸ hY.2)).2
  refine ⟨z, hS0 hz, le_antisymm h7 (le_of_not_gt fun h8 => hnot ?_), h5⟩
  rw [← h6]; exact .inr ⟨z, ⟨hz.1, h8⟩, rfl⟩

omit [NeZero p] H in
/-- Lifts of a curve in `U_N \ g⁻¹(𝒦)` to the annular cover at the disk where it starts. -/
lemma lift_Q (C : CoversS R h P t₀) {γ : ℝ → ℂ} {J : Set ℝ} (hJ : Convex ℝ J)
    (hJo : IsOpen J) (hγ : ContinuousOn γ J) (hm : ∀ y ∈ J, ft F 0 n (γ y) ∈ U \ ⋃ j, K 0 j)
    {Y : R.Disk} {c : ℝ} (hc : c ∈ J) {z : ℂ} (hz : z ∈ S (h Y.val.1)) (hzc : C.Q Y z = γ c) :
    ∃ φ, LiftOnS h C.Q Y γ J φ ∧ φ c = z :=
  by
  obtain ⟨φ, h1, h2, h3, h4⟩ :=
    T.lift_P Y.val.1 hJ hJo ((ft_cont' R.dbl 0 n).comp_continuousOn hγ) hm hc hz
      (by rw [← C.g_Q Y z hz, hzc]; rfl)
  refine ⟨φ, ⟨h1, h2, ?_⟩, h4⟩
  exact
    lift_unique (StripsS.cov' R) hJ.isPreconnected ((C.cont Y).comp h1 h2) hγ
      (fun y hy => (C.g_Q Y _ (h2 y hy)).trans (h3 y hy))
      (fun y hy => by rw [C.g_Q Y _ (h2 y hy), h3 y hy]; exact (hm y hy).2) hc
      (by rw [h4, hzc])

omit [NeZero p] in
/--
**Trivial or not**: the lift of a gap ends on the circle where it starts, and then the disk is the
same, or it ends high.
-/
lemma gap_end (C : CoversS R h P t₀) {γ : ℝ → ℂ} {d : ℝ} (hγ : ContinuousAt γ d)
    {Y Y' : R.Disk} (hY' : InDiskS R P t Y' (γ d)) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 d)
    (hfree : ∀ᶠ y in l, ∀ Y', ¬InDiskS R P t Y' (γ y)) {w : ℂ} (hw : w ∈ S (h Y.val.1))
    (hwd : C.Q Y w = γ d) : (Y' = Y ∧ w.im = t) ∨ h Y.val.1 - η < w.im :=
  by
  have ht := H.pos
  have h1 := H.le_η
  have h2 := H.η_le
  have hP : P Y.val.1 w = ft F 0 n (γ d) := by rw [← hwd, C.g_Q Y w hw]
  have h3 : P Y.val.1 w ∈ Vc (K 0) P t Y'.val.1 := hP ▸ hY'.2
  rcases H.sep _ _ w hw (Strips.Vc_sub_Vt (by linarith) _ h3) with h4 | h4
  · left
    have hw0 : w ∈ S t₀ := ⟨hw.1, by linarith⟩
    obtain ⟨h5, h6⟩ := (T.low_c H.thin (by linarith) hw0).1 h3
    have h7 : γ d ∈ Y.val.2 :=
      by
      have : C.Q Y w ∈ C.Q Y '' S t₀ := ⟨w, hw0, rfl⟩
      rw [C.low Y t₀ H.thin.pos le_rfl, hwd] at this; exact this.1.1
    have h8 := disk_unique hY'.1 h7
    subst h8
    obtain ⟨z, hz, hzt, hzd⟩ := bdry T H C hγ hY' hl hfree
    have h9 : P Y'.val.1 z = P Y'.val.1 w := by rw [← C.g_Q _ z hz, hzd, hP]
    refine ⟨rfl, ?_⟩
    rw [← hzt];
    exact
      (T.cov _).collar.height ⟨hz.1, by rw [hzt]; linarith [H.thin.lt Y'.val.1]⟩
        (S_mono (H.thin.lt _).le hw0) h9
  · exact .inr h4

omit [NeZero p] T H in
/-- Near a point of a disk the curve meets no other disk. -/
lemma near_disk {γ : ℝ → ℂ} {y₀ : ℝ} (hγ : ContinuousAt γ y₀) {Y : R.Disk}
    (hY : InDiskS R P t Y (γ y₀)) : ∀ᶠ y in 𝓝 y₀, ∀ Y', InDiskS R P t Y' (γ y) → Y' = Y :=
  (hγ.eventually_mem ((disk_open Y).mem_nhds hY.1)).mono fun _ hy _ hY' =>
    disk_unique hY'.1 hy

end Gaps

end MLC.Ct
