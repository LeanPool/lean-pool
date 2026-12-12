/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.RightRayArcs
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
public import LeanPool.TopologyByExample.Theorems.Metacompactness

/-!
# A real line with an initial-interval topology on its positive half

The open sets are the usual open subsets of the real line whose nonnegative portion is an
initial segment. The negative arm retains its usual topology.

This file was written by Codex (OpenAI's AI model) working under the direction of David R.
MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- The line with a usual negative arm and a positive arm open downwards. -/
def MixedRay := ℝ

namespace MixedRay

/-- Coordinate identification, continuous from the ordinary real line. -/
def ofReal : ℝ ≃ MixedRay := Equiv.refl _

instance : Nontrivial MixedRay := ofReal.symm.nontrivial
instance : Inhabited MixedRay := ⟨ofReal 0⟩

instance : TopologicalSpace MixedRay where
  IsOpen U := IsOpen (ofReal ⁻¹' U) ∧
    ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → ofReal y ∈ U → ofReal x ∈ U
  isOpen_univ := ⟨isOpen_univ, fun _ _ _ _ _ ↦ trivial⟩
  isOpen_inter S T hS hT := ⟨hS.1.inter hT.1, fun _ _ hx hxy hy ↦
    ⟨hS.2 hx hxy hy.1, hT.2 hx hxy hy.2⟩⟩
  isOpen_sUnion S hS := ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun s hs ↦ (hS s hs).1,
    fun x y hx hxy hy ↦ by
      obtain ⟨s, hs, hys⟩ := mem_sUnion.1 hy
      exact mem_sUnion.2 ⟨s, hs, (hS s hs).2 hx hxy hys⟩⟩

/-- The identity from the usual real line is continuous. -/
theorem continuous_ofReal : Continuous ofReal := continuous_def.2 fun _ hU ↦ hU.1

private theorem open_initial (a : ℝ) : IsOpen (ofReal.symm ⁻¹' Iio a) :=
  ⟨by simpa using (isOpen_Iio : IsOpen (Iio a)), fun _ _ _ hxy hy ↦ hxy.trans_lt hy⟩

instance : T0Space MixedRay := by
  refine ⟨fun x y h ↦ ?_⟩
  apply ofReal.symm.injective
  apply le_antisymm <;> by_contra! hn
  · have he := (inseparable_iff_forall_isOpen.1 h _ (open_initial (ofReal.symm x))).2 hn
    exact lt_irrefl _ he
  · have he := (inseparable_iff_forall_isOpen.1 h _ (open_initial (ofReal.symm y))).1 hn
    exact lt_irrefl _ he

private theorem specializes_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ofReal x ⤳ ofReal y :=
  specializes_iff_forall_open.2 fun _ hU hy ↦ hU.2 hx hxy hy

/-- Nonnegative coordinates are comparable in the specialization order. -/
theorem not_t1Space : ¬ T1Space MixedRay := by
  intro _
  have h := ofReal.injective (specializes_of_nonneg (x := 0) (y := 1) le_rfl zero_le_one).eq
  norm_num at h

instance : HasClosedPoint MixedRay := by
  refine ⟨ofReal (-1), isOpen_compl_iff.mp ⟨?_, ?_⟩⟩
  · change IsOpen (({-1} : Set ℝ)ᶜ)
    exact isClosed_singleton.isOpen_compl
  · intro x y hx _ _ he
    have he' : x = -1 := ofReal.injective he
    linarith

/-- Every real interval keeps its straight arcs in the coarser topology. -/
private theorem arc_image {s : Set ℝ} (hs : Convex ℝ s) : ArcConnectedSpace (ofReal '' s) :=
  arcConnectedSpace_image_of_continuousOn continuous_ofReal.continuousOn ofReal.injective.injOn
    (arcConnectedSpace_of_convex hs)

instance : ArcConnectedSpace MixedRay := by
  have : ArcConnectedSpace ℝ := arcConnectedSpace_of_real_vector_space
  exact arcConnectedSpace_of_continuous_bijective continuous_ofReal
    ofReal.injective ofReal.surjective

instance : LocallyArcConnectedSpace MixedRay := by
  constructor
  intro p U hU hp
  let s := ofReal ⁻¹' U
  let x := ofReal.symm p
  let V := connectedComponentIn s x
  have hx : x ∈ s := by simpa [x, s] using hp
  have ho : IsOpen V := hU.1.connectedComponentIn
  have hVU : V ⊆ s := connectedComponentIn_subset _ _
  refine ⟨ofReal '' V, ⟨by simpa using ho, ?_⟩, ?_, ?_, arc_image ?_⟩
  · intro a b ha hab hb
    have hb' : b ∈ V := ofReal.injective.mem_set_image.mp hb
    apply mem_image_of_mem
    change a ∈ connectedComponentIn s x
    rw [connectedComponentIn_eq hb']
    apply isPreconnected_Icc.subset_connectedComponentIn (s := Icc 0 b) ⟨ha.trans hab, le_rfl⟩
      (fun z hz ↦ hU.2 hz.1 hz.2 (hVU hb'))
    exact ⟨ha, hab⟩
  · exact ⟨x, mem_connectedComponentIn hx, ofReal.apply_symm_apply p⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hVU hz
  · exact isPreconnected_connectedComponentIn.convex

/-- The increasing cover by bounded initial intervals admits no point-finite refinement. -/
theorem not_countablyMetacompactSpace : ¬ CountablyMetacompactSpace MixedRay := by
  classical
  intro hc
  let U (n : ℕ) : Set MixedRay := ofReal.symm ⁻¹' Iio (n : ℝ)
  have hcov : ⋃₀ (range U) = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (ofReal.symm x)
    exact mem_sUnion.2 ⟨U n, mem_range_self n, hn⟩
  obtain ⟨V, hVo, hVcov, hVpf, hVref⟩ := hc.pointFinite_refinement (range U)
    (countable_range _) (by rintro _ ⟨n, rfl⟩; exact open_initial _) hcov
  have hb (v : V) : ∃ n, (v : Set MixedRay) ⊆ U n := by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hVref v v.property
    exact ⟨n, hn⟩
  choose n hn using hb
  let F : Set V := {v | ofReal 0 ∈ (v : Set MixedRay)}
  have hF : F.Finite := hVpf _
  let m := hF.toFinset.sup n
  obtain ⟨v, hv, hmv⟩ := mem_sUnion.1 (hVcov ▸ mem_univ (ofReal (m : ℝ)) :
    ofReal (m : ℝ) ∈ ⋃₀ V)
  have hv0 : ofReal 0 ∈ v := (hVo v hv).2 le_rfl (Nat.cast_nonneg _) hmv
  have hle : n ⟨v, hv⟩ ≤ m := Finset.le_sup (hF.mem_toFinset.2 hv0)
  have hlt : (m : ℝ) < (n ⟨v, hv⟩ : ℝ) := hn ⟨v, hv⟩ hmv
  exact (not_lt_of_ge hle) (by exact_mod_cast hlt)

private theorem euclidean_separated {A B : Set MixedRay} (h : Disjoint (closure A) B) :
    Disjoint (closure (ofReal ⁻¹' A)) (ofReal ⁻¹' B) :=
  (h.preimage ofReal).mono_left (continuous_ofReal.closure_preimage_subset A)

private theorem lift_separation {A B : Set MixedRay} {u v : Set ℝ} (hu : IsOpen u)
    (hv : IsOpen v) (hAu : ofReal ⁻¹' A ⊆ u) (hBv : ofReal ⁻¹' B ⊆ v) (hd : Disjoint u v)
    (hsu : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y ∈ u → x ∈ u)
    (hsv : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y ∈ v → x ∈ v) : SeparatedNhds A B :=
  ⟨ofReal.symm ⁻¹' u, ofReal.symm ⁻¹' v, ⟨by simpa using hu, hsu⟩,
    ⟨by simpa using hv, hsv⟩, fun x hx ↦ hAu (show ofReal (ofReal.symm x) ∈ A by simpa),
    fun x hx ↦ hBv (show ofReal (ofReal.symm x) ∈ B by simpa), hd.preimage ofReal.symm⟩

private theorem separate_with_nonnegative {A B : Set MixedRay}
    (hAB : Disjoint (closure A) B) (hBA : Disjoint (closure B) A)
    {a : ℝ} (ha : 0 ≤ a) (haA : ofReal a ∈ A) : SeparatedNhds A B := by
  have hneg {b : ℝ} (hb : ofReal b ∈ B) : b < 0 := by
    by_contra! hb0
    rcases le_total a b with hab | hba
    · exact disjoint_left.1 hAB
        ((specializes_of_nonneg ha hab).mem_closed isClosed_closure (subset_closure haA)) hb
    · exact disjoint_left.1 hBA
        ((specializes_of_nonneg hb0 hba).mem_closed isClosed_closure (subset_closure hb)) haA
  have hcz : (0 : ℝ) ∉ closure (ofReal ⁻¹' B) := fun hz ↦
    disjoint_left.1 hBA ((specializes_of_nonneg le_rfl ha).mem_closed isClosed_closure
      (continuous_ofReal.closure_preimage_subset B hz)) haA
  have hcl : closure (ofReal ⁻¹' B) ⊆ Iic (0 : ℝ) :=
    closure_minimal (fun x hx ↦ (hneg hx).le) isClosed_Iic
  have hsep : Disjoint (Ici 0) (closure (ofReal ⁻¹' B)) := disjoint_left.2 fun x hx hxB ↦
    hcz ((le_antisymm (hcl hxB) hx) ▸ hxB)
  have hs₁ : Disjoint (closure ((ofReal ⁻¹' A) ∪ Ici 0)) (ofReal ⁻¹' B) := by
    rw [closure_union, isClosed_Ici.closure_eq, disjoint_union_left]
    exact ⟨euclidean_separated hAB, hsep.mono_right subset_closure⟩
  have hs₂ : Disjoint ((ofReal ⁻¹' A) ∪ Ici 0) (closure (ofReal ⁻¹' B)) :=
    disjoint_union_left.2 ⟨(euclidean_separated hBA).symm, hsep⟩
  obtain ⟨u, v, hu, hv, hAu, hBv, hd⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal hs₁ hs₂)
  apply lift_separation hu hv (subset_union_left.trans hAu) hBv hd
  · exact fun _ _ hx _ _ ↦ hAu (Or.inr hx)
  · exact fun _ _ hx hxy hyv ↦ (disjoint_left.1 hd (hAu (Or.inr (hx.trans hxy))) hyv).elim

/-- Separated sets can meet the nonnegative arm on at most one side. -/
instance : CompletelyNormalSpace MixedRay := by
  refine ⟨fun A B hAB hBA ↦ separatedNhds_iff_disjoint.1 ?_⟩
  by_cases ha : ∃ a : ℝ, 0 ≤ a ∧ ofReal a ∈ A
  · obtain ⟨a, ha, haA⟩ := ha
    exact separate_with_nonnegative hAB hBA.symm ha haA
  by_cases hb : ∃ b : ℝ, 0 ≤ b ∧ ofReal b ∈ B
  · obtain ⟨b, hb, hbB⟩ := hb
    exact (separate_with_nonnegative hBA.symm hAB hb hbB).symm
  obtain ⟨u, v, hu, hv, hAu, hBv, hd⟩ := separatedNhds_iff_disjoint.2
    (completely_normal (euclidean_separated hAB) (euclidean_separated hBA.symm).symm)
  apply lift_separation (hu.inter (isOpen_Iio (a := (0 : ℝ)))) (hv.inter isOpen_Iio)
    (fun x hx ↦ ⟨hAu hx, lt_of_not_ge (fun hx0 ↦ ha ⟨x, hx0, hx⟩)⟩)
    (fun x hx ↦ ⟨hBv hx, lt_of_not_ge (fun hx0 ↦ hb ⟨x, hx0, hx⟩)⟩)
    (hd.mono inter_subset_left inter_subset_left)
  · exact fun _ _ hx hxy hy ↦ (not_lt_of_ge (hx.trans hxy) hy.2).elim
  · exact fun _ _ hx hxy hy ↦ (not_lt_of_ge (hx.trans hxy) hy.2).elim

end MixedRay

end TopologyByExample
