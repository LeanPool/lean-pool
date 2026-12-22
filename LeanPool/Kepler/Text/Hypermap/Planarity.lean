/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: WalkupOrbits, Planarity
module

public import LeanPool.Kepler.Text.Hypermap.Defs

/-!
# Walkup Orbits, Component Decompositions, and Degenerate Identities

Orbit and component analysis under hypermap walkup operations ported from
Flyspeck `hypermap/hypermap.hl`.
-/

@[expose] public section

/-! ### Section: `WalkupOrbits` -/
section
namespace Kepler.Text

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

/-- A nondegenerate dart whose node successor lies outside its edge orbit. -/
def IsEdgeMerge (H : Hypermap α) (x : α) : Prop := H.DartNondegenerate x ∧ H.nodeMap x ∉ H.edge x
/-- A nondegenerate dart whose node successor lies inside its edge orbit. -/
def IsEdgeSplit (H : Hypermap α) (x : α) : Prop := H.DartNondegenerate x ∧ H.nodeMap x ∈ H.edge x

theorem edge_eq_of_mem (H : Hypermap α) (hy : y ∈ H.edge x) : H.edge x = H.edge y :=
  (orbitMap_eq_of_mem H.edgeMap_permutes hy).symm

theorem node_eq_of_mem (H : Hypermap α) (hy : y ∈ H.node x) : H.node x = H.node y :=
  (orbitMap_eq_of_mem H.nodeMap_permutes hy).symm

theorem face_eq_of_mem (H : Hypermap α) (hy : y ∈ H.face x) : H.face x = H.face y :=
  (orbitMap_eq_of_mem H.faceMap_permutes hy).symm

/-- Euler characteristic of the hypermap minus twice its number of connected components. -/
noncomputable def planarIndex (H : Hypermap α) : ℤ :=
  H.numberOfEdges + H.numberOfNodes + H.numberOfFaces - H.darts.card - 2 * H.numberOfComponents

theorem planar_iff_planarIndex_eq_zero (H : Hypermap α) : H.Planar ↔ H.planarIndex = 0 := by
  unfold Planar planarIndex; omega

theorem planarIndex_eq_zero_of_darts_card_eq_zero (H : Hypermap α)
    (h : H.darts.card = 0) : H.planarIndex = 0 := by
  have hd : H.darts = ∅ := Finset.card_eq_zero.mp h
  have ho : ∀ f : Equiv.Perm α, setOfOrbits H.darts f = ∅ := fun f => by ext u; simp [setOfOrbits,
    hd]
  have hc : H.setPartComponents H.darts = ∅ := by ext u; simp [setPartComponents, hd]
  simp [planarIndex, numberOfEdges, numberOfNodes, numberOfFaces, numberOfComponents,
    edgeSet, nodeSet, faceSet, setOfComponents, ho, hc, h]

theorem setOfComponents_shift (H : Hypermap α) :
    H.setOfComponents = H.shift.setOfComponents := by
  have hcc : ∀ x, H.combComponent x = H.shift.combComponent x := fun x => by
    ext y
    exact exists_congr fun p => exists_congr fun n =>
      and_congr Iff.rfl <| and_congr Iff.rfl <| by
        rw [H.isPath_iff, H.shift.isPath_iff]
        exact forall_congr' fun _ => forall_congr' fun _ => by
          change (_ ∨ _ ∨ _) ↔ (_ ∨ _ ∨ _)
          tauto
  ext u
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (hcc x).symm.trans h⟩,
    fun ⟨x, hx, h⟩ => ⟨x, hx, (hcc x).trans h⟩⟩

theorem planarIndex_shift (H : Hypermap α) : H.planarIndex = H.shift.planarIndex := by
  unfold planarIndex numberOfComponents
  rw [H.setOfComponents_shift]
  change (H.numberOfEdges : ℤ) + H.numberOfNodes + H.numberOfFaces - H.darts.card - _ =
    (H.numberOfNodes : ℤ) + H.numberOfFaces + H.numberOfEdges - H.darts.card - _
  omega

omit [DecidableEq α] in
private theorem orbitMap_eq_of_eq_on {p p' : Equiv.Perm α} {y : α}
    (h : ∀ z ∈ orbitMap p y, p' z = p z) : orbitMap p y = orbitMap p' y :=
  orbitMap_eq_of_pow_apply_eq p p' y fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih,
        h _ (pow_apply_mem_orbitMap p m y)]

theorem walkup_orbits_delete (H : Hypermap α) {x : α} (_hx : x ∈ H.darts)
    {p p' : Equiv.Perm α} (hp : PermutesOn p H.darts)
    (heval : p' x = x ∧ p' (p.symm x) = p x ∧
      ∀ y : α, y ≠ x → y ≠ p.symm x → p' y = p y)
    (hp' : PermutesOn p' (H.darts.erase x)) :
    setOfOrbits H.darts p \ {orbitMap p x} =
      setOfOrbits (H.darts.erase x) p' \ {orbitMap p' (p.symm x)} := by
  have hpx : p.symm x ∈ orbitMap p x := hp.symm_apply_mem_orbitMap x
  ext u; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; constructor
  · rintro ⟨⟨y, hy, rfl⟩, hne⟩
    have hdisj : ∀ z ∈ orbitMap p y, z ∉ orbitMap p x := fun z hz hzx =>
      hne ((orbitMap_eq_of_mem hp hz).symm.trans (orbitMap_eq_of_mem hp hzx))
    have hu : orbitMap p y = orbitMap p' y := orbitMap_eq_of_eq_on fun z hz =>
      heval.2.2 z (fun h => hdisj z hz (h ▸ mem_orbitMap_self p x)) (fun h => hdisj z hz (h ▸ hpx))
    exact ⟨⟨y, Finset.mem_erase.mpr ⟨fun h => hne (h ▸ rfl), hy⟩, hu.symm⟩,
      fun hcon => hdisj (p.symm x) (hcon ▸ mem_orbitMap_self p' (p.symm x)) hpx⟩
  · rintro ⟨⟨y, hy, rfl⟩, hne⟩
    have hu : orbitMap p' y = orbitMap p y := orbitMap_eq_of_eq_on fun z hz =>
      (heval.2.2 z (Finset.mem_erase.mp (orbitMap_subset_of_permutesOn hp' hy hz)).1
        (fun h => hne (orbitMap_eq_of_mem hp' (h ▸ hz)).symm)).symm
    exact ⟨⟨y, (Finset.mem_erase.mp hy).2, hu.symm⟩,
      fun hcon => hne (orbitMap_eq_of_mem hp' (hcon ▸ hpx)).symm⟩

theorem nodeSet_walkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.nodeSet \ {H.node x} =
      (H.edgeWalkup x).nodeSet \ {(H.edgeWalkup x).node (H.nodeMap.symm x)} :=
  H.walkup_orbits_delete hx H.nodeMap_permutes
    ⟨(H.nodeMap_walkup x x).1, (H.nodeMap_walkup x x).2.1,
      fun y h1 h2 => (H.nodeMap_walkup x y).2.2 ⟨h1, h2⟩⟩
    (H.edgeWalkup x).nodeMap_permutes

theorem faceSet_walkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.faceSet \ {H.face x} =
      (H.edgeWalkup x).faceSet \ {(H.edgeWalkup x).face (H.faceMap.symm x)} :=
  H.walkup_orbits_delete hx H.faceMap_permutes
    ⟨(H.faceMap_walkup x x).1, (H.faceMap_walkup x x).2.1,
      fun y h1 h2 => (H.faceMap_walkup x y).2.2 ⟨h1, h2⟩⟩
    (H.edgeWalkup x).faceMap_permutes

theorem walkup_first_edge_eq (H : Hypermap α) {x y : α}
    (_hx : x ∈ H.darts) (h2 : x ∉ H.edge y) (h4 : H.nodeMap x ∉ H.edge y) :
    H.edge y = (H.edgeWalkup x).edge y ∧ H.edgeMap⁻¹ x ∉ H.edge y := by
  have hinv : H.edgeMap⁻¹ x ∉ H.edge y := fun hc =>
    h2 ((H.edge_eq_of_mem hc).trans
      (H.edge_eq_of_mem (H.edgeMap_permutes.symm_apply_mem_orbitMap x)).symm ▸ H.mem_edge_self x)
  exact ⟨orbitMap_eq_of_eq_on fun z hz => (H.edgeMap_walkup x z).2.2.2
    ⟨fun h => h2 (h ▸ hz), fun h => hinv (h ▸ hz), fun h => h4 (h ▸ hz)⟩, hinv⟩

theorem walkup_second_edge_eq (H : Hypermap α) {x y : α}
    (_hx : x ∈ H.darts) (hy : y ∈ H.darts) (hyx : y ≠ x)
    (h4 : H.nodeMap x ∉ (H.edgeWalkup x).edge y)
    (h5 : H.edgeMap⁻¹ x ∉ (H.edgeWalkup x).edge y) :
    H.edge y = (H.edgeWalkup x).edge y ∧ x ∉ H.edge y ∧ H.nodeMap x ∉ H.edge y := by
  have hyE : y ∈ H.darts.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
  have horbit : H.edge y = (H.edgeWalkup x).edge y :=
    (orbitMap_eq_of_eq_on fun z hz => ((H.edgeMap_walkup x z).2.2.2
      ⟨(Finset.mem_erase.mp ((H.edgeWalkup x).edge_subset_darts hyE hz)).1,
       fun h => h5 (h ▸ hz), fun h => h4 (h ▸ hz)⟩).symm).symm
  exact ⟨horbit,
    fun hc => (Finset.mem_erase.mp ((H.edgeWalkup x).edge_subset_darts hyE (horbit ▸ hc))).1 rfl,
    horbit ▸ h4⟩

theorem edgeSet_walkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.edgeSet \ {H.edge x, H.edge (H.nodeMap x)} =
      (H.edgeWalkup x).edgeSet \
        {(H.edgeWalkup x).edge (H.nodeMap x), (H.edgeWalkup x).edge (H.edgeMap⁻¹ x)} := by
  ext u; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; constructor
  · rintro ⟨⟨y, hy, rfl⟩, h4, h5⟩
    have h6 : x ∉ H.edge y := fun hc => h4 (H.edge_eq_of_mem hc)
    have h7 : H.nodeMap x ∉ H.edge y := fun hc => h5 (H.edge_eq_of_mem hc)
    obtain ⟨horbit, h8⟩ := H.walkup_first_edge_eq hx h6 h7
    refine ⟨⟨y, Finset.mem_erase.mpr ⟨fun h => h4 (h ▸ rfl), hy⟩, horbit.symm⟩,
      fun hc => h7 (by
        change _ ∈ orbitMap H.edgeMap y
        rw [hc]
        exact (H.edgeWalkup x).mem_edge_self _),
      fun hc => h8 (by
        change _ ∈ orbitMap H.edgeMap y
        rw [hc]
        exact (H.edgeWalkup x).mem_edge_self _)⟩
  · rintro ⟨⟨y, hy, rfl⟩, h4, h5⟩
    obtain ⟨hyx, hyD⟩ := Finset.mem_erase.mp hy
    obtain ⟨horbit, h8, h9⟩ := H.walkup_second_edge_eq hx hyD hyx
      (fun hc => h4 ((H.edgeWalkup x).edge_eq_of_mem hc))
      (fun hc => h5 ((H.edgeWalkup x).edge_eq_of_mem hc))
    refine ⟨⟨y, hyD, horbit⟩,
      fun hc => h8 (by
        rw [horbit]
        change _ ∈ orbitMap (H.edgeWalkup x).edgeMap y
        rw [hc]
        exact H.mem_edge_self _),
      fun hc => h9 (by
        rw [horbit]
        change _ ∈ orbitMap (H.edgeWalkup x).edgeMap y
        rw [hc]
        exact H.mem_edge_self _)⟩

theorem PermutesOn.mem_iff_orbitMap_mem_setOfOrbits {α : Type*} {p : Equiv.Perm α} {s : Finset α}
    (hp : PermutesOn p s) (x : α) : x ∈ s ↔ orbitMap p x ∈ setOfOrbits s p :=
  ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨_, hy, h⟩ => (h ▸ orbitMap_subset_of_permutesOn hp hy)
    (mem_orbitMap_self p x)⟩

theorem mem_darts_iff (H : Hypermap α) (x : α) :
    (x ∈ H.darts ↔ H.edge x ∈ H.edgeSet) ∧ (x ∈ H.darts ↔ H.node x ∈ H.nodeSet) ∧
      (x ∈ H.darts ↔ H.face x ∈ H.faceSet) :=
  ⟨PermutesOn.mem_iff_orbitMap_mem_setOfOrbits H.edgeMap_permutes x,
   PermutesOn.mem_iff_orbitMap_mem_setOfOrbits H.nodeMap_permutes x,
   PermutesOn.mem_iff_orbitMap_mem_setOfOrbits H.faceMap_permutes x⟩

theorem mem_darts_iff_edge_mem (H : Hypermap α) (x : α) : x ∈ H.darts ↔ H.edge x ∈ H.edgeSet :=
  (H.mem_darts_iff x).1
theorem mem_darts_iff_face_mem (H : Hypermap α) (x : α) : x ∈ H.darts ↔ H.face x ∈ H.faceSet :=
  (H.mem_darts_iff x).2.2

theorem face_representation (H : Hypermap α) {u : Set α} (hu : u ∈ H.faceSet) :
    ∃ x ∈ H.darts, u = H.face x := hu.imp fun _ h => ⟨h.1, h.2.symm⟩

theorem powers_in_component (H : Hypermap α) (x : α) (j : ℕ) :
    (H.edgeMap ^ j) x ∈ H.combComponent x ∧ (H.nodeMap ^ j) x ∈ H.combComponent x ∧
      (H.faceMap ^ j) x ∈ H.combComponent x :=
  ⟨⟨H.edgePath x, j, H.edgePath_zero x, rfl, H.isPath_edgePath x j⟩,
   ⟨H.nodePath x, j, H.nodePath_zero x, rfl, H.isPath_nodePath x j⟩,
   ⟨H.facePath x, j, H.facePath_zero x, rfl, H.isPath_facePath x j⟩⟩

theorem inverses_in_component (H : Hypermap α) (x : α) :
    H.edgeMap.symm x ∈ H.combComponent x ∧ H.nodeMap.symm x ∈ H.combComponent x ∧
      H.faceMap.symm x ∈ H.combComponent x := by
  obtain ⟨je, hje⟩ := H.edgeMap_permutes.exists_pow_symm_apply x
  obtain ⟨jn, hjn⟩ := H.nodeMap_permutes.exists_pow_symm_apply x
  obtain ⟨jf, hjf⟩ := H.faceMap_permutes.exists_pow_symm_apply x
  exact ⟨hje ▸ (H.powers_in_component x je).1,
    hjn ▸ (H.powers_in_component x jn).2.1, hjf ▸ (H.powers_in_component x jf).2.2⟩

theorem edge_subset_component (H : Hypermap α) (x : α) : H.edge x ⊆ H.combComponent x :=
  fun _ ⟨j, hj⟩ => hj ▸ (H.powers_in_component x j).1

theorem node_subset_component (H : Hypermap α) (x : α) : H.node x ⊆ H.combComponent x :=
  fun _ ⟨j, hj⟩ => hj ▸ (H.powers_in_component x j).2.1

theorem combComponent_eq_of_mem (H : Hypermap α) (h : y ∈ H.combComponent x) :
    H.combComponent x = H.combComponent y :=
  (H.partition_components x y).elim id fun h1 =>
    absurd (show y ∈ H.combComponent x ∩ H.combComponent y from ⟨h, H.mem_combComponent_self y⟩)
      (h1 ▸ Set.notMem_empty y)

theorem isInComponent_trans_step (H : Hypermap α) (h : H.isInComponent x y)
    (hs : H.goOneStep y z) : H.isInComponent x z := by
  obtain ⟨p, n, hp0, hpn, hp⟩ := h
  obtain ⟨g, hg0, hgm, hgpath, -, -⟩ := H.concatenate_two_paths hp
    ((H.isPath_succ (fun i => if i = 0 then y else z) 0).mpr ⟨trivial, by simp [hs]⟩) (by simp
      [hpn])
  exact ⟨g, n + 1, hg0.trans hp0, hgm.trans (by simp), hgpath⟩

theorem goOneStep_edgeWalkup_iff (H : Hypermap α) {x z w : α}
    (h1 : z ≠ x) (h2 : z ≠ H.nodeMap.symm x) (h3 : z ≠ H.faceMap.symm x)
    (h4 : z ≠ H.nodeMap x) (h5 : z ≠ H.edgeMap⁻¹ x) :
    H.goOneStep z w ↔ (H.edgeWalkup x).goOneStep z w := by
  unfold goOneStep
  rw [(H.edgeMap_walkup x z).2.2.2 ⟨h1, h5, h4⟩,
    (H.nodeMap_walkup x z).2.2 ⟨h1, h2⟩, (H.faceMap_walkup x z).2.2 ⟨h1, h3⟩]

private theorem combComponent_eq_of_step_iff {H₁ H₂ : Hypermap α} {y : α}
    (hstep : ∀ z ∈ H₁.combComponent y, ∀ w, H₁.goOneStep z w ↔ H₂.goOneStep z w) :
    H₁.combComponent y = H₂.combComponent y := by
  ext z; constructor
  · rintro ⟨p, m, hp0, hpm, hp⟩
    exact ⟨p, m, hp0, hpm, (H₂.isPath_iff p m).mpr fun i hi =>
      (hstep (p i) ⟨p, i, hp0, rfl, H₁.isPath_mono hp hi.le⟩ (p (i + 1))).mp
        ((H₁.isPath_iff p m).mp hp i hi)⟩
  · rintro ⟨p, m, hp0, hpm, hp⟩
    have hIH : ∀ k ≤ m, H₁.isPath p k ∧ p k ∈ H₁.combComponent y := fun k => by
      induction k with
      | zero => exact fun _ => ⟨trivial, hp0 ▸ H₁.mem_combComponent_self y⟩
      | succ k ih =>
        intro hkm
        obtain ⟨hpk, hmem⟩ := ih (Nat.le_of_succ_le hkm)
        have hs := (hstep (p k) hmem (p (k + 1))).mpr ((H₂.isPath_iff p m).mp hp k hkm)
        exact ⟨(H₁.isPath_succ p k).mpr ⟨hpk, hs⟩,
          H₁.isInComponent_trans_step ⟨p, k, hp0, rfl, hpk⟩ hs⟩
    exact ⟨p, m, hp0, hpm, (hIH m le_rfl).1⟩

theorem walkup_first_component_eq (H : Hypermap α) {x y : α}
    (_hx : x ∈ H.darts) (hy : x ∉ H.combComponent y) :
    H.combComponent y = (H.edgeWalkup x).combComponent y ∧
      H.nodeMap x ∉ H.combComponent y ∧ H.edgeMap⁻¹ x ∉ H.combComponent y := by
  have key : ∀ w ∈ H.combComponent x, ∀ z ∈ H.combComponent y, z ≠ w := fun w hw z hz hzw =>
    hy ((H.combComponent_eq_of_mem hz).trans (hzw ▸ (H.combComponent_eq_of_mem hw).symm) ▸
      H.mem_combComponent_self x)
  have hinv := H.inverses_in_component x
  have hav : ∀ z ∈ H.combComponent y,
      z ≠ x ∧ z ≠ H.nodeMap.symm x ∧ z ≠ H.faceMap.symm x ∧
        z ≠ H.nodeMap x ∧ z ≠ H.edgeMap⁻¹ x := fun z hz =>
    ⟨key x (H.mem_combComponent_self x) z hz, key _ hinv.2.1 z hz, key _ hinv.2.2 z hz,
     key _ (H.powers_in_component x 1).2.1 z hz, key _ hinv.1 z hz⟩
  refine ⟨combComponent_eq_of_step_iff fun z hz _ => ?_,
    fun h => (hav _ h).2.2.2.1 rfl, fun h => (hav _ h).2.2.2.2 rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hav z hz
  exact H.goOneStep_edgeWalkup_iff h1 h2 h3 h4 h5

theorem walkup_second_component_eq (H : Hypermap α) {x y : α}
    (_hx : x ∈ H.darts) (hy : y ∈ H.darts) (hyx : y ≠ x)
    (h4 : H.edgeMap⁻¹ x ∉ (H.edgeWalkup x).combComponent y)
    (h5 : H.nodeMap x ∉ (H.edgeWalkup x).combComponent y) :
    H.combComponent y = (H.edgeWalkup x).combComponent y ∧ y ∉ H.combComponent x := by
  have hyE : y ∈ H.darts.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
  have havx : ∀ z ∈ (H.edgeWalkup x).combComponent y, z ≠ x := fun z hz =>
    (Finset.mem_erase.mp ((H.edgeWalkup x).combComponent_subset_darts hyE hz)).1
  have hceq : ∀ z ∈ (H.edgeWalkup x).combComponent y,
      (H.edgeWalkup x).combComponent z = (H.edgeWalkup x).combComponent y :=
    fun z hz => ((H.edgeWalkup x).combComponent_eq_of_mem hz).symm
  have havn : ∀ z ∈ (H.edgeWalkup x).combComponent y, z ≠ H.nodeMap.symm x := fun z hz hcon =>
    h5 (hceq z hz ▸ by
      rw [← (H.nodeMap_walkup x x).2.1, ← hcon]; exact ((H.edgeWalkup x).powers_in_component z
        1).2.1)
  have havf : ∀ z ∈ (H.edgeWalkup x).combComponent y, z ≠ H.faceMap.symm x := fun z hz hcon => by
    by_cases hf1 : H.faceMap.symm x = x
    · exact havx z hz (hcon.trans hf1)
    · by_cases he1 : H.edgeMap⁻¹ x = x
      · have hfe := (H.edgeMap_fixed_iff x).mp ((Perm_apply_eq_self_iff_symm _ _).mpr he1)
        exact havn _ (hceq z hz ▸ by
          rw [← hfe, ← (H.faceMap_walkup x x).2.1, ← hcon]
          exact ((H.edgeWalkup x).powers_in_component z 1).2.2) rfl
      · have hee : (H.edgeWalkup x).edgeMap (H.edgeMap⁻¹ x) = z :=
          ((H.edgeMap_walkup x x).2.2.1 ⟨hf1, he1⟩).trans hcon.symm
        exact h4 (hceq z hz ▸ by
          rw [← Equiv.symm_apply_apply (H.edgeWalkup x).edgeMap (H.edgeMap⁻¹ x), hee]
          exact ((H.edgeWalkup x).inverses_in_component z).1)
  have hFF : H.combComponent y = (H.edgeWalkup x).combComponent y :=
    (combComponent_eq_of_step_iff (H₁ := H.edgeWalkup x) (H₂ := H) fun z hz _ =>
      (H.goOneStep_edgeWalkup_iff (havx z hz) (havn z hz) (havf z hz)
        (fun h => h5 (h ▸ hz)) (fun h => h4 (h ▸ hz))).symm).symm
  exact ⟨hFF, fun hc => havx x (hFF ▸ H.combComponent_symmetry hc) rfl⟩

theorem setOfComponents_walkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.setOfComponents \ {H.combComponent x} =
      (H.edgeWalkup x).setOfComponents \
        {(H.edgeWalkup x).combComponent (H.nodeMap x),
          (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x)} := by
  ext u; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; constructor
  · rintro ⟨⟨y, hy, rfl⟩, h4⟩
    obtain ⟨horb, h7, h8⟩ := H.walkup_first_component_eq hx (fun hc => h4 (H.combComponent_eq_of_mem
      hc))
    exact ⟨⟨y, Finset.mem_erase.mpr ⟨fun h => h4 (h ▸ rfl), hy⟩, horb.symm⟩,
      fun hc => h7 (hc.symm ▸ (H.edgeWalkup x).mem_combComponent_self _),
      fun hc => h8 (hc.symm ▸ (H.edgeWalkup x).mem_combComponent_self _)⟩
  · rintro ⟨⟨y, hy, rfl⟩, h4, h5⟩
    obtain ⟨hyx, hyD⟩ := Finset.mem_erase.mp hy
    obtain ⟨horb, h8⟩ := H.walkup_second_component_eq hx hyD hyx
      (fun hc => h5 ((H.edgeWalkup x).combComponent_eq_of_mem hc))
      (fun hc => h4 ((H.edgeWalkup x).combComponent_eq_of_mem hc))
    exact ⟨⟨y, hyD, horb⟩, fun hc => h8 (hc ▸ (H.edgeWalkup x).mem_combComponent_self y)⟩

theorem complement_two_edges (H : Hypermap α) (hx : x ∈ H.darts) (hy : y ∈ H.darts) :
    H.edge x ∪ H.edge y = ↑H.darts \ ⋃₀ (H.edgeSet \ {H.edge x, H.edge y}) := by
  ext z
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_sUnion, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_exists, not_and]
  constructor
  · intro hz
    refine ⟨hz.elim (fun h => H.edge_subset_darts hx h) (fun h => H.edge_subset_darts hy h), ?_⟩
    rintro _ ⟨⟨v, _, rfl⟩, hne⟩ hzv
    exact hz.elim
      (fun h => hne (Or.inl ((H.edge_eq_of_mem hzv).trans (H.edge_eq_of_mem h).symm)))
      (fun h => hne (Or.inr ((H.edge_eq_of_mem hzv).trans (H.edge_eq_of_mem h).symm)))
  · rintro ⟨hzD, hznot⟩
    by_cases hx' : H.edge z = H.edge x
    · exact Or.inl (hx' ▸ H.mem_edge_self z)
    · by_cases hy' : H.edge z = H.edge y
      · exact Or.inr (hy' ▸ H.mem_edge_self z)
      · exact absurd (H.mem_edge_self z)
          (hznot (H.edge z) ⟨(H.mem_darts_iff_edge_mem z).mp hzD, by tauto⟩)

theorem edgeMap_walkup_mem_darts (H : Hypermap α) (hx : x ∈ H.darts) (h : H.edgeMap x ≠ x) :
    H.edgeMap x ∈ (H.edgeWalkup x).darts ∧ H.edgeMap⁻¹ x ∈ (H.edgeWalkup x).darts :=
  ⟨Finset.mem_erase.mpr ⟨h, H.edgeMap_apply_mem hx⟩,
   Finset.mem_erase.mpr ⟨(Perm_apply_ne_self_iff_symm _ _).mp h, H.edgeMap_symm_apply_mem hx⟩⟩

theorem nodeMap_walkup_mem_darts (H : Hypermap α) (hx : x ∈ H.darts) (h : H.nodeMap x ≠ x) :
    H.nodeMap x ∈ (H.edgeWalkup x).darts ∧ H.nodeMap⁻¹ x ∈ (H.edgeWalkup x).darts :=
  ⟨Finset.mem_erase.mpr ⟨h, H.nodeMap_apply_mem hx⟩,
   Finset.mem_erase.mpr ⟨(Perm_apply_ne_self_iff_symm _ _).mp h, H.nodeMap_symm_apply_mem hx⟩⟩

theorem faceMap_walkup_mem_darts (H : Hypermap α) (hx : x ∈ H.darts) (h : H.faceMap x ≠ x) :
    H.faceMap x ∈ (H.edgeWalkup x).darts ∧ H.faceMap⁻¹ x ∈ (H.edgeWalkup x).darts :=
  ⟨Finset.mem_erase.mpr ⟨h, H.faceMap_apply_mem hx⟩,
   Finset.mem_erase.mpr ⟨(Perm_apply_ne_self_iff_symm _ _).mp h, H.faceMap_symm_apply_mem hx⟩⟩

theorem walkup_support_edges (H : Hypermap α) (hx : x ∈ H.darts)
    (hnd : H.DartNondegenerate x) :
    H.edge x ∪ H.edge (H.nodeMap x) =
      {x} ∪ ((H.edgeWalkup x).edge (H.nodeMap x) ∪
        (H.edgeWalkup x).edge (H.edgeMap⁻¹ x)) := by
  have hxU : x ∉ ⋃₀ (H.edgeSet \ {H.edge x, H.edge (H.nodeMap x)}) := by
    rintro ⟨_, ⟨⟨u, _, rfl⟩, hne⟩, hxu⟩; exact hne (Or.inl (H.edge_eq_of_mem hxu))
  rw [H.edgeSet_walkup hx] at hxU
  rw [H.complement_two_edges hx (H.nodeMap_apply_mem hx), H.edgeSet_walkup hx,
    (H.edgeWalkup x).complement_two_edges
      (H.nodeMap_walkup_mem_darts hx hnd.2.1).1 (H.edgeMap_walkup_mem_darts hx hnd.1).2]
  ext z; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]; constructor
  · rintro ⟨hzD, hzU⟩
    exact (eq_or_ne z x).elim Or.inl fun hzx =>
      Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzx, hzD⟩), hzU⟩
  · rintro (rfl | ⟨hzE, hzU⟩)
    · exact ⟨hx, hxU⟩
    · exact ⟨(Finset.mem_erase.mp (Finset.mem_coe.mp hzE)).2, hzU⟩

theorem pow_edgeMap_mem_edge (H : Hypermap α) (x : α) (n : ℕ) :
    (H.edgeMap ^ n) x ∈ H.edge x := pow_apply_mem_orbitMap _ _ _

theorem edgeMap_pow_card_edge (H : Hypermap α) (x : α) :
    (H.edgeMap ^ ((H.edge x).ncard)) x = x :=
  H.edgeMap_permutes.pow_ncard_orbitMap_apply_self x

private theorem edgeWalkup_pow_nodeMap_eq (H : Hypermap α) {x : α} {k : ℕ}
    (hnd : H.DartNondegenerate x)
    (hav : ∀ j, 1 ≤ j → j < k →
      (H.edgeMap ^ j) x ≠ x ∧ (H.edgeMap ^ j) x ≠ H.edgeMap⁻¹ x ∧
        (H.edgeMap ^ j) x ≠ H.nodeMap x) :
    ∀ m, 1 ≤ m → m ≤ k → ((H.edgeWalkup x).edgeMap ^ m) (H.nodeMap x) = (H.edgeMap ^ m) x := by
  have hchain : ∀ i < k, ((H.edgeWalkup x).edgeMap ^ i) (H.edgeMap x) = (H.edgeMap ^ (i + 1)) x :=
    by
    intro i; induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hik
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega),
        (H.edgeMap_walkup x _).2.2.2 (hav (i + 1) (by omega) hik),
        ← Equiv.Perm.mul_apply, ← pow_succ']
  intro m hm1 hmk
  conv_lhs => rw [(by omega : m = m - 1 + 1)]
  rw [pow_succ, Equiv.Perm.mul_apply, (H.edgeMap_walkup x x).2.1 ⟨hnd.2.1, hnd.1⟩,
    hchain (m - 1) (by omega), Nat.sub_add_cancel hm1]

theorem edge_split (H : Hypermap α) {x : α} (hx : x ∈ H.darts) (hsplit : H.IsEdgeSplit x) :
    H.faceMap⁻¹ x ∉ (H.edgeWalkup x).edge (H.nodeMap x) ∧
      H.edge x = {x} ∪ ((H.edgeWalkup x).edge (H.nodeMap x) ∪
        (H.edgeWalkup x).edge (H.faceMap⁻¹ x)) := by
  obtain ⟨hnd, hnx⟩ := hsplit
  set e' := (H.edgeWalkup x).edgeMap
  obtain ⟨k, hklt, hkeq⟩ := H.edgeMap_permutes.exists_lt_ncard_pow_apply hnx
  change k < (H.edge x).ncard at hklt
  have hk0 : k ≠ 0 := fun h0 => hnd.2.1 (by simpa [h0] using hkeq)
  have hfk : H.faceMap⁻¹ x = (H.edgeMap ^ (k + 1)) x := by
    rw [show H.faceMap⁻¹ x = H.edgeMap (H.nodeMap x) by rw [H.inverse_hypermap_maps.2.2]; rfl,
      hkeq, pow_succ', Equiv.Perm.mul_apply]
  have hk1 : k + 1 < (H.edge x).ncard := by
    by_contra hge
    exact hnd.2.2 ((Perm_apply_eq_self_iff_symm _ _).mpr
      (show H.faceMap⁻¹ x = x by
        rw [hfk, (by omega : k + 1 = (H.edge x).ncard)]
        exact H.edgeMap_pow_card_edge x))
  have hinj := (injOrbit_iff_pairwise _ _ _).mp
    (H.edgeMap_permutes.injOrbit_of_lt_ncard (show (H.edge x).ncard - 1 < (H.edge x).ncard by
      omega))
  have hpow := H.edgeWalkup_pow_nodeMap_eq (k := k) hnd fun j hj1 hjk =>
    ⟨fun hc => by have := hinj j 0 (by omega) (by omega) (by simpa using hc); omega,
     fun hc => by
       have h3 : (H.edgeMap ^ (j + 1)) x = x := by
         rw [pow_succ', Equiv.Perm.mul_apply, hc]; exact Equiv.apply_symm_apply H.edgeMap x
       have := hinj (j + 1) 0 (by omega) (by omega) (by simpa using h3); omega,
     fun hc => by have := hinj j k (by omega) (by omega) (hc.trans hkeq); omega⟩
  refine ⟨?_, ?_⟩
  · intro hmem
    change _ ∈ orbitMap e' (H.nodeMap x) at hmem
    rw [orbit_cyclic e' hk0 ((hpow k (by omega) le_rfl).trans hkeq.symm)] at hmem
    obtain ⟨m, hmk, hm⟩ := hmem
    have hmk' : m < k := Finset.mem_range.mp hmk
    change (e' ^ m) (H.nodeMap x) = H.faceMap⁻¹ x at hm; rw [hfk] at hm
    rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hm1
    · simp at hm; have := hinj (k + 1) k (by omega) (by omega) (hm.symm.trans hkeq); omega
    · rw [hpow m hm1 hmk'.le] at hm; have := hinj (k + 1) m (by omega) (by omega) hm.symm; omega
  · have hsup := H.walkup_support_edges hx hnd
    have hpart3 : e' (H.edgeMap⁻¹ x) = H.faceMap⁻¹ x := (H.edgeMap_walkup x x).2.2.1
      ⟨(Perm_apply_ne_self_iff_symm _ _).mp hnd.2.2, (Perm_apply_ne_self_iff_symm _ _).mp hnd.1⟩
    have hid2 : (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) = (H.edgeWalkup x).edge (H.faceMap⁻¹ x) :=
      (H.edgeWalkup x).edge_eq_of_mem (hpart3 ▸ (H.edgeWalkup x).pow_edgeMap_mem_edge _ 1)
    rwa [(H.edge_eq_of_mem hnx).symm, Set.union_self, hid2] at hsup

theorem edge_merge (H : Hypermap α) {x : α} (hx : x ∈ H.darts) (hmerge : H.IsEdgeMerge x) :
    {x} ∪ (H.edgeWalkup x).edge (H.nodeMap x) = H.edge x ∪ H.edge (H.nodeMap x) := by
  obtain ⟨hnd, hnx⟩ := hmerge
  obtain ⟨k, hklt, hkeq⟩ := H.edgeMap_permutes.exists_lt_ncard_pow_apply
    (H.edgeMap_permutes.symm_apply_mem_orbitMap x)
  change k < (H.edge x).ncard at hklt
  have hk0 : k ≠ 0 := fun h0 => (Perm_apply_ne_self_iff_symm _ _).mp hnd.1 (by simpa [h0] using
    hkeq)
  have hinj := (injOrbit_iff_pairwise _ _ _).mp
    (H.edgeMap_permutes.injOrbit_of_lt_ncard (show (H.edge x).ncard - 1 < (H.edge x).ncard by
      omega))
  have hcycle : ((H.edgeWalkup x).edgeMap ^ k) (H.nodeMap x) = H.edgeMap⁻¹ x :=
    (H.edgeWalkup_pow_nodeMap_eq (k := k) hnd (fun j hj1 hjk =>
      ⟨fun hc => by have := hinj j 0 (by omega) (by omega) (by simpa using hc); omega,
       fun hc => by have := hinj j k (by omega) (by omega) (hc.trans hkeq); omega,
       fun hc => hnx ⟨j, hc⟩⟩) k (by omega) le_rfl).trans hkeq.symm
  have hsup := H.walkup_support_edges hx hnd
  rw [((H.edgeWalkup x).edge_eq_of_mem ⟨k, hcycle⟩).symm, Set.union_self] at hsup
  exact hsup.symm

end Hypermap

theorem Hypermap.ext' {α : Type*} [DecidableEq α] {H1 H2 : Hypermap α}
    (hd : H1.darts = H2.darts) (he : H1.edgeMap = H2.edgeMap)
    (hn : H1.nodeMap = H2.nodeMap) (hf : H1.faceMap = H2.faceMap) : H1 = H2 := by
  cases H1; cases H2; simp_all

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

theorem edgeWalkup_edgeMap_eq_iff (H : Hypermap α) (x z w : α) :
    (H.edgeWalkup x).edgeMap z = w ↔
      (Equiv.swap x (H.nodeMap x) * H.nodeMap)
        ((Equiv.swap x (H.faceMap x) * H.faceMap) w) = z := by
  change ((Equiv.swap x (H.faceMap x) * H.faceMap)⁻¹ *
    (Equiv.swap x (H.nodeMap x) * H.nodeMap)⁻¹) z = w ↔ _
  rw [Equiv.Perm.mul_apply, Perm_inv_apply_inv_apply_iff]

theorem edge_degenerate_walkup_edgeMap (H : Hypermap α) {x : α} (_hx : x ∈ H.darts)
    (h : H.edgeMap x = x) (y : α) : (H.edgeWalkup x).edgeMap y = H.edgeMap y := by
  by_cases hyx : y = x
  · rw [hyx, (H.edgeMap_walkup x y).1, h]
  · by_cases hyn : y = H.nodeMap x
    · subst hyn
      have h3 : (Equiv.swap x (H.faceMap x) * H.faceMap) (H.faceMap⁻¹ x) = H.faceMap x :=
        (H.faceMap_walkup x x).2.1
      rw [H.edgeWalkup_edgeMap_eq_iff,
        show H.edgeMap (H.nodeMap x) = H.faceMap⁻¹ x by rw [H.inverse_hypermap_maps.2.2]; rfl,
        h3, (H.edgeMap_fixed_iff x).mp h]
      exact (H.nodeMap_walkup x x).2.1
    · exact (H.edgeMap_walkup x y).2.2.2
        ⟨hyx, by rwa [show H.edgeMap⁻¹ x = x from (Perm_apply_eq_self_iff_symm _ _).mp h], hyn⟩

theorem nodeMap_eq_of_edgeMap_faceMap_eq {α : Type*} [DecidableEq α] {H1 H2 : Hypermap α}
    (he : H1.edgeMap = H2.edgeMap) (hf : H1.faceMap = H2.faceMap) :
    H1.nodeMap = H2.nodeMap := by
  have h1 := H1.nodeMap_mul_faceMap; rw [he, hf, ← H2.nodeMap_mul_faceMap] at h1
  exact mul_right_cancel h1

theorem edge_degenerate_walkup_first_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (h : H.edgeMap x = x) : H.nodeWalkup x = H.edgeWalkup x := by
  have hE : (H.nodeWalkup x).edgeMap = (H.edgeWalkup x).edgeMap :=
    (show Equiv.swap x (H.edgeMap x) * H.edgeMap = H.edgeMap by
      rw [h, Equiv.swap_self]
      exact one_mul _).trans
      (Equiv.ext fun y => H.edge_degenerate_walkup_edgeMap hx h y).symm
  exact Hypermap.ext' rfl hE (nodeMap_eq_of_edgeMap_faceMap_eq hE rfl) rfl

theorem edge_degenerate_walkup_second_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (h : H.edgeMap x = x) : H.faceWalkup x = H.edgeWalkup x := by
  have hE : (H.faceWalkup x).edgeMap = (H.edgeWalkup x).edgeMap :=
    (show Equiv.swap x (H.edgeMap x) * H.edgeMap = H.edgeMap by
      rw [h, Equiv.swap_self]
      exact one_mul _).trans
      (Equiv.ext fun y => H.edge_degenerate_walkup_edgeMap hx h y).symm
  have hF : (H.faceWalkup x).faceMap = (H.edgeWalkup x).faceMap := by
    have h1 := (H.faceWalkup x).edgeMap_mul_nodeMap
    rw [hE, show (H.faceWalkup x).nodeMap = (H.edgeWalkup x).nodeMap from rfl,
      (H.edgeWalkup x).edgeMap_mul_nodeMap] at h1
    exact inv_injective h1.symm
  exact Hypermap.ext' rfl hE rfl hF

theorem edge_degenerate_walkup_third_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (h : H.edgeMap x = x) : H.nodeWalkup x = H.faceWalkup x :=
  (H.edge_degenerate_walkup_first_eq hx h).trans (H.edge_degenerate_walkup_second_eq hx h).symm

theorem shift_cycle (H : Hypermap α) : H.shift.shift.shift = H :=
  Hypermap.ext' rfl rfl rfl rfl

theorem degenerate_walkup_first_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (h : H.DartDegenerate x) : H.nodeWalkup x = H.edgeWalkup x := by
  rcases h with he | hn | hf
  · exact H.edge_degenerate_walkup_first_eq hx he
  · have h2 := H.shift.edge_degenerate_walkup_second_eq hx hn
    change ((H.shift.shift.shift).edgeWalkup x).shift = _ at h2; rw [H.shift_cycle] at h2
    change (H.shift.edgeWalkup x).shift.shift = H.edgeWalkup x
    rw [← h2, (H.edgeWalkup x).shift_cycle]
  · have h2 := H.shift.shift.edge_degenerate_walkup_third_eq hx hf
    change ((H.shift.shift.shift).edgeWalkup x).shift.shift =
      ((H.shift.shift.shift.shift).edgeWalkup x).shift at h2; rw [H.shift_cycle] at h2
    change (H.shift.edgeWalkup x).shift.shift = H.edgeWalkup x
    rw [← h2, (H.edgeWalkup x).shift_cycle]

theorem degenerate_walkup_second_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (h : H.DartDegenerate x) : H.faceWalkup x = H.edgeWalkup x := by
  rcases h with he | hn | hf
  · exact H.edge_degenerate_walkup_second_eq hx he
  · have h2 := H.shift.edge_degenerate_walkup_third_eq hx hn
    change _ = ((H.shift.shift.shift).edgeWalkup x).shift at h2; rw [H.shift_cycle] at h2
    have h5 := congrArg Hypermap.shift h2
    change (H.shift.shift.edgeWalkup x).shift.shift.shift = _ at h5
    rw [(H.shift.shift.edgeWalkup x).shift_cycle] at h5
    change (H.shift.shift.edgeWalkup x).shift = H.edgeWalkup x
    rw [h5, (H.edgeWalkup x).shift_cycle]
  · have h2 := H.shift.shift.edge_degenerate_walkup_first_eq hx hf
    change ((H.shift.shift.shift).edgeWalkup x).shift.shift = _ at h2; rw [H.shift_cycle] at h2
    change (H.shift.shift.edgeWalkup x).shift = H.edgeWalkup x
    rw [← h2, (H.edgeWalkup x).shift_cycle]

end Hypermap
end Kepler.Text
end

/-! ### Section: `Planarity` -/
section
/-!
# Planar Index Monotonicity and Euler Formula for Hypermaps

Euler characteristic and planarity invariance under walkup reductions ported
from Flyspeck `hypermap/hypermap.hl`:
* `planarIndex` change formulas for isolated, degenerate, and non-degenerate darts.
* Edge, node, face, and splitting-component counting under walkups.
* Non-positivity of the planar index (`planarIndex_le_zero`) and preservation
  of planarity under all three walkups (`planar_walkup`).
-/

namespace Kepler.Text

/--
The base figure for `s \ {x}` (`hypermap.hl`: 3919 `CARD_MINUS_ONE` version of `Set.ncard`).
-/
theorem ncard_diff_singleton_mem {α : Type*} {s : Set α} {x : α} (hx : x ∈ s) (hf : s.Finite) :
    (s \ {x}).ncard = s.ncard - 1 := by
  have h := Set.ncard_insert_of_notMem (a := x) (s := s \ {x}) (by simp) hf.sdiff
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] at h
  omega

/--
`s \ {x, y}` base figure (`hypermap.hl`:3932 `CARD_MINUS_DIFF_TWO_SET` version of `Set.ncard`).
-/
theorem ncard_diff_pair_mem {α : Type*} {s : Set α} {x y : α}
    (hxy : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) (hf : s.Finite) :
    (s \ {x, y}).ncard = s.ncard - 2 := by
  have _ := hf
  rw [Set.ncard_sdiff (Set.pair_subset hx hy) (Set.toFinite _), Set.ncard_pair hxy]

/--
The orbit is a single-point set and that point is the point of the orbit (the reverse of
`hypermap.hl`: 1044 `orbit_single_lemma`).
-/
theorem eq_of_orbit_eq_singleton {α : Type*} {f : Equiv.Perm α} {x y : α}
    (h : orbitMap f y = {x}) : y = x :=
  Set.mem_singleton_iff.mp (h ▸ mem_orbitMap_self f y)

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

private theorem ncard_pos_of_mem {β : Type*} {s : Set β} (hf : s.Finite) {a : β} (ha : a ∈ s) :
    1 ≤ s.ncard :=
  (Set.ncard_pos hf).mpr ⟨a, ha⟩

private theorem ncard_eq_of_sdiff_singleton {β : Type*} {s t : Set β} {a b : β}
    (hs : s.Finite) (ht : t.Finite) (ha : a ∈ s) (hb : b ∈ t) (h : s \ {a} = t \ {b}) :
    s.ncard = t.ncard := by
  have hcard := congrArg Set.ncard h
  rw [ncard_diff_singleton_mem ha hs, ncard_diff_singleton_mem hb ht] at hcard
  have := ncard_pos_of_mem hs ha
  have := ncard_pos_of_mem ht hb
  omega

private theorem ncard_succ_of_sdiff_pair {β : Type*} {s t : Set β} {a b c : β}
    (hs : s.Finite) (ht : t.Finite) (ha : a ∈ s) (hbc : b ≠ c) (hb : b ∈ t) (hc : c ∈ t)
    (h : s \ {a} = t \ {b, c}) :
    s.ncard + 1 = t.ncard := by
  have hcard := congrArg Set.ncard h
  rw [ncard_diff_singleton_mem ha hs, ncard_diff_pair_mem hbc hb hc ht] at hcard
  have := ncard_pos_of_mem hs ha
  have h2 : 2 ≤ t.ncard := by
    simpa [Set.ncard_pair hbc] using Set.ncard_le_ncard (Set.pair_subset hb hc) ht
  omega

private theorem singleton_not_mem_walkup_edgeSet (H : Hypermap α) (x : α) :
    ({x} : Set α) ∉ (H.edgeWalkup x).edgeSet := by
  rintro ⟨y, hy, hys⟩
  exact (Finset.mem_erase.mp hy).1 (eq_of_orbit_eq_singleton hys)

private theorem singleton_not_mem_walkup_combComponents (H : Hypermap α) (x : α) :
    ({x} : Set α) ∉ (H.edgeWalkup x).setOfComponents := by
  rintro ⟨y, hy, hys⟩
  have h1 : y ∈ (H.edgeWalkup x).combComponent y := (H.edgeWalkup x).mem_combComponent_self y
  rw [hys] at h1
  exact (Finset.mem_erase.mp hy).1 (Set.mem_singleton_iff.mp h1)

/-- `hypermap.hl`:3883 `component_at_isolated_dart`. -/
theorem combComponent_eq_singleton_of_isolated (H : Hypermap α) (hx : H.IsolatedDart x) :
    H.combComponent x = {x} := by
  obtain ⟨he, hn, hf⟩ := hx
  ext y
  constructor
  · rintro ⟨p, n, hp0, hpn, hp⟩
    have key : ∀ i ≤ n, p i = x := by
      intro i
      induction i with
      | zero => intro _; exact hp0
      | succ k ih =>
        intro hkn
        have hk : p k = x := ih (Nat.le_of_succ_le hkn)
        rcases H.goOneStep_of_isPath hp hkn with h | h | h
        · rw [h, hk, he]
        · rw [h, hk, hn]
        · rw [h, hk, hf]
    rw [Set.mem_singleton_iff, ← hpn]
    exact key n le_rfl
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    exact H.mem_combComponent_self x

/-- `hypermap.hl`:3989 `WALKUP_EXCEPTION_COMPONENT`. -/
theorem combComponent_walkup_singleton (H : Hypermap α) (x : α) :
    (H.edgeWalkup x).combComponent x = {x} :=
  (H.edgeWalkup x).combComponent_eq_singleton_of_isolated
    ⟨(H.edgeMap_walkup x x).1, (H.nodeMap_walkup x x).1, (H.faceMap_walkup x x).1⟩

/-- `hypermap.hl`:4019 `lemma_different_edges`. -/
theorem edge_ne_of_not_mem (H : Hypermap α) (h : x ∉ H.edge y) : H.edge x ≠ H.edge y :=
  fun hcon => h (hcon ▸ H.mem_edge_self x)

private theorem card_walkup_eq_succ_of_sdiff_singleton {β : Type*} {s t : Set β} {a : β}
    (hs : s.Finite) (ha : a ∈ s) (hat : a ∉ t) (h : s \ {a} = t \ {a}) :
    s.ncard = t.ncard + 1 := by
  have hcard := congrArg Set.ncard h
  rw [ncard_diff_singleton_mem ha hs, Set.sdiff_singleton_eq_self hat] at hcard
  have := ncard_pos_of_mem hs ha
  omega

/-- `hypermap.hl`:4053 `lemma_planar_index_on_walkup_at_isolated_dart`. -/
theorem planarIndex_edgeWalkup_isolated (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hiso : H.IsolatedDart x) : H.planarIndex = (H.edgeWalkup x).planarIndex := by
  obtain ⟨he, hn, hf⟩ := hiso
  have he' : (H.edgeWalkup x).edgeMap x = x := (H.edgeMap_walkup x x).1
  have hn' : (H.edgeWalkup x).nodeMap x = x := (H.nodeMap_walkup x x).1
  have hf' : (H.edgeWalkup x).faceMap x = x := (H.faceMap_walkup x x).1
  have hX1 : H.numberOfEdges = (H.edgeWalkup x).numberOfEdges + 1 := by
    have hE1 : H.edge x = {x} := (orbitMap_singleton_iff H.edgeMap x).mpr he
    have hE2 : H.edge (H.nodeMap x) = {x} := by rw [hn]; exact hE1
    have hG2 : (H.edgeWalkup x).edge (H.nodeMap x) = {x} := by
      rw [hn]; exact (orbitMap_singleton_iff (H.edgeWalkup x).edgeMap x).mpr he'
    have hG3 : (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) = {x} := by
      have h3 : H.edgeMap⁻¹ x = x := (Perm_apply_eq_self_iff_symm _ _).mp he
      rw [h3]
      exact (orbitMap_singleton_iff (H.edgeWalkup x).edgeMap x).mpr he'
    have hdiff := H.edgeSet_walkup hx
    simp only [hE1, hE2, hG2, hG3, Set.pair_eq_singleton] at hdiff
    exact card_walkup_eq_succ_of_sdiff_singleton H.edgeSet_finite ⟨x, hx, hE1⟩
      (H.singleton_not_mem_walkup_edgeSet x) hdiff
  have hX2 : H.numberOfNodes = (H.edgeWalkup x).numberOfNodes + 1 := by
    have hE1 : H.node x = {x} := (orbitMap_singleton_iff H.nodeMap x).mpr hn
    have hG1 : (H.edgeWalkup x).node (H.nodeMap.symm x) = {x} := by
      rw [(Perm_apply_eq_self_iff_symm _ _).mp hn]
      exact (orbitMap_singleton_iff (H.edgeWalkup x).nodeMap x).mpr hn'
    have hdiff := H.nodeSet_walkup hx
    simp only [hE1, hG1] at hdiff
    refine card_walkup_eq_succ_of_sdiff_singleton H.nodeSet_finite ⟨x, hx, hE1⟩ ?_ hdiff
    rintro ⟨y, hy, hys⟩
    exact (Finset.mem_erase.mp hy).1 (eq_of_orbit_eq_singleton hys)
  have hX3 : H.numberOfFaces = (H.edgeWalkup x).numberOfFaces + 1 := by
    have hE1 : H.face x = {x} := (orbitMap_singleton_iff H.faceMap x).mpr hf
    have hG1 : (H.edgeWalkup x).face (H.faceMap.symm x) = {x} := by
      rw [(Perm_apply_eq_self_iff_symm _ _).mp hf]
      exact (orbitMap_singleton_iff (H.edgeWalkup x).faceMap x).mpr hf'
    have hdiff := H.faceSet_walkup hx
    simp only [hE1, hG1] at hdiff
    refine card_walkup_eq_succ_of_sdiff_singleton H.faceSet_finite ⟨x, hx, hE1⟩ ?_ hdiff
    rintro ⟨y, hy, hys⟩
    exact (Finset.mem_erase.mp hy).1 (eq_of_orbit_eq_singleton hys)
  have hX4 : H.numberOfComponents = (H.edgeWalkup x).numberOfComponents + 1 := by
    have hC1 : H.combComponent x = {x} := H.combComponent_eq_singleton_of_isolated ⟨he, hn, hf⟩
    have hC3 : (H.edgeWalkup x).combComponent (H.nodeMap x) = {x} := by
      rw [hn]; exact H.combComponent_walkup_singleton x
    have hC4 : (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x) = {x} := by
      have h3 : H.edgeMap⁻¹ x = x := (Perm_apply_eq_self_iff_symm _ _).mp he
      rw [h3]
      exact H.combComponent_walkup_singleton x
    have hdiff := H.setOfComponents_walkup hx
    simp only [hC1, hC3, hC4, Set.pair_eq_singleton] at hdiff
    exact card_walkup_eq_succ_of_sdiff_singleton H.setOfComponents_finite ⟨x, hx, hC1⟩
      (H.singleton_not_mem_walkup_combComponents x) hdiff
  have hX5 : H.darts.card = (H.edgeWalkup x).darts.card + 1 := by
    change H.darts.card = (H.darts.erase x).card + 1
    rw [Finset.card_erase_of_mem hx]
    have hpos : 0 < H.darts.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  unfold planarIndex
  rw [hX1, hX2, hX3, hX4, hX5]
  push_cast
  omega

/-- `hypermap.hl`:4228 `lemma_planar_index_on_walkup_at_edge_degenerate_dart`. -/
theorem planarIndex_edgeWalkup_edge_degenerate (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hdeg : H.IsEdgeDegenerate x) : H.planarIndex = (H.edgeWalkup x).planarIndex := by
  obtain ⟨he, hn, hf⟩ := hdeg
  have hX1 : H.numberOfEdges = (H.edgeWalkup x).numberOfEdges + 1 := by
    have hE1 : H.edge x = {x} := (orbitMap_singleton_iff H.edgeMap x).mpr he
    have hG1 : (H.edgeWalkup x).edge x = {x} :=
      (orbitMap_singleton_iff (H.edgeWalkup x).edgeMap x).mpr (H.edgeMap_walkup x x).1
    have hEne1 : H.edge (H.nodeMap x) ≠ ({x} : Set α) := fun hcon =>
      hn (eq_of_orbit_eq_singleton hcon)
    have hG3 : (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) = {x} := by
      have h3 : H.edgeMap⁻¹ x = x := (Perm_apply_eq_self_iff_symm _ _).mp he
      rw [h3]
      exact hG1
    have hmem1 : ({x} : Set α) ∈ H.edgeSet := ⟨x, hx, hE1⟩
    have hmem2 : H.edge (H.nodeMap x) ∈ H.edgeSet := ⟨H.nodeMap x, H.nodeMap_apply_mem hx, rfl⟩
    have hGmem2 : (H.edgeWalkup x).edge (H.nodeMap x) ∈ (H.edgeWalkup x).edgeSet :=
      ⟨H.nodeMap x, (H.nodeMap_walkup_mem_darts hx hn).1, rfl⟩
    have hdiff := H.edgeSet_walkup hx
    rw [hE1, hG3] at hdiff
    have hncard := congrArg Set.ncard hdiff
    rw [ncard_diff_pair_mem hEne1.symm hmem1 hmem2 H.edgeSet_finite,
      show (H.edgeWalkup x).edgeSet \ {(H.edgeWalkup x).edge (H.nodeMap x), {x}} =
        ((H.edgeWalkup x).edgeSet \ {{x}}) \ {(H.edgeWalkup x).edge (H.nodeMap x)} from by
        ext u; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
      Set.sdiff_singleton_eq_self (H.singleton_not_mem_walkup_edgeSet x),
      ncard_diff_singleton_mem hGmem2 (H.edgeWalkup x).edgeSet_finite] at hncard
    have h2 : 2 ≤ H.edgeSet.ncard := by
      simpa [Set.ncard_pair hEne1.symm] using
        Set.ncard_le_ncard (Set.pair_subset hmem1 hmem2) H.edgeSet_finite
    have h1 := ncard_pos_of_mem (H.edgeWalkup x).edgeSet_finite hGmem2
    unfold numberOfEdges
    omega
  have hX2 : H.numberOfNodes = (H.edgeWalkup x).numberOfNodes :=
    ncard_eq_of_sdiff_singleton H.nodeSet_finite (H.edgeWalkup x).nodeSet_finite
      ⟨x, hx, rfl⟩ ⟨H.nodeMap.symm x, (H.nodeMap_walkup_mem_darts hx hn).2, rfl⟩
      (H.nodeSet_walkup hx)
  have hX4 : H.numberOfFaces = (H.edgeWalkup x).numberOfFaces :=
    ncard_eq_of_sdiff_singleton H.faceSet_finite (H.edgeWalkup x).faceSet_finite
      ⟨x, hx, rfl⟩ ⟨H.faceMap.symm x, (H.faceMap_walkup_mem_darts hx hf).2, rfl⟩
      (H.faceSet_walkup hx)
  have hX5 : H.numberOfComponents = (H.edgeWalkup x).numberOfComponents := by
    have hdiff := H.setOfComponents_walkup hx
    have hG3 : (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x) = {x} := by
      have h3 : H.edgeMap⁻¹ x = x := (Perm_apply_eq_self_iff_symm _ _).mp he
      rw [h3]
      exact H.combComponent_walkup_singleton x
    have hmem1 : H.combComponent x ∈ H.setOfComponents := ⟨x, hx, rfl⟩
    have hGmem2 : (H.edgeWalkup x).combComponent (H.nodeMap x) ∈
        (H.edgeWalkup x).setOfComponents :=
      ⟨H.nodeMap x, (H.nodeMap_walkup_mem_darts hx hn).1, rfl⟩
    rw [hG3] at hdiff
    have hncard := congrArg Set.ncard hdiff
    rw [ncard_diff_singleton_mem hmem1 H.setOfComponents_finite,
      show (H.edgeWalkup x).setOfComponents \
          {(H.edgeWalkup x).combComponent (H.nodeMap x), {x}} =
        ((H.edgeWalkup x).setOfComponents \ {{x}}) \
          {(H.edgeWalkup x).combComponent (H.nodeMap x)} from by
        ext u; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
      Set.sdiff_singleton_eq_self (H.singleton_not_mem_walkup_combComponents x),
      ncard_diff_singleton_mem hGmem2 (H.edgeWalkup x).setOfComponents_finite] at hncard
    have := ncard_pos_of_mem H.setOfComponents_finite hmem1
    have := ncard_pos_of_mem (H.edgeWalkup x).setOfComponents_finite hGmem2
    unfold numberOfComponents
    omega
  have hX6 : H.darts.card = (H.edgeWalkup x).darts.card + 1 := by
    change H.darts.card = (H.darts.erase x).card + 1
    rw [Finset.card_erase_of_mem hx]
    have hpos : 0 < H.darts.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  unfold planarIndex
  rw [hX1, hX2, hX4, hX5, hX6]
  push_cast
  omega

/-- `hypermap.hl`:4398 `lemma_planar_index_on_walkup_at_degenerate_dart`. -/
theorem planarIndex_edgeWalkup_degenerate (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hdeg : H.DartDegenerate x) : H.planarIndex = (H.edgeWalkup x).planarIndex := by
  rw [H.dartDegenerate_iff] at hdeg
  rcases hdeg with hiso | hedeg | hndeg | hfdeg
  · exact H.planarIndex_edgeWalkup_isolated hx hiso
  · exact H.planarIndex_edgeWalkup_edge_degenerate hx hedeg
  · obtain ⟨he, hn, hf⟩ := hndeg
    have h1 := (H.shift).planarIndex_edgeWalkup_edge_degenerate hx ⟨hn, hf, he⟩
    have h3 : ((H.shift).edgeWalkup x).planarIndex = (H.nodeWalkup x).planarIndex := by
      change ((H.shift).edgeWalkup x).planarIndex =
        (((H.shift).edgeWalkup x).shift.shift).planarIndex
      rw [← ((H.shift).edgeWalkup x).shift.planarIndex_shift]
      exact ((H.shift).edgeWalkup x).planarIndex_shift
    have h4 : H.nodeWalkup x = H.edgeWalkup x :=
      H.degenerate_walkup_first_eq hx ((H.dartDegenerate_iff x).mpr (Or.inr (Or.inr (Or.inl ⟨he, hn,
        hf⟩))))
    rw [H.planarIndex_shift, h1, h3, h4]
  · obtain ⟨he, hn, hf⟩ := hfdeg
    have h1 := (H.shift.shift).planarIndex_edgeWalkup_edge_degenerate hx ⟨hf, he, hn⟩
    have h2 : H.planarIndex = (H.shift.shift).planarIndex :=
      H.planarIndex_shift.trans H.shift.planarIndex_shift
    have h3 : ((H.shift.shift).edgeWalkup x).planarIndex = (H.faceWalkup x).planarIndex :=
      ((H.shift.shift).edgeWalkup x).planarIndex_shift
    have h4 : H.faceWalkup x = H.edgeWalkup x :=
      H.degenerate_walkup_second_eq hx ((H.dartDegenerate_iff x).mpr (Or.inr (Or.inr (Or.inr ⟨he,
        hn, hf⟩))))
    rw [h2, h1, h3, h4]

/-- `hypermap.hl`:4432 `lemma_card_walkup_dart`. -/
theorem card_walkup_dart (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.darts.card = (H.edgeWalkup x).darts.card + 1 := by
  change H.darts.card = (H.darts.erase x).card + 1
  rw [Finset.card_erase_of_mem hx]
  have hpos : 0 < H.darts.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-- `hypermap.hl`:4440 `lemma_splitting_case_count_edges`. -/
theorem splitting_case_count_edges (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hsplit : H.IsEdgeSplit x) : H.numberOfEdges + 1 = (H.edgeWalkup x).numberOfEdges := by
  obtain ⟨hnd, hnx⟩ := hsplit
  have hid : H.edge (H.nodeMap x) = H.edge x := (H.edge_eq_of_mem hnx).symm
  have hpart3 : (H.edgeWalkup x).edgeMap (H.edgeMap⁻¹ x) = H.faceMap⁻¹ x :=
    (H.edgeMap_walkup x x).2.2.1
      ⟨(Perm_apply_ne_self_iff_symm _ _).mp hnd.2.2,
        (Perm_apply_ne_self_iff_symm _ _).mp hnd.1⟩
  have hmem_f : H.faceMap⁻¹ x ∈ (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) := by
    have h1 := (H.edgeWalkup x).pow_edgeMap_mem_edge (H.edgeMap⁻¹ x) 1
    rwa [pow_one, hpart3] at h1
  have hid2 : (H.edgeWalkup x).edge (H.faceMap⁻¹ x) = (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) :=
    ((H.edgeWalkup x).edge_eq_of_mem hmem_f).symm
  have hne : (H.edgeWalkup x).edge (H.nodeMap x) ≠ (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) := by
    intro hcon
    apply (H.edge_split hx ⟨hnd, hnx⟩).1
    have h2 : H.faceMap⁻¹ x ∈ (H.edgeWalkup x).edge (H.faceMap⁻¹ x) :=
      (H.edgeWalkup x).mem_edge_self _
    rwa [hid2, ← hcon] at h2
  have hdiff := H.edgeSet_walkup hx
  rw [hid, Set.pair_eq_singleton] at hdiff
  exact ncard_succ_of_sdiff_pair H.edgeSet_finite (H.edgeWalkup x).edgeSet_finite
    ⟨x, hx, rfl⟩ hne
    ⟨H.nodeMap x, (H.nodeMap_walkup_mem_darts hx hnd.2.1).1, rfl⟩
    ⟨H.edgeMap⁻¹ x, (H.edgeMap_walkup_mem_darts hx hnd.1).2, rfl⟩ hdiff

/-- `hypermap.hl`:4491 `lemma_merge_case_count_edges`. -/
theorem merge_case_count_edges (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hmerge : H.IsEdgeMerge x) : H.numberOfEdges = (H.edgeWalkup x).numberOfEdges + 1 := by
  obtain ⟨hnd, hnx⟩ := hmerge
  have hne : H.edge x ≠ H.edge (H.nodeMap x) := (H.edge_ne_of_not_mem hnx).symm
  have hinv : H.edgeMap⁻¹ x ∈ H.edge x := H.edgeMap_permutes.symm_apply_mem_orbitMap x
  have hme := H.edge_merge hx ⟨hnd, hnx⟩
  have hid : (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) = (H.edgeWalkup x).edge (H.nodeMap x) := by
    have h1 : H.edgeMap⁻¹ x ∈ ({x} ∪ (H.edgeWalkup x).edge (H.nodeMap x) : Set α) := by
      rw [hme]; exact Set.mem_union_left _ hinv
    rcases h1 with h2 | h2
    · exact absurd (Set.mem_singleton_iff.mp h2) ((Perm_apply_ne_self_iff_symm _ _).mp hnd.1)
    · exact ((H.edgeWalkup x).edge_eq_of_mem h2).symm
  have hdiff := H.edgeSet_walkup hx
  rw [hid, Set.pair_eq_singleton] at hdiff
  exact (ncard_succ_of_sdiff_pair (H.edgeWalkup x).edgeSet_finite H.edgeSet_finite
    ⟨H.nodeMap x, (H.nodeMap_walkup_mem_darts hx hnd.2.1).1, rfl⟩
    hne ⟨x, hx, rfl⟩ ⟨H.nodeMap x, H.nodeMap_apply_mem hx, rfl⟩ hdiff.symm).symm

/-- `hypermap.hl`:4540 `lemma_walkup_count_nodes`. -/
theorem walkup_count_nodes (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hnd : H.DartNondegenerate x) : H.numberOfNodes = (H.edgeWalkup x).numberOfNodes :=
  ncard_eq_of_sdiff_singleton H.nodeSet_finite (H.edgeWalkup x).nodeSet_finite
    ⟨x, hx, rfl⟩ ⟨H.nodeMap.symm x, (H.nodeMap_walkup_mem_darts hx hnd.2.1).2, rfl⟩
    (H.nodeSet_walkup hx)

/-- `hypermap.hl`:4563 `lemma_walkup_count_faces`. -/
theorem walkup_count_faces (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hnd : H.DartNondegenerate x) : H.numberOfFaces = (H.edgeWalkup x).numberOfFaces :=
  ncard_eq_of_sdiff_singleton H.faceSet_finite (H.edgeWalkup x).faceSet_finite
    ⟨x, hx, rfl⟩ ⟨H.faceMap.symm x, (H.faceMap_walkup_mem_darts hx hnd.2.2).2, rfl⟩
    (H.faceSet_walkup hx)

/-- `hypermap.hl`:4589 `lemma_walkup_count_splitting_components`. -/
theorem walkup_count_splitting_components (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hnd : H.DartNondegenerate x)
    (hsplit : (H.edgeWalkup x).combComponent (H.nodeMap x) ≠
      (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x)) :
    H.numberOfComponents + 1 = (H.edgeWalkup x).numberOfComponents :=
  ncard_succ_of_sdiff_pair H.setOfComponents_finite (H.edgeWalkup x).setOfComponents_finite
    ⟨x, hx, rfl⟩ hsplit
    ⟨H.nodeMap x, (H.nodeMap_walkup_mem_darts hx hnd.2.1).1, rfl⟩
    ⟨H.edgeMap⁻¹ x, (H.edgeMap_walkup_mem_darts hx hnd.1).2, rfl⟩
    (H.setOfComponents_walkup hx)

/-- `hypermap.hl`:4616 `lemma_walkup_count_not_splitting_components`. -/
theorem walkup_count_not_splitting_components (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hnd : H.DartNondegenerate x)
    (hnsplit : (H.edgeWalkup x).combComponent (H.nodeMap x) =
      (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x)) :
    H.numberOfComponents = (H.edgeWalkup x).numberOfComponents := by
  have hdiff := H.setOfComponents_walkup hx
  rw [hnsplit, Set.pair_eq_singleton] at hdiff
  exact ncard_eq_of_sdiff_singleton H.setOfComponents_finite (H.edgeWalkup x).setOfComponents_finite
    ⟨x, hx, rfl⟩ ⟨H.edgeMap⁻¹ x, (H.edgeMap_walkup_mem_darts hx hnd.1).2, rfl⟩ hdiff

/-- `hypermap.hl`:4639 `is_splitting_component`. -/
def IsSplittingComponent (H : Hypermap α) (x : α) : Prop :=
  (H.edgeWalkup x).combComponent (H.nodeMap x) ≠ (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x)

/--
The two suture components are equal in the Merge case (`hypermap.hl`: 4641 for `J1`).
-/
theorem merge_combComponent_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hmerge : H.IsEdgeMerge x) :
    (H.edgeWalkup x).combComponent (H.nodeMap x) =
      (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x) := by
  obtain ⟨hnd, hnx⟩ := hmerge
  have hinv : H.edgeMap⁻¹ x ∈ H.edge x := H.edgeMap_permutes.symm_apply_mem_orbitMap x
  have h1 : H.edgeMap⁻¹ x ∈ ({x} ∪ (H.edgeWalkup x).edge (H.nodeMap x) : Set α) := by
    rw [H.edge_merge hx ⟨hnd, hnx⟩]; exact Set.mem_union_left _ hinv
  rcases h1 with h2 | h2
  · exact absurd (Set.mem_singleton_iff.mp h2) ((Perm_apply_ne_self_iff_symm _ _).mp hnd.1)
  · exact (H.edgeWalkup x).combComponent_eq_of_mem ((H.edgeWalkup x).edge_subset_component _ h2)

/-- `hypermap.hl`:4641 `lemma_planar_index_on_nondegenerate`. -/
theorem planarIndex_edgeWalkup_nondegenerate (H : Hypermap α) {x : α}
    (hx : x ∈ H.darts) (hnd : H.DartNondegenerate x) :
    (H.IsEdgeSplit x ∧ ¬ H.IsSplittingComponent x →
      H.planarIndex + 2 = (H.edgeWalkup x).planarIndex) ∧
    (¬(H.IsEdgeSplit x ∧ ¬ H.IsSplittingComponent x) →
      H.planarIndex = (H.edgeWalkup x).planarIndex) := by
  have hN := H.walkup_count_nodes hx hnd
  have hF := H.walkup_count_faces hx hnd
  have hD := H.card_walkup_dart hx
  constructor
  · intro ⟨hsplit, hnsplit⟩
    have hE := H.splitting_case_count_edges hx hsplit
    have hC := H.walkup_count_not_splitting_components hx hnd (not_not.mp hnsplit)
    unfold planarIndex
    omega
  · intro h
    by_cases hsplit : H.IsEdgeSplit x
    · have hsc : H.IsSplittingComponent x := by
        by_contra hcon
        exact h ⟨hsplit, hcon⟩
      have hE := H.splitting_case_count_edges hx hsplit
      have hC := H.walkup_count_splitting_components hx hnd hsc
      unfold planarIndex
      omega
    · have hmerge : H.IsEdgeMerge x := ⟨hnd, fun hcon => hsplit ⟨hnd, hcon⟩⟩
      have hE := H.merge_case_count_edges hx hmerge
      have hC := H.walkup_count_not_splitting_components hx hnd
        (H.merge_combComponent_eq hx hmerge)
      unfold planarIndex
      omega

/-- `hypermap.hl`:4705 `lemma_desc_planar_index`. -/
theorem planarIndex_le_edgeWalkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.planarIndex ≤ (H.edgeWalkup x).planarIndex := by
  rcases H.dartNondegenerate_or_dartDegenerate x with hnd | hdeg
  · obtain ⟨h1, h2⟩ := H.planarIndex_edgeWalkup_nondegenerate hx hnd
    by_cases h : H.IsEdgeSplit x ∧ ¬ H.IsSplittingComponent x
    · have := h1 h; omega
    · have := h2 h; omega
  · have := H.planarIndex_edgeWalkup_degenerate hx hdeg; omega

/-- `hypermap.hl`:4721 `lemmaBISHKQW`. -/
theorem planarIndex_le_walkups (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.planarIndex ≤ (H.edgeWalkup x).planarIndex ∧
      H.planarIndex ≤ (H.nodeWalkup x).planarIndex ∧
        H.planarIndex ≤ (H.faceWalkup x).planarIndex := by
  refine ⟨H.planarIndex_le_edgeWalkup hx, ?_, ?_⟩
  · have h1 := (H.shift).planarIndex_le_edgeWalkup hx
    rw [← H.planarIndex_shift] at h1
    have h2 : ((H.shift).edgeWalkup x).planarIndex = (H.nodeWalkup x).planarIndex := by
      change ((H.shift).edgeWalkup x).planarIndex =
        (((H.shift).edgeWalkup x).shift.shift).planarIndex
      rw [← ((H.shift).edgeWalkup x).shift.planarIndex_shift]
      exact ((H.shift).edgeWalkup x).planarIndex_shift
    rwa [h2] at h1
  · have h1 := (H.shift.shift).planarIndex_le_edgeWalkup hx
    rw [← H.planarIndex_shift.trans H.shift.planarIndex_shift] at h1
    have h3 : ((H.shift.shift).edgeWalkup x).planarIndex = (H.faceWalkup x).planarIndex :=
      ((H.shift.shift).edgeWalkup x).planarIndex_shift
    rwa [h3] at h1

/--
`hypermap.hl`: 4741 `lemmaFOAGLPA` (Euler Principle: `planar_index ≤ 0`).
-/
theorem planarIndex_le_zero (H : Hypermap α) : H.planarIndex ≤ 0 := by
  have key : ∀ n : ℕ, ∀ H : Hypermap α, H.darts.card ≤ n → H.planarIndex ≤ 0 := by
    intro n
    induction n with
    | zero =>
      intro H h
      exact (H.planarIndex_eq_zero_of_darts_card_eq_zero (by omega)).le
    | succ n ihn =>
      intro H h
      by_cases hd : H.darts = ∅
      · exact (H.planarIndex_eq_zero_of_darts_card_eq_zero (Finset.card_eq_zero.mpr hd)).le
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hd
        have h1 := H.planarIndex_le_edgeWalkup hx
        have h2 : (H.edgeWalkup x).planarIndex ≤ 0 := ihn _ (by
          change (H.darts.erase x).card ≤ n
          rw [Finset.card_erase_of_mem hx]
          omega)
        omega
  exact key H.darts.card H le_rfl

/-- `hypermap.hl`:4771 `lemmaSGCOSXK`. -/
theorem planar_walkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) (hplanar : H.Planar) :
    (H.edgeWalkup x).Planar ∧ (H.nodeWalkup x).Planar ∧ (H.faceWalkup x).Planar := by
  rw [H.planar_iff_planarIndex_eq_zero] at hplanar
  obtain ⟨hE, hN, hF⟩ := H.planarIndex_le_walkups hx
  have h1 := (H.edgeWalkup x).planarIndex_le_zero
  have h2 := (H.nodeWalkup x).planarIndex_le_zero
  have h3 := (H.faceWalkup x).planarIndex_le_zero
  refine ⟨?_, ?_, ?_⟩ <;> rw [planar_iff_planarIndex_eq_zero] <;> omega

end Hypermap
end Kepler.Text
end
