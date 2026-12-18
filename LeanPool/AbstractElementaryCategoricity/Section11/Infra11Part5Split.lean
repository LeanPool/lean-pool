/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description,
  system to arrow
- excerpt: aec.tex 4364 "splitting off the last axis identifies a system of shape L' with an arrow
  X → Y in G_L such that the complementary piece at s has size µ for s ∈ Q and is empty for s ∉ Q";
  4372 "put X_s = Z_s and Y_s = Z_{s∪{k}}. A partition for Y is obtained by combining H_s with
  H_{s∪{k}} when s ∈ Q, and using H_s alone otherwise."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_5_le_le {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    (Z : GeometricSystem K n L) {a b c : Finset (Fin n)} (h1 : a ⊆ b) (h2 : b ⊆ c) (h3 : a ⊆ c)
    (x : (Z.vertex a).carrier) : Z.le h2 (Z.le h1 x) = Z.le h3 x :=
  (DFunLike.congr_fun (Z.le_trans h1 h2) x).symm

theorem infra_11_5_image_le {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (Z : GeometricSystem K n L) {a b c : Finset (Fin n)} (h1 : a ⊆ b)
    (h2 : b ⊆ c) (h3 : a ⊆ c) (A : Set (Z.vertex a).carrier) :
    Z.le h2 '' (Z.le h1 '' A) = Z.le h3 '' A := by
  rw [Set.image_image]
  exact Set.image_congr (fun x _ => infra_11_5_le_le Z h1 h2 h3 x)

/-- Independence transfers along the inclusions of a pointed system above `λ₀` (Theorem 10.5). -/
theorem infra_11_5_indep_le (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {Z : GeometricSystem K n L} (PZ : Z.IsPointed D)
    (hcard : ∀ t, D.lam0 ≤ Model.card (Z.vertex t)) {t u : Finset (Fin n)} (h : t ⊆ u)
    (S : Set (Z.vertex t).carrier) : Z.indep t S ↔ Z.indep u (Z.le h '' S) := by
  rw [PZ.indep_eq, PZ.indep_eq]
  exact pointIndep_map_iff K D hD _ _ _ _ (Z.le h) (Z.inK t) (Z.inK u) (PZ.copy_strong t)
    (Z.le_strong h) (PZ.copy_comm h) (hcard t) hls0 S

/-- A pointed system uniform at `μ ≥ λ₀` has all vertices of size at least `λ₀`. -/
theorem infra_11_5_card_vertex {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) {Z : GeometricSystem K n L} {μ : Cardinal.{u}}
    (hZ : Z.UniformAt μ) (hμ : D.lam0 ≤ μ) (t : Finset (Fin n)) :
    D.lam0 ≤ Model.card (Z.vertex t) := by
  have h1 : #(Z.piece ∅ hL.empty_mem) = μ := by rw [Z.piece_card]; exact hZ.2 _ _
  have h2 : #(Z.piece ∅ hL.empty_mem) ≤ Model.card (Z.vertex ∅) := Cardinal.mk_set_le _
  have h3 : Model.card (Z.vertex ∅) ≤ Model.card (Z.vertex t) :=
    Cardinal.mk_le_of_injective (Z.le (Finset.empty_subset t)).injective
  exact hμ.trans (h1 ▸ h2 |>.trans h3)

theorem infra_11_5_split (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → ∀ (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L),
      UpwardClosed L Q → Lemma115Split D hL hQ μ := by
  classical
  refine ⟨D.lam0 ⊔ ℵ₀, fun μ hμ Q hQ hup Z PZ hZ => ?_⟩
  have hμ0 : D.lam0 ≤ μ := le_sup_left.trans hμ
  have hμω : ℵ₀ ≤ μ := le_sup_right.trans hμ
  have hcard : ∀ t, D.lam0 ≤ Model.card (Z.vertex t) :=
    infra_11_5_card_vertex Z.admissible hZ hμ0
  have tr : ∀ {t u : Finset (Fin (n + 1))} (h : t ⊆ u) (S : Set (Z.vertex t).carrier),
      Z.indep t S ↔ Z.indep u (Z.le h '' S) := fun h S =>
    infra_11_5_indep_le K D hD hls0 PZ hcard h S
  have LL : ∀ {a b c : Finset (Fin (n + 1))} (h1 : a ⊆ b) (h2 : b ⊆ c) (h3 : a ⊆ c)
      (x : (Z.vertex a).carrier), Z.le h2 (Z.le h1 x) = Z.le h3 x := fun h1 h2 h3 x =>
    infra_11_5_le_le Z h1 h2 h3 x
  have hcu : ∀ {s t : Finset (Fin n)}, s ≠ t → castUp n s ≠ castUp n t := fun hst e =>
    hst (by simpa [toOld_castUp] using congrArg (toOld n) e)
  have hwl : ∀ {s t : Finset (Fin n)}, s ≠ t → withLast n s ≠ withLast n t := fun hst e =>
    hst (by simpa [toOld_withLast] using congrArg (toOld n) e)
  have hcw : ∀ s t : Finset (Fin n), castUp n s ≠ withLast n t := fun s t e =>
    last_not_mem_castUp n s (e ▸ last_mem_withLast n t)
  -- Pieces of `Z` in the top, as one set.
  set PS : Set (Z.vertex Finset.univ).carrier :=
    {y | ∃ s, ∃ hs : s ∈ extendFamily n L Q, ∃ z, z ∈ Z.piece s hs ∧
      Z.le (Finset.subset_univ s) z = y} with hPS
  have hlowU : castUp n (Finset.univ : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hupU : withLast n (Finset.univ : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  -- The lower layer is pointed.
  let PX : (Z.lowerLayer hL).IsPointed D :=
    { copy := fun t => PZ.copy (castUp n t)
      copy_strong := fun t => PZ.copy_strong _
      copy_delta := fun t => PZ.copy_delta _
      root_diagram := PZ.diagram _
      copy_comm := fun h => PZ.copy_comm _
      inP_eq := fun t => PZ.inP_eq _
      indep_eq := fun t S => PZ.indep_eq _ S
      piece_disjoint := by
        intro s hs t ht hst
        change Disjoint (Z.le (castUp_mono (Finset.subset_univ s)) ''
            Z.piece (castUp n s) (castUp_mem_extendFamily hs))
          (Z.le (castUp_mono (Finset.subset_univ t)) ''
            Z.piece (castUp n t) (castUp_mem_extendFamily ht))
        refine Disjoint.of_image (f := Z.le hlowU) ?_
        rw [infra_11_5_image_le Z _ _ (Finset.subset_univ _),
          infra_11_5_image_le Z _ _ (Finset.subset_univ _)]
        exact PZ.piece_disjoint _ _ _ _ (hcu hst)
      piece_indep := by
        intro F hF hsub
        refine (PZ.indep_eq _ F).mp ((tr hlowU F).mpr ?_)
        refine (PZ.indep_eq _ _).mpr (PZ.piece_indep _ (hF.image _) ?_)
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨s, hs, z, hz, rfl⟩ := hsub hx
        exact ⟨castUp n s, castUp_mem_extendFamily hs, z, hz, (LL _ _ _ z).symm⟩ }
  -- The upper layer is pointed.
  have hupper_mem : ∀ s (hs : s ∈ L) (y : (Z.vertex (withLast n s)).carrier),
      y ∈ Z.upperPiece s hs →
      (∃ z, z ∈ Z.piece (castUp n s) (castUp_mem_extendFamily hs) ∧
        Z.le (Finset.subset_univ _) z = Z.le (Finset.subset_univ _) y) ∨
      (∃ hq : s ∈ Q, y ∈ Z.piece (withLast n s) (withLast_mem_extendFamily hq)) := by
    rintro s hs y (⟨z, hz, rfl⟩ | ⟨hq, hy⟩)
    · exact Or.inl ⟨z, hz, (LL _ _ _ z).symm⟩
    · exact Or.inr ⟨hq, hy⟩
  let PY : (Z.upperLayer hL hQ).IsPointed D :=
    { copy := fun t => PZ.copy (withLast n t)
      copy_strong := fun t => PZ.copy_strong _
      copy_delta := fun t => PZ.copy_delta _
      root_diagram := PZ.diagram _
      copy_comm := fun h => PZ.copy_comm _
      inP_eq := fun t => PZ.inP_eq _
      indep_eq := fun t S => PZ.indep_eq _ S
      piece_disjoint := by
        intro s hs t ht hst
        change Disjoint (Z.le (withLast_mono (Finset.subset_univ s)) '' Z.upperPiece s hs)
          (Z.le (withLast_mono (Finset.subset_univ t)) '' Z.upperPiece t ht)
        refine Disjoint.of_image (f := Z.le hupU) ?_
        rw [Set.image_image, Set.image_image]
        rw [Set.disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy0⟩
        have hyy : Z.le (Finset.subset_univ _) y' = Z.le (Finset.subset_univ _) y :=
          (LL _ hupU _ y').symm.trans (hyy0.trans (LL _ hupU _ y))
        rcases hupper_mem s hs y hy with ⟨z, hz, ez⟩ | ⟨hq, hz⟩ <;>
          rcases hupper_mem t ht y' hy' with ⟨z', hz', ez'⟩ | ⟨hq', hz'⟩
        · exact Set.disjoint_left.mp (PZ.piece_disjoint _ _ _ _ (hcu hst)) ⟨z, hz, ez⟩
            ⟨z', hz', ez'.trans hyy⟩
        · exact Set.disjoint_left.mp (PZ.piece_disjoint _ _ _ _ (hcw s t)) ⟨z, hz, ez⟩
            ⟨y', hz', hyy⟩
        · exact Set.disjoint_left.mp (PZ.piece_disjoint _ _ _ _ (hcw t s).symm) ⟨y, hz, rfl⟩
            ⟨z', hz', ez'.trans hyy⟩
        · exact Set.disjoint_left.mp (PZ.piece_disjoint _ _ _ _ (hwl hst)) ⟨y, hz, rfl⟩
            ⟨y', hz', hyy⟩
      piece_indep := by
        intro F hF hsub
        refine (PZ.indep_eq _ F).mp ((tr hupU F).mpr ?_)
        refine (PZ.indep_eq _ _).mpr (PZ.piece_indep _ (hF.image _) ?_)
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨s, hs, y, hy, rfl⟩ := hsub hx
        change ∃ u, ∃ hu : u ∈ extendFamily n L Q, ∃ z, z ∈ Z.piece u hu ∧
          Z.le (Finset.subset_univ u) z = Z.le hupU (Z.le (withLast_mono (Finset.subset_univ s)) y)
        rcases hupper_mem s hs y hy with ⟨z, hz, ez⟩ | ⟨hq, hz⟩
        · exact ⟨castUp n s, castUp_mem_extendFamily hs, z, hz, ez.trans (LL _ _ _ y).symm⟩
        · exact ⟨withLast n s, withLast_mem_extendFamily hq, y, hz, (LL _ _ _ y).symm⟩ }
  -- Sizes.
  have hpc : ∀ u (hu : u ∈ extendFamily n L Q), #(Z.piece u hu) = μ := fun u hu => by
    rw [Z.piece_card]; exact hZ.2 _ _
  have hcomp_eq : ∀ s (hs : s ∈ L) (hq : s ∈ Q),
      Z.upperComplement s hs = Z.piece (withLast n s) (withLast_mem_extendFamily (L := L) hq) := by
    intro s hs hq
    ext y; exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hq, hy⟩⟩
  have hcomp_empty : ∀ s (hs : s ∈ L), s ∉ Q → Z.upperComplement s hs = ∅ := by
    intro s hs hq
    ext y; exact ⟨fun ⟨h, _⟩ => absurd h hq, fun h => h.elim⟩
  have hcompl_le : ∀ s (hs : s ∈ L), #(Z.upperComplement s hs) ≤ μ := by
    intro s hs
    by_cases hq : s ∈ Q
    · rw [hcomp_eq s hs hq, hpc]
    · rw [hcomp_empty s hs hq]; simp
  have hold : ∀ s (hs : s ∈ L),
      #(Z.le (castUp_subset_withLast s) '' Z.piece (castUp n s) (castUp_mem_extendFamily hs)) = μ :=
    fun s hs => by
      rw [Cardinal.mk_image_eq (Z.le _).injective, hpc]
  refine ⟨PX, PY, fun t => rfl, fun t => rfl, ⟨hZ.1, fun s hs => hZ.2 _ _⟩, ⟨hZ.1, ?_⟩, ?_⟩
  · intro s hs
    change #(Z.upperPiece s hs) = μ
    refine le_antisymm ?_ ?_
    · refine (Cardinal.mk_union_le _ _).trans ?_
      rw [hold s hs]
      exact (add_le_add le_rfl (hcompl_le s hs)).trans (Cardinal.add_eq_self hμω).le
    · rw [← hold s hs]
      exact Cardinal.mk_le_mk_of_subset Set.subset_union_left
  refine ⟨{
    onVertex := Z.layerMap hL hQ
    onVertex_strong := fun s => Z.le_strong _
    comm := ?_
    extends_piece := fun s hs => Set.subset_union_left
    indep_image := fun s S => tr _ S }, fun s => rfl, fun s => PZ.copy_comm _, ?_, ?_, hcomp_empty⟩
  · intro s t h
    ext x
    change Z.le (castUp_subset_withLast t) (Z.le (castUp_mono h) x) =
      Z.le (withLast_mono h) (Z.le (castUp_subset_withLast s) x)
    exact (LL _ _ (castUp_subset_withLast_iff.mpr h) x).trans
      (LL _ _ (castUp_subset_withLast_iff.mpr h) x).symm
  · intro s hs
    refine ⟨Set.disjoint_left.mpr ?_, rfl⟩
    rintro _ ⟨z, hz, rfl⟩ ⟨hq, hy⟩
    refine Set.disjoint_left.mp (PZ.piece_disjoint _ _ _ _ (hcw s s)) ⟨z, hz, rfl⟩ ⟨_, hy, ?_⟩
    exact LL _ _ _ z
  · intro s hs hq
    rw [hcomp_eq s hs hq, hpc]

end
end AEC
