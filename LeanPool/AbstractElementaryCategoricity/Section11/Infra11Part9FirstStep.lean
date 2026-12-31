/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Theorem119
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Split
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Maps
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4ReplaceRoot

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), first assertion, next axis
- excerpt: aec.tex 4551 "Suppose the second assertion is known for all shapes on fewer axes. For a
  shape with last-axis description L', apply the first assertion for L to its lower layers and then
  the second assertion for L to its upper layers. The pieces added at labels in Q are exactly the
  pieces bearing labels s ∪ {k} in L'. Prescribe their given bijections, and prescribe the empty
  maps at the other labels. This produces the desired isomorphism of the two-layer systems by
  Lemma 11.5. If an auxiliary root basis has been chosen, replace the target root basis by its
  image under the prescribed root isomorphism; Lemma 11.4 permits that replacement without changing
  any prescribed nonroot piece. Thus the first assertion at the next number of axes follows from
  the preceding second assertion."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A system re-pieced by a witnessing partition of the same size is again a pointed system
uniform at `μ` with the same copies (Lemma 11.4). -/
def infra119RepiecePointed {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {Z : GeometricSystem K n L} (PZ : Z.IsPointed D)
    (P : ∀ s, s ∈ L → Set (Z.vertex s).carrier) (hP : Z.IsWitnessingPartition P) :
    (Z.repiece P).IsPointed D where
  copy := PZ.copy
  copy_strong := PZ.copy_strong
  copy_delta := PZ.copy_delta
  root_diagram := PZ.root_diagram
  copy_comm := PZ.copy_comm
  inP_eq t := by
    change PointClosureOf (Z.indep t) _ = _
    rw [← hP.2.2 t, PZ.inP_eq]
    rfl
  indep_eq := PZ.indep_eq
  piece_disjoint := hP.1
  piece_indep F hF hsub := (PZ.indep_eq _ F).mp (hP.2.1 F hF hsub)

/-- Equal sets are equivalent as types. -/
def infra119SetEq {α : Type u} {s t : Set α} (h : s = t) : s ≃ t := h ▸ Equiv.refl _

@[simp] theorem infra_11_9_setEq_apply {α : Type u} {s t : Set α} (h : s = t) (x : s) :
    (infra119SetEq h x).val = x.val := by
  subst h; rfl

theorem infra_11_9_first_step (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L Q : Set (Finset (Fin n))} (hL : Admissible n L)
    (hQ : Q ⊆ L) (hup : UpwardClosed L Q) (T : Set Cardinal.{u})
    (hT : EligibleSubclass Set.univ T)
    (h : ∀ μ ∈ T, ClassifyExtend D n L μ ∧ ClassifyAmalgam D n L μ) :
    ∃ T', EligibleSubclass T T' ∧ ∀ μ ∈ T', ClassifyExtend D (n + 1) (extendFamily n L Q) μ := by
  classical
  have hL' : Admissible (n + 1) (extendFamily n L Q) := Admissible.step hL hQ hup
  obtain ⟨θ1, hsplit⟩ := infra_11_5_split K D hD hls0 hL
  obtain ⟨θ2, hrep⟩ := infra_11_4_replace_root K D hD hls0 hL'
  have hTt := hT.tail (θ1 ⊔ θ2 ⊔ D.lam0)
  refine ⟨eligibleTail T (θ1 ⊔ θ2 ⊔ D.lam0), ⟨fun μ hμ => hμ.1, hTt.2.1, hTt.2.2⟩, ?_⟩
  rintro μ ⟨hμT, hμ⟩ Z Z' PZ PZ' hZ hZ' e0 he0 e
  simp only [sup_le_iff] at hμ
  obtain ⟨⟨hμ1, hμ2⟩, hμ0⟩ := hμ
  obtain ⟨hExt, hAm⟩ := h μ hμT
  have hcard' : ∀ t, D.lam0 ≤ Model.card (Z'.vertex t) := infra_11_5_card_vertex hL' hZ' hμ0
  have hcard : ∀ t, D.lam0 ≤ Model.card (Z.vertex t) := infra_11_5_card_vertex hL' hZ hμ0
  have h0L : (∅ : Finset (Fin (n + 1))) ∈ extendFamily n L Q := hL'.empty_mem
  -- Replace the target root basis by the image of the source root basis (aec.tex 4480).
  set B : Set (Z'.vertex ∅).carrier := e0 '' Z.piece ∅ h0L with hB
  have hW := hrep μ hμ2 Z Z' PZ PZ' hZ hZ' e0 he0
  set Z'' := Z'.repiece (Z'.rootReplaced B) with hZ''
  let PZ'' : Z''.IsPointed D := infra119RepiecePointed PZ' _ hW
  have hroot : ∀ (hs : (∅ : Finset (Fin (n + 1))) ∈ extendFamily n L Q),
      Z'.rootReplaced B ∅ hs = B := fun hs => by
    simp [GeometricSystem.rootReplaced]
  have hnonroot : ∀ s (hs : s ∈ extendFamily n L Q), s ≠ ∅ →
      Z'.rootReplaced B s hs = Z'.piece s hs := fun s hs h0 => by
    simp [GeometricSystem.rootReplaced, h0]
  have hZ''u : Z''.UniformAt μ := by
    refine ⟨hZ'.1, fun s hs => ?_⟩
    change #(Z'.rootReplaced B s hs) = μ
    by_cases h0 : s = ∅
    · subst h0
      rw [hroot, hB, Cardinal.mk_image_eq e0.injective, Z.piece_card]; exact hZ.2 _ _
    · rw [hnonroot s hs h0, Z'.piece_card]; exact hZ'.2 _ _
  -- Split both systems into their two layers (Lemma 11.5).
  obtain ⟨PX, PY, hPXc, hPYc, hXu, hYu, f, hf, hfP, hfC, -, -⟩ := hsplit μ hμ1 Q hQ hup Z PZ hZ
  obtain ⟨PX'', PY'', hPXc'', hPYc'', hXu'', hYu'', f'', hf'', hfP'', hfC'', -, -⟩ :=
    hsplit μ hμ1 Q hQ hup Z'' PZ'' hZ''u
  -- First assertion for `L` on the lower layers.
  have hcu0 : ∀ s : Finset (Fin n), s ≠ ∅ → castUp n s ≠ ∅ := fun s hs e' =>
    hs (Finset.map_eq_empty.mp e')
  let eX : ∀ s (hs : s ∈ L), s ≠ ∅ → (Z.lowerLayer hL).piece s hs ≃ (Z''.lowerLayer hL).piece s
    hs :=
    fun s hs h0 => (e (castUp n s) (castUp_mem_extendFamily hs) (hcu0 s h0)).trans
      (infra119SetEq (hnonroot _ _ (hcu0 s h0)).symm)
  obtain ⟨φ, hφbij, hφ0, hφe⟩ := hExt _ _ PX PX'' hXu hXu'' e0
    (fun a => by rw [hPXc, hPXc'']; exact he0 a) eX
  -- `φ` carries the chosen pieces onto the chosen pieces.
  have hφpiece : ∀ s (hs : s ∈ L),
      φ.onVertex s '' (Z.lowerLayer hL).piece s hs = (Z''.lowerLayer hL).piece s hs := by
    intro s hs
    by_cases h0 : s = ∅
    · subst h0
      change φ.onVertex ∅ '' Z.piece ∅ (castUp_mem_extendFamily hs) =
        Z'.rootReplaced B ∅ (castUp_mem_extendFamily hs)
      refine Eq.trans ?_ (hroot (castUp_mem_extendFamily hs)).symm
      exact Set.image_congr (fun x _ => hφ0 x)
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hφe s hs h0 ⟨x, hx⟩]; exact (eX s hs h0 ⟨x, hx⟩).property
      · intro hy
        obtain ⟨x, hx⟩ := (eX s hs h0).surjective ⟨y, hy⟩
        refine ⟨x.val, x.property, ?_⟩
        rw [hφe s hs h0 x, hx]
  have hφindep : ∀ t (S : Set ((Z.lowerLayer hL).vertex t).carrier),
      (Z.lowerLayer hL).indep t S ↔ (Z''.lowerLayer hL).indep t (φ.onVertex t '' S) := by
    intro t S
    rw [PX.indep_eq, PX''.indep_eq]
    exact pointIndep_map_iff K D hD _ _ _ _ (φ.onVertex t) ((Z.lowerLayer hL).inK t)
      ((Z''.lowerLayer hL).inK t) (PX.copy_strong t) (φ.onVertex_strong t) (φ.pointed t)
      (hcard _) hls0 S
  let φG : GeometricArrow K (Z.lowerLayer hL) (Z''.lowerLayer hL) :=
    { onVertex := φ.onVertex
      onVertex_strong := φ.onVertex_strong
      comm := φ.comm
      extends_piece := fun s hs => (hφpiece s hs).subset
      indep_image := hφindep }
  obtain ⟨fZ, hfZ⟩ := GeometricArrow.exists_comp K _ _ _ φG f''
  have hfZP : fZ.IsPointed PX PY'' := by
    intro t
    ext a
    rw [hfZ]
    simp only [Language.Embedding.comp_apply]
    have h1 := DFunLike.congr_fun (φ.pointed t) a
    have h2 := DFunLike.congr_fun (hfP'' t) a
    simp only [Language.Embedding.comp_apply] at h1 h2
    change f''.onVertex t (φ.onVertex t (PX.copy t a)) = PY''.copy t a
    rw [h1, h2]
  have hfZC : IsPieceExtension fZ (fun s hs => Z''.upperComplement s hs) := by
    intro s hs
    have himg : fZ.onVertex s '' (Z.lowerLayer hL).piece s hs =
        f''.onVertex s '' (Z''.lowerLayer hL).piece s hs := by
      rw [← hφpiece s hs, Set.image_image]
      exact Set.image_congr (fun x _ => by rw [hfZ]; rfl)
    rw [himg]; exact hfC'' s hs
  -- Prescribed bijections of the complementary pieces.
  have hwl0 : ∀ s : Finset (Fin n), withLast n s ≠ ∅ := fun s e' =>
    by simpa [e'] using last_mem_withLast n s
  let eC : ∀ s (hs : s ∈ L), Z.upperComplement s hs ≃ Z''.upperComplement s hs := fun s hs =>
    if hq : s ∈ Q then
      (infra119SetEq (by ext y; exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hq, hy⟩⟩)).trans
        ((e (withLast n s) (withLast_mem_extendFamily hq) (hwl0 s)).trans
          (infra119SetEq (by
            ext y
            constructor
            · intro hy
              exact ⟨hq, by
                change y ∈ Z'.rootReplaced B _ _
                rw [hnonroot _ _ (hwl0 s)]; exact hy⟩
            · rintro ⟨hq', hy⟩
              have hy' : y ∈ Z'.rootReplaced B _ _ := hy
              rw [hnonroot _ _ (hwl0 s)] at hy'
              exact hy')))
    else
      { toFun := fun x => absurd x.property.1 hq
        invFun := fun x => absurd x.property.1 hq
        left_inv := fun x => absurd x.property.1 hq
        right_inv := fun x => absurd x.property.1 hq }
  obtain ⟨g, hgP, hgbij, hgf, hge⟩ := hAm _ _ _ PX PY PY'' hXu hYu hYu'' f fZ hfP hfZP
    (fun s hs => Z.upperComplement s hs) (fun s hs => Z''.upperComplement s hs) hfC hfZC eC
  -- Glue the two layers (Lemma 11.5 on maps).
  obtain ⟨hG, hGc, hGw⟩ := infra_11_5_maps K hL hQ Z Z'' φG g
    (by
      intro s
      ext x
      have := hgf s x
      rw [hf s, hfZ s, Language.Embedding.comp_apply, hf'' s] at this
      exact this)
    (by
      rintro s hs _ ⟨y, hy, rfl⟩
      rw [hge s hs ⟨y, hy⟩]; exact (eC s hs ⟨y, hy⟩).property)
  -- The glued map is an isomorphism of `G_{L'}` (Definition 11.1 arrow, aec.tex 4338).
  have hpt : ∀ t, (hG.onVertex t).comp (PZ.copy t) = PZ'.copy t := by
    intro t
    rcases infra_11_5_label_rep t with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · ext c
      have e2 := DFunLike.congr_fun (φ.pointed a) c
      rw [hPXc, hPXc''] at e2
      exact (DFunLike.congr_fun (hGc a) _).trans e2
    · ext c
      have e2 := DFunLike.congr_fun (hgP a) c
      rw [hPYc, hPYc''] at e2
      exact (DFunLike.congr_fun (hGw a) _).trans e2
  refine ⟨{
    onVertex := hG.onVertex
    onVertex_strong := hG.onVertex_strong
    comm := hG.comm
    pointed := hpt
    extends_witness := ⟨Z.piece, Z'.rootReplaced B, PZ.piece_witnessing, hW,
      fun s hs => hG.extends_piece s hs⟩ }, ?_, ?_, ?_⟩
  · intro t
    rcases infra_11_5_label_rep t with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · change Function.Bijective (hG.onVertex (castUp n a))
      rw [hGc a]; exact hφbij a
    · change Function.Bijective (hG.onVertex (withLast n a))
      rw [hGw a]; exact hgbij a
  · intro x
    change hG.onVertex (castUp n ∅) x = e0 x
    rw [hGc ∅]; exact hφ0 x
  · intro s hs hs0 x
    rcases infra_11_5_label_rep s with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have ha : a ∈ L := by
        rcases mem_extendFamily.mp hs with ⟨b, hb, e'⟩ | ⟨b, hb, e'⟩
        · rw [← toOld_castUp a, e', toOld_castUp]; exact hb
        · exact absurd (e' ▸ last_mem_withLast n b) (last_not_mem_castUp n a)
      have ha0 : a ≠ ∅ := fun h' => hs0 (by rw [h']; rfl)
      change hG.onVertex (castUp n a) x.val = _
      rw [hGc a]
      exact (hφe a ha ha0 x).trans (infra_11_9_setEq_apply _ _)
    · have hq : a ∈ Q := by
        rcases mem_extendFamily.mp hs with ⟨b, hb, e'⟩ | ⟨b, hb, e'⟩
        · exact absurd (e' ▸ last_mem_withLast n a) (last_not_mem_castUp n b)
        · rw [← toOld_withLast a, e', toOld_withLast]; exact hb
      change hG.onVertex (withLast n a) x.val = _
      rw [hGw a]
      refine (hge a (hQ hq) ⟨x.val, hq, x.property⟩).trans ?_
      have haL : a ∈ L := Set.mem_of_subset_of_mem hQ hq
      have hx : infra119SetEq (s := Z.upperComplement a haL)
          (t := Z.piece (withLast n a) (withLast_mem_extendFamily hq))
          (by ext y; exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hq, hy⟩⟩) ⟨x.val, hq, x.property⟩ = x :=
        Subtype.ext (infra_11_9_setEq_apply _ _)
      simp only [eC, hq, dite_true]
      change ((infra119SetEq _) ((e (withLast n a) (withLast_mem_extendFamily hq) (hwl0 a))
        ((infra119SetEq (s := Z.upperComplement a haL)
          (t := Z.piece (withLast n a) (withLast_mem_extendFamily hq)) _)
          ⟨x.val, hq, x.property⟩))).val = _
      exact (infra_11_9_setEq_apply _ _).trans
        (congrArg (fun y => (e (withLast n a) (withLast_mem_extendFamily hq) (hwl0 a) y).val) hx)

end
end AEC
