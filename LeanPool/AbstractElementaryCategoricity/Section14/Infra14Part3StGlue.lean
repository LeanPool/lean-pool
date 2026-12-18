/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5GlueSystem
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5GluePointed

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:250-252
- step: Add a new last axis k. Regard U_i± → U_{i+1}± as the two layers of systems with active
  labels L'.
- excerpt: Add a new last axis k. Regard $ U_{i^{±}} → U_{i+1^{±}} $ as the two layers of systems
  with active labels L' = L ∪ {s ∪ {k}: s ∈ Q}. The old pieces have their previous cardinalities
  and the additional pieces all have cardinality χ. These are valid decompositions: the old and
  added coordinate sets are disjoint subsets of the fixed global basis, and their unions span the
  new vertices.

Adding an axis to a pointed system along an arrow with complementary pieces, without a uniform
level (aec.tex 5268; the converse direction of Lemma 11.5, aec.tex 4372, `Lemma115Glue`, whose
proof `glued` does not use uniformity except for the piece ranks). The piece ranks of the glued
system are the old piece sizes at old labels and the complement sizes at new labels.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_glue (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L)
    (hQu : UpwardClosed L Q)
    (X0 Y0 : GeometricSystem K n L) (P0 : X0.IsPointed D) (P1 : Y0.IsPointed D)
    (f : GeometricArrow K X0 Y0) (hfP : f.IsPointed P0 P1)
    (C : ∀ s, s ∈ L → Set (Y0.vertex s).carrier) (hC : IsPieceExtension f C)
    (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅) :
    ∃ (Z : GeometricSystem K (n + 1) (extendFamily n L Q)) (PZ : Z.IsPointed D)
      (a : ∀ s, (X0.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier)
      (b : ∀ s, (Y0.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier),
      (∀ {s t} (hst : s ⊆ t) x, a t (X0.le hst x) = Z.le (castUp_mono hst) (a s x)) ∧
      (∀ {s t} (hst : s ⊆ t) y, b t (Y0.le hst y) = Z.le (withLast_mono hst) (b s y)) ∧
      (∀ s x, b s (f.onVertex s x) = Z.le (castUp_subset_withLast s) (a s x)) ∧
      (∀ s c, a s (P0.copy s c) = PZ.copy (castUp n s) c) ∧
      (∀ s c, b s (P1.copy s c) = PZ.copy (withLast n s) c) ∧
      (∀ s (hs : s ∈ L),
        Z.pieceRank (castUp n s) (castUp_mem_extendFamily hs) = #(X0.piece s hs)) ∧
      ∀ s (hs : s ∈ L) (hq : s ∈ Q),
        Z.pieceRank (withLast n s) (withLast_mem_extendFamily hq) = #(C s hs) := by
  classical
  let Z := Glue115.glued f hL hQ hQu C
  let ea : ∀ s, (X0.vertex s).carrier ≃ (Z.vertex (castUp n s)).carrier := fun s =>
    Equiv.ofBijective (Glue115.a0 f s) ⟨(Glue115.a0 f s).injective, Glue115.a0_surj f s⟩
  let eb : ∀ s, (Y0.vertex s).carrier ≃ (Z.vertex (withLast n s)).carrier := fun s =>
    Equiv.ofBijective (Glue115.b0 f s) ⟨(Glue115.b0 f s).injective, Glue115.b0_surj f s⟩
  let a : ∀ s, (X0.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier := fun s =>
    embeddingEquivOfSurjective (Glue115.a0 f s) (Glue115.a0_surj f s)
  let b : ∀ s, (Y0.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier := fun s =>
    embeddingEquivOfSurjective (Glue115.b0 f s) (Glue115.b0_surj f s)
  have hla : ∀ {s t} (hst : s ⊆ t) x, a t (X0.le hst x) = Z.le (castUp_mono hst) (a s x) := by
    intro s t hst x
    apply Subtype.ext
    change Y0.le _ (f.onVertex t (X0.le hst x)) = Y0.le _ (Y0.le _ (f.onVertex s x))
    rw [Glue115.comm_apply, Glue115.le_le, Glue115.le_le]
  have hlb : ∀ {s t} (hst : s ⊆ t) y, b t (Y0.le hst y) = Z.le (withLast_mono hst) (b s y) := by
    intro s t hst y
    apply Subtype.ext
    change Y0.le _ (Y0.le hst y) = Y0.le _ (Y0.le _ y)
    rw [Glue115.le_le, Glue115.le_le]
  have hab : ∀ s x, b s (f.onVertex s x) = Z.layerMap hL hQ s (a s x) := by
    intro s x
    apply Subtype.ext
    change Y0.le _ (f.onVertex s x) = Y0.le _ (Y0.le _ (f.onVertex s x))
    rw [Glue115.le_le]
  have hinPX : ∀ s, Z.inP (castUp n s) = a s '' X0.inP s := by
    intro s
    change Z.inP (castUp n s) = ea s '' X0.inP s
    rw [Glue115.glued_inP, Glue115.lower_castUp f hQ C s, X0.span_lower]
    exact Glue115.PointClosureOf.image_equiv (ea s)
      (fun S => (Glue115.indep_castUp f hL hQ hQu C s S).symm) _
  have hinPY : ∀ s, Z.inP (withLast n s) = b s '' Y0.inP s := by
    intro s
    change Z.inP (withLast n s) = eb s '' Y0.inP s
    rw [Glue115.glued_inP, Glue115.lower_withLast f hL hQ hQu C hC hCn s, Y0.span_lower]
    exact Glue115.PointClosureOf.image_equiv (eb s)
      (fun S => (Glue115.indep_withLast f hL hQ hQu C s S).symm) _
  obtain ⟨PZ, hPZ⟩ := infra_11_5_glue_pointed K D hD hls0 hL Q hQ hQu X0 Y0 f C hC hCn P0 P1 hfP
    Z a b
    ⟨hla, hlb, hab, fun s S => Glue115.indep_castUp f hL hQ hQu C s S,
      fun s S => Glue115.indep_withLast f hL hQ hQu C s S, hinPX, hinPY,
      fun s hs => Glue115.piece_castUp f hQ C hs,
      fun s hs => Glue115.complement_withLast f hL hQ hQu C hCn hs⟩
  refine ⟨Z, PZ, a, b, hla, hlb, hab, hPZ, ?_, ?_, ?_⟩
  · intro s c
    have e1 := DFunLike.congr_fun (PZ.copy_comm (castUp_subset_withLast s)) c
    simp only [Language.Embedding.comp_apply] at e1
    rw [← e1, ← hPZ s c]
    have e2 := hab s (P0.copy s c)
    have e3 := DFunLike.congr_fun (hfP s) c
    simp only [Language.Embedding.comp_apply] at e3
    rw [← e3, e2]
    rfl
  · intro s hs
    change #(Glue115.gPiece f hQ C (castUp n s) _) = _
    rw [← Glue115.piece_castUp f hQ C hs, Cardinal.mk_image_eq (Glue115.a0 f s).injective]
  · intro s hs hq
    have h := Glue115.complement_withLast f hL hQ hQu C hCn hs
    have e : Glue115.gPiece f hQ C (withLast n s) (withLast_mem_extendFamily hq) =
        Glue115.b0 f s '' C s hs := by
      rw [h]; ext y; exact ⟨fun hy => ⟨hq, hy⟩, fun ⟨_, hy⟩ => hy⟩
    change #(Glue115.gPiece f hQ C (withLast n s) _) = _
    rw [e, Cardinal.mk_image_eq (Glue115.b0 f s).injective]

end
end AEC
