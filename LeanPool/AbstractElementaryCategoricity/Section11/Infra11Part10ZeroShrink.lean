/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevels

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: source/openai-tex/build/sections/11-geometric-systems.tex:600-603
- step: the K-amalgam identifying the two tuples is read at the level: a Löwenheim–Skolem hull of
  the two images is a strong submodel of size at most `µ` through which both maps factor.
- excerpt: aec.tex 4486 "Types in the pointed scheme over a whole pointed base are the underlying
  K-types: an amalgam or type identification over that base already fixes the point."; 4316 "At an
  eligible uniform level µ, all vertices have size µ."
- reading (interpretation, not a repair): the type of Claim 11.10 is a type of `G_L` at the level
  `µ` (`SamePointedGeometricType`), so the underlying K-amalgam is cut down to size `µ` by the
  Löwenheim–Skolem axiom and coherence before it is pieced.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_10_zero_shrink (K : AbstractElementaryClass.{u}) {n : ℕ}
    {L : Set (Finset (Fin n))} (X Y0 Y1 : GeometricSystem K n L)
    (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1)
    {k : ℕ} (labs : Fin k → Finset (Fin n))
    (b0 : ∀ i, (Y0.vertex (labs i)).carrier) (b1 : ∀ i, (Y1.vertex (labs i)).carrier)
    {μ : Cardinal.{u}} (hls : ls K ≤ μ)
    (hc0 : ∀ t, Model.card (Y0.vertex t) ≤ μ) (hc1 : ∀ t, Model.card (Y1.vertex t) ≤ μ)
    (N : Model K.τ) (h0 : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N.carrier)
    (h1 : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N.carrier)
    (hN : K.Mem N) (hh0 : ∀ t, K.Strong (h0 t)) (hh1 : ∀ t, K.Strong (h1 t))
    (hcomm : ∀ t, (h0 t).comp (f0.onVertex t) = (h1 t).comp (f1.onVertex t))
    (hb : ∀ i, h0 (labs i) (b0 i) = h1 (labs i) (b1 i)) :
    ∃ (N' : Model K.τ) (h0' : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N'.carrier)
      (h1' : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N'.carrier),
      K.Mem N' ∧ (∀ t, K.Strong (h0' t)) ∧ (∀ t, K.Strong (h1' t)) ∧
      (∀ t, (h0' t).comp (f0.onVertex t) = (h1' t).comp (f1.onVertex t)) ∧
      (∀ i, h0' (labs i) (b0 i) = h1' (labs i) (b1 i)) ∧ Model.card N' ≤ μ := by
  classical
  have hω : ℵ₀ ≤ μ := (isLSBound_ls K).1.trans hls
  let A : Set N.carrier :=
    ⋃ t : ULift.{u} (Finset (Fin n)), (Set.range (h0 t.down) ∪ Set.range (h1 t.down))
  have hA : #A ≤ μ := by
    refine (Cardinal.mk_iUnion_le
      (fun t : ULift.{u} (Finset (Fin n)) =>
        (Set.range (h0 t.down) ∪ Set.range (h1 t.down) : Set N.carrier))).trans ?_
    have hfin : #(ULift.{u} (Finset (Fin n))) ≤ μ := (Cardinal.lt_aleph0_of_finite _).le.trans hω
    have hsup : (⨆ t : ULift.{u} (Finset (Fin n)),
        #(↥(Set.range (h0 t.down) ∪ Set.range (h1 t.down)))) ≤ μ :=
      ciSup_le' fun t => (Cardinal.mk_union_le _ _).trans
        (Cardinal.add_le_of_le hω (Cardinal.mk_range_le.trans (hc0 t.down))
          (Cardinal.mk_range_le.trans (hc1 t.down)))
    exact (mul_le_mul' hfin hsup).trans (Cardinal.mul_eq_self hω).le
  obtain ⟨N', e, hN', he, hAe, hcard⟩ := (isLSBound_ls K).2.2 N hN A
  have himg0 : ∀ t (y : (Y0.vertex t).carrier), ∃ z, e z = h0 t y := fun t y =>
    hAe _ (Set.mem_iUnion.2 ⟨ULift.up t, Or.inl ⟨y, rfl⟩⟩)
  have himg1 : ∀ t (y : (Y1.vertex t).carrier), ∃ z, e z = h1 t y := fun t y =>
    hAe _ (Set.mem_iUnion.2 ⟨ULift.up t, Or.inr ⟨y, rfl⟩⟩)
  refine ⟨N', fun t => factorEmbedding (h0 t) e (himg0 t),
    fun t => factorEmbedding (h1 t) e (himg1 t), hN',
    fun t => strong_factorEmbedding (h0 t) e (hh0 t) he (himg0 t),
    fun t => strong_factorEmbedding (h1 t) e (hh1 t) he (himg1 t), fun t => ?_, fun i => ?_,
    hcard.trans (Cardinal.add_le_of_le hω hA hls)⟩
  · ext x
    apply e.injective
    simp only [Language.Embedding.comp_apply, factorEmbedding_apply]
    exact DFunLike.congr_fun (hcomm t) x
  · apply e.injective
    simp only [factorEmbedding_apply]
    exact hb i

end
end AEC
