/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1113
public import LeanPool.AbstractElementaryCategoricity.Section10.Results
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115Union

/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), first clause
- step: the embedded all-dominated object is all of `U`.
- excerpt: aec.tex 4546 "Its image V contains in each vertex the old P-set and all the
  complementary coordinates with labels below that vertex. Relative closedness and the span
  identity imply P(V_t) = P(U_t) for every t. The no-proper-pair conclusion then gives V_t = U_t
  for every vertex. Thus V = U".
- reading: the threshold is Corollary 10.10's (4316 "All model sizes exceed the threshold of
  Corollary 10.10. Thus a strong inclusion of pointed models with equal P-sets is equality").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem castCarrier_self_dom {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {a : Finset (Fin n)} (h : a = a) (x : (Y.vertex a).carrier) :
    castCarrier h x = x := rfl

theorem castCarrier_trans_dom {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {r s t : Finset (Fin n)} (e1 : r = s) (e2 : s = t)
    (w : (Y.vertex r).carrier) :
    castCarrier e2 (castCarrier e1 w) = castCarrier (e1.trans e2) w := by
  subst e1; subst e2; rfl

theorem castCarrier_map_dom {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {X Y : GeometricSystem K n L}
    (φ : ∀ t, Language.Embedding K.τ (X.vertex t).carrier (Y.vertex t).carrier)
    {a b : Finset (Fin n)} (h : a = b) (z : (X.vertex a).carrier) :
    castCarrier h (φ a z) = φ b (castCarrier h z) := by
  subst h; rfl

theorem infra_11_13_dom_onto (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ θ : Cardinal.{u}, ∀ μ (hμ : μ ∈ W.eligible), θ ≤ μ →
      ∀ (X U Z : W.Object μ hμ)
        (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
        (_hsf : W.permitted (X := X) (Y := U) sf)
        (f : GeometricArrow K (Gd.G X) (Gd.G U)),
        f.IsPointed (Gd.P X) (Gd.P U) → SchemeFacesAgree f sf (Gd.F X) (Gd.F U) →
        ∀ {ι : Type u} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
          (b : ∀ i, ((Gd.G U).vertex (label i)).carrier),
          EnumeratesComplements f label active b →
          ∀ (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Z))
            (c : ι → Occurrence K S (W.asSystem _ Z))
            (emb : SystemArrow K S (W.asSystem _ Z) (W.asSystem _ U)),
            W.permitted (X := Z) (Y := U) emb → SystemArrow.comp incl emb = sf →
            (∀ i, emb.mapOcc (c i) =
              (Gd.F U).toOccurrence (⟨label i, active i, b i⟩ : Coordinate (Gd.G U))) →
            ∀ v, Function.Surjective (emb.onVertex v) := by
  -- aec.tex 4546: "Its image V contains in each vertex the old P-set and all the complementary
  -- coordinates with labels below that vertex. Relative closedness and the span identity imply
  -- P(V_t) = P(U_t) for every t. The no-proper-pair conclusion then gives V_t = U_t for every
  -- vertex." Relative closedness is Theorem 10.5(2) (`infra_10_5_rel_closed`, 4031); the
  -- no-proper-pair conclusion is Corollary 10.10 (4316 "a strong inclusion of pointed models with
  -- equal P-sets is equality").
  obtain ⟨lam, hlam0, hbij, -, -⟩ := corollary_10_10 K D hD hD0 hls0
  refine ⟨lam, fun μ hμ hθ X U Z sf hsf f hfP hfa ι label active b hb incl c emb hemb hcomp hc =>
    ?_⟩
  classical
  obtain ⟨e, hea⟩ := (Gd.permitted_iff μ μ hμ hμ Z U emb).1 hemb
  have hl0μ : D.lam0 ≤ μ := hlam0.le.trans hθ
  have hUL : (Gd.G U).LargeVertices D := (Gd.uniform μ hμ U).largeVertices hl0μ
  have hZL : (Gd.G Z).LargeVertices D := (Gd.uniform μ hμ Z).largeVertices hl0μ
  have hZcard : ∀ t, lam ≤ Model.card ((Gd.G Z).vertex t) := by
    intro t
    have hZu := Gd.uniform μ hμ Z
    have h0 : ∅ ∈ L := (Gd.G Z).admissible.empty_mem
    have hp : #((Gd.G Z).piece ∅ h0) = μ := ((Gd.G Z).piece_card ∅ h0).trans (hZu.2 ∅ h0)
    have hle : #((Gd.G Z).piece ∅ h0) ≤ #((Gd.G Z).vertex t).carrier :=
      (Cardinal.mk_subtype_le _).trans
        (Cardinal.mk_le_of_injective ((Gd.G Z).le (Finset.empty_subset t)).injective)
    calc lam ≤ μ := hθ
      _ = #((Gd.G Z).piece ∅ h0) := hp.symm
      _ ≤ #((Gd.G Z).vertex t).carrier := hle
  -- the image contains the pieces of `U`
  have hA : ∀ s (y : ((W.asSystem hμ U).obj ((Gd.F U).vertex.symm s)).carrier),
      y ∈ Set.range (emb.onVertex _) →
      castCarrier ((Gd.F U).vertex.apply_symm_apply s) ((Gd.F U).carrier _ y) ∈
        Set.range (e.onVertex s) := by
    rintro s _ ⟨x, rfl⟩
    obtain ⟨h, hx⟩ := hea ((Gd.F U).vertex.symm s)
    rw [hx, castCarrier_trans_dom, castCarrier_map_dom e.onVertex]
    exact ⟨_, rfl⟩
  have hf_range : ∀ s (x : ((Gd.G X).vertex s).carrier),
      f.onVertex s x ∈ Set.range (e.onVertex s) := by
    intro s x
    obtain ⟨hX, hxf⟩ := hfa ((Gd.F U).vertex.symm s)
    have hv : (Gd.F U).vertex ((Gd.F U).vertex.symm s) = s := (Gd.F U).vertex.apply_symm_apply s
    have h1 := hA s (sf.onVertex _ ((Gd.F X).carrier _ |>.symm (castCarrier (hX.trans hv).symm x)))
      ⟨incl.onVertex _ _, by rw [← hcomp]; rfl⟩
    rw [hxf] at h1
    simp only [Equiv.apply_symm_apply] at h1
    rw [castCarrier_trans_dom, castCarrier_map_dom f.onVertex, castCarrier_trans_dom,
      castCarrier_self_dom] at h1
    exact h1
  have hb_range : ∀ i, b i ∈ Set.range (e.onVertex (label i)) := by
    intro i
    have hci := hc i
    generalize c i = oc at hci
    obtain ⟨v', z⟩ := oc
    simp only [SystemArrow.mapOcc, SchemeFace.toOccurrence] at hci
    obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 hci
    have h1 := hA (label i) _ ⟨z, eq_of_heq hh⟩
    simp only [Equiv.apply_symm_apply] at h1
    rw [castCarrier_trans_dom, castCarrier_self_dom] at h1
    exact h1
  have hpiece_range : ∀ s (hs : s ∈ L) w, w ∈ (Gd.G U).piece s hs →
      w ∈ Set.range (e.onVertex s) := by
    obtain ⟨extra, -, hun, -, hex⟩ := hb.1
    intro s hs w hw
    rw [← hun s hs] at hw
    rcases hw with ⟨x, -, rfl⟩ | hw
    · exact hf_range s x
    · obtain ⟨i, h, rfl⟩ := hex s hs w hw
      subst h
      exact hb_range i
  -- points correspond along `e`
  have hpts : ∀ t x, x ∈ (Gd.G Z).inP t ↔ e.onVertex t x ∈ (Gd.G U).inP t := by
    intro t x
    rw [← (Gd.P Z).mat_E hD hls0 hZL t, ← (Gd.P U).mat_E hD hls0 hUL t,
      e.toEmb.mat_comap hD hls0 hZL hUL t, Matroid.comap_ground_eq]
    rfl
  have hlower : ∀ t, (Gd.G U).lower t ⊆ e.onVertex t '' (Gd.G Z).inP t := by
    rintro t _ ⟨s, hs, hst, w, hw, rfl⟩
    have hy : (Gd.G U).le hst w ∈ (Gd.G U).inP t := by
      rw [← (Gd.P U).mat_E hD hls0 hUL t]
      exact (Gd.P U).piece_le_mem_E hD hls0 hUL (Gd.P U).piece_witnessing hs hst hw
    obtain ⟨z, rfl⟩ := hpiece_range s hs w hw
    have hcz := DFunLike.congr_fun (e.comm hst) z
    simp only [Language.Embedding.comp_apply] at hcz
    rw [← hcz] at hy ⊢
    exact ⟨_, (hpts t _).2 hy, rfl⟩
  have hP : ∀ t, (Gd.G U).inP t ⊆ e.onVertex t '' (Gd.G Z).inP t := by
    intro t y hy
    rw [(Gd.G U).span_lower t] at hy
    have he : (Gd.G U).indep t = pointIndep D _ ((Gd.P U).copy t) :=
      funext fun S => propext ((Gd.P U).indep_eq t S)
    rw [he, pointClosureOf_pointIndep D hD _ _ ((Gd.G U).inK t)] at hy
    have hy' : y ∈ pointClosure D ((Gd.G U).vertex t) ((Gd.P U).copy t)
        (e.onVertex t '' {a | InPointSet D ((Gd.G Z).vertex t) ((Gd.P Z).copy t) a}) := by
      refine ⟨hy.1, InClosure.mono ?_ hy.2⟩
      intro w hw
      obtain ⟨z, hz, rfl⟩ := hlower t hw
      rw [(Gd.P Z).inP_eq] at hz
      exact ⟨z, hz, rfl⟩
    obtain ⟨a, ha, rfl⟩ := infra_10_5_rel_closed K D hD ((Gd.G U).vertex t) ((Gd.P U).copy t)
      ((Gd.G U).inK t) ((Gd.P U).copy_strong t) (hUL t) hls0 ((Gd.G Z).vertex t)
      ((Gd.P Z).copy t) (e.onVertex t) ((Gd.G Z).inK t) ((Gd.P Z).copy_strong t)
      (e.onVertex_strong t) (e.pointed t) (hZL t) hy'
    exact ⟨a, by rw [(Gd.P Z).inP_eq]; exact ha, rfl⟩
  have hbijt : ∀ t, Function.Bijective (e.onVertex t) := by
    intro t
    refine hbij ⟨(Gd.G Z).vertex t, (Gd.P Z).copy t, (Gd.P Z).copy_strong t,
        (Gd.P Z).copy_delta t⟩
      ⟨(Gd.G U).vertex t, (Gd.P U).copy t, (Gd.P U).copy_strong t, (Gd.P U).copy_delta t⟩
      (e.onVertex t) (e.onVertex_strong t) (e.pointed t) (hZcard t) fun y => ?_
    constructor
    · intro hy
      have hy' : y ∈ (Gd.G U).inP t := by rw [(Gd.P U).inP_eq]; exact hy
      obtain ⟨x, hx, rfl⟩ := hP t hy'
      rw [(Gd.P Z).inP_eq] at hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have := (hpts t x).1 (by rw [(Gd.P Z).inP_eq]; exact hx)
      rw [(Gd.P U).inP_eq] at this
      exact this
  intro v y
  obtain ⟨h, hx⟩ := hea v
  obtain ⟨z, hz⟩ := (hbijt ((Gd.F U).vertex v)).2 ((Gd.F U).carrier v y)
  refine ⟨((Gd.F Z).carrier v).symm (castCarrier h.symm z), ?_⟩
  apply ((Gd.F U).carrier v).injective
  rw [hx]
  simp only [Equiv.apply_symm_apply]
  rw [castCarrier_map_dom e.onVertex, castCarrier_trans_dom, castCarrier_self_dom, hz]

end
end AEC
