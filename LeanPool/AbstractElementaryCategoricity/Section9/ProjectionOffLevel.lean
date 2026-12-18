/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionProducts
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting
public import LeanPool.AbstractElementaryCategoricity.Section6.ApproximationSequence

/-!
Injectivity of the projected type map for a second tuple hosted at an arbitrary level.

Proposition 9.1 compares types at one base level. When only the first tuple is hosted at the base
level, the second host is pushed up to a closed level of the class. Then a level-`μ` section is
cut down that contains the pushed tuple. Same-level injectivity applies to the section, and
Theorem 6.6 above the base level (`infra_79s_id_testing`) carries the conclusion back. No two
hosts above the base level are ever amalgamated.
-/

@[expose] public section

namespace AEC.SchemeProjection

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

/-- A permitted arrow between hosts, over the base and matching the values, gives the same
type. -/
theorem sameGalois_of_arrow {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} (t r : TupleOver K S W hμ X)
    (g : SystemArrow K S (W.asSystem t.hν t.host) (W.asSystem r.hν r.host))
    (hg : W.permitted (X := t.host) (Y := r.host) g)
    (hincl : ∀ v, (g.onVertex v).comp (t.incl.onVertex v) = r.incl.onVertex v)
    (e : t.idx ≃ r.idx) (hval : ∀ k, g.mapOcc (t.val k) = r.val (e k)) :
    SameGaloisType t r e (Equiv.refl _) := by
  have hperm : W.permitted (X := r.host) (Y := r.host)
      (SystemArrow.refl (W.asSystem r.hν r.host)) :=
    W.structural_iso r.host r.host (SystemArrow.refl _) (W.isStructIso_refl r.host)
  refine ⟨r.ν, r.hν, r.host, g, SystemArrow.refl _, hg, hperm, fun v => ?_, fun i => ?_⟩
  · rw [hincl v]
    rfl
  · have h := hval (e.symm i)
    rw [e.apply_symm_apply] at h
    exact h

theorem alignJoint_refl {S : SystemShape.{u}} {idx ι : Type u} {X : SystemObject K S}
    (xs : idx ⊕ ι → Occurrence K S X) : alignJoint (Equiv.refl idx) xs = xs := by
  funext t
  rcases t with i | k <;> rfl

theorem diagramEq_alignRefl_right {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {X : W.Object μ hμ}
    {Y : W.Object ν hν} {b β : Type u} {xs : b ⊕ β → Occurrence K S (W.asSystem hμ X)}
    {ys : b ⊕ β → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs (alignJoint (Equiv.refl b) ys)) :
    W.DiagramEq (X := X) (Y := Y) xs ys := by
  rwa [alignJoint_refl] at h

theorem diagramEq_alignRefl_left {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {X : W.Object μ hμ}
    {Y : W.Object ν hν} {a β : Type u} {xs : a ⊕ β → Occurrence K S (W.asSystem hμ X)}
    {ys : a ⊕ β → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) (alignJoint (Equiv.refl a) xs) ys) :
    W.DiagramEq (X := X) (Y := Y) xs ys := by
  rwa [alignJoint_refl] at h

/-- Move a coordinate alignment to the other side of a diagram equality. -/
theorem diagramEq_flip {S : SystemShape.{u}} {W : WorkingScheme K S} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {X : W.Object μ hμ} {Y : W.Object ν hν}
    {a b β : Type u} (e : a ≃ b) (xs : a ⊕ β → Occurrence K S (W.asSystem hμ X))
    (ys : b ⊕ β → Occurrence K S (W.asSystem hν Y))
    (h : W.DiagramEq (X := X) (Y := Y) (alignJoint e xs) ys) :
    W.DiagramEq (X := Y) (Y := X) (alignJoint e.symm ys) xs := by
  have h' := W.diagramEq_precomp Y X ys (alignJoint e xs) (Sum.map e id)
    (Sum.map_injective.mpr ⟨e.injective, Function.injective_id⟩) (W.diagram_symm X Y _ _ h)
  convert h' using 1 <;> funext t <;> rcases t with i | k <;> simp [alignJoint]

/-- On a refined class, same-level reflection of types at `μ` already reflects types whose
second host has an arbitrary level, provided the first host lies at the base level. -/
theorem reflects_offLevel [CategoricalUnbounded K] (hC : IsWorkingPackage C)
    (hD : IsWorkingPackage D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∀ μ, μ ∈ T → P.ReflectsTypesAt μ →
      ∀ (hμ : μ ∈ C.eligible) (X : C.Object μ hμ) (p q : P.RetainedOver hμ X)
        (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        SameGaloisType p.toProj q.toProj e (Equiv.refl _) →
          SameGaloisType p.toFull q.toFull e (Equiv.refl _) := by
  classical
  have hT5D : EligibleSubclass D.eligible T5 := ⟨fun _ h => P.levels (hT5.1 h), hT5.2⟩
  obtain ⟨TC, hTC, idC⟩ := infra_79s_id_testing C hC T5 hT5
  obtain ⟨TD, hTD, idD⟩ := infra_79s_id_testing D hD T5 hT5D
  have hT := hTC.inter hTD
  refine ⟨TC ∩ TD, hT, ?_⟩
  rintro μ ⟨hμC, hμD⟩ refl hμ X p q e hp hq h
  obtain ⟨l, hlbig, hlT⟩ := hT.2.1 (Order.succ (max μ q.ν))
  have hbig := (Order.lt_succ (max μ q.ν)).trans_le hlbig
  have hμl := (le_max_left μ q.ν).trans_lt hbig
  have hql := (le_max_right μ q.ν).trans_lt hbig
  have hl : l ∈ C.eligible := hT5.1 (hTC.1 hlT.1)
  obtain ⟨L, g, hg⟩ := C.liftBase hC q.hν hl hql q.host
  let q1 : P.RetainedOver hμ X := ⟨l, hl, L, q.incl.comp g, C.comp _ _ q.incl_arrow hg, q.idx,
    fun k => ⟨(q.val k).1, g.onVertex _ (q.val k).2⟩⟩
  have h01 : SameGaloisType q.toFull q1.toFull (Equiv.refl _) (Equiv.refl _) :=
    sameGalois_of_arrow q.toFull q1.toFull g hg (fun _ => rfl) (Equiv.refl _) (fun _ => rfl)
  obtain ⟨C0, j, inc', val', hj, hinc', hc, hv⟩ := infra_79s_tuple_section hC L q1.incl
    q1.incl_arrow (P.full q1.val) hμl.le hq.le
  have hy : ∀ k, ∃ y : ((C.asSystem hμ C0).obj (P.vmap (q.val k).1)).carrier,
      j.onVertex _ y = g.onVertex _ (q.val k).2 := by
    intro k
    have he := hv k
    rcases hyk : val' k with ⟨w, y⟩
    rw [hyk] at he
    change (⟨w, j.onVertex w y⟩ : Occurrence K S _) =
      ⟨P.vmap (q.val k).1, g.onVertex _ (q.val k).2⟩ at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, eq_of_heq he⟩
  choose y hy using hy
  let q2 : P.RetainedOver hμ X := ⟨μ, hμ, C0, inc', hinc', q.idx, fun k => ⟨(q.val k).1, y k⟩⟩
  have h21 : SameGaloisType q2.toFull q1.toFull (Equiv.refl _) (Equiv.refl _) :=
    sameGalois_of_arrow q2.toFull q1.toFull j hj (fun v => congrArg (fun F => F.onVertex v) hc)
      (Equiv.refl _) (fun k => congrArg (Sigma.mk _) (hy k))
  have hP01 := P.sameGaloisType_toProj hP q q1 _ _ h01
  have hP21 := P.sameGaloisType_toProj hP q2 q1 _ _ h21
  have hpq : #p.idx ≤ #q.idx := (mk_congr e).le
  -- same-level comparison in `D`, then in `C`, of `p` with the section `q2`
  obtain ⟨τD, hτD, testD⟩ := idD μ μ hμD hμD (P.levels hμ) (P.levels hμ) le_rfl _ hq
  have hD2 : SameGaloisType p.toProj q2.toProj e (Equiv.refl _) := by
    refine testD (P.obj X) p.toProj q2.toProj e hp rfl hpq ?_
    intro β Z hβ
    have hβμ : #β < μ := hβ.trans_lt hτD
    have A := infra_612s_dEq_of_sameGalois h Z hq hβμ
    have B := infra_612s_dEq_of_sameGalois hP01 Z hq hβμ
    have B' := infra_612s_dEq_of_sameGalois hP21 Z hq hβμ
    exact D.diagram_trans _ _ _ _ _ _ (diagramEq_alignRefl_right A)
      (D.diagram_trans _ _ _ _ _ _ (diagramEq_alignRefl_left (diagramEq_alignRefl_right B))
        (D.diagram_symm _ _ _ _ (diagramEq_alignRefl_left (diagramEq_alignRefl_right B'))))
  have hC2 := refl hμ X p q2 e hp rfl hq hD2
  obtain ⟨τC, hτC, testC⟩ := idC μ l hμC hlT.1 hμ hl hμl.le _ hq
  have hC1 : SameGaloisType q1.toFull p.toFull e.symm (Equiv.refl _) := by
    refine testC X q1.toFull p.toFull e.symm rfl hp le_rfl ?_
    intro β Z hβ
    have hβμ : #β < μ := hβ.trans_lt hτC
    have A := infra_612s_dEq_of_sameGalois hC2 Z hq hβμ
    have B := infra_612s_dEq_of_sameGalois h21 Z hq hβμ
    exact diagramEq_flip e _ _ (C.diagram_trans _ _ _ _ _ _ (diagramEq_alignRefl_right A)
      (diagramEq_alignRefl_left (diagramEq_alignRefl_right B)))
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hC1
  refine ⟨ρ, hρ, top, f2, g.comp f1, hf2, C.comp _ _ hg hf1, fun v => (hcomm v).symm,
    fun i => ?_⟩
  change ∀ k : p.idx, (⟨(P.full q1.val (e k)).1, f1.onVertex _ (P.full q1.val (e k)).2⟩ :
      Occurrence K S (C.asSystem hρ top)) = ⟨(P.full p.val k).1, f2.onVertex _ (P.full p.val k).2⟩
    at hval
  have := hval (e.symm i)
  rw [e.apply_symm_apply] at this
  exact this.symm

end AEC.SchemeProjection

end
