/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionTiedLift
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part1Forward
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sUnique
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sIndep
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sLiftBase
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType

/-! # Projection products -/

@[expose] public section

namespace AEC.SchemeProjection

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

/-- Injectivity over the *whole* base, for hosts at the base level (the paper's same-level
convention). -/
def ReflectsTypesAt (μ : Cardinal.{u}) : Prop :=
  ∀ (hμ : μ ∈ C.eligible) (X : C.Object μ hμ) (p q : P.RetainedOver hμ X) (e : p.idx ≃ q.idx),
    p.ν = μ → q.ν = μ → #q.idx < μ → SameGaloisType p.toProj q.toProj e (Equiv.refl _) →
      SameGaloisType p.toFull q.toFull e (Equiv.refl _)

private theorem diagram_vertices (hC : IsWorkingPackage C)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    {X : C.Object μ hμ} {Y : C.Object ν hν} {α : Type u}
    {xs : α → Occurrence K S (C.asSystem _ X)} {ys : α → Occurrence K S (C.asSystem _ Y)}
    (h : C.DiagramEq X Y xs ys) (hm : #α < μ) (hn : #α < ν) (i : α) :
    (xs i).1 = (ys i).1 := by
  obtain ⟨l, hl, hlC⟩ := C.eligible_unbounded (Order.succ (max μ ν))
  have hl' := (Order.lt_succ (max μ ν)).trans_le hl
  have hml := (le_max_left μ ν).trans_lt hl'
  have hnl := (le_max_right μ ν).trans_lt hl'
  obtain ⟨A, a, ha⟩ := C.liftBase hC hμ hlC hml X
  obtain ⟨B, b, hb⟩ := C.liftBase hC hν hlC hnl Y
  have da := C.diagram_preserved X A a ha xs hm (hm.trans hml)
  have db := C.diagram_preserved Y B b hb ys hn (hn.trans hnl)
  obtain ⟨_, _, hi⟩ := (C.diagram_iso A B _ _ (hm.trans hml)).mp
    (C.diagram_trans A X B _ _ _ (C.diagram_symm X A _ _ da) (C.diagram_trans X Y B _ _ _ h db))
  exact (congrArg Sigma.fst (hi i)).symm

/-- The extension clause of 6.10 on the empty query already fixes every vertex.
Consequently one may take its actual lift in the retained sorts, even across levels. -/
private theorem retainedLift [CategoricalUnbounded K] (hC : IsWorkingPackage C)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∀ μ ν, μ ∈ T → ν ∈ T → ∀ (hμ : μ ∈ C.eligible)
      (hν : ν ∈ C.eligible), μ ≤ ν → ∀ (X : C.Object μ hμ) (Y : C.Object ν hν)
      (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y)) (_hf : C.permitted X Y f)
      (p : P.RetainedOver hμ X), p.ν = μ → #p.idx < μ →
      ∃ (r : P.RetainedOver hν Y) (e : p.idx ≃ r.idx), r.ν = ν ∧
        General.IsTiedFreeMixed f p.toFull r.toFull e := by
  obtain ⟨T, hT, lift⟩ := infra_610s_exist C hC T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ ν m n hμ hν hle X Y f hf p hp hi
  obtain ⟨r, e, hr, agree, ht⟩ := lift μ ν m n hμ hν hle f hf p.toFull hp hi
  have hempty : #PEmpty.{u + 1} < μ := by
    rw [mk_eq_zero]; exact aleph0_pos.trans_le (C.eligible_infinite μ hμ)
  have d := agree (fun i : PEmpty.{u + 1} => i.elim) hempty
  have hcard : #(p.idx ⊕ PEmpty.{u + 1}) < μ := by simpa using hi
  have hv (j : r.idx) : (r.val j).1 = P.vmap (p.val (e.symm j)).1 := by
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    exact (diagram_vertices hC d (by change #(p.idx ⊕ PEmpty) < p.ν; rwa [hp])
      (by change #(p.idx ⊕ PEmpty) < r.ν; rw [hr]; exact hcard.trans_le hle) (.inl i)).symm
  let val : P.Retained r.host r.idx := fun j => ⟨(p.val (e.symm j)).1,
    cast (congrArg (fun v => ((C.asSystem r.hν r.host).obj v).carrier) (hv j)) (r.val j).2⟩
  have hval : P.full val = r.val := funext fun j => Sigma.ext (hv j).symm (cast_heq _ _)
  let s : P.RetainedOver hν Y := ⟨r.ν, r.hν, r.host, r.incl, r.incl_arrow, r.idx, val⟩
  refine ⟨s, e, hr, ?_⟩
  intro seq β Z Z0 hl hβ hβμ hm
  simpa only [s, RetainedOver.toFull, hval] using ht seq Z Z0 hl hβ hβμ hm

private def join {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}
    (p : P.RetainedOver hμ X) (r : P.RetainedOver p.hν p.host) : P.RetainedOver hμ X :=
  ⟨r.ν, r.hν, r.host, p.incl.comp r.incl, C.comp _ _ p.incl_arrow r.incl_arrow,
    p.idx ⊕ r.idx, Sum.elim (fun i => ⟨(p.val i).1, r.incl.onVertex _ (p.val i).2⟩) r.val⟩

private theorem same_of_fields {W : WorkingScheme K S} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {X : W.Object μ hμ} {Y : W.Object ν hν}
    {f g : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y)}
    {hf : W.permitted X Y f} {hg : W.permitted X Y g} {α : Type u}
    {xs ys : α → Occurrence K S (W.asSystem _ Y)} (t : TupleOver K S W hμ X) (e : t.idx ≃ α)
    (hfg : f = g) (hxy : xs = ys) :
    SameGaloisType t ⟨ν, hν, Y, f, hf, α, xs⟩ e (Equiv.refl _) ↔
      SameGaloisType t ⟨ν, hν, Y, g, hg, α, ys⟩ e (Equiv.refl _) := by
  subst g; subst ys; rfl

private theorem same_join_full {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}
    (t p : P.RetainedOver hμ X) (r : P.RetainedOver p.hν p.host)
    (e : t.idx ≃ p.idx ⊕ r.idx) :
    SameGaloisType t.toFull (P.join p r).toFull e (Equiv.refl _) ↔
      SameGaloisType t.toFull (p.toFull.join r.toFull) e (Equiv.refl _) := by
  have hv : (P.join p r).toFull.val = (p.toFull.join r.toFull).val := by
    funext j; cases j <;> rfl
  exact same_of_fields t.toFull e rfl hv

private theorem same_join_proj {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}
    (t p : P.RetainedOver hμ X) (r : P.RetainedOver p.hν p.host)
    (e : t.idx ≃ p.idx ⊕ r.idx) :
    SameGaloisType t.toProj (P.join p r).toProj e (Equiv.refl _) ↔
      SameGaloisType t.toProj (p.toProj.join r.toProj) e (Equiv.refl _) := by
  have hv : (P.join p r).toProj.val = (p.toProj.join r.toProj).val := by
    funext j
    rcases j with i | i
    · exact congrArg (Sigma.mk (p.val i).1) (P.arr_comm _ _ r.incl r.incl_arrow _ _).symm
    · rfl
  exact same_of_fields t.toProj e (P.arr_comp _ _ _ _ _ p.incl_arrow r.incl_arrow) hv

/-- On one refinement, products and mixed free lifts are reflected as soon as the
type map is injective at the target. Their forward directions need no injectivity. -/
theorem compatOnTypes [CategoricalUnbounded K] (hC : IsWorkingPackage C)
    (hD : IsWorkingPackage D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      (∀ μ ν, μ ∈ T → ν ∈ T → ∀ (hμ : μ ∈ C.eligible) (hν : ν ∈ C.eligible), μ ≤ ν →
        ∀ (X : C.Object μ hμ) (Y : C.Object ν hν)
          (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y)) (hf : C.permitted X Y f)
          (p : P.RetainedOver hμ X) (q : P.RetainedOver hν Y) (e : p.idx ≃ q.idx),
          p.ν = μ → q.ν = ν → #p.idx < μ → P.ReflectsTypesAt ν →
          (General.IsTiedFreeMixed f p.toFull q.toFull e ↔
            General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj q.toProj e)) ∧
      (∀ μ, μ ∈ T → ∀ (hμ : μ ∈ C.eligible) (X : C.Object μ hμ)
        (p q j : P.RetainedOver hμ X) (e : p.idx ⊕ q.idx ≃ j.idx),
        p.ν = μ → q.ν = μ → j.ν = μ → #p.idx < μ → #q.idx < μ →
        (General.IsProductTied p.toFull q.toFull j.toFull e →
          General.IsProductTied p.toProj q.toProj j.toProj e) ∧
        (P.ReflectsTypesAt μ → General.IsProductTied p.toProj q.toProj j.toProj e →
          General.IsProductTied p.toFull q.toFull j.toFull e)) := by
  have hD5 : EligibleSubclass D.eligible T5 := ⟨fun _ h => P.levels (hT5.1 h), hT5.2⟩
  obtain ⟨A, hA, proj⟩ := P.tiedFree_toProj hC hP T5 hT5
  obtain ⟨B, hB, lift⟩ := P.retainedLift hC T5 hT5
  obtain ⟨F, hF, unique⟩ := infra_610s_unique D hD T5 hD5
  obtain ⟨U, hU, prodC⟩ := infra_612s_indep C hC T5 hT5
  obtain ⟨V, hV, prodD⟩ := infra_612s_indep D hD T5 hD5
  refine ⟨(A ∩ B) ∩ (F ∩ (U ∩ V)), (hA.inter hB).inter (hF.inter (hU.inter hV)), ?_, ?_⟩
  · intro μ ν m n hμ hν hle X Y f hf p q e hp hq hi inj
    refine ⟨proj μ m.1.1 hμ hν hle X Y f hf p q e hp hq hi, fun ht => ?_⟩
    obtain ⟨r, er, hr, hc⟩ := lift μ ν m.1.2 n.1.2 hμ hν hle X Y f hf p hp hi
    have hd := proj μ m.1.1 hμ hν hle X Y f hf p r er hp hr hi hc
    have hs := unique μ ν m.2.1 n.2.1 _ _ hle _ (P.arr_permitted X Y f hf)
      p.toProj r.toProj q.toProj er e hp hi hr hq hd ht
    have hs' := infra_612s_sameGalois_trans_equiv hs e
    have hs' : SameGaloisType r.toProj q.toProj (er.symm.trans e) (Equiv.refl q.idx) :=
      (Equiv.symm_trans_self e) ▸ hs'
    have href := inj hν Y r q (er.symm.trans e) hr hq (((mk_congr e).symm.trans_lt hi).trans_le
      hle) hs'
    have H := infra_79s_tiedFreeMixed_right_congr f (q := p.toFull) (qB := r.toFull)
      (qB' := q.toFull) er (er.symm.trans e) hc href hi
      (hle.trans_eq hr.symm) (hle.trans_eq hq.symm)
    have he : er.trans (er.symm.trans e) = e := by ext x; simp
    exact he ▸ H
  · intro μ m hμ X p q j e hp hq hj hi hqidx
    have mp : p.ν ∈ B := hp.symm ▸ m.1.2
    obtain ⟨r, er, hr, hc⟩ := lift μ p.ν m.1.2 mp hμ p.hν hp.ge X p.host
      p.incl p.incl_arrow q hq hqidx
    have hd := proj μ m.1.1 hμ p.hν hp.ge X p.host p.incl p.incl_arrow q r er hq hr hqidx hc
    let k := P.join p r
    let E := Equiv.sumCongr (Equiv.refl p.idx) er
    have hk : k.ν = μ := hr.trans hp
    have kval : #k.idx < μ := by
      change #(p.idx ⊕ r.idx) < μ
      rw [mk_sum, lift_id, lift_id, ← mk_congr er]
      exact add_lt_of_lt (C.eligible_infinite μ hμ) hi hqidx
    have prodC_of (t : P.RetainedOver hμ X) (a : p.idx ⊕ q.idx ≃ t.idx)
        (hs : SameGaloisType t.toFull k.toFull (a.symm.trans E) (Equiv.refl _)) :
        General.IsProductTied p.toFull q.toFull t.toFull a :=
      ⟨p.toFull, Equiv.refl _, SameGaloisType.refl _, r.toFull, er, hc,
        (P.same_join_full t p r _).mp hs⟩
    have prodD_of (t : P.RetainedOver hμ X) (a : p.idx ⊕ q.idx ≃ t.idx)
        (hs : SameGaloisType t.toProj k.toProj (a.symm.trans E) (Equiv.refl _)) :
        General.IsProductTied p.toProj q.toProj t.toProj a :=
      ⟨p.toProj, Equiv.refl _, SameGaloisType.refl _, r.toProj, er, hd,
        (P.same_join_proj t p r _).mp hs⟩
    have kc := prodC_of k E ((Equiv.symm_trans_self E).symm ▸ SameGaloisType.refl _)
    have kd := prodD_of k E ((Equiv.symm_trans_self E).symm ▸ SameGaloisType.refl _)
    constructor
    · intro H
      have he := prodC μ m.2.2.1 hμ X p.toFull q.toFull hp hq hi hqidx j.toFull k.toFull e E H kc
        j.toFull k.toFull
        (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) hj hk
      have hs := infra_612s_sameGalois_trans_equiv he E
      simp only [Equiv.refl_trans] at hs
      exact prodD_of j e (P.sameGaloisType_toProj hP j k _ _ ((Equiv.symm_trans_self E) ▸ hs))
    · intro inj H
      have he := prodD μ m.2.2.2 _ (P.obj X) p.toProj q.toProj hp hq hi hqidx j.toProj k.toProj e
        E H kd j.toProj k.toProj
        (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) hj hk
      have hs := infra_612s_sameGalois_trans_equiv he E
      simp only [Equiv.refl_trans] at hs
      exact prodC_of j e (inj hμ X j k _ hj hk kval ((Equiv.symm_trans_self E) ▸ hs))

end AEC.SchemeProjection

end
