/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionBranchChain
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sRealizeLarger
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
The successor hypothesis of the branch recursion for Proposition 9.1: on a refined class, the
6.10 free lift of a retained type at the base level is realized by a retained tuple, and its
host embeds over the current stage into any ambient of a larger level of the class.
-/

@[expose] public section

namespace AEC.SchemeProjection

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

private theorem diagram_vertices' (hC : IsWorkingPackage C)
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

/-- The successor hypothesis of the branch recursion holds on a refined class. -/
theorem succHyp_exists [CategoricalUnbounded K] (hC : IsWorkingPackage C)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ U, EligibleSubclass T5 U ∧ ∀ μ l, μ ∈ U → l ∈ U → μ < l →
      ∀ (hμ : μ ∈ C.eligible) (hl : l ∈ C.eligible) (N : C.Object l hl) (X : C.Object μ hμ)
        {I : Type u} (T : I → P.RetainedOver hμ X) {α : Type u} (E : ∀ i, (T i).idx ≃ α),
        (∀ i, (T i).ν = μ) → (∀ i, #(T i).idx < μ) → BrRec.SuccHyp P T E N := by
  obtain ⟨A, hA, lift⟩ := infra_610s_exist C hC T5 hT5
  obtain ⟨B, hB, real⟩ := infra_67s_realize_larger C hC T5 hT5
  obtain ⟨F, hF, idt⟩ := infra_79s_id_testing C hC T5 hT5
  refine ⟨A ∩ (B ∩ F), hA.inter (hB.inter hF), ?_⟩
  rintro μ l ⟨mA, mB, mF⟩ ⟨lA, lB, lF⟩ hμl hμ hl N X I T α E hTν hTi s i g hg
  obtain ⟨qB, eB, hqB, agree, free⟩ := lift μ μ mA mA hμ hμ le_rfl g hg (T i).toFull (hTν i)
    (hTi i)
  rcases qB with ⟨ν, hν, H, inc, hinc, idx, val⟩
  change ν = μ at hqB
  subst hqB
  obtain ⟨k, hk, hkc⟩ := real ν l mB lB hμ hl hμl s.1 H N inc s.2.val hinc s.2.property
  have hempty : #PEmpty.{u + 1} < ν := by
    rw [mk_eq_zero]; exact aleph0_pos.trans_le (C.eligible_infinite ν hμ)
  have d0 := agree (fun j : PEmpty.{u + 1} => j.elim) hempty
  have hcard : #((T i).idx ⊕ PEmpty.{u + 1}) < ν := by simpa using hTi i
  have hv (a : α) : (val (eB ((E i).symm a))).1 = P.vmap ((T i).val ((E i).symm a)).1 :=
    (diagram_vertices' hC d0 (by change _ < (T i).ν; rw [hTν i]; exact hcard) hcard
      (.inl ((E i).symm a))).symm
  let b : P.Retained H α := fun a => ⟨((T i).val ((E i).symm a)).1,
    cast (congrArg (fun v => ((C.asSystem hμ H).obj v).carrier) (hv a)) (val (eB ((E i).symm a))).2⟩
  have hb : P.full b = fun a => val (eB ((E i).symm a)) :=
    funext fun a => Sigma.ext (hv a).symm (cast_heq _ _)
  refine ⟨H, inc, hinc, b, k, hk, hkc, ?_, ?_⟩
  · rw [hb]
    obtain ⟨τ0, hτ0, test⟩ := idt ν ν mF mF hμ hμ le_rfl (#(T i).idx) (hTi i)
    refine test X (T i).toFull (⟨ν, hμ, H, SystemArrow.comp g inc, C.comp g inc hg hinc, α,
      fun a => val (eB ((E i).symm a))⟩ : TupleOver K S C hμ X) (E i) (hTν i) rfl le_rfl ?_
    intro β Z0 hβ
    have d := agree Z0 (hβ.trans_lt hτ0)
    exact infra_79s_dEq_transport d (Equiv.sumCongr (E i).symm (Equiv.refl β))
      (fun t => by rcases t with a | j <;> rfl) (fun t => by rcases t with a | j <;> rfl)
  · rw [hb]
    let e' : idx ≃ α := eB.symm.trans (E i)
    have hS : SameGaloisType (⟨ν, hμ, H, inc, hinc, idx, val⟩ : TupleOver K S C hμ s.1)
        ⟨ν, hμ, H, inc, hinc, α, fun a => val (eB ((E i).symm a))⟩ e' (Equiv.refl _) := by
      refine sameGalois_of_arrow (⟨ν, hμ, H, inc, hinc, idx, val⟩ : TupleOver K S C hμ s.1)
        ⟨ν, hμ, H, inc, hinc, α, fun a => val (eB ((E i).symm a))⟩ (SystemArrow.refl _)
        (C.structural_iso H H (SystemArrow.refl _) (C.isStructIso_refl H)) (fun _ => rfl) e' ?_
      intro j
      change _ = val (eB ((E i).symm ((E i) (eB.symm j))))
      erw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rfl
    have H2 := infra_79s_tiedFreeMixed_right_congr g
      (qB' := ⟨ν, hμ, H, inc, hinc, α, fun a => val (eB ((E i).symm a))⟩) eB e' free hS (hTi i)
      (le_refl ν) (le_refl ν)
    have he : eB.trans e' = E i := by
      ext x
      change (E i) (eB.symm (eB x)) = (E i) x
      erw [Equiv.symm_apply_apply]
    rwa [he] at H2

end AEC.SchemeProjection

end
