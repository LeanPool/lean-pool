/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.Projection
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sMoveMixed
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72MovesAgreeScheme

/-! # Projection tied lift -/

@[expose] public section

namespace AEC.SchemeProjection

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

private def push {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    {X : C.Object μ hμ} {Y : C.Object ν hν} {α : Type u}
    (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y)) (xs : P.Retained X α) :
    P.Retained Y α := fun i => ⟨(xs i).1, f.onVertex _ (xs i).2⟩

private theorem proj_push {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    {X : C.Object μ hμ} {Y : C.Object ν hν} {α : Type u}
    (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y)) (hf : C.permitted X Y f)
    (xs : P.Retained X α) :
    P.proj (P.push f xs) = fun i => (P.arr X Y f hf).mapOcc (P.proj xs i) := by
  funext i
  exact congrArg (Sigma.mk (xs i).1) (P.arr_comm X Y f hf _ _).symm

private theorem compareJoint (hP : P.Comparison)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    {X : C.Object μ hμ} {Y : C.Object ν hν} {α β : Type u}
    (a : P.Retained X α) (b : P.Retained X β) (c : P.Retained Y α) (d : P.Retained Y β)
    (hm : #(α ⊕ β) < μ) (hn : #(α ⊕ β) < ν)
    (h : C.DiagramEq X Y (seqJoint (P.full a) (P.full b)) (seqJoint (P.full c) (P.full d))) :
    D.DiagramEq (P.obj X) (P.obj Y) (seqJoint (P.proj a) (P.proj b))
      (seqJoint (P.proj c) (P.proj d)) := by
  have H := (hP X Y (Sum.elim a b) (Sum.elim c d) hm hn).mp (by
    convert h using 1 <;> funext t <;> cases t <;> rfl)
  convert H using 1 <;> funext t <;> cases t <;> rfl

/-- Project a tied free lift. Move the query over both the full approximating list and
the pulled-back projected list at once. Only the query and the second list need to be
retained; no lifting or modification of an approximation sequence is required. -/
theorem tiedFree_toProj [CategoricalUnbounded K] (hC : IsWorkingPackage C) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∀ μ, μ ∈ T → ∀ {ν} (hμ : μ ∈ C.eligible)
      (hν : ν ∈ C.eligible), μ ≤ ν → ∀ (X : C.Object μ hμ) (Y : C.Object ν hν)
      (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y)) (hf : C.permitted X Y f)
      (p : P.RetainedOver hμ X) (q : P.RetainedOver hν Y) (e : p.idx ≃ q.idx),
      p.ν = μ → q.ν = ν → #p.idx < μ → General.IsTiedFreeMixed f p.toFull q.toFull e →
      General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj q.toProj e := by
  obtain ⟨T, hT, seqs⟩ := infra_69s_exists_seq C hC T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ hμT ν hμ hν hle X Y f hf p q e hp hq hidx ht sd β Z Z0 hdlong hdβ hβ hmove
  obtain ⟨sc, hcβ, hclong, -⟩ := seqs μ hμT hμ p.toFull hp hidx _ hβ
  let xs : (sc.κIndex × p.idx) ⊕ (sd.κIndex × p.idx) → Occurrence K S (C.asSystem _ X) :=
    Sum.elim (fun ij => sc.family ij.1 ij.2) (fun ij => P.full (P.unproj (sd.family ij.1)) ij.2)
  have hxs : #((sc.κIndex × p.idx) ⊕ (sd.κIndex × p.idx)) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (C.eligible_infinite μ hμ) sc.concat_bounded sd.concat_bounded
  let z := P.unproj Z
  obtain ⟨W, hW⟩ := infra_610s_move_mixed hC f hf hle xs (P.full z) hxs hβ
  -- The move preserves the query's vertices: compare in the common level `ν`.
  have hwz := (C.diagram_restrict X Y _ _ _ _ hW).2
  have hwf := C.diagram_preserved X Y f hf W hβ (hβ.trans_le hle)
  obtain ⟨g, -, hg⟩ := (C.diagram_iso Y Y _ _ (hβ.trans_le hle)).mp
    (C.diagram_trans Y X Y _ _ _ (C.diagram_symm X Y _ _ hwf) hwz)
  have hw : ∀ i, (W i).1 = P.vmap (z i).1 := fun i => (congrArg Sigma.fst (hg i)).symm
  let w : P.Retained X β := fun i => ⟨(z i).1,
    cast (congrArg (fun v => ((C.asSystem hμ X).obj v).carrier) (hw i)) (W i).2⟩
  have hew : P.full w = W := funext fun i => Sigma.ext (hw i).symm (cast_heq _ _)
  have hcard : #(p.idx ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (C.eligible_infinite μ hμ) hidx hβ
  have mc : General.infra78IsMoveMixed f sc (P.full z) (P.full w) := by
    intro i
    let ρ : p.idx ⊕ β → ((sc.κIndex × p.idx) ⊕ (sd.κIndex × p.idx)) ⊕ β :=
      Sum.map (fun j => Sum.inl (i, j)) id
    have hinj : Function.Injective ρ := Sum.map_injective.mpr
      ⟨fun a b h => (Prod.ext_iff.mp (Sum.inl_injective h)).2, Function.injective_id⟩
    rw [hew]
    convert WorkingScheme.diagramEq_precomp X Y _ _ ρ hinj hW using 1 <;>
      first | rfl | apply heq_of_eq; funext t; cases t <;> rfl
  have md : General.infra78IsMoveMixed (P.arr X Y f hf) sd Z (P.proj w) := by
    intro i
    let a := P.unproj (sd.family i)
    let ρ : p.idx ⊕ β → ((sc.κIndex × p.idx) ⊕ (sd.κIndex × p.idx)) ⊕ β :=
      Sum.map (fun j => Sum.inr (i, j)) id
    have hinj : Function.Injective ρ := Sum.map_injective.mpr
      ⟨fun a b h => (Prod.ext_iff.mp (Sum.inr_injective h)).2, Function.injective_id⟩
    have m := P.compareJoint hP a w (P.push f a) z hcard (hcard.trans_le hle) (by
      rw [hew]
      convert WorkingScheme.diagramEq_precomp X Y _ _ ρ hinj hW using 1 <;>
        first | rfl | apply heq_of_eq; funext t; cases t <;> rfl)
    rw [P.proj_push f hf, show P.proj a = sd.family i from P.proj_unproj _,
      show P.proj z = Z from P.proj_unproj _] at m
    exact m
  have hfirst := infra_72_moves_agree_scheme (P.arr X Y f hf) sd Z Z0 (P.proj w) hmove md
    hdβ ((add_le_add hdβ le_rfl).trans_lt hdlong)
  apply D.diagram_trans _ _ _ _ _ _ hfirst
  have ans := ht sc (P.full z) (P.full w) hclong hcβ hβ mc
  have m := P.compareJoint hP p.val (P.push p.incl w) (fun i => q.val (e i))
    (P.push q.incl z) (hp.symm ▸ hcard) (hq.symm ▸ hcard.trans_le hle) (by
      convert ans using 1 <;> first | rfl | apply heq_of_eq; funext t; cases t <;> rfl)
  rw [P.proj_push p.incl p.incl_arrow, P.proj_push q.incl q.incl_arrow, show P.proj z = Z
    from P.proj_unproj _] at m
  convert m using 1 <;> first | rfl | apply heq_of_eq; funext t; cases t <;> rfl

end AEC.SchemeProjection

end
