/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Ops

/-! # Packing families of registers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi Input.pairShape
attribute [local implicit_reducible] Input.Map

namespace Input
variable (z : Input) {I : NSA.Obj.{0}}

theorem packs [sm : z.G.Small I] (w : I → z.Reg) (hw : Legal w := by legal) :
    ★[p := (z.many w).val, xs := z.skeleton w](∃ _ : Finite I, p = Shape.pi xs) := by
  have fin := sm.finite
  have e := z.many_base w hw
  standardize with fin e
  exact ⟨fin, e.trans (dite_eq_left fin)⟩

private theorem toSmall [a : z.knobs.Ar I] : z.G.Small I := a.size

instance [z.G.Small I] : z.knobs.Ar I := ⟨inferInstance⟩

/-- Expose the underlying maps of the wire operations before `standardize`. -/
local macro "expose_wire" : tactic => `(tactic|
  dsimp +instances only [HX.Knobs.fst, HX.Knobs.snd, HX.Knobs.inl, HX.Knobs.inr, HX.Knobs.Arr.comp,
    HX.Knobs.Arr.pair, HX.Knobs.prod, HX.Knobs.id, HX.Knobs.pi, HX.Knobs.tuple, HX.Knobs.eval,
    HX.Knobs.diag, HX.Knobs.single, HX.Knobs.subtotal, HX.Knobs.codiag, HX.Knobs.block,
    knobs, pair])

attribute [local instance] toSmall in
instance : z.knobs.Coherent where
  legal_zero := by legal
  legal_hadd := by legal
  legal_neg := by legal
  legal_hsub := by legal
  legal_prod := by legal
  legal_id := by legal
  legal_comp := by legal
  legal_pair := by legal
  legal_fst := by legal
  legal_snd := by legal
  legal_inl := by legal
  legal_inr := by legal
  legal_pi := by legal
  legal_tuple := by legal
  legal_eval := by legal
  legal_diag := by legal
  legal_single := by legal
  legal_subtotal := by legal
  fst_inl := by intros; expose_wire; standardize; rfl
  fst_inr := by intros; expose_wire; standardize; rfl
  snd_inl := by intros; expose_wire; standardize; rfl
  snd_inr := by intros; expose_wire; standardize; rfl
  sum_id := by
    intro a b
    expose_wire
    standardize
    apply LinearMap.ext
    rintro ⟨x,y⟩
    simp
  fst_pair := by intros; expose_wire; standardize; rfl
  snd_pair := by intros; expose_wire; standardize; rfl
  eval_diag := by
    intro I ai a i
    have sm : z.G.Small I := ai.size
    obtain ⟨a,h⟩ := a
    expose_wire
    std_named [pw := z.packs (fun _ : I => ⟨a,h⟩)]
    rcases pw with ⟨fin,rfl⟩
    simp
  subtotal_empty := by
    intro I ai a
    have sm : z.G.Small I := ai.size
    obtain ⟨a,h⟩ := a
    change _ = (0 : z.Map (z.many fun _ : I => ⟨a,h⟩) ⟨a,h⟩)
    expose_wire
    std_named [pw := z.packs (fun _ : I => ⟨a,h⟩)]
    rcases pw with ⟨fin,rfl⟩
    simp
  subtotal_plus := by
    intro I ai a p i hi
    have sm : z.G.Small I := ai.size
    obtain ⟨a,h⟩ := a
    expose_wire
    std_named [pw := z.packs (fun _ : I => ⟨a,h⟩)] with hi
    rcases pw with ⟨fin,rfl⟩
    let := Fintype.ofFinite I
    simp only [want_self]
    classical
    simp only [finsum_eq_sum_of_fintype]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rw [ite_eq_left (Or.inl rfl), ite_eq_right hi, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1]
  eval_tuple := by
    intro I ai a w f i hw hf
    have sm : z.G.Small I := ai.size
    obtain ⟨w,h,rfl⟩ := z.unpack hw
    unfold reg at hw f hf ⊢
    obtain ⟨f,e,rfl⟩ := hf.sections
    have he : (opack fun j => ibox (evalSec f e j)) i = ibox (evalSec f e i) :=
      opack_apply hf.boxed i
    expose_wire
    std_named [pw := z.packs (fun i => ⟨w i, h i⟩)] with he
    rcases pw with ⟨fin,rfl⟩
    simp
  eval_single_self := by
    intro I ai w i hw
    have sm : z.G.Small I := ai.size
    obtain ⟨w,h,rfl⟩ := z.unpack hw
    unfold reg at hw ⊢
    expose_wire
    std_named [pw := z.packs (fun i => ⟨w i, h i⟩)]
    rcases pw with ⟨fin,rfl⟩
    ext; simp
  eval_single_of_ne := by
    intro I ai w i j ne hw
    have sm : z.G.Small I := ai.size
    obtain ⟨w,h,rfl⟩ := z.unpack hw
    unfold reg at hw ⊢
    expose_wire
    std_named [pw := z.packs (fun i => ⟨w i, h i⟩)] with ne
    rcases pw with ⟨fin,rfl⟩
    ext; simp [ne]
  codiag_single := by
    intro I ai a i
    have sm : z.G.Small I := ai.size
    obtain ⟨a,h⟩ := a
    expose_wire
    std_named [pw := z.packs (fun _ : I => ⟨a,h⟩)]
    rcases pw with ⟨fin,rfl⟩
    let := Fintype.ofFinite I
    ext; simp [finsum_eq_sum_of_fintype]
  comp_codiag := by
    intro I ai a b f
    have sm : z.G.Small I := ai.size
    obtain ⟨a,h⟩ := a
    obtain ⟨b,k⟩ := b
    expose_wire
    std_named [pa := z.packs (fun _ : I => ⟨a,h⟩), pb := z.packs (fun _ : I => ⟨b,k⟩)]
    rcases pa with ⟨fin,rfl⟩
    rcases pb with ⟨_,rfl⟩
    let := Fintype.ofFinite I
    apply LinearMap.ext
    intro x; simp [finsum_eq_sum_of_fintype]

/-- The FQ shape wire signature. -/
abbrev sig : HX.Sig z.G where
  toKnobs := z.knobs
  arity := inferInstance

end Input
end OAI.NumberTheory.EllipticRank.FQ
