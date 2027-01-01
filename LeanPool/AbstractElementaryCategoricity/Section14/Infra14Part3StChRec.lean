/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.Order.WellFounded
public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:210-216
- step: We construct continuous chains of subsystems ... and compatible full system isomorphisms
- excerpt: Let δ = cf(κ). ... We construct continuous chains of subsystems $ (U_{i^{-}}: i < $ δ),
  $ (U_{i^{+}}: i < $ δ), and compatible full system isomorphisms $ f_{i}: U_{i^{-}} ≃ U_{i^{+}}. $

Recursion with history along a well-order (the construction of the chain, aec.tex 5256): if a new
element can be chosen after every admissible history, there is a sequence each of whose elements is
admissible after its own history. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u v


open Cardinal

theorem infra_14_3_st_ch_rec {J : Type u} [LinearOrder J] [WellFoundedLT J] {σ : Type v}
    (Q : ∀ i : J, ({j // j < i} → σ) → σ → Prop)
    (step : ∀ i (c : {j // j < i} → σ),
      (∀ x : {j // j < i},
        Q x.val (fun y => c ⟨y.val, y.property.trans x.property⟩) (c x)) → ∃ b, Q i c b) :
    ∃ F : J → σ, ∀ i, Q i (fun j => F j.val) (F i) := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  obtain ⟨i0, -, hi0⟩ := (wellFounded_lt (α := J)).has_min Set.univ
    ⟨Classical.arbitrary J, trivial⟩
  have : IsEmpty {j // j < i0} := ⟨fun x => hi0 x.val trivial x.property⟩
  have : Nonempty σ := ⟨Classical.choose (step i0 isEmptyElim (fun x => isEmptyElim x))⟩
  let G : ∀ i : J, (∀ j : J, j < i → σ) → σ := fun i r =>
    if h : ∀ x : {j // j < i},
        Q x.val (fun y => r y.val (y.property.trans x.property)) (r x.val x.property) then
      Classical.choose (step i (fun x => r x.val x.property) h)
    else Classical.arbitrary σ
  let F : J → σ := (wellFounded_lt (α := J)).fix G
  have hF : ∀ i, F i = G i (fun j _ => F j) := fun i => (wellFounded_lt (α := J)).fix_eq G i
  refine ⟨F, fun i => (wellFounded_lt (α := J)).induction (C := fun i => Q i (fun j =>
    F j.val) (F i)) i ?_⟩
  intro i ih
  have h : ∀ x : {j // j < i}, Q x.val (fun y => F y.val) (F x.val) := fun x => ih x.val x.property
  rw [hF i]
  simp only [G, h, implies_true, ↓reduceDIte]
  exact Classical.choose_spec (step i (fun x => F x.val) h)

end
end AEC
