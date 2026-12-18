/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section3.RenamingKill

/-!
- result: Proposition 11.7, the processing chain of the two-union argument (Stage B6)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:424-436
- excerpt: "Repeatedly choose aligned small copies, each containing the previous one, and
  process their at most a^θ tuples in the large level. Whenever a tuple can still be sent to
  p, send it onward to r. From that point it cannot reach p."

The transfinite chain of Theorem 3.11 (`AEC/Section3/text.md:188`–`192`,
`AEC/Section3/RenamingKill.lean`) uses only an associative composition on the self-arrows of
one object, and the fact that a coherent chain of self-arrows can be continued through its
union. Both are stated here for an arbitrary associative operation, so that the same recursion
serves the arrows of `G_L`. The unions themselves are supplied by the caller
(`HasChainBases`): for systems they are Lemma 11.5 followed by categoricity.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

variable {S : Type u}

/-- The family `e β γ` (`γ < β < δ`) is a coherent chain for the composition `mul`
(`mul f g` is "`f` after `g`"). -/
def MulChainGood (mul : S → S → S) (δ : Ordinal.{u}) (e : Ordinal.{u} → Ordinal.{u} → S) :
    Prop :=
  ∀ β, β < δ → ∀ γ, γ < β → ∀ ε, ε < γ → mul (e β γ) (e γ ε) = e β ε

/-- Every coherent chain of nonzero length of cardinality at most `κ` has a compatible family
of maps from its stages back into the object ("unions exist and are again copies"). -/
def HasChainBases (mul : S → S → S) (κ : Cardinal.{u}) : Prop :=
  ∀ δ : Ordinal.{u}, δ ≠ 0 → δ.card ≤ κ → ∀ e : Ordinal.{u} → Ordinal.{u} → S,
    MulChainGood mul δ e →
    ∃ b : Ordinal.{u} → S, ∀ β, β < δ → ∀ γ, γ < β → mul (b β) (e β γ) = b γ

/-- One stage of the recursion: continue the earlier stages through their union by maps `b β`
and then apply the step `k α (b 0)`. -/
noncomputable def mulChainStep (mul : S → S → S) (one : S) (k : Ordinal.{u} → S → S)
    (α : Ordinal.{u}) (e : Ordinal.{u} → Ordinal.{u} → S) : Ordinal.{u} → S := by
  classical
  exact
    if h : ∃ b : Ordinal.{u} → S, ∀ β, β < α → ∀ γ, γ < β → mul (b β) (e β γ) = b γ then
      fun β => mul (k α (Classical.choose h 0)) (Classical.choose h β)
    else fun _ => one

theorem mulChainStep_pos (mul : S → S → S) (one : S) (k : Ordinal.{u} → S → S)
    (α : Ordinal.{u}) (e : Ordinal.{u} → Ordinal.{u} → S)
    (h : ∃ b : Ordinal.{u} → S, ∀ β, β < α → ∀ γ, γ < β → mul (b β) (e β γ) = b γ)
    (β : Ordinal.{u}) :
    mulChainStep mul one k α e β =
      mul (k α (Classical.choose h 0)) (Classical.choose h β) := by
  unfold mulChainStep
  rw [dite_eq_left h]

/-- The transfinite chain driven by the steps `k`: `mulChainRec mul one k α β` is the
transition from stage `β` to stage `α > β`. -/
noncomputable def mulChainRec (mul : S → S → S) (one : S) (k : Ordinal.{u} → S → S) :
    Ordinal.{u} → Ordinal.{u} → S := by
  classical
  exact WellFounded.fix (C := fun _ => Ordinal.{u} → S) (wellFounded_lt (α := Ordinal.{u}))
    (fun α rec => mulChainStep mul one k α
      (fun β => if h : β < α then rec β h else fun _ => one))

theorem mulChainRec_eq (mul : S → S → S) (one : S) (k : Ordinal.{u} → S → S)
    (α : Ordinal.{u}) :
    mulChainRec mul one k α = mulChainStep mul one k α
      (fun β => if β < α then mulChainRec mul one k β else fun _ => one) := by
  classical
  unfold mulChainRec
  rw [WellFounded.fix_eq]
  rfl

/-- The chain is coherent at every stage of cardinality at most `κ`, and each transition into
a nonzero stage `α` is the step `k α (b 0)` after a map `b β` from stage `β`. -/
theorem mulChainRec_spec {mul : S → S → S} (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (one : S) {κ : Cardinal.{u}} (hS : HasChainBases mul κ) (k : Ordinal.{u} → S → S)
    (α : Ordinal.{u}) (hα : α.card ≤ κ) :
    (∀ γ, γ < α → ∀ ε, ε < γ →
      mul (mulChainRec mul one k α γ) (mulChainRec mul one k γ ε) =
        mulChainRec mul one k α ε) ∧
    (α ≠ 0 → ∃ b : Ordinal.{u} → S, ∀ β, β < α →
      mulChainRec mul one k α β = mul (k α (b 0)) (b β)) := by
  classical
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h0 : α = 0
    · subst h0
      exact ⟨fun γ hγ => absurd hγ not_lt_zero, fun h => absurd rfl h⟩
    · have hcard : ∀ β, β < α → β.card ≤ κ := fun β hβ =>
        (Ordinal.card_le_card hβ.le).trans hα
      have he : ∀ β, β < α →
          (if β < α then mulChainRec mul one k β else fun _ => one) =
            mulChainRec mul one k β :=
        fun β hβ => ite_eq_left hβ
      have hgood : MulChainGood mul α
          (fun β => if β < α then mulChainRec mul one k β else fun _ => one) := by
        intro β hβ γ hγ ε hε
        simp only [he β hβ, he γ (hγ.trans hβ)]
        exact (ih β hβ (hcard β hβ)).1 γ hγ ε hε
      have hex := hS α h0 hα _ hgood
      have hF : ∀ β, mulChainRec mul one k α β =
          mul (k α (Classical.choose hex 0)) (Classical.choose hex β) := by
        intro β
        rw [mulChainRec_eq]
        exact mulChainStep_pos mul one k α _ hex β
      have hb2 := Classical.choose_spec hex
      refine ⟨fun γ hγ ε hε => ?_, fun _ => ⟨Classical.choose hex, fun β _ => hF β⟩⟩
      rw [hF γ, hF ε, hassoc]
      have h2 := hb2 γ hγ ε hε
      rw [he γ hγ] at h2
      rw [h2]

/-- **Processing a family of tuples** (`AEC/Section3/text.md:190`–`192`). Let the self-arrows
act on tuples, and let `Dead` be a property of tuples which is preserved by every arrow and
can be reached from every tuple by some arrow. If chains of length of cardinality at most `κ`
can be continued through their unions, then one arrow makes a whole family of at most `κ`
tuples dead: process the tuples one per stage; a processed tuple stays dead at all later
stages. -/
theorem exists_dead_of_chainBases {mul : S → S → S}
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (one : S)
    {Tup : Type u} (act : S → Tup → Tup)
    (hact : ∀ s s' x, act (mul s s') x = act s (act s' x))
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hS : HasChainBases mul κ)
    (Dead : Tup → Prop) (hpers : ∀ s x, Dead x → Dead (act s x))
    (hkill : ∀ x, ∃ s : S, Dead (act s x))
    {T : Type u} (hT : #T ≤ κ) (tup : T → Tup) : ∃ g : S, ∀ t, Dead (act g (tup t)) := by
  classical
  let σ : T → Ordinal.{u} := fun t =>
    Order.succ (Ordinal.typein (WellOrderingRel (α := T)) t)
  let Λ : Ordinal.{u} := Order.succ (Ordinal.type (WellOrderingRel (α := T)))
  have hσinj : Function.Injective σ := fun t t' h =>
    Ordinal.typein_injective _ (Order.succ_injective h)
  have hσlt : ∀ t, σ t < Λ := fun t =>
    Order.succ_lt_succ_iff.2 (Ordinal.typein_lt_type _ t)
  have hσpos : ∀ t, 0 < σ t := fun t => zero_le.trans_lt (Order.lt_succ _)
  have hΛ : Λ.card ≤ κ := by
    have hΛeq : Λ.card = #T + 1 := by
      change (Order.succ (Ordinal.type (WellOrderingRel (α := T)))).card = _
      rw [Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_type, Ordinal.card_one]
    rw [hΛeq]
    exact add_le_of_le hκ hT (one_le_aleph0.trans hκ)
  let pick : Ordinal.{u} → Option T := fun α =>
    if h : ∃ t, σ t = α then some (Classical.choose h) else none
  have hpick : ∀ t, pick (σ t) = some t := by
    intro t
    have hex : ∃ t', σ t' = σ t := ⟨t, rfl⟩
    change (if h : ∃ t', σ t' = σ t then some (Classical.choose h) else none) = some t
    rw [dite_eq_left hex]
    exact congrArg some (hσinj (Classical.choose_spec hex))
  choose dm hdm using hkill
  let k : Ordinal.{u} → S → S := fun α b =>
    (pick α).elim one (fun t => dm (act b (tup t)))
  have hkσ : ∀ t b, k (σ t) b = dm (act b (tup t)) := by
    intro t b
    change (pick (σ t)).elim one (fun t => dm (act b (tup t))) = _
    rw [hpick t]
    rfl
  have hspec := fun α hα => mulChainRec_spec hassoc one hS k α hα
  refine ⟨mulChainRec mul one k Λ 0, fun t => ?_⟩
  have hαc : (σ t).card ≤ κ := (Ordinal.card_le_card (hσlt t).le).trans hΛ
  obtain ⟨b, hFb⟩ := (hspec (σ t) hαc).2 (hσpos t).ne'
  have hdead : Dead (act (mulChainRec mul one k (σ t) 0) (tup t)) := by
    rw [hFb 0 (hσpos t), hkσ t (b 0), hact]
    exact hdm (act (b 0) (tup t))
  have hcomp : mul (mulChainRec mul one k Λ (σ t)) (mulChainRec mul one k (σ t) 0) =
      mulChainRec mul one k Λ 0 := (hspec Λ hΛ).1 (σ t) (hσlt t) 0 (hσpos t)
  rw [← hcomp, hact]
  exact hpers _ _ hdead

end
end AEC
