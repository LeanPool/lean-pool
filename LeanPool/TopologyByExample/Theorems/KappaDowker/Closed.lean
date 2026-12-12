/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.KappaDowker.Limit
public import LeanPool.TopologyByExample.Theorems.KappaDowker.Defs

/-!
# The κ-Dowker family of Rudin's κ-Dowker space

For `α < κ` let `D α` be the set of points of `Space P` whose coordinates `β ≤ α` all take their
largest possible value `λ_β`. These sets decrease, are closed, and have empty intersection: a
point in all of them would have every coordinate of cofinality `λ_β`, which no single `λ_γ`
bounds. The heart of the matter is that open sets `U α ⊇ D α` always have a common point.

The first step (Rudin's Lemma 2) shows that an open set containing `D α` contains a whole cone
`{x | g < x}` of points whose coordinates lie strictly below the top. Otherwise a chain of length
`λ_α` of points outside the open set, with coordinates `β ≤ α` climbing cofinally towards `λ_β`,
would have a limit point in `D α`, all of whose neighbourhoods meet the chain. The second step
(Rudin's Lemma 3) takes a point above the `κ` many cones.

When `λ_β = κ⁺` no ordinal below `λ_β` has cofinality above `κ`, so every point has `β`th
coordinate `λ_β`; the cone condition is therefore only imposed on the coordinates with
`κ⁺ < λ_β` (at most one coordinate is excluded).

## Main results

* `TopologyByExample.KappaDowker.D`: the sets `D α`.
* `TopologyByExample.KappaDowker.exists_cone_subset`: an open set containing `D α` contains a
  cone.
* `TopologyByExample.KappaDowker.isKappaDowkerFamily_D`: the sets `D α` form a κ-Dowker family.

The sets `D α` and the statement of Lemma 3 generalise the decreasing closed sets of
`TopologyByExample.Spaces.RudinPart01` and `TopologyByExample.Spaces.RudinPart02`; the proof of
Lemma 2 follows Rudin's 1978 paper rather than the finite descent used there.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set
open Cardinal hiding univ

namespace TopologyByExample.KappaDowker

variable {κ : Cardinal.{0}}

/-- The points whose coordinates `β ≤ α` all take the top value `λ_β`. -/
def D (P : Params κ) (α : Idx κ) : Set (Space P) := {x | ∀ β ≤ α, x.coord β = P.top β}

variable (P : Params κ)

/-- The sets `D α` decrease. -/
theorem antitone_D : Antitone (D P) :=
  fun _ _ hαα' _ hx β hβ ↦ hx β (hβ.trans hαα')

/-- Each set `D α` is closed. -/
theorem isClosed_D (α : Idx κ) : IsClosed (D P α) := by
  rw [← isOpen_compl_iff]
  apply Space.isOpen_of_forall_box
  intro x hx
  change ¬ ∀ β ≤ α, x.coord β = P.top β at hx
  push Not at hx
  obtain ⟨β, hβ, hne⟩ := hx
  refine ⟨0, x.coord_pos, fun y hy hyD ↦ hne ?_⟩
  exact le_antisymm (x.le_top β) ((hyD β hβ).symm.le.trans (hy β).2)

/-- The sets `D α` have empty intersection. -/
theorem iInter_D : ⋂ α, D P α = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  have htop (β : Idx κ) : x.coord β = P.top β := mem_iInter.1 hx β β le_rfl
  obtain ⟨γ, hγ⟩ := x.bounded
  have := Cardinal.noMaxOrder P.aleph0_le
  obtain ⟨β, hβ⟩ := exists_gt γ
  have h := hγ β
  rw [htop β, P.cof_top β] at h
  exact (P.lam_strictMono hβ).not_ge h

/-- Above the coordinates `β ≤ α`, the cardinal `λ_β` exceeds `κ⁺`. -/
theorem succ_lt_lam_of_lt {α β : Idx κ} (h : α < β) : Order.succ κ < P.lam β :=
  (Order.succ_le_of_lt (P.lt_lam α)).trans_lt (P.lam_strictMono h)

/-- **Rudin's Lemma 2.** An open set containing `D α` contains a cone of points: every point lying
above some `g < λ` and strictly below the top in each coordinate with `κ⁺ < λ_β` belongs to it. -/
theorem exists_cone_subset (α : Idx κ) {U : Set (Space P)} (hU : IsOpen U) (hD : D P α ⊆ U) :
    ∃ g : Idx κ → Ordinal.{0}, (∀ β, g β < P.top β) ∧
      ∀ x : Space P, (∀ β, Order.succ κ < P.lam β → x.coord β < P.top β) →
        (∀ β, g β < x.coord β) → x ∈ U := by
  classical
  by_contra! h
  have hN : ∀ β ∈ Iic α, κ < (P.top β).cof ∧ (P.top β).cof ≤ P.lam α ∧ P.top β ≤ P.top β :=
    fun β hβ ↦ ⟨P.lt_cof_top β, (P.cof_top β).le.trans (P.lam_strictMono.monotone hβ),
      le_rfl⟩
  obtain ⟨r, hr⟩ := exists_recurrent_tuple P α
  obtain ⟨s, hs⟩ := exists_cofinal_family P α fun β hβ ↦ ⟨(hN β hβ).1, (hN β hβ).2.1⟩
  have hM : ∀ β ∉ Iic α, P.lam α < (P.top β).cof := fun β hβ ↦ by
    rw [P.cof_top β]
    exact P.lam_strictMono (lt_of_not_ge hβ)
  have hJ : #Unit ≤ κ := by
    rw [Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one]
    exact Cardinal.one_le_aleph0.trans P.aleph0_le
  let Good : (Unit → Space P) → Prop := fun p ↦
    p () ∉ U ∧ ∀ β, Order.succ κ < P.lam β → (p ()).coord β < P.top β
  obtain ⟨q, hgood, hlow, hstrict, -⟩ := exists_chain α hJ Good (fun δ β ↦ s β (r δ β))
    (fun δ β hβ ↦ (hs β hβ).1 _) hM fun f hf ↦ by
      obtain ⟨x, hx1, hx2, hx3⟩ := h f hf
      exact ⟨fun _ ↦ x, ⟨hx3, hx1⟩, fun _ β ↦ hx2 β,
        fun _ β hβ ↦ hx1 β (succ_lt_lam_of_lt P (lt_of_not_ge hβ))⟩
  obtain ⟨x, hxN, -, hnhds⟩ := exists_mixed_limit r hr s (fun β hβ ↦ (hs β hβ).2) hN q
    (fun δ j β _ ↦ (q δ j).le_top β) hlow hstrict
  obtain ⟨δ, hδ⟩ := hnhds U hU (hD fun β hβ ↦ hxN β hβ)
  exact (hgood δ).1 (hδ ())

/-- **Rudin's Lemma 3.** The sets `D α` form a κ-Dowker family. -/
theorem isKappaDowkerFamily_D : IsKappaDowkerFamily (D P) := by
  classical
  refine ⟨antitone_D P, isClosed_D P, iInter_D P, fun U hU hDU ↦ ?_⟩
  choose g hg hgU using fun α ↦ exists_cone_subset P α (hU α) (hDU α)
  let m : Idx κ → Ordinal.{0} := fun β ↦ ⨆ α, g α β
  have hm (β : Idx κ) : m β < P.top β :=
    iSup_lt_of_mk_le Params.mk_idx.le (P.lt_cof_top β) fun α ↦ hg α β
  have hgm (α β : Idx κ) : g α β ≤ m β := Ordinal.le_iSup (fun α ↦ g α β) α
  have hsucc0 : (Order.succ κ).ord ≠ 0 :=
    Cardinal.ord_eq_zero.not.2 (Order.bot_lt_succ κ).ne'
  let c : Idx κ → Ordinal.{0} := fun β ↦
    if Order.succ κ < P.lam β then m β + (Order.succ κ).ord else P.top β
  have hc (β : Idx κ) : c β ≤ P.top β ∧ (Order.succ κ < P.lam β → c β < P.top β) ∧
      (c β).cof = Order.succ κ ∧ ∀ α, g α β < c β := by
    by_cases hβ : Order.succ κ < P.lam β
    · have hlt : c β < P.top β := by
        simp only [c, hβ, ↓reduceIte]
        refine Cardinal.lt_ord.2 ?_
        rw [Ordinal.card_add, Cardinal.card_ord]
        exact Cardinal.add_lt_of_lt (P.aleph0_le_lam β) (Cardinal.lt_ord.1 (hm β)) hβ
      refine ⟨hlt.le, fun _ ↦ hlt, ?_, fun α ↦ ?_⟩
      · simp only [c, hβ, ↓reduceIte]
        rw [Ordinal.cof_add _ hsucc0, (Cardinal.isRegular_succ P.aleph0_le).cof_ord]
      · simp only [c, hβ, ↓reduceIte]
        exact (hgm α β).trans_lt (lt_add_of_pos_right _ (pos_iff_ne_zero.2 hsucc0))
    · have heq : P.lam β = Order.succ κ :=
        le_antisymm (not_lt.1 hβ) (Order.succ_le_of_lt (P.lt_lam β))
      simp only [c, hβ, ↓reduceIte]
      exact ⟨le_rfl, fun h ↦ h.elim, (P.cof_top β).trans heq, fun α ↦ hg α β⟩
  have hne : Nonempty (Idx κ) := Ordinal.nonempty_toType_iff.2
    (Cardinal.ord_eq_zero.not.2 (Cardinal.aleph0_pos.trans_le P.aleph0_le).ne')
  let β₀ : Idx κ := Classical.arbitrary _
  let x : Space P := ⟨c, fun β ↦ (hc β).1, fun β ↦ by rw [(hc β).2.2.1]; exact Order.lt_succ κ,
    ⟨β₀, fun β ↦ by rw [(hc β).2.2.1]; exact Order.succ_le_of_lt (P.lt_lam β₀)⟩⟩
  exact ⟨x, mem_iInter.2 fun α ↦ hgU α x (fun β ↦ (hc β).2.1) fun β ↦ (hc β).2.2.2 α⟩

end TopologyByExample.KappaDowker
