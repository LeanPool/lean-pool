/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.BlockRestriction
public import LeanPool.AbstractElementaryCategoricity.Section7.DescentIsolation

/-!
# Lemma 7.6 — descent of relative isolation along a tied-free lift

English Lemma 7.6 for an arbitrary isolating fragment `W ⊆ B` (same level). The free lift is
the English free evaluation `IsTiedFree`. The tied answer of `q_B` on a list `w` from `B` is
the answer of `q_A` on the members `w_k` of an approximation list of `tp(w/A)` inside `A`,
off a bounded exception set (`infra_76_tied_majority`): each good `w_k` is a sequence-move of
`w`, and moves are answered alike. The fragment of `q_A` is the union of the `w_k`.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal FirstOrder Function

attribute [local instance] Classical.propDecidable

noncomputable section

variable {K : AbstractElementaryClass.{u}}


/-! ## Tails for a larger arity -/

open Classical in
theorem infra_76_pad_recursion_mono_sigma {σ σ' b a : Cardinal.{u}} (hσ : σ ≤ σ')
    (i : Ordinal.{u}) :
    infra69PadRecursion σ b a i ≤ infra69PadRecursion σ' b a i := by
  refine WellFounded.induction
    (C := fun i => infra69PadRecursion σ b a i ≤ infra69PadRecursion σ' b a i)
    wellFounded_lt i ?_
  intro i ih
  by_cases h0 : i = 0
  · rw [h0, infra_69_pad_recursion_zero, infra_69_pad_recursion_zero]
  · by_cases hsuc : ∃ j, i = Order.succ j
    · obtain ⟨j, hj⟩ := hsuc
      have hlt : j < i := by rw [hj]; exact Order.lt_succ j
      rw [hj, infra_69_pad_recursion_succ, infra_69_pad_recursion_succ]
      exact add_le_add (add_le_add
        (power_le_power_left two_ne_zero (ih j hlt)) hσ) le_rfl
    · rw [infra_69_pad_recursion_limit h0 (fun j hj => hsuc ⟨j, hj⟩),
        infra_69_pad_recursion_limit h0 (fun j hj => hsuc ⟨j, hj⟩)]
      have : Nonempty (Set.Iio i) := ⟨⟨0,
        lt_of_le_of_ne (bot_le : (0 : Ordinal.{u}) ≤ i) (Ne.symm h0)⟩⟩
      exact ciSup_le fun t => (ih t.val t.property).trans
        (le_ciSup (f := fun t : Set.Iio i => infra69PadRecursion σ' b a t.val)
          bddAbove_of_small t)

open Classical in
theorem infra_76_rec_mono {P : SingleModelData K} {σ σ' μ : Cardinal.{u}} (hσ : σ ≤ σ')
    (h : μ ∈ recursionClosedLevels P σ') : μ ∈ recursionClosedLevels P σ := by
  refine ⟨h.1, fun β₀ hβ₀ => ?_⟩
  have h' := h.2 β₀ hβ₀
  unfold infra69PadRecursionClosed at h' ⊢
  refine lt_of_le_of_lt ?_ h'
  exact (infra_69_pad_recursion_mono σ _ β₀
    (Cardinal.ord_le_ord.mpr (Order.succ_le_succ hσ))).trans
    (infra_76_pad_recursion_mono_sigma hσ _)

open Classical in
theorem infra_76_lt_h (P : SingleModelData K) (σ : Cardinal.{u}) : σ < infra73H P σ :=
  (le_max_left σ (infra73Chi P σ)).trans_lt (Order.lt_succ_of_not_isMax (not_isMax _))

open Classical in
/-- A level in the `σ'`-tail is in the `σ`-tail when `h(σ) ≤ σ'`. -/
theorem infra_76_tail_mono {P : SingleModelData K} {σ σ' μ : Cardinal.{u}}
    (hh : infra73H P σ ≤ σ') (h : μ ∈ infra73TailSet P σ') : μ ∈ infra73TailSet P σ := by
  have hσ : σ ≤ σ' := (infra_76_lt_h P σ).le.trans hh
  refine ⟨infra_76_rec_mono hσ h.1, ?_⟩
  exact (Order.succ_le_succ (max_le (hσ.trans (le_max_left _ _))
    (hh.trans (le_max_left _ _)))).trans h.2

open Classical in
/-- The arity bound of the descent: `h(h(σ))`. -/
def infra76Sigma2 (P : SingleModelData K) (σ : Cardinal.{u}) : Cardinal.{u} :=
  infra73H P (infra73H P σ)

/-! ## The descent -/

open Classical in
theorem infra_76_two_good {κ : Type u} (E1 E2 : Set κ) {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (h1 : #E1 ≤ c) (h2 : #E2 ≤ c) (hκ : c < #κ) : ∃ k, k ∉ E1 ∧ k ∉ E2 := by
  by_contra hno
  push Not at hno
  have hU : E1 ∪ E2 = Set.univ := Set.eq_univ_of_forall fun k => by
    by_cases hk : k ∈ E1
    · exact Or.inl hk
    · exact Or.inr (hno k hk)
  have hle : #κ ≤ c := by
    rw [← mk_univ, ← hU]
    exact (mk_union_le E1 E2).trans ((add_le_add h1 h2).trans (add_eq_self hc).le)
  exact absurd hκ (not_lt_of_ge hle)


end
end
end AEC
