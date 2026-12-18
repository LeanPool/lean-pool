/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:256-266
- step: The cardinal assignment on L' is monotone.
- excerpt: The old pieces have their previous cardinalities and the additional pieces all have
  cardinality χ. ... The cardinal assignment on L' is monotone. Comparisons among old labels use
  the old monotonicity, comparisons among new labels use equality to χ, and an old label below a
  new one has size at most χ by its choice. No new label is contained in an old one. All assigned
  cardinals are at least γ and the maximum is still strictly below κ.

The assignment on L' = L ∪ {s ∪ {k} : s ∈ Q} (aec.tex 5268): old sizes σ on old labels, χ on new
labels.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_ext_assign {n : ℕ} {L Q : Set (Finset (Fin n))} {γ χ κ : Cardinal.{u}}
    (_hQ : Q ⊆ L) (σ : Finset (Fin n) → Cardinal.{u})
    (hσγ : ∀ s, s ∈ L → γ ≤ σ s) (hσmono : ∀ s t, s ∈ L → t ∈ L → s ⊆ t → σ s ≤ σ t)
    (hσχ : ∀ s, s ∈ L → σ s ≤ χ) (hχ : γ ≤ χ) (hχκ : χ < κ) :
    ∃ A' : CardinalAssignment (n + 1) (extendFamily n L Q) γ,
      (∀ s, s ∈ L → A'.kappa (castUp n s) = σ s) ∧
      (∀ s, s ∈ Q → A'.kappa (withLast n s) = χ) ∧
      ∀ t, t ∈ extendFamily n L Q → A'.kappa t < κ := by
  classical
  have kc : ∀ s, (if Fin.last n ∈ castUp n s then χ else σ (toOld n (castUp n s))) = σ s := by
    intro s
    rw [ite_eq_right (last_not_mem_castUp n s), toOld_castUp]
  have kw : ∀ s, (if Fin.last n ∈ withLast n s then χ else σ (toOld n (withLast n s))) = χ := by
    intro s
    exact ite_eq_left (last_mem_withLast n s)
  refine ⟨{ kappa := fun t => if Fin.last n ∈ t then χ else σ (toOld n t)
            lower := fun t ht => ?_
            mono := fun t₁ t₂ h₁ h₂ hsub => ?_ }, fun s hs => kc s, fun s hs => kw s, ?_⟩
  · rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
    · show γ ≤ (if Fin.last n ∈ castUp n s then χ else σ (toOld n (castUp n s)))
      rw [kc]; exact hσγ s hs
    · show γ ≤ (if Fin.last n ∈ withLast n s then χ else σ (toOld n (withLast n s)))
      rw [kw]; exact hχ
  · rcases h₁ with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩ <;> rcases h₂ with ⟨s', hs', rfl⟩ | ⟨s', hq', rfl⟩
    · show (if Fin.last n ∈ castUp n s then χ else σ (toOld n (castUp n s))) ≤
        (if Fin.last n ∈ castUp n s' then χ else σ (toOld n (castUp n s')))
      rw [kc, kc]; exact hσmono s s' hs hs' (castUp_subset_castUp_iff.mp hsub)
    · show (if Fin.last n ∈ castUp n s then χ else σ (toOld n (castUp n s))) ≤
        (if Fin.last n ∈ withLast n s' then χ else σ (toOld n (withLast n s')))
      rw [kc, kw]; exact hσχ s hs
    · exact absurd hsub (withLast_not_subset_castUp s s')
    · show (if Fin.last n ∈ withLast n s then χ else σ (toOld n (withLast n s))) ≤
        (if Fin.last n ∈ withLast n s' then χ else σ (toOld n (withLast n s')))
      rw [kw, kw]
  · intro t ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
    · change (if Fin.last n ∈ castUp n s then χ else σ (toOld n (castUp n s))) < κ
      rw [kc]; exact (hσχ s hs).trans_lt hχκ
    · change (if Fin.last n ∈ withLast n s then χ else σ (toOld n (withLast n s))) < κ
      rw [kw]; exact hχκ

end
end AEC
