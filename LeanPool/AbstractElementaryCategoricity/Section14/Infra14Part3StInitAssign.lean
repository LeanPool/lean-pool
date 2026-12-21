/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:218-222
- step: This gives systems with the same piece sizes and maximum below κ.
- excerpt: For the initial stage, choose χ < κ bounding γ, the retained pieces, and the sizes of
  the requested initial enumeration segments. Apply Lemma 14.2 on both sides. This gives systems
  with the same piece sizes and maximum below κ, whose proper-face maps are the restrictions of the
  given prescription.

The initial cardinal assignment: the retained values κ_s < κ, and χ on the growing labels (aec.tex
5262).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_init_assign {n : ℕ} {L : Set (Finset (Fin n))} {γ κ χ : Cardinal.{u}}
    (A : CardinalAssignment n L γ) (_hmax : ∀ s, s ∈ L → A.kappa s ≤ κ)
    (hχ : γ ≤ χ) (hχκ : χ < κ) (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ) :
    ∃ A0 : CardinalAssignment n L γ,
      (∀ s, s ∈ L → A.kappa s < κ → A0.kappa s = A.kappa s) ∧
      (∀ s, s ∈ L → A.kappa s = κ → A0.kappa s = χ) ∧
      ∀ s, s ∈ L → A0.kappa s < κ := by
  classical
  refine ⟨{ kappa := fun s => if A.kappa s < κ then A.kappa s else χ
            lower := fun s hs => ?_
            mono := fun s t hs ht hst => ?_ }, ?_, ?_, ?_⟩
  · show γ ≤ (if A.kappa s < κ then A.kappa s else χ)
    split_ifs
    · exact A.lower s hs
    · exact hχ
  · show (if A.kappa s < κ then A.kappa s else χ) ≤ (if A.kappa t < κ then A.kappa t else χ)
    have hm := A.mono s t hs ht hst
    split_ifs with h1 h2 h2
    · exact hm
    · exact hsmall s hs h1
    · exact absurd (hm.trans_lt h2) h1
    · exact le_rfl
  · intro s hs h1
    change (if A.kappa s < κ then A.kappa s else χ) = A.kappa s
    exact ite_eq_left h1
  · intro s hs h1
    change (if A.kappa s < κ then A.kappa s else χ) = χ
    exact ite_eq_right (by rw [h1]; exact lt_irrefl κ)
  · intro s hs
    change (if A.kappa s < κ then A.kappa s else χ) < κ
    split_ifs with h1
    · exact h1
    · exact hχκ

end
end AEC
