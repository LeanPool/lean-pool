/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass
public import LeanPool.AbstractElementaryCategoricity.Section6.PaddedPlacement
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagram

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:466-473
- step: (p1) levels: an eligible class of levels µ > LS(K), ℵ₀ closed under the diagram threshold t
  and under the σ⁺ profile-count recursion of Lemma 6.4 at every bounded σ and test size.
- excerpt: aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old
  tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with
  the coherent locally possible prescriptions on every bounded subset. For each bounded desired
  test size, closure under the full profile-count recursion in that lemma supplies a placement in
  an enlargement of this E-order realizing all prescriptions through that size."; aec.tex 2593 "For
  a padded order that need not be well-ordered, it suffices instead to have locally possible
  coherent prescriptions on every bounded subset and closure under the profile-count growth used in
  the proof."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_pad` (levels closed
  under the profile-count recursion `infra_12_2_pad_levels`, local possibility read as natural
  diagrams over the target's E-order `infra_12_2_pad_local`, Lemma 6.4's padded clause over the
  boundary parameter set `infra_12_2_pad_compact`, the placed comparison from natural diagrams
  `infra_12_2_pad_match`, and the assembly); no hypothesis beyond `infra_12_2_fw_pad`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_pad_levels (K : AbstractElementaryClass.{u}) (SD : StableDiagram K) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T, ls K < μ ∧ aleph0 < μ ∧
      (∀ σ, σ < μ → SD.t σ < μ) ∧
      ∀ σ κ, aleph0 ≤ σ → σ < μ → κ < μ →
        infra69PadRecursionClosed σ (max (ls K) aleph0) κ μ := by
  classical
  let bb : Cardinal.{u} := max (ls K) aleph0
  let rr : Cardinal.{u} → Cardinal.{u} := fun c =>
    ⨆ p : Set.Iic c × Set.Iic c, infra69PadRecursion p.1.val bb p.2.val (Order.succ p.1.val).ord
  have hrr : ∀ {c σ κ : Cardinal.{u}}, σ ≤ c → κ ≤ c →
      infra69PadRecursion σ bb κ (Order.succ σ).ord ≤ rr c := fun {c σ κ} hσ hκ =>
    le_ciSup (f := fun p : Set.Iic c × Set.Iic c =>
      infra69PadRecursion p.1.val bb p.2.val (Order.succ p.1.val).ord) bddAbove_of_small (⟨σ, hσ⟩,
        ⟨κ, hκ⟩)
  refine ⟨{μ | ls K < μ ∧ aleph0 < μ ∧ (∀ σ, σ < μ → SD.t σ < μ) ∧
      ∀ σ κ, aleph0 ≤ σ → σ < μ → κ < μ → infra69PadRecursionClosed σ bb κ μ},
    ⟨Set.subset_univ _, fun κ => ?_, ⟨fun f hf hmono => ?_⟩⟩, fun μ hμ => hμ⟩
  · let g : ℕ → Cardinal.{u} := fun k =>
      Nat.rec (Order.succ (max κ bb)) (fun _ c => Order.succ (max (max c (SD.t c)) (rr c))) k
    have hg : ∀ k, g (k + 1) = Order.succ (max (max (g k) (SD.t (g k))) (rr (g k))) := fun k => rfl
    have hgmono : Monotone g := monotone_nat_of_le_succ fun k => by
      rw [hg]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
    have hle : ∀ k, g k ≤ ⨆ k, g k := fun k => le_ciSup (f := g) bddAbove_of_small k
    have hex : ∀ c, c < ⨆ k, g k → ∃ k, c < g k := fun c hc => (lt_ciSup_iff bddAbove_of_small).1 hc
    have h0 : bb < ⨆ k, g k := ((le_max_right κ bb).trans_lt (Order.lt_succ _)).trans_le (hle 0)
    refine ⟨⨆ k, g k, ((le_max_left κ bb).trans (Order.le_succ _)).trans (hle 0), ?_⟩
    refine ⟨(le_max_left _ _).trans_lt h0, (le_max_right _ _).trans_lt h0, fun c hc => ?_,
      fun σ κ' hσ hσμ hκμ => ?_⟩
    · obtain ⟨k, hk⟩ := hex c hc
      calc SD.t c ≤ SD.t (g k) := SD.mono _ _ hk.le
        _ < g (k + 1) := by
          rw [hg]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)
        _ ≤ _ := hle (k + 1)
    · obtain ⟨k1, hk1⟩ := hex σ hσμ
      obtain ⟨k2, hk2⟩ := hex κ' hκμ
      have h1 : σ ≤ g (max k1 k2) := hk1.le.trans (hgmono (le_max_left _ _))
      have h2 : κ' ≤ g (max k1 k2) := hk2.le.trans (hgmono (le_max_right _ _))
      change infra69PadRecursion σ bb κ' (Order.succ σ).ord < _
      calc infra69PadRecursion σ bb κ' (Order.succ σ).ord ≤ rr (g (max k1 k2)) := hrr h1 h2
        _ < g (max k1 k2 + 1) := by rw [hg]; exact (le_max_right _ _).trans_lt (Order.lt_succ _)
        _ ≤ _ := hle (max k1 k2 + 1)
  · have hle : ∀ k, f k ≤ sSup (Set.range f) := fun k =>
      le_csSup bddAbove_of_small (Set.mem_range_self k)
    have hex : ∀ c, c < sSup (Set.range f) → ∃ k, c < f k := fun c hc => by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hc
      exact ⟨k, hk⟩
    refine ⟨(hf 0).1.trans_le (hle 0), (hf 0).2.1.trans_le (hle 0), fun c hc => ?_,
      fun σ κ' hσ hσμ hκμ => ?_⟩
    · obtain ⟨k, hk⟩ := hex c hc
      exact ((hf k).2.2.1 c hk).trans_le (hle k)
    · obtain ⟨k1, hk1⟩ := hex σ hσμ
      obtain ⟨k2, hk2⟩ := hex κ' hκμ
      have hm : Monotone f := hmono.monotone
      exact ((hf (max k1 k2)).2.2.2 σ κ' hσ (hk1.trans_le (hm (le_max_left _ _)))
        (hk2.trans_le (hm (le_max_right _ _)))).trans_le (hle _)

end
end AEC
