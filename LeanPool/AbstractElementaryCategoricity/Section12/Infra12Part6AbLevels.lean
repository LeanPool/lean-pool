/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.LayoutTestingBound

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:344-345
- step: the sufficiently closed levels: an eligible class of μ above ls K, categorical, closed
  under the diagram threshold t, under 2^λ (strong limit), and under the testing bound g.
- excerpt: aec.tex 4752 "a pointed K-presentation of cardinality µ at a sufficiently closed uniform
  level"; 4758 "Strong-limit closure keeps the resulting set S below µ"; 4760 "Saturation for
  bounded K-diagrams in E(S ∪ V)"; 519 "fix one AEC K categorical in unboundedly many cardinals".
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis
  beyond the lemma's own data; CategoricalUnbounded K is the paper's standing hypothesis (aec.tex
  519).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_6_ab_levels (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : StableDiagram K) (g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ls K < μ ∧ aleph0 < μ ∧ Categorical K μ ∧ (∀ σ, σ < μ → D.t σ < μ) ∧
      (∀ l, l < μ → (2 : Cardinal.{u}) ^ l < μ) ∧ (∀ σ τ, σ < μ → τ < μ → g σ τ < μ) := by
  classical
  have : ArbitrarilyLarge K := arbitrarilyLarge_of_categoricalUnbounded K
  let bb : Cardinal.{u} := max (ls K) aleph0
  let G : Cardinal.{u} → Cardinal.{u} := fun c => ⨆ p : Set.Iic c × Set.Iic c, g p.1.val p.2.val
  have hG : ∀ {c σ τ : Cardinal.{u}}, σ ≤ c → τ ≤ c → g σ τ ≤ G c := fun {c σ τ} hσ hτ =>
    le_ciSup (f := fun p : Set.Iic c × Set.Iic c => g p.1.val p.2.val) bddAbove_of_small (⟨σ, hσ⟩,
      ⟨τ, hτ⟩)
  let P : Cardinal.{u} → Prop := fun μ => ls K < μ ∧ aleph0 < μ ∧ (∀ σ, σ < μ → D.t σ < μ) ∧
      (∀ l, l < μ → (2 : Cardinal.{u}) ^ l < μ) ∧ (∀ σ τ, σ < μ → τ < μ → g σ τ < μ)
  have h0 : EligibleSubclass Set.univ {μ | P μ} := by
    refine ⟨Set.subset_univ _, fun κ => ?_, ⟨fun f hf hmono => ?_⟩⟩
    · let s : ℕ → Cardinal.{u} := fun k =>
        Nat.rec (Order.succ (max κ bb))
          (fun _ c => Order.succ (max (max c (D.t c)) (max (2 ^ c) (G c)))) k
      have hs : ∀ k, s (k + 1) =
          Order.succ (max (max (s k) (D.t (s k))) (max (2 ^ (s k)) (G (s k)))) := fun k => rfl
      have hsmono : Monotone s := monotone_nat_of_le_succ fun k => by
        rw [hs]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
      have hle : ∀ k, s k ≤ ⨆ k, s k := fun k => le_ciSup (f := s) bddAbove_of_small k
      have hex : ∀ c, c < ⨆ k, s k → ∃ k, c < s k := fun c hc =>
        (lt_ciSup_iff bddAbove_of_small).1 hc
      have h0' : bb < ⨆ k, s k :=
        ((le_max_right κ bb).trans_lt (Order.lt_succ _)).trans_le (hle 0)
      refine ⟨⨆ k, s k, ((le_max_left κ bb).trans (Order.le_succ _)).trans (hle 0), ?_⟩
      refine ⟨(le_max_left _ _).trans_lt h0', (le_max_right _ _).trans_lt h0', fun c hc => ?_,
        fun c hc => ?_, fun σ τ hσ hτ => ?_⟩
      · obtain ⟨k, hk⟩ := hex c hc
        calc D.t c ≤ D.t (s k) := D.mono _ _ hk.le
          _ < s (k + 1) := by
            rw [hs]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)
          _ ≤ _ := hle (k + 1)
      · obtain ⟨k, hk⟩ := hex c hc
        calc (2 : Cardinal.{u}) ^ c ≤ 2 ^ (s k) := Cardinal.power_le_power_left two_ne_zero hk.le
          _ < s (k + 1) := by
            rw [hs]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
          _ ≤ _ := hle (k + 1)
      · obtain ⟨k1, hk1⟩ := hex σ hσ
        obtain ⟨k2, hk2⟩ := hex τ hτ
        have h1 : σ ≤ s (max k1 k2) := hk1.le.trans (hsmono (le_max_left _ _))
        have h2 : τ ≤ s (max k1 k2) := hk2.le.trans (hsmono (le_max_right _ _))
        calc g σ τ ≤ G (s (max k1 k2)) := hG h1 h2
          _ < s (max k1 k2 + 1) := by
            rw [hs]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
          _ ≤ _ := hle (max k1 k2 + 1)
    · have hle : ∀ k, f k ≤ sSup (Set.range f) := fun k =>
        le_csSup bddAbove_of_small (Set.mem_range_self k)
      have hex : ∀ c, c < sSup (Set.range f) → ∃ k, c < f k := fun c hc => by
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hc
        exact ⟨k, hk⟩
      have hm : Monotone f := hmono.monotone
      have hf' : ∀ k, P (f k) := hf
      refine ⟨(hf' 0).1.trans_le (hle 0), (hf' 0).2.1.trans_le (hle 0), fun c hc => ?_,
        fun c hc => ?_, fun σ τ hσ hτ => ?_⟩
      · obtain ⟨k, hk⟩ := hex c hc
        exact ((hf' k).2.2.1 c hk).trans_le (hle k)
      · obtain ⟨k, hk⟩ := hex c hc
        exact ((hf' k).2.2.2.1 c hk).trans_le (hle k)
      · obtain ⟨k1, hk1⟩ := hex σ hσ
        obtain ⟨k2, hk2⟩ := hex τ hτ
        exact ((hf' (max k1 k2)).2.2.2.2 σ τ (hk1.trans_le (hm (le_max_left _ _)))
          (hk2.trans_le (hm (le_max_right _ _)))).trans_le (hle _)
  refine ⟨_, h0.countableCofinality, fun μ hμ => ?_⟩
  obtain ⟨⟨hls, hal, ht, h2, hg⟩, hcof⟩ := hμ
  exact ⟨hls, hal, (prop43_hull_back_and_forth K D μ hls hcof fun σ _ hσ => ht σ hσ).1, ht, h2, hg⟩

end
end AEC
