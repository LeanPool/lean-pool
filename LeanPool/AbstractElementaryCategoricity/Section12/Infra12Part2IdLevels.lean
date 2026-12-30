/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagram

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:231-234
- step: (i1) levels: an eligible class of levels above a given cardinal, closed under the diagram
  threshold and under a given cardinal bound in two arguments (the testing bound of Lemma 12.5).
- excerpt: aec.tex 4728 "There is a monotone cardinal bound g_A(σ, τ), depending also on E and J_0,
  with the following property whenever |J| = µ and µ is a sufficiently closed level above the input
  cardinals, |J_0|, and this bound."; 4770 "Use its testing bound for this layout in the following
  placement and realization arguments."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed
  under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally
  tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms
  `infra_12_2_id_query_out`, designated-part terms as boundary occurrences
  `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`,
  transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the
  two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s
  own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_id_levels (K : AbstractElementaryClass.{u}) (SD : StableDiagram K)
    (g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}) (c : Cardinal.{u}) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T, c < μ ∧
      (∀ σ, σ < μ → SD.t σ < μ) ∧ ∀ σ τ, σ < μ → τ < μ → g σ τ < μ := by
  classical
  let rr : Cardinal.{u} → Cardinal.{u} := fun c' => ⨆ p : Set.Iic c' × Set.Iic c', g p.1.val p.2.val
  have hrr : ∀ {c' σ τ : Cardinal.{u}}, σ ≤ c' → τ ≤ c' → g σ τ ≤ rr c' := fun {c' σ τ} hσ hτ =>
    le_ciSup (f := fun p : Set.Iic c' × Set.Iic c' => g p.1.val p.2.val) bddAbove_of_small
      (⟨σ, hσ⟩, ⟨τ, hτ⟩)
  refine ⟨{μ | c < μ ∧ (∀ σ, σ < μ → SD.t σ < μ) ∧ ∀ σ τ, σ < μ → τ < μ → g σ τ < μ},
    ⟨Set.subset_univ _, fun κ => ?_, ⟨fun f hf hmono => ?_⟩⟩, fun μ hμ => hμ⟩
  · let G : ℕ → Cardinal.{u} := fun k =>
      Nat.rec (Order.succ (max κ c)) (fun _ x => Order.succ (max (max x (SD.t x)) (rr x))) k
    have hG : ∀ k, G (k + 1) = Order.succ (max (max (G k) (SD.t (G k))) (rr (G k))) :=
      fun k => rfl
    have hGmono : Monotone G := monotone_nat_of_le_succ fun k => by
      rw [hG]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
    have hle : ∀ k, G k ≤ ⨆ k, G k := fun k => le_ciSup (f := G) bddAbove_of_small k
    have hex : ∀ x, x < ⨆ k, G k → ∃ k, x < G k := fun x hx =>
      (lt_ciSup_iff bddAbove_of_small).1 hx
    refine ⟨⨆ k, G k, ((le_max_left κ c).trans (Order.le_succ _)).trans (hle 0),
      ((le_max_right κ c).trans_lt (Order.lt_succ _)).trans_le (hle 0), fun x hx => ?_,
      fun σ τ hσμ hτμ => ?_⟩
    · obtain ⟨k, hk⟩ := hex x hx
      calc SD.t x ≤ SD.t (G k) := SD.mono _ _ hk.le
        _ < G (k + 1) := by
          rw [hG]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)
        _ ≤ _ := hle (k + 1)
    · obtain ⟨k1, hk1⟩ := hex σ hσμ
      obtain ⟨k2, hk2⟩ := hex τ hτμ
      have h1 : σ ≤ G (max k1 k2) := hk1.le.trans (hGmono (le_max_left _ _))
      have h2 : τ ≤ G (max k1 k2) := hk2.le.trans (hGmono (le_max_right _ _))
      calc g σ τ ≤ rr (G (max k1 k2)) := hrr h1 h2
        _ < G (max k1 k2 + 1) := by
          rw [hG]; exact (le_max_right _ _).trans_lt (Order.lt_succ _)
        _ ≤ _ := hle (max k1 k2 + 1)
  · have hle : ∀ k, f k ≤ sSup (Set.range f) := fun k =>
      le_csSup bddAbove_of_small (Set.mem_range_self k)
    have hex : ∀ x, x < sSup (Set.range f) → ∃ k, x < f k := fun x hx => by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hx
      exact ⟨k, hk⟩
    refine ⟨(hf 0).1.trans_le (hle 0), fun x hx => ?_, fun σ τ hσμ hτμ => ?_⟩
    · obtain ⟨k, hk⟩ := hex x hx
      exact ((hf k).2.1 x hk).trans_le (hle k)
    · obtain ⟨k1, hk1⟩ := hex σ hσμ
      obtain ⟨k2, hk2⟩ := hex τ hτμ
      have hm : Monotone f := hmono.monotone
      exact ((hf (max k1 k2)).2.2 σ τ (hk1.trans_le (hm (le_max_left _ _)))
        (hk2.trans_le (hm (le_max_right _ _)))).trans_le (hle _)

end
end AEC
