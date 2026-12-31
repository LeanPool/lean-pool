/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section6.Results

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:372-379
- step: support closure (Lemma 6.14) in J*: a bounded S ⊆ J \ V containing the old supports such
  that any ≤ χ positions of J \ V move into S over ≤ χ positions of S and over T*, with their side
  of V.
- excerpt: aec.tex 4756 "By Lemma 6.14, there is a bounded S ⊆ J \ V containing the supports of the
  fixed old entries and the point such that the following holds. Given a list Q of at most χ
  positions in J \ V and at most χ positions R in S, one can move Q to a list in S, preserving all
  order comparisons and equalities relative to R and T*, as well as its side of V."; 4758 "the
  witnesses can be chosen through χ⁺ stages inside a set of size at most 2^λ".
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis
  beyond the lemma's own data. The side of V is passed to Lemma 6.14 as a colour on J* (below V, in
  V, above V, outside J), which plays the role of the paper's convex hull of V in J*.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_6_ab_close {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
    (incl : J ↪o Jstar) {V : Set J} (_hV : V.OrdConnected) (χ lam : Cardinal.{u})
    (hχ : aleph0 ≤ χ) (hlam : χ ≤ lam) {τ : Type u} (Tstar : τ → Jstar) (hτ : #τ ≤ lam)
    (S0 : Set J) (hS0 : #S0 ≤ lam) (hS0V : ∀ x ∈ S0, x ∉ V) :
    ∃ S : Set J, S0 ⊆ S ∧ (∀ x ∈ S, x ∉ V) ∧ #S ≤ (2 : Cardinal.{u}) ^ lam ∧
      ∀ {ι : Type u} (_hι : #ι ≤ χ) (p : ι → J), (∀ i, p i ∈ S) →
        ∀ {ρ : Type u} (_hρ : #ρ ≤ χ) (q : ρ → J), (∀ i, q i ∉ V) →
          ∃ q' : ρ → J, (∀ i, q' i ∈ S) ∧
            SameOrderDiagram (Sum.elim (Sum.elim (fun i => incl (p i)) Tstar) (fun i => incl (q i)))
              (Sum.elim (Sum.elim (fun i => incl (p i)) Tstar) (fun i => incl (q' i))) ∧
            ∀ i, ((∀ w ∈ V, q i < w) ↔ (∀ w ∈ V, q' i < w)) := by
  classical
  let c : Jstar → ℕ := fun y =>
    if ∃ x ∈ V, incl x = y then 1 else
    if ∃ x, x ∉ V ∧ (∀ w ∈ V, x < w) ∧ incl x = y then 0 else
    if ∃ x, incl x = y then 2 else 3
  have hcV : ∀ x ∈ V, c (incl x) = 1 := fun x hx => by
    simp only [c]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨x, hx, rfl⟩)]
  have hc0 : ∀ x, x ∉ V → (∀ w ∈ V, x < w) → c (incl x) = 0 := fun x hx hw => by
    have h1 : ¬ ∃ x' ∈ V, incl x' = incl x := fun ⟨x', hx', he⟩ => hx (incl.injective he ▸ hx')
    simp only [c]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true ⟨x, hx,
      hw, rfl⟩)]
  have hc2 : ∀ x, x ∉ V → ¬ (∀ w ∈ V, x < w) → c (incl x) = 2 := fun x hx hw => by
    have h1 : ¬ ∃ x' ∈ V, incl x' = incl x := fun ⟨x', hx', he⟩ => hx (incl.injective he ▸ hx')
    have h2 : ¬ ∃ x', x' ∉ V ∧ (∀ w ∈ V, x' < w) ∧ incl x' = incl x :=
      fun ⟨x', _, hw', he⟩ => hw (incl.injective he ▸ hw')
    simp only [c]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨x, rfl⟩)]
  have hc3 : ∀ y, y ∉ Set.range incl → c y = 3 := fun y hy => by
    have h1 : ¬ ∃ x' ∈ V, incl x' = y := fun ⟨x', _, he⟩ => hy ⟨x', he⟩
    have h2 : ¬ ∃ x', x' ∉ V ∧ (∀ w ∈ V, x' < w) ∧ incl x' = y := fun ⟨x', _, _, he⟩ => hy ⟨x', he⟩
    have h3 : ¬ ∃ x', incl x' = y := fun ⟨x', he⟩ => hy ⟨x', he⟩
    simp only [c]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
      ite_eq_right_of_eq_false _ _ (eq_false h3)]
  have hcout : ∀ x, x ∉ V → c (incl x) = 0 ∨ c (incl x) = 2 := fun x hx => by
    by_cases hw : ∀ w ∈ V, x < w
    · exact Or.inl (hc0 x hx hw)
    · exact Or.inr (hc2 x hx hw)
  have hS0' : #↥(incl '' S0) ≤ lam := Cardinal.mk_image_le.trans hS0
  obtain ⟨Sst, hS0sub, hTsub, hSc, hmove⟩ := lemma_6_14 c χ lam hχ hlam Tstar hτ (incl '' S0) hS0'
  refine ⟨{x | incl x ∈ Sst ∧ x ∉ V}, fun x hx => ⟨hS0sub ⟨x, hx, rfl⟩, hS0V x hx⟩,
    fun x hx => hx.2, ?_, ?_⟩
  · refine le_trans ?_ hSc
    refine Cardinal.mk_le_of_injective (f := fun x : {x | incl x ∈ Sst ∧ x ∉ V} =>
      (⟨incl x.val, x.property.1⟩ : Sst)) ?_
    intro a b hab
    exact Subtype.ext (incl.injective (congrArg Subtype.val hab))
  · intro ι hι p hp ρ hρ q hq
    obtain ⟨q'', hq''S, hsame, hcolq⟩ := hmove hι (fun i => incl (p i)) (fun i => (hp i).1) hρ
      (fun i => incl (q i))
    have hrange : ∀ i, q'' i ∈ Set.range incl := fun i => by
      by_contra h
      have h1 := hcolq i
      rw [hc3 _ h] at h1
      rcases hcout _ (hq i) with h2 | h2 <;> omega
    choose x hx using hrange
    have hcx : ∀ i, c (incl (q i)) = c (incl (x i)) := fun i => by rw [hx i]; exact hcolq i
    have hxV : ∀ i, x i ∉ V := fun i hxi => by
      have h1 := hcx i
      rw [hcV _ hxi] at h1
      rcases hcout _ (hq i) with h2 | h2 <;> omega
    refine ⟨x, fun i => ⟨(hx i).symm ▸ hq''S i, hxV i⟩, ?_, fun i => ?_⟩
    · have : (fun i => incl (x i)) = q'' := funext hx
      rw [this]
      exact hsame
    · have h1 := hcx i
      constructor
      · intro h
        by_contra h'
        rw [hc0 _ (hq i) h, hc2 _ (hxV i) h'] at h1
        omega
      · intro h
        by_contra h'
        rw [hc2 _ (hq i) h', hc0 _ (hxV i) h] at h1
        omega

end
end AEC
