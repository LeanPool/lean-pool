/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Arcs

/-! # Charging failures of cluster transport to useful points -/

@[expose] public section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Clusters.Frame
noncomputable section

/-- Summation over all choices of prime label commutes with the bound for
the cardinality of a finite union. -/
theorem sum_biUnion_card {ι κ γ : Type*} [DecidableEq γ]
    (I : Finset ι) (J : Finset κ) (f : ι → κ → Finset γ) :
    ∑ i ∈ I, ((J.biUnion (f i)).card : ℝ) ≤ ∑ j ∈ J, ∑ i ∈ I, ((f i j).card : ℝ) := by
  rw [sum_comm (s := J)]
  exact sum_le_sum fun i _ => by exact_mod_cast card_biUnion_le

variable {α : Type*} [DecidableEq α] [Fintype α] {E : Edges α} {P : Finset ℕ}
  {ξ : ℝ} {r p q : ℕ} {x y : α} {S : Finset (Pt α)}

/-- Arcs failing the usefulness test in a fixed cluster at a fixed label pair. -/
def underused (E : Edges α) (S : Finset (Pt α)) (ξ : ℝ) (r : ℕ) (pq : ℕ × ℕ) :=
  if ((useful E pq.1 pq.2 S).card : ℝ) < ξ * S.card then
    (arcs E).filter (fun e => e.2.2 = pq ∧ (e.1, r) ∈ S)
  else ∅

@[simp] theorem mem_underused {u v : ℕ} :
    (x, y, p, q) ∈ underused E S ξ r (u, v) ↔
      ((useful E u v S).card : ℝ) < ξ * S.card ∧ (p, q) ∈ E x y ∧
      (p, q) = (u, v) ∧ (x, r) ∈ S := by
  unfold underused
  split <;> simp_all

/-- The arcs counted here are injectively determined by the useful source
point after fixing the two labels. -/
theorem underused_count (he : Labelling E P) (hξ : 0 ≤ ξ) (S : Finset (Pt α))
    (pq : ℕ × ℕ) :
    ∑ r ∈ P, ((underused E S ξ r pq).card : ℝ) ≤ ξ * S.card := by
  obtain ⟨p, q⟩ := pq
  by_cases h : ((useful E p q S).card : ℝ) < ξ * S.card
  · have hle (r) : (underused E S ξ r (p, q)).card ≤
        ((useful E p q S).filter fun a => a.2 = r).card := by
      apply card_le_card_of_injOn (fun e => (e.1, r))
      · rintro ⟨x, y, u, v⟩ ha
        obtain ⟨_, hp, heq, hx⟩ := mem_underused.mp ha
        rw [heq] at hp
        exact mem_filter.mpr ⟨mem_useful.mpr ⟨hx, y, hp⟩, rfl⟩
      rintro ⟨x, y, u, v⟩ ha ⟨x', y', u', v'⟩ hb heq
      have hxx : x = x' := (Prod.mk.inj heq).1
      subst x'
      obtain ⟨_, ha', heqa, _⟩ := mem_underused.mp ha
      obtain ⟨_, hb', heqb, _⟩ := mem_underused.mp hb
      rw [heqa] at ha' ⊢
      rw [heqb] at hb' ⊢
      rw [he.target ha' hb']
    have hsum := sum_le_sum (s := P) (fun r _ => hle r)
    rw [sum_card_fiberwise_eq_card_filter _ _ Prod.snd] at hsum
    exact (show ∑ r ∈ P, ((underused E S ξ r (p, q)).card : ℝ) ≤
      (useful E p q S).card by exact_mod_cast hsum.trans (card_filter_le _ _)).trans h.le
  · simp [underused, h, mul_nonneg hξ]

/-- Union of the failure sets over the test family and all prime pairs. -/
def failed (E : Edges α) (P : Finset ℕ) (K : Finset (Finset (Pt α))) (ξ : ℝ) (r : ℕ) :=
  K.biUnion fun S => (P ×ˢ P).biUnion (underused E S ξ r)

theorem useful_of_not_failed {K : Finset (Finset (Pt α))} (he : Labelling E P)
    (hpq : (p, q) ∈ E x y) (h : (x, y, p, q) ∉ failed E P K ξ r)
    (S : Finset (Pt α)) (hS : S ∈ K) (hx : (x, r) ∈ S) :
    ξ * S.card ≤ ((useful E p q S).card : ℝ) := by
  by_contra! hlt
  exact h (mem_biUnion.mpr ⟨S, hS, mem_biUnion.mpr ⟨(p, q), mem_product.mpr (he.labels hpq),
    mem_underused.mpr ⟨hlt, hpq, rfl, hx⟩⟩⟩)

theorem failed_count (he : Labelling E P) (hξ : 0 ≤ ξ)
    (K : Finset (Finset (Pt α)))
    (hk : (∑ S ∈ K, S.card) ≤ 3 * Fintype.card α * P.card) :
    ∑ r ∈ P, ((failed E P K ξ r).card : ℝ) ≤ 3 * ξ * Fintype.card α * (P.card : ℝ) ^ 3 := by
  unfold failed
  apply (sum_biUnion_card P K _).trans
  calc
    _ ≤ ∑ S ∈ K, ∑ _ ∈ P ×ˢ P, ξ * S.card := by
      refine sum_le_sum fun S _ => (sum_biUnion_card P (P ×ˢ P) (underused E S ξ)).trans ?_
      exact sum_le_sum fun pq _ => underused_count he hξ S pq
    _ = ((P.card : ℝ) ^ 2 * ξ) * (↑(∑ S ∈ K, S.card) : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, Nat.cast_sum, ← mul_sum]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity)).trans
      push_cast
      exact le_of_eq (by ring)

end
end Chowla.Lift
