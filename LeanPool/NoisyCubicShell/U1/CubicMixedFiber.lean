/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicAnchoredBank

/-! # Cubic Mixed Fiber -/

@[expose] public section
namespace U1.Chi.Descent
open Finset
noncomputable section

/-- Upper cardinality for one fixed mixed-parity fiber; polynomial in the
shorter-order catalog bound at fixed cardinality k. -/
def mixedCost (k B : ℕ) :=
  (k * (2 ^ k * k ^ 2) * B + 1) ^ k

/-- An all-site rooted high displacement is controlled by the finite row-edge
bank. This charges shorter-order catalogs only, and is uniform in the actual
coefficients, the assigned pair of anchored endpoints and the low pattern. -/
theorem mixed_fiber_cover {I : Type} [Fintype I] (a b : I) (c : I → RF) (l : I → Site)
    (n B : ℕ) (hsmall : ∀ m < Fintype.card I, orderCover m (n + 1) B) (hca : c a = 1)
    (mixed : ∃ i, c i * siteM (l i) ∉ Sq) :
    ∃ D : Finset Site,
      D.card ≤ mixedCost (Fintype.card I) B ∧
        ∀ p, anchoredSolution c a (n + 1) p → (∀ i, siteResidue 1 (p i) = l i) → p b ∈ D :=
  by
  classical
  by_cases hla : l a = 0
  · obtain ⟨i, hmix⟩ := mixed
    have haz : c a * siteM (l a) = 1 := by simp [hca, hla, siteM]
    obtain ⟨k, hk, row, cover⟩ := weighted_mixed_descent c l haz hmix
    obtain ⟨E, cardE, bank⟩ := row_edge_bank row n B hsmall
    let W := walkMenu E (Fintype.card I)
    let lift := fun x : Site => (2 : ℕ) • x + l b
    refine ⟨W.image lift, ?_, ?_⟩
    · have bound :
        E.card ≤ Fintype.card I * (2 ^ (Fintype.card I) * (Fintype.card I) ^ 2) * B := by
        simpa only [Fintype.card_fin] using
          cardE.trans
            (Nat.mul_le_mul_right B
              (Nat.mul_le_mul_right _
                (show Fintype.card (Fin k) ≤ Fintype.card I by simpa using hk)))
      exact
        card_image_le.trans
          ((walkMenu_card E _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right bound 1) _))
    · intro p sol bits
      let q := fun i => siteQuotient 1 (p i)
      have hq : ∀ i, inBox n (q i) := fun i => halve_box (sol.2.1 i)
      have cut (t : Finset I) (ht : t ⊂ univ) (hnt : t.Nonempty) :
        ∃ i ∈ t, ∃ j ∉ t, q j - q i ∈ E :=
        by
        obtain ⟨j, u, hu, hm, ⟨x, hx, hxt⟩, y, hy, hyt⟩ := cover p bits sol.2.2 t ht hnt
        have hxy : x ≠ y := fun eq => hyt (eq ▸ hxt)
        have size := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
        exact ⟨x, hxt, y, hyt, bank j u x y q hq hu size hx hy hm⟩
      have got := offsets_of_cuts q a E cut b
      have qa : q a = 0 := by simp [q, sol.1, siteQuotient]
      rw [qa, sub_zero] at got
      exact mem_image.mpr ⟨q b, got, (bits b ▸ site_halve_reconstruct (p b)).symm⟩
  · refine ⟨∅, by simp, ?_⟩
    intro p sol bits
    exact (hla ((bits a).symm.trans (by rw [sol.1]; rfl))).elim

end
end U1.Chi.Descent
