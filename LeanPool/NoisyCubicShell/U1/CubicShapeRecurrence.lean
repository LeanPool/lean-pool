/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicMixedFiber

/-! # Cubic Shape Recurrence -/

@[expose] public section
namespace U1.Chi.Descent
open Finset
noncomputable section

/-- All square-compatible solutions have one low pattern and one next coefficient
family. Bounding this branch costs the previous *same-order* cover just once,
not once per parity pattern or endpoint. -/
theorem square_fiber_cover {I : Type} [Fintype I] (a b : I) (c : I → RF) (n A : ℕ)
    (prev : orderCover (Fintype.card I) n A) (hca : c a = 1) (hc : ∀ i, c i ≠ 0) :
    ∃ D : Finset Site,
      D.card ≤ A ∧ ∀ p, anchoredSolution c a (n + 1) p → squareCompatible c p → p b ∈ D :=
  by
  classical
  by_cases some : ∃ p, anchoredSolution c a (n + 1) p ∧ squareCompatible c p
  · obtain ⟨p₀, sol₀, ok₀⟩ := some
    let c' := squareNext c p₀ ok₀
    have one : c' a = 1 := by
      apply squareIso.injective
      change squareIso (squareIso.symm _) = _
      rw [RingEquiv.apply_symm_apply, map_one]
      apply Subtype.ext
      change c a * lo (p₀ a) = 1
      simp [lo, sol₀.1, siteResidue, siteM, hca]
    obtain ⟨P, hP, cov⟩ := prev I rfl a b c' one (squareNext_nonzero hc ok₀)
    let lift := fun x : Site => (2 : ℕ) • x + siteResidue 1 (p₀ b)
    refine ⟨P.image lift, card_image_le.trans hP, ?_⟩
    intro p sol hp
    have eq := squareNext_unique hc hp ok₀
    have H := (squareCompatible_minimal hp univ).mp sol.2.2
    rw [eq] at H
    have qin :=
      cov (fun i => siteQuotient 1 (p i))
        ⟨by simp [sol.1, siteQuotient], fun i => halve_box (sol.2.1 i), H⟩
    have eb := congrFun (squareCompatible_unique hc hp ok₀) b
    exact mem_image.mpr ⟨_, qin, (eb ▸ site_halve_reconstruct (p b)).symm⟩
  · exact ⟨∅, by simp, fun p sol ok => (some ⟨p, sol, ok⟩).elim⟩

/-- All parity vectors of an integer site; there are exactly eight. -/
def lowCube : Finset Site :=
  ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)

theorem lowCube_card : lowCube.card = 8 := by decide

theorem siteResidue_one_mem (x : Site) : siteResidue 1 x ∈ lowCube :=
  by
  simp only [lowCube, siteResidue, resolution, pow_one, Nat.cast_ofNat, mem_product,
    mem_insert, mem_singleton]
  exact ⟨by omega, by omega, by omega⟩

/-- Uniform shape-count recurrence on the exact weighted native cubic monomials.
The leading coefficient on the same-order, one-scale-smaller term is exactly one. -/
theorem orderCover_step (k n A B : ℕ) (prev : orderCover k n A)
    (hsmall : ∀ m < k, orderCover m (n + 1) B) :
    orderCover k (n + 1) (A + 8 ^ k * mixedCost k B) := by
  classical
  intro I _ hI a b c hca hc
  subst k
  obtain ⟨D, hD, one⟩ := square_fiber_cover a b c n A prev hca hc
  let P := Fintype.piFinset (fun _ : I => lowCube)
  have get (l : I → Site) :
    ∃ E : Finset Site,
      E.card ≤ mixedCost (Fintype.card I) B ∧
        ∀ p,
          anchoredSolution c a (n + 1) p →
            (∀ i, siteResidue 1 (p i) = l i) → (∃ i, c i * siteM (l i) ∉ Sq) → p b ∈ E :=
    by
    by_cases h : ∃ i, c i * siteM (l i) ∉ Sq
    · obtain ⟨E, hE, see⟩ := mixed_fiber_cover a b c l n B hsmall hca h
      exact ⟨E, hE, fun p hs hp _ => see p hs hp⟩
    · exact ⟨∅, by simp, fun _ _ _ hh => (h hh).elim⟩
  choose E hE catalog using get
  refine ⟨D ∪ P.biUnion E, ?_, ?_⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add hD (card_biUnion_le.trans ?_))
    calc
      _ ≤ ∑ _l ∈ P, mixedCost (Fintype.card I) B := sum_le_sum (fun l _ => hE l)
      _ = _ := by simp [P, Fintype.card_piFinset, lowCube_card]
  · intro p sol
    by_cases ok : squareCompatible c p
    · exact mem_union_left _ (one p sol ok)
    · have hmix : ∃ i, c i * lo (p i) ∉ Sq := by
        simpa only [squareCompatible, not_forall] using ok
      refine mem_union_right _ (mem_biUnion.mpr ⟨fun i => siteResidue 1 (p i), ?_, ?_⟩)
      · exact Fintype.mem_piFinset.mpr (fun i => siteResidue_one_mem _)
      · exact catalog _ p sol (fun i => rfl) hmix

end
end U1.Chi.Descent
