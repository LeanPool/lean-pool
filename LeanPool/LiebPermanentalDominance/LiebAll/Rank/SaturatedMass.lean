/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedAverage
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedAverage
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddMass
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # Averaging the height-drop comparison on a saturated row -/
open Equiv MonoidAlgebra Finset Matrix MeasureTheory
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

variable {s n : ℕ}

public theorem removeDiag_width {γ : YoungDiagram} {q : ℕ}
    (hw : γ.rowLen 0 = q) (hw' : γ.rowLen 1 = q) {S : Finset (ℕ × ℕ)}
    (hs : IsLegalRemoval γ S) : (removeDiag γ S).rowLen 0 = q := by
  obtain ⟨h1,h2⟩ := (isHorizStripOver_iff_rowLen _ _).mp (isHorizStripOver_removeDiag hs)
  exact le_antisymm ((h1 0).trans hw.le) (hw'.ge.trans (h2 0))

private theorem projected_scalar (γ : Nat.Partition s)
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2)
    (hw' : (YoungDiagram.ofPartition γ).rowLen 1 = n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hwS : IsSymT w)
    (μ : Nat.Partition (s * (n + 1))) (ν : Nat.Partition (s * (n + 1) + (n + 2)))
    (hne : eigenW (dualTN a) w μ ν ≠ 0)
    (C : ℝ) (W : Finset (ℕ × ℕ) → ℚ)
    (hW : ∀ S, IsLegalRemoval (YoungDiagram.ofPartition γ) S →
      minFraction (dualStripDiag (YoungDiagram.ofPartition γ) s (n + 2) S) (n + 1) = C * W S) :
    projectedScalar ν (n + 1) (s - (n + 2)) = (C : ℂ) *
      (W (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n + 2)
        (YoungDiagram.ofPartition ν)) : ℂ) := by
  have hhor : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) := by
    by_contra h; exact hne (eigenW_eq_zero_of_not_horiz _ w hwS h)
  have hν : (YoungDiagram.ofPartition ν).colLen 0 ≤ n + 2 := by
    by_contra h; exact hne (eigenW_eq_zero_of_lt_colLen _ w (by omega))
  have hμ : YoungDiagram.ofPartition μ = compDiag (YoungDiagram.ofPartition γ) s (n + 2) := by
    by_contra he
    apply hne
    apply eigenW_eq_zero_of_proj
    rw [← ha]
    exact centralProj_mulVec_dualTN γ μ he a
  have hcard : ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card =
      n + 2 := by
    rw [card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hhor.1), ← YoungDiagram.card,
      ← YoungDiagram.card, YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
    omega
  have hs := stripOfDualDiag_isLegalRemoval (YoungDiagram.card_ofPartition γ) hc hw.le
    (hμ ▸ hhor) hν
  have he := dualStripDiag_stripOfDualDiag (YoungDiagram.card_ofPartition γ) hc hw.le
    (hμ ▸ hhor) (hμ ▸ hcard) hν
  have hlast : (YoungDiagram.ofPartition ν).rowLen (n + 1) = s - (n + 2) := by
    conv_lhs => rw [← he]
    simp [dualStripDiag_rowLen, removeDiag_width hw hw' hs]
  have h := hW _ hs
  rw [he] at h
  rw [← hlast, projected_scalar_min ν hν, h, Complex.ofReal_mul, Complex.ofReal_ratCast]

public theorem saturated_mass (γ : Nat.Partition s)
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2)
    (hw' : (YoungDiagram.ofPartition γ).rowLen 1 = n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hwP : IsSymProd w)
    (C : ℝ) (hC : 0 < C) (W f : Finset (ℕ × ℕ) → ℚ)
    (hW : ∀ S, IsLegalRemoval (YoungDiagram.ofPartition γ) S →
      minFraction (dualStripDiag (YoungDiagram.ofPartition γ) s (n + 2) S) (n + 1) = C * W S)
    (hpos : ∀ (b : (Fin s → Fin (n + 2)) → ℂ) (u : (Fin (n + 2) → Fin (n + 2)) → ℂ),
      centralProj γ *ᵥ b = b → IsSymProd u → (∀ g, u g ≠ 0 → ∀ j, (g j : ℕ) < n + 1) →
      0 ≤ sectorMass γ (lastProj (n + 1) s (n + 2) *ᵥ b) u f) :
    0 ≤ sectorMass γ a w (fun S => W S * f S) := by
  have hs : n + 2 ≤ s := hw.ge.trans ((rowLen_le_card _ _).trans
    (YoungDiagram.card_ofPartition γ).le)
  let g := fun ν : Nat.Partition (s * (n + 1) + (n + 2)) =>
    stripOfDualDiag (YoungDiagram.ofPartition γ) s (n + 2) (YoungDiagram.ofPartition ν)
  have ht : s - (n + 2) ≤ s * (n + 1) + (n + 2) := by
    exact (Nat.sub_le _ _).trans ((Nat.le_mul_of_pos_right s (Nat.succ_pos n)).trans
      (Nat.le_add_right _ _))
  have h := sum_quad_pos ht (prodT (dualTN a) w) (fun ν => (f (g ν) : ℂ)) (by
    intro U
    obtain ⟨b,u,hb,hu,hu',he⟩ := saturated_orbit γ hw hs a ha w hwP U
    simp_rw [he]
    have h0 : 0 ≤ (sectorMass γ (lastProj (n + 1) s (n + 2) *ᵥ b) u f : ℂ) :=
      Complex.nonneg_iff.mpr ⟨hpos b u hb hu hu',rfl⟩
    rw [sector_quad] at h0
    exact h0)
  have he : (∑ ν, projectedScalar ν (n + 1) (s - (n + 2)) *
      centralQuad ν (prodT (dualTN a) w) * (f (g ν) : ℂ)) =
      (C : ℂ) * (sectorMass γ a w (fun S => W S * f S) : ℂ) := by
    rw [mass_cast, sum_comm, mul_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [quad_prod, mul_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    by_cases hn : eigenW (dualTN a) w μ ν = 0
    · simp [hn]
    rw [projected_scalar γ hc hw hw' a ha w (isSymT_of_isSymProd hwP) μ ν hn C W hW, Rat.cast_mul]
    unfold g
    ring
  rw [he, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  exact nonneg_of_mul_nonneg_right h hC

end Lieb.Durfee
