/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddMass
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Shift
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # Positivity and linearity of the sector functional -/
public section
namespace LiebAll.Rank
open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee Lieb.Durfee.HD7
open scoped ComplexOrder

variable {s n : ℕ} {γ : Nat.Partition s}
    {a : (Fin s → Fin (n + 2)) → ℂ} {w : (Fin (n + 2) → Fin (n + 2)) → ℂ}

theorem mass_mono
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (ha : centralProj (d := n + 2) γ *ᵥ a = a) (hw' : IsSymT w)
    {f g : Finset (ℕ × ℕ) → ℚ}
    (hfg : ∀ S, IsLegalRemoval (YoungDiagram.ofPartition γ) S → f S ≤ g S) :
    sectorMass γ a w f ≤ sectorMass γ a w g := by
  refine sum_le_sum fun μ _ => sum_le_sum fun ν _ => ?_
  by_cases hE0 : eigenW (dualTN a) w μ ν = 0
  · rw [hE0, Complex.zero_re, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ (Complex.nonneg_iff.mp (eigenW_nonneg (dualTN a) w μ ν)).1
  apply Rat.cast_le.mpr
  apply hfg
  have hhor : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_not_horiz _ w hw' h)
  have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ n + 2 := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_lt_colLen _ w (by omega))
  have hproj : centralProj (d := n + 2) μ *ᵥ dualTN a ≠ 0 := fun h =>
    hE0 (eigenW_eq_zero_of_proj _ w ν h)
  obtain ⟨γ',hγ'a,hμγ'⟩ := exists_of_centralProj_dualTN_ne_zero a μ hproj
  have hγeq : γ' = γ := by
    by_contra hne; apply hγ'a
    rw [← ha, Matrix.mulVec_mulVec, centralProj, centralProj, ← map_mul,
      centralIdempotent_mul_of_ne hne, map_zero, Matrix.zero_mulVec]
  rw [hγeq] at hμγ'
  exact stripOfDualDiag_isLegalRemoval (YoungDiagram.card_ofPartition γ) hc hw
    (hμγ' ▸ hhor) hνcol

theorem mass_sum {ι : Type} (I : Finset ι) (v : ι → ℚ)
    (f : ι → Finset (ℕ × ℕ) → ℚ) :
    sectorMass γ a w (fun S => ∑ i ∈ I, v i * f i S) =
      ∑ i ∈ I, (v i : ℝ) * sectorMass γ a w (f i) := by
  unfold sectorMass
  simp only [Rat.cast_sum, Rat.cast_mul, mul_sum]
  rw [sum_comm (s := I)]
  refine sum_congr rfl fun μ _ => ?_
  rw [sum_comm (s := I)]
  exact sum_congr rfl fun ν _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem mass_sub (f g : Finset (ℕ × ℕ) → ℚ) (c : ℚ) :
    sectorMass γ a w (fun S => f S - c * g S) =
      sectorMass γ a w f - c * sectorMass γ a w g := by
  unfold sectorMass
  simp only [Rat.cast_sub, Rat.cast_mul, mul_sum, mul_sub, sum_sub_distrib]
  rw [sub_right_inj]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mass_one_nonneg
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (ha : centralProj (d := n + 2) γ *ᵥ a = a) (hw' : IsSymT w) :
    0 ≤ sectorMass γ a w (newtonCoeff (n + 2) 1) := by
  have h : sectorMass γ a w (fun _ => 0) = 0 := by simp [sectorMass]
  rw [← h]
  apply mass_mono hc hw ha hw'
  intro S hs
  rw [newton_one hc hw hs]
  apply sub_nonneg.mpr
  have hcard := (card_le_rowLen_of_isLegalRemoval hs).trans hw
  calc
    _ ≤ ∑ _ ∈ range S.card, ((n + 2 : ℕ) : ℚ) :=
      sum_le_sum fun _ hi => Nat.cast_le.mpr ((mem_range.mp hi).le.trans hcard)
    _ = ∑ _ ∈ S, ((n + 2 : ℕ) : ℚ) := by rw [sum_const, sum_const, card_range]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      have := shift_spec hc le_rfl hw hs x hx
      exact_mod_cast (by omega : ((n + 2 : ℕ) : ℤ) ≤ 2 * ((n + 2 : ℕ) : ℤ) - 1 + boxContent x)

end LiebAll.Rank
