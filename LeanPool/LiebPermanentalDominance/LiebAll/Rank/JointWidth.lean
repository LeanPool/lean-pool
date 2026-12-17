/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointFee
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointAllocation
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddPayment
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointFee
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointMass

/-! # Shared Newton payments at arbitrary target size -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee Lieb.SWD Lieb.Durfee.HD7 Matrix

theorem width_payment {s n r : ℕ} (γ : Nat.Partition s) (hr : 1 ≤ r)
    (hrq : r < n + 2) (hc : (YoungDiagram.ofPartition γ).colLen 0 ≤ r)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hp : IsSymProd w) :
    ∀ i k : ℕ, 1 ≤ k → k < i → i ≤ (YoungDiagram.ofPartition γ).rowLen 0 →
      sectorMass γ a w (fun S => if S.card = i then widthGain (n+2) r S k else 0) ≤
        sectorMass γ a w (fun S => newtonCoeff (n+2) k S / up r k) := by
  intro i k _ hk hi
  let q := n+2
  let α := YoungDiagram.ofPartition γ
  let Z := fullStrip α
  let C := (q-k).choose (q-i)
  let f := fun S => if S.card = i then widthGain q r S k else 0
  have hq := hi.trans hw
  have hs : i ≤ s := by
    have hh := removeDiag_card (isLegalRemoval_fullStrip (YoungDiagram.ofPartition γ))
    rw [card_fullStrip,YoungDiagram.card_ofPartition] at hh
    omega
  have ht := isSymT_of_isSymProd hp
  have hc' := hc.trans_lt hrq
  have hC : 0 < (C : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by unfold q; omega))
  have hu : 0 < (up r k : ℝ) := by exact_mod_cast up_pos hr k
  have hbound : sectorMass γ a w (fun S => (up r k * (C : ℚ)) * f S) ≤
      sectorMass γ a w (fun S => ∑ Y ∈ marks α Z i,
        fee q k Y * markedContractionFactor q Y S) :=
    mass_mono hc' hw ha ht fun _ hS => fees_cover hr hrq hc hw hS hk.le
  rw [mass_scale,mass_sum _ _ (markedContractionFactor q)] at hbound
  have hall : ∑ Y ∈ marks α Z i, (fee q k Y : ℝ) *
      sectorMass γ a w (markedContractionFactor q Y) ≤
      (C : ℝ) * sectorMass γ a w (newtonCoeff q k) := by
    have hz := boxContent_injOn_of_isLegalRemoval (isLegalRemoval_fullStrip α)
    have hi' : i ≤ Z.card := by rw [card_fullStrip]; exact hi
    have hw' : Z.card ≤ q := by rw [card_fullStrip]; exact hw
    refine le_trans ?_ ((allocation_bound hz hi' hw' hk.le (pool γ a w) (α := α)
      (fun J hj => pool_nonneg hc' hw ha ht (marks_mem.mp hj).2)).trans
      (mul_le_mul_of_nonneg_left (sum_pool hc' hw ha ht Z (hk.le.trans hs) (hk.le.trans hq)) hC.le))
    refine sum_le_sum fun Y hy => ?_
    obtain ⟨⟨_,he⟩,hY⟩ := marks_mem.mp hy
    have hh := joint_root hc' hw ha hp hY (show k ≤ Y.card by omega)
    unfold fee
    simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_prod,
      Rat.cast_add,Rat.cast_intCast]
    refine le_trans (le_of_eq ?_) hh
    unfold pool q
    ring
  have h := hbound.trans hall
  rw [Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast,mul_comm (up r k : ℝ),mul_assoc] at h
  have ht' := le_of_mul_le_mul_left h hC
  simp only [div_eq_inv_mul]
  rw [mass_scale, Rat.cast_inv,Rat.cast_natCast,le_inv_mul_iff₀ hu]
  exact ht'

end LiebAll.Rank
