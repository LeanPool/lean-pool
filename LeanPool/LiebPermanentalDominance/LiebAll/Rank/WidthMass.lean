/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthMassBudget
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # Allocating the Newton terms of a width certificate -/

public section

namespace LiebAll.Rank

open Finset Lieb Lieb.Durfee Lieb.SWD Lieb.Durfee.HD7 Matrix

namespace WidthMass

variable {s n r : ℕ} {γ : Nat.Partition s}
    {a : (Fin s → Fin (n + 2)) → ℂ} {w : (Fin (n + 2) → Fin (n + 2)) → ℂ}

theorem pay
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (ha : centralProj (d := n + 2) γ *ᵥ a = a) (hp : IsSymT w)
    {b : ℚ} {p : ℕ → ℕ → ℚ} (hnn : ∀ i k, 0 ≤ p i k)
    (hall : ∀ k ∈ Ico 1 (n + 2), b + ∑ i ∈ Icc (k + 1) (n + 2), p i k ≤ 1)
    (hpay : ∀ i k : ℕ, 1 ≤ k → k < i → i ≤ (YoungDiagram.ofPartition γ).rowLen 0 →
      sectorMass γ a w (indexed (n+2) r k i) ≤
        sectorMass γ a w (fun S => newtonCoeff (n+2) k S / up r k))
    (k : ℕ) (hk : k ∈ Ico 1 (n+2)) :
    sectorMass γ a w (budget (n+2) r p k) ≤
      ((1-b : ℚ) : ℝ) * sectorMass γ a w (fun S => newtonCoeff (n+2) k S / up r k) := by
  let F := fun S => newtonCoeff (n+2) k S / (up r k : ℚ)
  have hf (S) (hs : IsLegalRemoval (YoungDiagram.ofPartition γ) S) : 0 ≤ F S :=
    div_nonneg (newton_nonneg hc hw hs k) (Nat.cast_nonneg _)
  have hz : 0 ≤ sectorMass γ a w F := by
    rw [show (0 : ℝ) = sectorMass γ a w (fun _ => 0) by simp [sectorMass]]
    exact mass_mono hc hw ha hp hf
  have hle (i : ℕ) (hi : i ∈ Icc (k+1) (n+2)) :
      sectorMass γ a w (indexed (n+2) r k i) ≤ sectorMass γ a w F := by
    by_cases hi' : i ≤ (YoungDiagram.ofPartition γ).rowLen 0
    · exact hpay i k (mem_Ico.mp hk).1 (mem_Icc.mp hi).1 hi'
    apply mass_mono hc hw ha hp
    intro S hs
    have hne : S.card ≠ i := ne_of_lt
      ((card_le_rowLen_of_isLegalRemoval hs).trans_lt (not_le.mp hi'))
    rw [indexed, ite_eq_right hne]
    exact hf S hs
  unfold budget
  rw [mass_sum (Icc (k+1) (n+2)) (fun i => p i k) (indexed (n+2) r k)]
  refine (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hle i hi)
    (Rat.cast_nonneg.mpr (hnn i k)))).trans ?_
  rw [← sum_mul, ← Rat.cast_sum]
  exact mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (by linarith [hall k hk])) hz

end WidthMass

theorem mass_of_widthCertificate {s n r : ℕ} (γ : Nat.Partition s) (hr : 1 ≤ r)
    (hrq : r < n + 2) (hc : (YoungDiagram.ofPartition γ).colLen 0 ≤ r)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hp : IsSymProd w)
    (hcert : WidthCertificate (YoungDiagram.ofPartition γ) (n + 2) r)
    (hpay : ∀ i k : ℕ, 1 ≤ k → k < i → i ≤ (YoungDiagram.ofPartition γ).rowLen 0 →
      sectorMass γ a w (fun S => if S.card = i then widthGain (n+2) r S k else 0) ≤
        sectorMass γ a w (fun S => newtonCoeff (n+2) k S / up r k)) :
    0 ≤ sectorMass γ a w (mixedGap (n+2) r) := by
  obtain ⟨b,p,hb,hb',hnn,hall,hprice⟩ := hcert
  have hc' := hc.trans_lt hrq
  have hs := isSymT_of_isSymProd hp
  let I := Ico 1 (n+2)
  let F (k : ℕ) := fun S => newtonCoeff (n+2) k S / (up r k : ℚ)
  let G := WidthMass.budget (n+2) r p
  have htotal : sectorMass γ a w
      (fun S => (∑ k ∈ I, (1-b)*F k S) - 1 * (∑ k ∈ I, (1:ℚ)*G k S)) ≤
      sectorMass γ a w (mixedGap (n+2) r) := by
    apply mass_mono hc' hw ha hs
    intro S hS
    simp only [one_mul]
    exact WidthMass.pointwise hr hc' hw hb hb' hnn hprice hS
  apply le_trans _ htotal
  rw [mass_sub, mass_sum I (fun _ => 1-b) F, mass_sum I (fun _ => 1) G]
  simp only [Rat.cast_one, one_mul]
  exact sub_nonneg.mpr (sum_le_sum (WidthMass.pay hc' hw ha hs hnn hall hpay))

end LiebAll.Rank
