/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.Algebra
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddTrace

/-! # Freezing short tensor indices in a marked-strip comparison -/

public section

open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

/-- The tensor slice obtained by fixing the labels of the last q − b positions. -/
noncomputable def freeze {b q D : ℕ} (hb : b ≤ q)
    (w : (Fin q → Fin D) → ℂ) (g : Fin (q - b) → Fin D) :
    (Fin b → Fin D) → ℂ := fun f => w (joinHead hb f g)

theorem freeze_sym {b q D : ℕ} (hb : b ≤ q)
    (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w) (g : Fin (q - b) → Fin D) :
    IsSymT (freeze hb w g) := by
  intro τ f
  unfold freeze
  rw [← hw (blockPerm hb τ 1) (joinHead hb f g)]
  congr 1
  funext i
  rw [Function.comp_apply]
  by_cases hi : i.val < b
  · rw [joinHead_apply_lt _ _ _ i hi]
    change _ = joinHead hb f g (blockPerm hb τ 1 (Fin.castLE hb ⟨i.val,hi⟩))
    rw [blockPerm_one_apply_castLE, joinHead_apply_lt _ _ _ _ (by simp)]
    rfl
  rw [blockPerm_one_apply_of_le _ _ _ (by omega),
    joinHead_apply_ge _ _ _ _ (by omega), joinHead_apply_ge _ _ _ _ (by omega)]

private theorem join_spectator {b q k D : ℕ} (hk : k ≤ b) (hb : b ≤ q)
    (c : Fin k → Fin D) (f : Fin (b - k) → Fin D) (g : Fin (q - b) → Fin D) :
    joinHead hb (joinHead hk c f) g =
      joinHead (hk.trans hb) c (joinHead (show b-k ≤ q-k by omega) f
        (g ∘ finCongr (by omega))) := by
  funext i
  by_cases hi : i.val < k
  · rw [joinHead_apply_lt hb _ _ i (by omega), joinHead_apply_lt hk _ _ _ (by simp; omega),
      joinHead_apply_lt (hk.trans hb) _ _ i hi]
  rw [joinHead_apply_ge (hk.trans hb) _ _ i (by omega)]
  by_cases hi' : i.val < b
  · rw [joinHead_apply_lt hb _ _ i hi', joinHead_apply_ge hk _ _ _ (by simp; omega),
      joinHead_apply_lt _ _ _ _ (by simp; omega)]
  rw [joinHead_apply_ge hb _ _ i (by omega), joinHead_apply_ge _ _ _ _ (by simp; omega),
    Function.comp_apply]
  congr 1
  ext
  simp
  omega

theorem sum_freeze {s b q k D : ℕ} (hks : k ≤ s) (hk : k ≤ b) (hb : b ≤ q)
    (μ : Nat.Partition (s - k)) (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) :
    ∑ g, markedNormSq k hks hk μ a (freeze hb w g) =
      markedNormSq k hks (hk.trans hb) μ a w := by
  unfold markedNormSq
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm, sum_fin_eq_sum_joinHead (show b-k ≤ q-k by omega)]
  refine sum_congr rfl fun h _ => ?_
  let e : (Fin (q-b) → Fin D) ≃ (Fin ((q-k)-(b-k)) → Fin D) :=
    Equiv.arrowCongr (finCongr (by omega : (q-k)-(b-k) = q-b)).symm (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun g => ?_
  simp only [contractK, freeze, join_spectator hk hb]
  rfl

theorem marked_strip_compare {s b q D : ℕ} (h1 : 1 ≤ b) (hbs : b ≤ s) (hbq : b ≤ q)
    (γ : Nat.Partition s) (β : Nat.Partition (s - b)) (μ : Nat.Partition (s - 1))
    (hh : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition γ))
    (hb : YoungDiagram.ofPartition β ≤ YoungDiagram.ofPartition μ)
    (hm : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition γ)
    (a : (Fin s → Fin D) → ℂ) (ha : centralProj (d := D) γ *ᵥ a = a)
    (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w) :
    let p := ((sliceWeight ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition μ).cells)
      ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition β).cells) / (b : ℚ) : ℚ) : ℂ)
    star p * p * markedNormSq b hbs hbq β a w ≤
      (D : ℂ) * (p * (spechtChar β 1 / spechtChar μ 1) *
        markedNormSq 1 (h1.trans hbs) (h1.trans hbq) μ a w) := by
  intro p
  rw [← sum_freeze hbs le_rfl hbq, ← sum_freeze (h1.trans hbs) h1 hbq,
    mul_sum, mul_sum, mul_sum]
  exact sum_le_sum fun g _ =>
    strip_rank_avg h1 hbs γ β μ hh hb hm a ha _ (freeze_sym hbq w hw g)

end Lieb.Durfee
