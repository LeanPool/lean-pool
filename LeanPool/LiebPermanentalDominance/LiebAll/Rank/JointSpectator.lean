/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointTrace
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.Spectator

/-! # Joint comparison after freezing the uncontracted short slots -/

public section

open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

theorem joint_spectator {s i q D k : ℕ} {ι : Type} [Fintype ι]
    (hk : k ≤ i) (hs : i ≤ s) (hq : i ≤ q)
    (γ : Nat.Partition s) (δ : Nat.Partition (s - i))
    (μ : ι → Nat.Partition (s - k)) (hi : Function.Injective μ)
    (hh : IsHorizStripOver (YoungDiagram.ofPartition δ) (YoungDiagram.ofPartition γ))
    (hb : ∀ j, YoungDiagram.ofPartition δ ≤ YoungDiagram.ofPartition (μ j))
    (hm : ∀ j, YoungDiagram.ofPartition (μ j) ≤ YoungDiagram.ofPartition γ)
    (a : (Fin s → Fin D) → ℂ) (ha : centralProj (d := D) γ *ᵥ a = a)
    (w : (Fin q → Fin D) → ℂ) (hw : IsSymProd w)
    (β : ι → ℂ) :
    let p := fun j => ((sliceWeight ((YoungDiagram.ofPartition γ).cells \
      (YoungDiagram.ofPartition (μ j)).cells)
      ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition δ).cells) /
        (i.choose k : ℚ) : ℚ) : ℂ)
    let B := ∑ j, β j * p j
    star B * B * markedNormSq i hs hq δ a w ≤
      (q.choose k : ℂ) * ∑ j, (star (β j) * β j) * (p j * (spechtChar δ 1 / spechtChar (μ j) 1) *
        markedNormSq k (hk.trans hs) (hk.trans hq) (μ j) a w) := by
  intro p B
  have hwS := isSymT_of_isSymProd hw
  obtain ⟨u,v,h⟩ := isSymProd_factor_choose hw (hk.trans hq)
  let V := fun g : Fin (q - i) → Fin D => fun j (f : Fin (i - k) → Fin D) =>
    v j (joinHead (show i - k ≤ q - k by omega) f (g ∘ finCongr (by omega)))
  have hv (g : Fin (q - i) → Fin D) (c : Fin k → Fin D) (f : Fin (i - k) → Fin D) :
      freeze hq w g (joinHead hk c f) = ∑ j, u j c * V g j f := by
    rw [freeze,join_spectator hk hq,h]
  rw [← sum_freeze hs le_rfl hq,mul_sum]
  have he (j : ι) : markedNormSq k (hk.trans hs) (hk.trans hq) (μ j) a w =
      ∑ g, markedNormSq k (hk.trans hs) hk (μ j) a (freeze hq w g) :=
    (sum_freeze _ _ _ _ _ _).symm
  simp_rw [he, mul_sum]
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_sum]
  exact
    joint_trace hk hs γ δ μ hi hh hb hm a ha _ (freeze_sym hq w hwS g) u (V g) (hv g) β

end Lieb.Durfee
