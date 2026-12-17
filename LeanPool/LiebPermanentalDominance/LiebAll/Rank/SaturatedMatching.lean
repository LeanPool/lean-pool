/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedBranch
import all LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.SharpWidthDrop
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # Restriction of the matching sums to a fixed set of saturated slots -/

public section

open Equiv MonoidAlgebra Finset Matrix
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

variable {s d t : ℕ}

private theorem kept_last {M : Fin s → Option (Fin (d + 1))} (hM : IsPInj M)
    (f : Fin s → Fin (d + 1)) (g : Fin (d + 1) → Fin (d + 1))
    (h : ∀ j, (g j : ℕ) < d) (h' : ∀ j, (mRight M f g j : ℕ) < d) :
    hiSet d (mLeft M f g) = hiSet d f := by
  ext i
  simp only [hiSet, mem_filter, mem_univ, true_and]
  rcases he : M i with _ | j
  · simp [mLeft, he]
  · have hi := h' j
    rw [mRight_of_some hM he] at hi
    simp [mLeft, he, (h j).not_ge, hi.not_ge]

theorem sum_patterns (k : ℕ) (v : (Fin s → Fin (d + 1)) → ℂ)
    (w : (Fin (d + 1) → Fin (d + 1)) → ℂ) (hw : ∀ g, w g ≠ 0 → ∀ j, (g j : ℕ) < d) :
    mSumK k v w = ∑ H : Finset (Fin s), mSumK k (patR d v H) w := by
  unfold mSumK
  rw [sum_comm]
  refine sum_congr rfl fun M hM => ?_
  have hp := (mem_filter.mp hM).2.1
  unfold mVal
  conv_rhs => rw [sum_comm]
  conv_rhs => enter [2, f]; rw [sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  by_cases hwg : w g = 0
  · simp [hwg]
  by_cases hwr : w (mRight M f g) = 0
  · simp [hwr]
  have he := kept_last hp f g (hw g hwg) (hw _ hwr)
  rw [sum_eq_single (hiSet d f)]
  · simp [patR, he]
  · intro H _ hH
    simp [patR, Ne.symm hH]
  simp

private theorem ext_card (M : Fin t → Option (Fin (d + 1))) :
    (msupp (extM (m := s) M)).card = (msupp M).card := by
  have he : msupp (extM (m := s) M) = (msupp M).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext l
    rcases l with l | l <;> simp [mem_msupp, extM]
  rw [he, card_map]

private theorem relabel_card {ι : Type} [Fintype ι] (e : ι ≃ Fin s)
    (M : Fin s → Option (Fin (d + 1))) :
    (msupp (M ∘ e)).card = (msupp M).card := by
  classical
  have he : msupp (M ∘ e) = (msupp M).map e.symm.toEmbedding := by
    ext l
    simp [mem_msupp]
  rw [he, card_map]

private theorem mVal_high_zero {m : ℕ} (x : (Fin t ⊕ Fin m → Fin (d + 1)) → ℂ)
    (w : (Fin (d + 1) → Fin (d + 1)) → ℂ) (hw : ∀ g, w g ≠ 0 → ∀ j, (g j : ℕ) < d)
    (hx : ∀ F, x F ≠ 0 → ∀ i, F (Sum.inr i) = Fin.last d)
    {M : Fin t ⊕ Fin m → Option (Fin (d + 1))} (hM : IsPInj M)
    (hn : ¬ ∀ i, M (Sum.inr i) = none) : mVal x w M = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hn
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hi)
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => ?_
  by_cases hf : x f = 0
  · simp [hf]
  have he : w (mRight M f g) = 0 := by
    by_contra h
    have hh := hw _ h j
    rw [mRight_of_some hM hj, hx f hf i, Fin.val_last] at hh
    omega
  simp [he]

private theorem mVal_low {m : ℕ} (x : (Fin t ⊕ Fin m → Fin (d + 1)) → ℂ)
    (w : (Fin (d + 1) → Fin (d + 1)) → ℂ)
    (hx : ∀ F, x F ≠ 0 → ∀ i, F (Sum.inr i) = Fin.last d)
    {M : Fin t → Option (Fin (d + 1))} (hM : IsPInj M) :
    mVal x w (extM M) = mVal (fun f => x (Sum.elim f fun _ => Fin.last d)) w M := by
  rw [mVal_extM le_rfl x w (fun g _ j => (g j).isLt) (fun f _ i => (f _).isLt) hM,
    sum_eq_single (fun _ => Fin.last d)]
  · rfl
  · intro η _ hη
    have hz : sliceT le_rfl x η = 0 := by
      funext f
      by_contra h
      exact hη (funext fun i => hx _ h i)
    simp [hz, mVal]
  simp

theorem pattern_moment {m : ℕ} (e : Fin t ⊕ Fin m ≃ Fin s)
    (k : ℕ) (v : (Fin s → Fin (d + 1)) → ℂ)
    (w : (Fin (d + 1) → Fin (d + 1)) → ℂ) (hw : ∀ g, w g ≠ 0 → ∀ j, (g j : ℕ) < d)
    (hv : ∀ f, v f ≠ 0 → ∀ i, f (e (Sum.inr i)) = Fin.last d) :
    mSumK k v w =
      mSumK k (fun f => v (Sum.elim f (fun _ => Fin.last d) ∘ e.symm)) w := by
  let x := fun F => v (F ∘ e.symm)
  have hx : ∀ F, x F ≠ 0 → ∀ i, F (Sum.inr i) = Fin.last d := by
    intro F h i
    simpa using hv _ h i
  unfold mSumK
  rw [← sum_filter_add_sum_filter_not _ (fun M => ∀ i, M (e (Sum.inr i)) = none)]
  have hz : ∑ M ∈ (univ.filter (fun M : Fin s → Option (Fin (d + 1)) =>
      IsPInj M ∧ (msupp M).card = k)).filter (fun M => ¬ ∀ i, M (e (Sum.inr i)) = none),
      mVal v w M = 0 := by
    refine sum_eq_zero fun M hM => ?_
    have hp := (mem_filter.mp (mem_filter.mp hM).1).2.1
    rw [← mVal_relabel e.symm v w hp]
    exact mVal_high_zero x w hw hx (fun _ _ _ h h' => e.injective (hp _ _ _ h h'))
      (mem_filter.mp hM).2
  rw [hz, add_zero, filter_filter]
  refine sum_nbij' (fun M => M ∘ e ∘ Sum.inl) (fun M => extM M ∘ e.symm) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM ⊢
    refine ⟨fun _ _ _ h h' => Sum.inl_injective (e.injective (hM.1.1 _ _ _ h h')), ?_⟩
    have he : M ∘ e = extM (M ∘ e ∘ Sum.inl) := by
      funext l
      rcases l with l | l
      · rfl
      exact hM.2 l
    rw [← ext_card (s := m), ← he, relabel_card, hM.1.2]
  · intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM ⊢
    have hp := isPInj_extM (m := m) hM.1
    refine ⟨⟨fun _ _ _ h h' => e.symm.injective (hp _ _ _ h h'), ?_⟩, fun i => by simp [extM]⟩
    rw [← relabel_card e, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
      ext_card, hM.2]
  · intro M hM
    funext l
    obtain ⟨i,rfl⟩ := e.surjective l
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases i with i | i
    · rfl
    exact ((mem_filter.mp hM).2.2 i).symm
  · intro M _
    funext i
    simp [extM]
  intro M hM
  have hp := (mem_filter.mp hM).2.1.1
  have he : M ∘ e = extM (M ∘ e ∘ Sum.inl) := by
    funext l
    rcases l with l | l
    · rfl
    exact (mem_filter.mp hM).2.2 l
  rw [← mVal_relabel e.symm v w hp, Equiv.symm_symm, he]
  exact mVal_low x w hx (fun _ _ _ h h' => Sum.inl_injective (e.injective (hp _ _ _ h h')))

end Lieb.Durfee
