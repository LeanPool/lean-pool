/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedReduction
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedReduction
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.CoherentBranching

/-! # Saturating a coordinate on the unitary orbit of a mixed product -/
open Equiv MonoidAlgebra Finset Matrix
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

variable {s q d n : ℕ}

private theorem symProd_rotate {w : (Fin q → Fin d) → ℂ} (hw : IsSymProd w)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : IsSymProd (tensorOrbit w U) := by
  obtain ⟨y,hy⟩ := hw
  let A : Matrix (Fin d) (Fin d) ℂ := U
  refine ⟨fun j => A *ᵥ y j, ?_⟩
  intro c
  unfold tensorOrbit Matrix.mulVec dotProduct
  simp_rw [hy, tensorMat, ← mul_assoc, mul_comm _ ((q.factorial : ℂ)⁻¹), mul_assoc,
    ← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl (Fin d))) _ _ fun g => ?_
  simp only [Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.symm_symm, Equiv.coe_refl,
    prod_mul_distrib]
  congr 1
  exact (Equiv.prod_comp τ fun j => A (c j) (g j)).symm

private theorem symProd_cut {w : (Fin q → Fin (d + 1)) → ℂ} (hw : IsSymProd w) :
    IsSymProd (lastProj d q 0 *ᵥ w) ∧
      ∀ g, (lastProj d q 0 *ᵥ w) g ≠ 0 → ∀ j, (g j : ℕ) < d := by
  have he : ∀ f : Fin q → Fin (d+1), fillContent f (Fin.last d) = 0 ↔
      ∀ j, f j ≠ Fin.last d := by
    intro f
    simp [fillContent, filter_eq_empty_iff]
  constructor
  · obtain ⟨y,hy⟩ := hw
    refine ⟨fun j a => if a = Fin.last d then 0 else y j a, ?_⟩
    intro c
    simp only [lastProj_mulVec, he]
    split
    next h => simp [h,hy]
    next h =>
      push Not at h
      obtain ⟨i,hi⟩ := h
      symm
      apply mul_eq_zero_of_right
      refine sum_eq_zero fun τ _ => prod_eq_zero (mem_univ (τ.symm i)) ?_
      simp [hi]
  intro g hg j
  by_contra! hn
  have he' : g j = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
  apply hg
  rw [lastProj_mulVec, ite_eq_right (fun h => (he g).mp h j he')]

private theorem orbit_prodT (x : (Fin s → Fin d) → ℂ) (w : (Fin q → Fin d) → ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    tensorOrbit (prodT x w) U = prodT (tensorOrbit x U) (tensorOrbit w U) := by
  funext F
  simp only [tensorOrbit, prodT, Matrix.mulVec, dotProduct]
  rw [sum_append_eq, sum_mul]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp [tensorMat, Fin.prod_univ_add, Function.comp_def]
  ring

private theorem orbit_dual (γ : Nat.Partition s)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj γ *ᵥ a = a)
    (U : Matrix.unitaryGroup (Fin (n + 2)) ℂ) :
    ∃ b, centralProj γ *ᵥ b = b ∧ tensorOrbit (dualTN a) U = dualTN b := by
  let A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ := U
  refine ⟨star (A.det ^ s) • tensorOrbit a U, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, tensorOrbit, Matrix.mulVec_mulVec, centralProj,
      tensorAction_mul_tensorMat,
      ← Matrix.mulVec_mulVec, ← centralProj, ha]
  have he : (fun i => star ((star (A.det ^ s) • tensorOrbit a U) i)) =
      (A.det ^ s) • (tensorMat (fun _ : Fin s => A.map (starRingEnd ℂ)) *ᵥ
        (fun i => star (a i))) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', star_star, tensorOrbit, Matrix.mulVec,
      dotProduct, star_sum, tensorMat, star_prod, Matrix.map_apply, starRingEnd_apply]
    rfl
  rw [dualTN_eq_mulVec, tensorOrbit, Matrix.mulVec_mulVec, tensorMat_mul_PsiM_of_unitary,
    dualTN_eq_mulVec, he, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

private theorem last_dual_sum {F : Fin (s * (n + 1)) → Fin (n + 2)} {b : Fin s → Fin (n + 2)}
    (h : PsiM F b ≠ 0) :
    fillContent F (Fin.last (n+1)) + fillContent b (Fin.last (n+1)) = s := by
  rw [fillContent_last_of_PsiM_ne_zero h, ← hiSet_card]
  have he : hiSet (n+1) b = univ.filter fun l : Fin s => ¬ (b l).val < n+1 := by
    simp [hiSet]
  rw [he, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

private theorem last_dual (γ : Nat.Partition s)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2) (hs : n + 2 ≤ s)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj γ *ᵥ a = a) :
    lastProj (n+1) (s*(n+1)) (s-(n+2)) *ᵥ dualTN a =
      dualTN (lastProj (n+1) s (n+2) *ᵥ a) ∧
    ∀ F, dualTN a F ≠ 0 → s-(n+2) ≤ fillContent F (Fin.last (n+1)) := by
  constructor
  · funext F
    rw [lastProj_mulVec, dualTN_eq_mulVec, dualTN_eq_mulVec]
    simp only [Matrix.mulVec, dotProduct, ite_sum_zero]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : PsiM F b = 0
    · simp [h]
    have he := last_dual_sum h
    change _ = PsiM (n := n) F b * star ((lastProj (n+1) s (n+2) *ᵥ a) b)
    rw [lastProj_mulVec]
    split <;> split <;> first | rfl | omega | simp
  intro F h
  by_contra! hn
  apply h
  rw [dualTN_eq_mulVec]
  refine sum_eq_zero fun b _ => ?_
  by_cases h' : PsiM F b = 0
  · simp [h']
  by_cases hb : a b = 0
  · simp [hb]
  have := last_dual_sum h'
  have := saturated_support γ a ha b hb
  omega

private theorem last_prodT {k : ℕ} (x : (Fin s → Fin (d + 1)) → ℂ)
    (hx : ∀ f, x f ≠ 0 → k ≤ fillContent f (Fin.last d)) (w : (Fin q → Fin (d + 1)) → ℂ) :
    lastProj d (s+q) k *ᵥ prodT x w =
      prodT (lastProj d s k *ᵥ x) (lastProj d q 0 *ᵥ w) := by
  funext F
  have he : fillContent F (Fin.last d) = fillContent (F ∘ Fin.castAdd q) (Fin.last d) +
      fillContent (F ∘ Fin.natAdd s) (Fin.last d) := by
    unfold fillContent
    simp only [card_eq_sum_ones, sum_filter, Fin.sum_univ_add, Function.comp_apply]
  simp only [lastProj_mulVec, prodT]
  by_cases h : x (F ∘ Fin.castAdd q) = 0
  · simp [h]
  have := hx _ h
  split_ifs <;> first | rfl | omega | simp

public theorem saturated_orbit (γ : Nat.Partition s)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2) (hs : n + 2 ≤ s)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw' : IsSymProd w)
    (U : Matrix.unitaryGroup (Fin (n + 2)) ℂ) :
    ∃ b u, centralProj γ *ᵥ b = b ∧ IsSymProd u ∧
      (∀ g, u g ≠ 0 → ∀ j, (g j : ℕ) < n+1) ∧
      lastProj (n+1) _ (s-(n+2)) *ᵥ tensorOrbit (prodT (dualTN a) w) U =
        prodT (dualTN (lastProj (n+1) s (n+2) *ᵥ b)) u := by
  obtain ⟨b,hb,he⟩ := orbit_dual γ a ha U
  obtain ⟨hu,hu'⟩ := symProd_cut (d := n+1) (symProd_rotate hw' U)
  refine ⟨b,_,hb,hu,hu',?_⟩
  obtain ⟨hv,hv'⟩ := last_dual γ hw hs b hb
  rw [orbit_prodT, he, last_prodT _ hv', hv]

end Lieb.Durfee
