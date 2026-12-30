/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.TensorContractions

import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddTrace

/-! # The joint rank comparison for an arbitrary target strip -/

public section

open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder

namespace Lieb.Durfee

private theorem contract_strip_orth {q s k D : ℕ} (hks : k ≤ s) (hkq : k ≤ q)
    {μ₁ μ₂ : Nat.Partition (s - k)} (hμne : μ₁ ≠ μ₂)
    (P : MonoidAlgebra ℂ (Perm (Fin s)))
    (v0 : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (gR : Fin (q - k) → Fin D) :
    ∑ fL : Fin (s - k) → Fin D,
        star (contractK k hks hkq (tensorAction (blockLeftAlg (Nat.sub_le s k)
          (centralIdempotent μ₁) * P) *ᵥ v0) w fL gR) *
          contractK k hks hkq (tensorAction (blockLeftAlg (Nat.sub_le s k)
            (centralIdempotent μ₂) * P) *ᵥ v0) w fL gR = 0 := by
  set v : (Fin (s - k) → Fin D) → ℂ := fun fL => contractK k hks hkq (tensorAction P *ᵥ v0) w fL gR
  have h1 : (fun fL => contractK k hks hkq
      (tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ₁) * P) *ᵥ v0) w fL gR) =
      centralProj (d := D) μ₁ *ᵥ v := by
    funext fL
    rw [map_mul, ← Matrix.mulVec_mulVec]
    exact contractK_tensorAction_blockLeftAlg k hks hkq (centralIdempotent μ₁) _ w fL gR
  have h2 : (fun fL => contractK k hks hkq
      (tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ₂) * P) *ᵥ v0) w fL gR) =
      centralProj (d := D) μ₂ *ᵥ v := by
    funext fL
    rw [map_mul, ← Matrix.mulVec_mulVec]
    exact contractK_tensorAction_blockLeftAlg k hks hkq (centralIdempotent μ₂) _ w fL gR
  change star (fun fL => _) ⬝ᵥ (fun fL => _) = 0
  rw [h1, h2, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    centralProj_isHermitian _, centralProj, centralProj, ← map_mul,
    centralIdempotent_mul_of_ne hμne, map_zero, Matrix.vecMul_zero, zero_dotProduct]

public theorem joint_trace {s q D k R : ℕ} {ι : Type} [Fintype ι]
    (hkle : k ≤ q) (hqs : q ≤ s)
    (γ : Nat.Partition s) (α₀ : Nat.Partition (s - q))
    (μ : ι → Nat.Partition (s - k)) (hi : Function.Injective μ)
    (hhorZ : IsHorizStripOver (YoungDiagram.ofPartition α₀) (YoungDiagram.ofPartition γ))
    (hb : ∀ j, YoungDiagram.ofPartition α₀ ≤ YoungDiagram.ofPartition (μ j))
    (hm : ∀ j, YoungDiagram.ofPartition (μ j) ≤ YoungDiagram.ofPartition γ)
    (a : (Fin s → Fin D) → ℂ) (ha : centralProj (d := D) γ *ᵥ a = a)
    (w : (Fin q → Fin D) → ℂ) (hwS : IsSymT w)
    (uW : Fin R → (Fin k → Fin D) → ℂ) (vW : Fin R → (Fin (q - k) → Fin D) → ℂ)
    (hw_fac : ∀ c g, w (joinHead hkle c g) = ∑ j, uW j c * vW j g)
    (βJ : ι → ℂ) :
    let p := fun j => ((sliceWeight ((YoungDiagram.ofPartition γ).cells \
      (YoungDiagram.ofPartition (μ j)).cells)
      ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition α₀).cells) /
        (q.choose k : ℚ) : ℚ) : ℂ)
    let B := ∑ j, βJ j * p j
    star B * B * markedNormSq q hqs le_rfl α₀ a w ≤
      (R : ℂ) * ∑ j, (star (βJ j) * βJ j) * (p j * (spechtChar α₀ 1 / spechtChar (μ j) 1) *
        markedNormSq k (hkle.trans hqs) hkle (μ j) a w) := by
  classical
  intro p B
  let hks := hkle.trans hqs
  let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
    symIdemTail (Nat.sub_le s q)
  let eOf (j : ι) := blockLeftAlg (Nat.sub_le s k) (centralIdempotent (μ j))
  let M : Perm (Fin s) → (Fin (s - q) → Fin D) → (Fin (q - k) → Fin D) → (Fin (q - k) → Fin D) →
      ℂ := fun σ f0 cM gR =>
      ∑ J, βJ J *
        contractK k hks hkle (tensorAction (eOf J * P) *ᵥ (permTensorMat (d := D) σ *ᵥ a)) w
          (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) gR
  -- Step 1: Rank `≤ C(q, k)` bound on each `(σ, f0)`
  have hM_rank : ∀ σ f0,
      star (∑ cM, M σ f0 cM cM) * (∑ cM, M σ f0 cM cM) ≤
        (R : ℂ) * ∑ cM, ∑ gR, star (M σ f0 cM gR) * M σ f0 cM gR := by
    intro σ f0
    let U : Fin R → (Fin (q - k) → Fin D) → ℂ := fun t cM =>
      ∑ J, βJ J * ∑ c : Fin k → Fin D,
        (tensorAction (eOf J * P) *ᵥ (permTensorMat (d := D) σ *ᵥ a))
          (joinTail hks (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) c) *
          star (uW t c)
    refine HD7.trace_sq_le_rank_mul_hs U (fun t gR => star (vW t gR)) (M σ f0) fun cM gR => ?_
    simp only [M, U, contractK, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hw_fac c gR, star_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [star_mul']; ring
  -- Step 2: Trace of `M σ f0`
  let elim0q : Fin (q - q) → Fin D := Fin.elim0 ∘ finCongr (Nat.sub_self q)
  have hM_tr : ∀ σ f0,
      ∑ cM, M σ f0 cM cM =
        B * contractK q hqs le_rfl (tensorAction P *ᵥ
          (permTensorMat (d := D) σ *ᵥ a)) w f0 elim0q := by
    intro σ f0
    simp only [M,B]
    rw [sum_comm,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, strip_trace_term hkle hqs γ α₀ (μ j) hhorZ (hb j) (hm j) a w hwS σ f0]
    rw [← mul_assoc]
  -- Step 3: HS norm squared of `M σ f0`
  have hM_hs : ∀ σ : Perm (Fin s),
      ∑ f0 : Fin (s - q) → Fin D, ∑ cM : Fin (q - k) → Fin D, ∑ gR : Fin (q - k) → Fin D,
        star (M σ f0 cM gR) * M σ f0 cM gR =
      ∑ J, (star (βJ J) * βJ J) *
        ∑ fL : Fin (s - k) → Fin D, ∑ gR : Fin (q - k) → Fin D,
          star (contractK k hks hkle (tensorAction (eOf J * P) *ᵥ
            (permTensorMat (d := D) σ *ᵥ a)) w fL gR) *
            contractK k hks hkle (tensorAction (eOf J * P) *ᵥ
              (permTensorMat (d := D) σ *ᵥ a)) w fL gR := by
    intro σ
    have hrecomb : ∀ F : (Fin (s - k) → Fin D) → ℂ,
        ∑ f0 : Fin (s - q) → Fin D, ∑ cM : Fin (q - k) → Fin D,
          F (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) =
        ∑ fL : Fin (s - k) → Fin D, F fL := fun F => by
      rw [sum_fin_eq_sum_joinFin (show s - q ≤ s - k by omega) F]
      refine Finset.sum_congr rfl fun f0 _ => ?_
      let eM : (Fin (q - k) → Fin D) ≃ (Fin ((s - k) - (s - q)) → Fin D) :=
        Equiv.arrowCongr (finCongr (by omega : (s - k) - (s - q) = q - k)).symm (Equiv.refl _)
      exact Fintype.sum_equiv eM _ _ fun _ => rfl
    simp_rw [M]
    rw [hrecomb (fun fL => ∑ gR : Fin (q - k) → Fin D,
      star (∑ J, βJ J * contractK k hks hkle
          (tensorAction (eOf J * P) *ᵥ (permTensorMat (d := D) σ *ᵥ a)) w fL gR) *
        (∑ J, βJ J * contractK k hks hkle
          (tensorAction (eOf J * P) *ᵥ (permTensorMat (d := D) σ *ᵥ a)) w fL gR))]
    rw [Finset.sum_comm]
    have horth : ∀ gR : Fin (q - k) → Fin D,
        ∑ fL : Fin (s - k) → Fin D,
          star (∑ J, βJ J * contractK k hks hkle
              (tensorAction (eOf J * P) *ᵥ (permTensorMat (d := D) σ *ᵥ a)) w fL gR) *
            (∑ J, βJ J * contractK k hks hkle
              (tensorAction (eOf J * P) *ᵥ (permTensorMat (d := D) σ *ᵥ a)) w fL gR) =
        ∑ J, (star (βJ J) * βJ J) *
          ∑ fL : Fin (s - k) → Fin D,
            star (contractK k hks hkle (tensorAction (eOf J * P) *ᵥ
              (permTensorMat (d := D) σ *ᵥ a)) w fL gR) *
              contractK k hks hkle (tensorAction (eOf J * P) *ᵥ
                (permTensorMat (d := D) σ *ᵥ a)) w fL gR := by
      intro gR
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J₁ _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single J₁]
      · refine Finset.sum_congr rfl fun fL _ => by rw [star_mul']; ring
      · intro J₂ _ hJne
        have hμne : μ J₁ ≠ μ J₂ := fun h =>
          hJne (hi h).symm
        have hdot := contract_strip_orth hks hkle hμne P (permTensorMat (d := D) σ *ᵥ a) w gR
        have hfact : ∑ fL : Fin (s - k) → Fin D,
            star (βJ J₁ * contractK k hks hkle (tensorAction (eOf J₁ * P) *ᵥ
              (permTensorMat (d := D) σ *ᵥ a)) w fL gR) *
              (βJ J₂ * contractK k hks hkle (tensorAction (eOf J₂ * P) *ᵥ
                (permTensorMat (d := D) σ *ᵥ a)) w fL gR) =
            (star (βJ J₁) * βJ J₂) * ∑ fL : Fin (s - k) → Fin D,
              star (contractK k hks hkle (tensorAction (eOf J₁ * P) *ᵥ
                (permTensorMat (d := D) σ *ᵥ a)) w fL gR) *
                contractK k hks hkle (tensorAction (eOf J₂ * P) *ᵥ
                  (permTensorMat (d := D) σ *ᵥ a)) w fL gR := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun fL _ => by rw [star_mul']; ring
        rw [hfact, hdot, mul_zero]
      · simp
    simp_rw [horth]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ f0 : Fin (s - q) → Fin D,
        star (∑ cM, M σ f0 cM cM) * (∑ cM, M σ f0 cM cM) ≤
      (R : ℂ) * ((s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ f0 : Fin (s - q) → Fin D,
        ∑ cM, ∑ gR, star (M σ f0 cM gR) * M σ f0 cM gR) := by
    have hs0 : (0 : ℂ) ≤ (s.factorial : ℂ)⁻¹ := by
      rw [show ((s.factorial : ℂ)⁻¹) = ((((s.factorial : ℝ)⁻¹) : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.2 (inv_nonneg.2 (Nat.cast_nonneg _))
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun f0 _ => hM_rank σ f0
  have hG := avg_perm_contractK_pieriTail_eq le_rfl hqs α₀ α₀ γ hhorZ le_rfl hhorZ.1 a ha w hwS
  have hp : blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * P = P := by
    simp only [P, ← mul_assoc, ← map_mul, centralIdempotent_mul_self]
  have hg0 : (Finset.univ : Finset (Fin (q-q) → Fin D)) = {elim0q} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i; exact absurd i.isLt (by omega)
  dsimp only at hG
  unfold P at hp
  rw [hp] at hG
  simp only [hg0, sum_singleton, sliceWeight, Finset.sdiff_self, prod_empty, prod_const_one,
    mul_one, Nat.choose_self, Nat.cast_one, div_one, Rat.cast_one, one_mul,
    div_self (spechtChar_one_ne_zero' α₀)] at hG
  refine le_trans (le_of_eq ?_) (hsum.trans_eq ?_)
  · rw [← hG, mul_left_comm]
    simp_rw [hM_tr]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun f0 _ => ?_
    rw [star_mul']
    ring
  · congr 1
    simp_rw [hM_hs]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum,mul_left_comm]
    exact congrArg (fun x => star (βJ j) * βJ j * x)
      (avg_perm_contractK_pieriTail_eq hkle hqs α₀ (μ j) γ hhorZ (hb j) (hm j) a ha w hwS)

end Lieb.Durfee
