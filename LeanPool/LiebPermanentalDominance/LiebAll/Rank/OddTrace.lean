/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.TensorContractions

/-!
# One-cell comparison for a marked horizontal strip

The trace calculation in ProductInputSoundness works unchanged with an arbitrary
number of colors D. A single input slot gives rank at most D, even when the
short tensor is only symmetric. This allows us to freeze a spectator slot later.
-/

public section

open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder

namespace Lieb.Durfee

private theorem strip_trace_term {q s k D : ℕ} (hkle : k ≤ q) (hqs : q ≤ s)
    (γ : Nat.Partition s) (α₀ : Nat.Partition (s - q)) (μ : Nat.Partition (s - k))
    (hhorZ : IsHorizStripOver (YoungDiagram.ofPartition α₀) (YoungDiagram.ofPartition γ))
    (hα₀μ : YoungDiagram.ofPartition α₀ ≤ YoungDiagram.ofPartition μ)
    (hμγ : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition γ)
    (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (hwS : IsSymT w)
    (σ : Perm (Fin s)) (f0 : Fin (s - q) → Fin D) :
    let hks : k ≤ s := hkle.trans hqs
    let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
      symIdemTail (Nat.sub_le s q)
    let eμ := blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)
    let elim0q : Fin (q - q) → Fin D := Fin.elim0 ∘ finCongr (Nat.sub_self q)
    ∑ cM : Fin (q - k) → Fin D,
        contractK k hks hkle (tensorAction (eμ * P) *ᵥ (permTensorMat (d := D) σ *ᵥ a)) w
          (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) cM =
      (((sliceWeight ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition μ).cells)
          ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition α₀).cells) /
        ((q.choose k : ℕ) : ℚ) : ℚ) : ℂ)) *
        contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d := D) σ *ᵥ a)) w f0 elim0q := by
  intro hks P eμ elim0q
  rw [trace_contractK_eq_contractK_full hkle hqs _ w hwS f0]
  have hP_left : contractK q hqs le_rfl (tensorAction (eμ * P) *ᵥ (permTensorMat (d :=
    D) σ *ᵥ a)) w =
      contractK q hqs le_rfl (tensorAction (P * eμ * P) *ᵥ (permTensorMat (d := D) σ *ᵥ a)) w := by
    have h1 := (contractK_tensorAction_symIdemTail q hqs le_rfl
      (tensorAction (eμ * P) *ᵥ (permTensorMat (d := D) σ *ᵥ a)) w hwS).symm
    rw [h1, Matrix.mulVec_mulVec, ← map_mul]
    congr 3
    have hcomm_α₀ : blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * eμ =
        eμ * blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) := by
      simp only [eμ]
      rw [← blockLeftAlg_comp (show s - q ≤ s - k by omega) (Nat.sub_le s k),
        ← map_mul, ← map_mul, centralIdempotent_mul_comm]
    have hα₀_P : blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * P = P := by
      simp only [P, ← mul_assoc, ← map_mul, centralIdempotent_mul_self]
    have hγ_P : centralIdempotent γ * P = P := by
      simp only [P]
      rw [← mul_assoc, ← mul_assoc, ← centralIdempotent_mul_comm γ,
        mul_assoc (blockLeftAlg _ _), centralIdempotent_mul_self]
    have hsym_comm : symIdemTail (Nat.sub_le s q) *
        (blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ) = P := by
      simp only [P]
      rw [← mul_assoc, symIdemTail_mul_comm_blockLeftAlg,
        mul_assoc (blockLeftAlg _ _), centralIdempotent_mul_comm γ, ← mul_assoc]
    calc symIdemTail (Nat.sub_le s q) * (eμ * P)
        = symIdemTail (Nat.sub_le s q) * (eμ * (blockLeftAlg (Nat.sub_le s q)
          (centralIdempotent α₀) *
          (centralIdempotent γ * P))) := by rw [hγ_P, hα₀_P]
      _ = symIdemTail (Nat.sub_le s q) * ((blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) *
          centralIdempotent γ) * (eμ * P)) := by
          rw [← mul_assoc eμ, ← hcomm_α₀, mul_assoc (blockLeftAlg _ _),
            ← mul_assoc eμ, centralIdempotent_mul_comm γ, mul_assoc, mul_assoc]
      _ = (symIdemTail (Nat.sub_le s q) * (blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) *
          centralIdempotent γ)) * (eμ * P) := by rw [← mul_assoc]
      _ = P * eμ * P := by rw [hsym_comm, ← mul_assoc]
  rw [hP_left]
  have hslice := pieri_slice_alg_id_tail (show s - q ≤ s - k by omega) (Nat.sub_le s k)
    α₀ μ γ hhorZ hα₀μ hμγ
  have hsub1 : s - (s - q) = q := Nat.sub_sub_self hqs
  have hsub2 : s - (s - k) = k := Nat.sub_sub_self hks
  rw [hsub1, hsub2] at hslice
  change contractK q hqs le_rfl (tensorAction (P * eμ * P) *ᵥ (permTensorMat (d :=
    D) σ *ᵥ a)) w f0 elim0q = _
  rw [show P * eμ * P = _ • P by simpa only [P, eμ, mul_assoc] using hslice]
  rw [map_smul, Matrix.smul_mulVec]
  simp only [contractK, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum]

public theorem strip_rank {s q D : ℕ} (h1 : 1 ≤ q) (hqs : q ≤ s)
    (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    (f0 : Fin (s - q) → Fin D) :
    let M := fun (c g : Fin (q-1) → Fin D) =>
      contractK 1 (h1.trans hqs) h1 a w
        (joinFin (show s-q ≤ s-1 by omega) f0 (c ∘ finCongr (by omega))) g
    star (∑ c, M c c) * (∑ c, M c c) ≤
      (D : ℂ) * ∑ c, ∑ g, star (M c g) * M c g := by
  intro M
  let e : Fin D ≃ (Fin 1 → Fin D) :=
    ⟨fun i _ => i, fun f => f 0, fun _ => rfl, fun f => by funext i; fin_cases i; rfl⟩
  refine HD7.trace_sq_le_rank_mul_hs
    (fun i c => a (joinTail (h1.trans hqs)
      (joinFin (show s-q ≤ s-1 by omega) f0 (c ∘ finCongr (by omega))) (e i)))
    (fun i g => star (w (joinHead h1 (e i) g))) M fun c g => ?_
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

public theorem strip_rank_avg {s q D : ℕ} (h1 : 1 ≤ q) (hqs : q ≤ s)
    (γ : Nat.Partition s) (β : Nat.Partition (s - q)) (μ : Nat.Partition (s - 1))
    (hh : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition γ))
    (hb : YoungDiagram.ofPartition β ≤ YoungDiagram.ofPartition μ)
    (hm : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition γ)
    (a : (Fin s → Fin D) → ℂ) (ha : centralProj (d := D) γ *ᵥ a = a)
    (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w) :
    let p := ((sliceWeight ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition μ).cells)
      ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition β).cells) / (q : ℚ) : ℚ) : ℂ)
    star p * p * markedNormSq q hqs le_rfl β a w ≤
      (D : ℂ) * (p * (spechtChar β 1 / spechtChar μ 1) *
        markedNormSq 1 (h1.trans hqs) h1 μ a w) := by
  classical
  intro p
  let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent β) * centralIdempotent γ *
    symIdemTail (Nat.sub_le s q)
  let E := blockLeftAlg (Nat.sub_le s 1) (centralIdempotent μ)
  let F (σ : Perm (Fin s)) := tensorAction (E * P) *ᵥ (permTensorMat (d := D) σ *ᵥ a)
  let z : Fin (q - q) → Fin D := Fin.elim0 ∘ finCongr (Nat.sub_self q)
  have hF := avg_perm_contractK_pieriTail_eq h1 hqs β μ γ hh hb hm a ha w hw
  have hG := avg_perm_contractK_pieriTail_eq le_rfl hqs β β γ hh le_rfl hh.1 a ha w hw
  have hp : blockLeftAlg (Nat.sub_le s q) (centralIdempotent β) * P = P := by
    simp only [P, ← mul_assoc, ← map_mul, centralIdempotent_mul_self]
  dsimp only at hF hG
  rw [Nat.choose_one_right] at hF
  have hg0 : (Finset.univ : Finset (Fin (q-q) → Fin D)) = {z} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i; exact absurd i.isLt (by omega)
  unfold P at hp
  rw [hp] at hG
  simp only [hg0, sum_singleton, sliceWeight, Finset.sdiff_self, prod_empty, prod_const_one,
    mul_one, Nat.choose_self,
    Nat.cast_one, div_one, Rat.cast_one, one_mul, div_self (spechtChar_one_ne_zero' β)] at hG
  rw [← hF, ← hG, mul_left_comm (star p * p), mul_left_comm (D : ℂ)]
  have hs0 : (0 : ℂ) ≤ (s.factorial : ℂ)⁻¹ := by
    rw [show ((s.factorial : ℂ)⁻¹) = ((((s.factorial : ℝ)⁻¹) : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.2 (inv_nonneg.2 (Nat.cast_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ hs0
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [sum_fin_eq_sum_joinFin (show s-q ≤ s-1 by omega), mul_sum, mul_sum]
  refine sum_le_sum fun f0 _ => ?_
  have h := strip_rank h1 hqs (F σ) w f0
  have htr := strip_trace_term h1 hqs γ β μ hh hb hm a w hw σ f0
  dsimp only at h htr
  rw [Nat.choose_one_right] at htr
  unfold F E P at h
  rw [htr, star_mul', mul_mul_mul_comm] at h
  refine h.trans_eq ?_
  congr 1
  let e : (Fin (q-1) → Fin D) ≃ (Fin ((s-1)-(s-q)) → Fin D) :=
    Equiv.arrowCongr (finCongr (by omega : (s-1)-(s-q) = q-1)).symm (Equiv.refl _)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

end Lieb.Durfee
