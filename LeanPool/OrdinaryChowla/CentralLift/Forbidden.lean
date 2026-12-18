/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Gates
public import LeanPool.OrdinaryChowla.Lift.Average

/-! # Marked labels and symmetric edge choices -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {α ι : Type*} {F : System α ι} {E : Edges α} {σ θ ξ a Y : ℝ} {U : Finset α}

namespace Marked
variable (M : Marked F)

/-- The estimate takes account of both labels at each vertex. Reversal
then excludes both labels at each endpoint. -/
def Few : Prop := ∀ x, 2 * ((M.bad x).card : ℝ) ≤ F.N ^ ((9 : ℝ) / 10)

variable [Fintype α] [DecidableEq α]

/-- Arcs with at least one prime label exceptional at the initial vertex. -/
def forbidden (E : Edges α) : Finset (Arc α) :=
  univ.biUnion fun x => ((row E univ x).filter fun a =>
    a.2.1 ∈ M.bad x ∨ a.2.2 ∈ M.bad x).image (Prod.mk x)

@[simp] lemma mem_forbidden {x y : α} {p q : ℕ} :
    (x, y, p, q) ∈ M.forbidden E ↔ (p, q) ∈ E x y ∧ (p ∈ M.bad x ∨ q ∈ M.bad x) := by
  simp [forbidden]

lemma forbidden_count (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few) :
    ((M.forbidden E).card : ℝ) ≤ F.weak * Fintype.card α * F.N ^ 2 := by
  have hN := h.ready.pos
  have hpow : F.N ^ ((9 : ℝ) / 10) * F.N ≤ F.weak * F.N ^ 2 := by
    unfold System.weak Frame.weak
    change _ ≤ F.N ^ ((-1 : ℝ) / 10000) * F.N ^ 2
    rw [show F.N ^ ((9 : ℝ) / 10) * F.N = F.N ^ ((9 : ℝ) / 10 + 1) by
      rw [Real.rpow_add hN, Real.rpow_one],
      ← Real.rpow_two F.N, ← Real.rpow_add hN]
    exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : α, F.weak * F.N ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      refine (Nat.cast_le.mpr card_image_le).trans ?_
      let T := (row E univ x).filter fun a => a.2.1 ∈ M.bad x ∨ a.2.2 ∈ M.bad x
      have hle := (F.labelling he).delete_cost univ x (M.bad x) (M.bad x) false T
        (filter_subset _ _) (fun z hz => (mem_filter.mp hz).2.imp_right Or.inl)
      apply (Nat.cast_le.mpr hle).trans
      simp only [Bool.toNat_false, add_zero, Nat.cast_mul, ← two_mul]
      exact (mul_le_mul_of_nonneg_right (hf x) hN.le).trans hpow
    _ = _ := by simp;ring

lemma all_gates (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, M.forbidden E ⊆ D r) ∧
      (∀ r, ∀ i ≤ 10, ∀ V, F.Gate E (remove E (D r)) V r ξ (F.radii F.initial i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 45 * ξ * Fintype.card α * F.N ^ 3 := by
  obtain ⟨D, hg, hcount⟩ := h.all_gates he hξ
  refine ⟨fun r => D r ∪ M.forbidden E, fun _ => subset_union_right, ?_, ?_⟩
  · intro r i hi V
    apply hg r i hi _ _ V
    rintro x y ⟨p, q⟩ hz
    obtain ⟨h₁, h₂, h₃⟩ := mem_remove.mp hz
    exact mem_remove.mpr ⟨h₁, fun h => h₂ (mem_union_left _ h), fun h => h₃ (mem_union_left _ h)⟩
  · calc
      _ ≤ ∑ r ∈ F.P, ((D r).card + ((M.forbidden E).card : ℝ)) :=
        sum_le_sum fun _ _ => by exact_mod_cast card_union_le _ _
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        have hf' := (M.forbidden_count h he hf).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg _))
            (sq_nonneg _))
        apply (add_le_add hcount (mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg _))).trans
        exact le_of_eq (by unfold System.N System.P Frame.N;ring)

end Marked
end Chowla.CentralLift
