/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileForceRecipientRowFactor
public import LeanPool.C173.C173NativeProfileForceModalRecipients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The actual original surviving force polynomial equals the physical E8 kernel -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace C173.Call47

open Call35 Call40 Call41 SpringProfile Pathwise

private theorem recipient_tag_flag (ρ : NativeProfileForceRecipients) (i j : Fin 4) :
    nativeProfileRecipientTag ρ i j = (i, decide (ρ i 3 = j)) := by
  have hp : (ρ i).symm j = 3 ↔ ρ i 3 = j := (ρ i).symm_apply_eq.trans eq_comm
  simp [nativeProfileRecipientTag, nativeProfileForceOccurrenceTag, hp]

private theorem physical_adjacency_color_swap {H : ℝ} (α κ T : ℝ) (t : Fin 4 → Horizon H)
    (x y : Fin 4 × Bool) :
    nativeProfilePhysicalColor α κ T t .adjacency x y = nativeProfilePhysicalColor α κ T t
      .adjacency y x := by
  unfold nativeProfilePhysicalColor Call38.temporal
  rw [abs_sub_comm (t y.1 : ℝ) (t x.1 : ℝ)]
  ring

private def physicalForceBase (α κ T : ℝ) (t : Fin 4 → ℝ) (e : Fin 6) (b : Bool) : ℝ :=
  T * ((if b then (-1 : ℝ) else 1)/(4 * darkRate α κ b))*
    Real.exp (-darkRate α κ b*|t (edgeEnd e)-t (edgeStart e)|)

private def physicalForceEdgePower (rate : Fin 6 → ℝ) (ρ : NativeProfileForceRecipients)
    (e : Fin 6) : ℝ :=
  rate e ^ (if ρ (edgeStart e) 3 = edgeEnd e then 1 else 0 : ℕ) *
    rate e ^ (if ρ (edgeEnd e) 3 = edgeStart e then 1 else 0 : ℕ)

private def physicalForceMeanPower (α : ℝ) (ρ : NativeProfileForceRecipients) : ℝ :=
  ∏ i, α ^ (if ρ i 3 = i then 1 else 0 : ℕ)

private theorem physical_force_modal_readback {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (T : ℝ)
    {H : ℝ} (t : Fin 4 → Horizon H) (ρ : NativeProfileForceRecipients) (e : Fin 6) :
    nativeProfilePhysicalColor α κ T t .adjacency
      (nativeProfileRecipientTag ρ (edgeStart e) (edgeEnd e))
      (nativeProfileRecipientTag ρ (edgeEnd e) (edgeStart e)) =
      ∑ b : Bool, physicalForceBase α κ T (fun i ↦ (t i : ℝ)) e b *
        physicalForceEdgePower (fun _ ↦ darkRate α κ b) ρ e := by
  have hA : α + 4 * κ ≠ 0 := by positivity
  have hB : α + 8 * κ ≠ 0 := by positivity
  rw [recipient_tag_flag, recipient_tag_flag]
  simp only [nativeProfilePhysicalColor, Call38.temporal, Call38.darkRate, physicalForceBase,
    physicalForceEdgePower, Fintype.sum_bool, darkRate, Bool.false_eq_true, ite_false, ite_true,
    decide_eq_true_eq]
  by_cases hL : ρ (edgeStart e) 3 = edgeEnd e <;>
    by_cases hR : ρ (edgeEnd e) 3 = edgeStart e <;>
    simp [hL, hR] <;> field_simp <;> ring

private theorem physical_force_mean_readback {H : ℝ} (α : ℝ) (y : Call34.BrightPath H)
    (t : Fin 4 → Horizon H) (ρ : NativeProfileForceRecipients) :
    (∏ i, nativeProfilePhysicalMean α y t (nativeProfileRecipientTag ρ i i)) =
      ((∏ i, y (t i))/16 ^ 4) * physicalForceMeanPower α ρ := by
  have hre (i : Fin 4) : nativeProfilePhysicalMean α y t (nativeProfileRecipientTag ρ i i) =
      α ^ (if ρ i 3 = i then 1 else 0 : ℕ) * (y (t i)/16) := by
    rw [recipient_tag_flag]
    simp [nativeProfilePhysicalMean]
  simp_rw [hre]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
      physicalForceMeanPower, mul_comm]

private theorem physical_force_base_product (α κ T : ℝ) (t : Fin 4 → ℝ) (b : Fin 6 → Bool) :
    (∏ e, physicalForceBase α κ T t e (b e)) =
      T ^ 6 * (∏ e, (if b e then (-1 : ℝ) else 1)/(4 * darkRate α κ (b e)))*
       Real.exp (-(∑ e, darkRate α κ (b e)*|t (edgeEnd e)-t (edgeStart e)|)) := by
  simp only [physicalForceBase, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  simp only [neg_mul]

/-- The original all-force visible tagged Wick weight (before the
common 192 graph factor, four physical 1/(2T) weights and 1/24 Taylor
factor) is the literal Appendix E kernel times the four unstandardized
observations and exact thermal and occurrence prefactor. -/
theorem nativeProfile_four_visible_physical_force_kernel {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (T : ℝ)
    {H : ℝ} (t : Fin 4 → Horizon H) (y : Call34.BrightPath H) :
    let k : Fin 4 → VertexKind := fun _ ↦ .force
    let xs := tupleLegs k
    sumRows (rowValue (nativeProfilePhysicalMean α y t) (nativeProfilePhysicalColor α κ T t))
      ((coloredRows xs.length xs).filter (fun r ↦
        @decide (nativeProfileFourVisibleTagged r) (Classical.propDecidable _))) =
      (T ^ 6 * (6 : ℝ) ^ 4/16 ^ 4) * (∏ i, y (t i)) * nativeProfileFourTimeKernel α κ (fun i
        ↦ (t i : ℝ)) := by
  classical
  dsimp only
  rw [nativeProfile_four_visible_tagged_reindex]
  let Y := (∏ i, y (t i))/16 ^ 4
  let B (b : Fin 6 → Bool) := ∏ e, physicalForceBase α κ T (fun i ↦ (t i : ℝ)) e (b e)
  let U (ρ : NativeProfileForceRecipients) (b : Fin 6 → Bool) :=
    physicalForceMeanPower α ρ * ∏ e, physicalForceEdgePower (fun e ↦ darkRate α κ (b e)) ρ e
  have hOne (ρ : NativeProfileForceRecipients) :
      rowValue (nativeProfilePhysicalMean α y t) (nativeProfilePhysicalColor α κ T t)
        (nativeProfileForceTaggedRow (nativeProfileForceRecipientEquiv ρ).val) =
        ∑ b : Fin 6 → Bool, Y * B b * U ρ b := by
    rw [nativeProfile_force_recipient_row_factor ρ _ _ (physical_adjacency_color_swap α κ T t),
      physical_force_mean_readback]
    simp_rw [physical_force_modal_readback hα hκ T t ρ]
    rw [Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold Y B U
    dsimp only [physicalForceEdgePower]
    simp only [Finset.prod_mul_distrib]
    ring
  have hColors (b : Fin 6 → Bool) :
      (∑ ρ : NativeProfileForceRecipients, U ρ b) =
        (6 : ℝ) ^ 4 * ∏ i : Fin 4, (α + ∑ e : Fin 6,
          if edgeStart e = i ∨ edgeEnd e = i then darkRate α κ (b e) else 0) := by
    exact nativeProfile_force_modal_recipient_sum α (fun e ↦ darkRate α κ (b e))
  simp_rw [hOne]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hColors]
  unfold nativeProfileFourTimeKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [Y, B]
  rw [physical_force_base_product]
  unfold C173.Call08.physicalCoefficient
  ring

end C173.Call47
