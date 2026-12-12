/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileForceRecipientMultiplicity
public import LeanPool.C173.C173NativeProfileFourTimeKernelNative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Local transformed-force recipient expansion at the literal six K4 edges -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace C173.Call47

open SpringProfile

/-- Self is the physical mean α. An edge recipient uses its actual
unshifted dark rate, in the literal Appendix E ordering of the six edges. -/
def nativeProfileRecipientRate (α : ℝ) (rate : Fin 6 → ℝ) (i j : Fin 4) : ℝ :=
  if i = j then α else
    ∑ e : Fin 6, if (edgeStart e = i ∧ edgeEnd e = j) ∨
      (edgeEnd e = i ∧ edgeStart e = j) then rate e else 0

private def localRecipientEdgePower (rate : Fin 6 → ℝ) (e : Fin 6) (i j : Fin 4) : ℝ :=
  if edgeStart e = i then rate e^(if j = edgeEnd e then 1 else 0 : ℕ) else
    if edgeEnd e = i then rate e^(if j = edgeStart e then 1 else 0 : ℕ) else 1

private theorem localRecipientEdgePower_prod (rate : Fin 6 → ℝ) (p : Fin 4 → Fin 4) (e : Fin 6) :
    (∏ i : Fin 4, localRecipientEdgePower rate e i (p i)) =
      rate e^(if p (edgeStart e) = edgeEnd e then 1 else 0 : ℕ)*
      rate e^(if p (edgeEnd e) = edgeStart e then 1 else 0 : ℕ) := by
  fin_cases e <;> simp [localRecipientEdgePower,edgeStart,edgeEnd,Fin.prod_univ_succ] <;> rfl

private theorem localRecipientRate_factor (α : ℝ) (rate : Fin 6 → ℝ) (i j : Fin 4) :
    α^(if j = i then 1 else 0 : ℕ) * (∏ e, localRecipientEdgePower rate e i j) =
      nativeProfileRecipientRate α rate i j := by
  fin_cases i <;> fin_cases j <;>
    simp [localRecipientEdgePower,nativeProfileRecipientRate,edgeStart,edgeEnd,
      Fin.prod_univ_succ,Fin.sum_univ_succ]

/-- The sole transformed leg at each of the four centers contributes
either its original mean α or the dark rate of its actual chosen
incident edge, and no other center controls that factor. -/
theorem nativeProfile_force_modal_recipient_factor (α : ℝ) (rate : Fin 6 → ℝ)
    (p : Fin 4 → Fin 4) :
    (∏ i, α^(if p i = i then 1 else 0 : ℕ)) *
      (∏ e, rate e^(if p (edgeStart e) = edgeEnd e then 1 else 0 : ℕ) *
        rate e^(if p (edgeEnd e) = edgeStart e then 1 else 0 : ℕ)) =
      ∏ i, nativeProfileRecipientRate α rate i (p i) := by
  simp_rw [← localRecipientEdgePower_prod rate p]
  rw [Finset.prod_comm,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ ↦ localRecipientRate_factor α rate i (p i))

/-- The center sum in the frozen E8 kernel is exactly the sum over its
four original recipients, with each of the three incident edges once. -/
theorem nativeProfile_force_recipient_rate_sum (α : ℝ) (rate : Fin 6 → ℝ) (i : Fin 4) :
    (∑ j, nativeProfileRecipientRate α rate i j) =
      α + ∑ e, if edgeStart e = i ∨ edgeEnd e = i then rate e else 0 := by
  fin_cases i <;> simp [nativeProfileRecipientRate,edgeStart,edgeEnd,Fin.sum_univ_succ] <;> ring

/-- Combined multiplicity and displacement-derivative rate product
for an arbitrary assignment of rates to the six physical K4 edges. -/
theorem nativeProfile_force_modal_recipient_sum (α : ℝ) (rate : Fin 6 → ℝ) :
    (∑ ρ : NativeProfileForceRecipients,
      (∏ i, α^(if ρ i 3 = i then 1 else 0 : ℕ)) *
        (∏ e, rate e^(if ρ (edgeStart e) 3 = edgeEnd e then 1 else 0 : ℕ) *
          rate e^(if ρ (edgeEnd e) 3 = edgeStart e then 1 else 0 : ℕ))) =
      (6:ℝ)^4 * ∏ i : Fin 4, (α + ∑ e : Fin 6,
        if edgeStart e = i ∨ edgeEnd e = i then rate e else 0) := by
  calc
    _ = ∑ ρ : NativeProfileForceRecipients, ∏ i, nativeProfileRecipientRate α rate i (ρ i 3) :=
      Finset.sum_congr rfl (fun ρ _ ↦
        nativeProfile_force_modal_recipient_factor α rate (fun i ↦ ρ i 3))
    _ = _ := by
      rw [nativeProfile_force_recipient_weight_sum]
      simp only [nativeProfile_force_recipient_rate_sum]

end C173.Call47
