/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call08Witness
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact all-bulk four-time coefficient on the full physical cube -/
@[expose] public section
noncomputable section
open Set
namespace C173.Call47

open C173.SpringProfile C173.Call08

/-- The signed edge-color sum in the all-bulk part of Appendix E, at
the original trap and spring rates, with the thermal prefactor held
outside. Each of the six edges retains its absolute time gap. -/
def nativeProfileFourTimeKernel (α κ : ℝ) (t : Fin 4 → ℝ) : ℝ :=
  ∑ color : Fin 6 → Bool, physicalCoefficient α κ color *
    Real.exp (-(∑ e : Fin 6,
      darkRate α κ (color e)*|t (edgeEnd e)-t (edgeStart e)|))

/-- The actual four-time kernel is continuous, including at repeated
dates; strict ordering is needed only for the nonvanishing witness. -/
theorem nativeProfile_four_time_kernel_continuous (α κ : ℝ) :
    Continuous (nativeProfileFourTimeKernel α κ) := by
  unfold nativeProfileFourTimeKernel
  fun_prop

/-- For positive physical rates and horizon the exact four-time
coefficient is nonzero at four strictly ordered interior dates. The
point is an explicit translation of the already certified equally
spaced witness; no approximation or sign assumption is used. -/
theorem nativeProfile_four_time_kernel_interior_nonzero {α κ H : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hH : 0 < H) :
    ∃ t : Fin 4 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ioo 0 H) ∧
      nativeProfileFourTimeKernel α κ t ≠ 0 := by
  obtain ⟨s,hs,hK⟩ := physical_four_time_nonzero hα hκ hH
  let t (i : Fin 4) := H/8 + (i.val:ℝ)*s
  refine ⟨t,?_,?_,?_⟩
  · intro i j hij
    have h : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
    exact add_lt_add_right (mul_lt_mul_of_pos_right h hs.1) _
  · intro i
    have hi : (i.val:ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
    have hIp : 0 ≤ (i.val:ℝ) := by positivity
    exact ⟨add_pos_of_pos_of_nonneg (by positivity : 0 < H/8) (mul_nonneg hIp hs.1.le),
      (add_le_add_right (mul_le_mul_of_nonneg_right hi hs.1.le)
        (H/8)).trans_lt (by linarith [hs.2])⟩
  have hEdge (e : Fin 6) : edgeStart e ≤ edgeEnd e := by fin_cases e <;> decide
  unfold nativeProfileFourTimeKernel
  convert hK using 1
  apply Finset.sum_congr rfl
  intro color _
  have hE (e : Fin 6) : |t (edgeEnd e)-t (edgeStart e)| = gap e*s := by
    have he : ((edgeStart e).val:ℝ) ≤ (edgeEnd e).val := by exact_mod_cast (hEdge e)
    have ht : t (edgeStart e) ≤ t (edgeEnd e) :=
      add_le_add_right (mul_le_mul_of_nonneg_right he hs.1.le) _
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    unfold t gap
    ring
  simp_rw [hE]
  unfold fourTimeSlope
  rw [neg_mul,Finset.sum_mul]
  congr 3
  apply Finset.sum_congr rfl
  intro e _
  ring

end C173.Call47
