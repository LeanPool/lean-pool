/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Strict sign preservation on a closed solution interval

Source: §2.2, line 209, and §2.4, lines 269–280 of the source paper. This is the
scalar uniqueness argument needed to preserve the three strict defining inequalities.
-/

@[expose] public section

open Set
namespace Hilbert16

/-- A scalar cofactor equation preserves a strictly negative initial value, including
at the final endpoint. Source: §2.2, line 209 (expanded uniqueness argument).

Proof: If a nonnegative value occurred, continuity would supply a zero at an
intermediate time. Reverse the solution from that zero back to the initial time.
The continuous coefficient is bounded on the compact interval. Gronwall's zero
uniqueness theorem makes the reversed solution identically zero, contradicting the
strictly negative initial value. Only derivatives within the closed interval are used. -/
theorem scalarCofactorSign {f K : ℝ → ℝ} {b : ℝ}
    (hK : ContinuousOn K (Icc 0 b))
    (hf : ∀ t ∈ Icc 0 b, HasDerivWithinAt f (K t * f t) (Icc 0 b) t)
    (h0 : f 0 < 0) : ∀ t ∈ Icc 0 b, f t < 0 := by
  have hcont : ContinuousOn f (Icc 0 b) := fun t ht ↦ (hf t ht).continuousWithinAt
  intro t ht
  by_contra hneg
  have hseg : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc ht.1 (hcont.mono hseg)
    (show (0 : ℝ) ∈ Icc (f 0) (f t) from ⟨h0.le, le_of_not_gt hneg⟩)
  have hrb : r ≤ b := hr.2.trans ht.2
  have href (u : ℝ) (hu : u ∈ Icc 0 r) : r - u ∈ Icc 0 b :=
    ⟨sub_nonneg.mpr hu.2, (sub_le_self _ hu.1).trans hrb⟩
  let g : ℝ → ℝ := fun u ↦ f (r - u)
  have hg (u : ℝ) (hu : u ∈ Icc 0 r) :
      HasDerivWithinAt g ((-K (r - u)) * g u) (Icc 0 r) u := by
    simpa only [g, Function.comp_def, id_eq, mul_neg_one, neg_mul] using
      (hf (r - u) (href u hu)).comp u
        ((hasDerivAt_id u).const_sub r).hasDerivWithinAt href
  have hgc : ContinuousOn g (Icc 0 r) := fun u hu ↦ (hg u hu).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hK.comp (continuous_const.sub continuous_id).continuousOn href)
  have hright : ∀ u ∈ Ico 0 r,
      HasDerivWithinAt g ((-K (r - u)) * g u) (Ici u) u := by
    intro u hu
    apply (hg u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Icc_mem_nhdsGE hu.2)
      (Icc_subset_Icc hu.1 le_rfl)
  have hzero : g 0 = 0 := by simpa [g] using hfr
  have hgr := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hgc hright hzero
    (fun u hu ↦ show ‖-K (r - u) * g u‖ ≤ M * ‖g u‖ by
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right (hM u ⟨hu.1, hu.2.le⟩) (norm_nonneg _))
    r ⟨hr.1, le_rfl⟩
  exact h0.ne (by simpa [g] using hgr)

end Hilbert16
