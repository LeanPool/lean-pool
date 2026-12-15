/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.Separation.Hausdorff

/-! # The oriented endpoint rays of the reference connection

Source: §2.3, lines 232–249 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
The compact embedded arc identifies the parameter limits of its complete trajectory.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Melnikov.ConnectionData

/-- The normalized displacement along the reference orbit tends to its oriented
endpoint tangent. Source: §2.3, lines 232–249, expanding the endpoint-ray convention.

Proof: choose the unique interior arc parameter of each orbit point. The inverse of
an injective continuous map on the compact interval is continuous, so these parameters
tend to the appropriate endpoint. The derivative-as-slope limit, normalized at the
nonzero endpoint derivative, gives the claimed limit. The scalar in the secant is
positive at zero and negative at one, accounting for the incoming minus sign. -/
theorem gamma_endpoint_ray {I : Type*} [Fintype I] (D : ConnectionData I)
    {a : ℝ} (ha : a = 0 ∨ a = 1) {l : Filter ℝ}
    (hlim : Tendsto D.gamma l (𝓝 (D.curve a))) :
    Tendsto (fun t ↦ ‖D.gamma t - D.curve a‖⁻¹ • (D.gamma t - D.curve a)) l
      (𝓝 (if a = 0 then ‖deriv D.curve a‖⁻¹ • deriv D.curve a
        else -(‖deriv D.curve a‖⁻¹ • deriv D.curve a))) := by
  classical
  have haI : a ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> norm_num
  have hpre (t : ℝ) : ∃ r ∈ Ioo (0 : ℝ) 1, D.curve r = D.gamma t := by
    have hm := mem_range_self t (f := D.gamma)
    rw [D.gamma_range] at hm
    exact hm
  let p : ℝ → Icc (0 : ℝ) 1 := fun t ↦
    ⟨Function.invFunOn D.curve (Ioo 0 1) (D.gamma t),
      Ioo_subset_Icc_self (Function.invFunOn_mem (hpre t))⟩
  have hp (t : ℝ) : (p t : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ D.curve (p t) = D.gamma t :=
    ⟨Function.invFunOn_mem (hpre t), Function.invFunOn_eq (hpre t)⟩
  have hc := D.curve_smooth.continuousOn.mono D.interval_subset_arcDomain
  have hgp : Tendsto (fun t ↦ D.curve (p t)) l (𝓝 (D.curve a)) :=
    hlim.congr (fun t ↦ (hp t).2.symm)
  have hplim : Tendsto p l (𝓝 (⟨a, haI⟩ : Icc (0 : ℝ) 1)) :=
    (hc.domRestrict.isClosedEmbedding D.curve_injective.injective).tendsto_nhds_iff.mpr hgp
  have hval : Tendsto (fun t ↦ (p t : ℝ)) l (𝓝 a) :=
    continuous_subtype_val.continuousAt.tendsto.comp hplim
  have hne : ∀ᶠ t in l, (p t : ℝ) ≠ a := Filter.Eventually.of_forall fun t ↦ by
    rcases ha with rfl | rfl
    · exact ne_of_gt (hp t).1.1
    · exact ne_of_lt (hp t).1.2
  have hd := ((D.curve_smooth.contDiffAt (D.arcDomain_open.mem_nhds
    (D.interval_subset_arcDomain haI))).differentiableAt (by simp)).hasDerivAt
  have hs := hd.tendsto_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨hval, hne⟩)
  have hn := (hs.norm.inv₀ (norm_ne_zero_iff.mpr (D.curve_regular a haI))).smul hs
  change Tendsto (fun t ↦ NormedSpace.normalize (D.gamma t - D.curve a)) l _
  rcases ha with rfl | rfl
  · simp only [ite_true]
    apply hn.congr
    intro t
    change NormedSpace.normalize (slope D.curve 0 (p t)) = _
    rw [slope_def_module, sub_zero,
      NormedSpace.normalize_smul_of_pos (inv_pos.mpr (hp t).1.1), (hp t).2]
  · simp only [one_ne_zero, ite_false]
    apply hn.neg.congr
    intro t
    change -NormedSpace.normalize (slope D.curve 1 (p t)) = _
    rw [slope_def_module,
      NormedSpace.normalize_smul_of_neg (inv_lt_zero.mpr (sub_neg.mpr (hp t).1.2)),
      neg_neg, (hp t).2]

end Hilbert16.Melnikov.ConnectionData
