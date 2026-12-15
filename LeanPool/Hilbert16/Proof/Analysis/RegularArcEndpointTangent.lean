/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.Separation.Hausdorff

/-! # The tangent ray at the endpoint of an embedded arc

Source: the endpoint identification implicit in §2.3, lines 217–250 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
This supplies the general topological and differential argument for
`G08_SourceConnectionRayAlignment`. DAG: `G08_RegularArcEndpointTangent`.
-/

@[expose] public section

noncomputable section
open Set Filter NormedSpace
open scoped Topology

namespace Hilbert16

/-- If the open image of one arc lies in that of a compact embedded arc, their
nonzero endpoint derivatives have the same direction at a shared labeled endpoint.

Source: §2.3, lines 217–250, expanding the implicit endpoint-ray identification.
Proof: choose parameters in the second arc for interior points of the first. The
compact embedding of the second arc implies these parameters tend to the matching
endpoint. Normalize the derivative-as-slope limits along both parameter paths. On
the interior the secant scalar has a fixed sign (positive at zero, negative at one),
so the normalized chords agree and uniqueness of limits identifies the tangents.
No differentiability of the parameter change at the endpoint is used. -/
theorem regular_arc_endpoint_tangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a : ℝ} {v w : E}
    (ha : a = 0 ∨ a = 1)
    (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hgi : InjOn g (Icc (0 : ℝ) 1))
    (himage : f '' Ioo (0 : ℝ) 1 ⊆ g '' Ioo (0 : ℝ) 1)
    (heq : f a = g a)
    (hf : HasDerivAt f v a) (hdg : HasDerivAt g w a)
    (hv : v ≠ 0) (hw : w ≠ 0) :
    ‖v‖⁻¹ • v = ‖w‖⁻¹ • w := by
  classical
  have haI : a ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> norm_num
  let l := 𝓝[Ioo (0 : ℝ) 1] a
  have hl : NeBot l := by
    rcases ha with rfl | rfl
    · exact left_nhdsWithin_Ioo_neBot zero_lt_one
    · exact right_nhdsWithin_Ioo_neBot zero_lt_one
  have hpre (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ∃ t ∈ Ioo (0 : ℝ) 1, g t = f r := himage (mem_image_of_mem f hr)
  let p : ℝ → Icc (0 : ℝ) 1 := fun r ↦
    if hr : r ∈ Ioo (0 : ℝ) 1 then
      ⟨Function.invFunOn g (Ioo 0 1) (f r),
        Ioo_subset_Icc_self (Function.invFunOn_mem (hpre r hr))⟩
    else ⟨a, haI⟩
  have hp (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      (p r : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ g (p r) = f r := by
    simp only [p, dite_eq_left hr]
    exact ⟨Function.invFunOn_mem (hpre r hr), Function.invFunOn_eq (hpre r hr)⟩
  have hi : ∀ᶠ r in l, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hgp : Tendsto (fun r ↦ g (p r)) l (𝓝 (g a)) := by
    rw [← heq]
    exact (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hi.mono fun r hr ↦ (hp r hr).2.symm)
  have hpcont : Tendsto p l (𝓝 (⟨a, haI⟩ : Icc (0 : ℝ) 1)) :=
    (hg.domRestrict.isClosedEmbedding hgi.injective).tendsto_nhds_iff.mpr hgp
  have hplim : Tendsto (fun r ↦ (p r : ℝ)) l (𝓝 a) :=
    continuous_subtype_val.continuousAt.tendsto.comp hpcont
  have hnorm {c : ℝ → E} {z : E} (hc : HasDerivAt c z a) (hz : z ≠ 0)
      {u : ℝ → ℝ} (hu : Tendsto u l (𝓝 a))
      (hui : ∀ᶠ r in l, u r ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun r ↦ normalize (c (u r) - c a)) l
        (𝓝 (if a = 0 then normalize z else -normalize z)) := by
    have hune : ∀ᶠ r in l, u r ≠ a := hui.mono fun r hr ↦ by
      rcases ha with rfl | rfl
      · exact ne_of_gt hr.1
      · exact ne_of_lt hr.2
    have hs := hc.tendsto_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨hu, hune⟩)
    have hn : Tendsto (fun r ↦ normalize (slope c a (u r))) l (𝓝 (normalize z)) :=
      (hs.norm.inv₀ (norm_ne_zero_iff.mpr hz)).smul hs
    rcases ha with rfl | rfl
    · simp only [ite_true]
      apply hn.congr'
      filter_upwards [hui] with r hr
      simp only [slope_def_module, sub_zero]
      exact normalize_smul_of_pos (inv_pos.mpr hr.1) _
    · simp only [one_ne_zero, ite_false]
      apply hn.neg.congr'
      filter_upwards [hui] with r hr
      rw [slope_def_module, normalize_smul_of_neg (inv_lt_zero.mpr (sub_neg.mpr hr.2))]
      exact neg_neg _
  have hnf := hnorm hf hv (show Tendsto (fun r : ℝ ↦ r) l (𝓝 a) from
    nhdsWithin_le_nhds) hi
  have hng := hnorm hdg hw hplim (hi.mono fun r hr ↦ (hp r hr).1)
  have hng' : Tendsto (fun r ↦ normalize (f r - f a)) l
      (𝓝 (if a = 0 then normalize w else -normalize w)) := hng.congr' (by
    filter_upwards [hi] with r hr
    rw [(hp r hr).2, heq])
  have h := tendsto_nhds_unique hnf hng'
  rcases ha with rfl | rfl
  · simpa only [ite_true, NormedSpace.normalize] using h
  · simpa only [one_ne_zero, ite_false, neg_inj, NormedSpace.normalize] using h

end Hilbert16
