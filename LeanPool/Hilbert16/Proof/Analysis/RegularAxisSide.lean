/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.IntermediateValue

/-! # Propagation of a transverse sign along a regular zero axis

Source: manuscript §2.1, lines 185–193, and §2.4, lines 253–274.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- A regular defining function vanishing on the positive horizontal axis has
negative transverse derivative everywhere on that axis if it is negative on the
positive vertical axis. Source: §2.4, orientation of the supplied saddle chart.
Proof: right difference quotients give a zero horizontal derivative. Regularity
makes the vertical derivative nonzero. At the origin the negative vertical values
give a nonpositive, hence negative derivative. Continuity and the intermediate
value theorem propagate that sign along the connected horizontal interval. -/
theorem regularAxisSide {f : (ℝ × ℝ) → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Ioo (-R) R ×ˢ Ioo (-R) R))
    (hzero : ∀ a ∈ Ico (0 : ℝ) R, f (a, 0) = 0)
    (hnz : ∀ a ∈ Ico (0 : ℝ) R, fderiv ℝ f (a, 0) ≠ 0)
    (hneg : ∀ᶠ b in 𝓝[>] (0 : ℝ), f (0, b) < 0) :
    ∀ a ∈ Ico (0 : ℝ) R, fderiv ℝ f (a, 0) (0, 1) < 0 := by
  have hmem (a : ℝ) (ha : a ∈ Ico (0 : ℝ) R) :
      (a, 0) ∈ Ioo (-R) R ×ˢ Ioo (-R) R := by
    exact ⟨⟨by linarith [ha.1], ha.2⟩, neg_neg_of_pos hR, hR⟩
  have hdiff (a : ℝ) (ha : a ∈ Ico (0 : ℝ) R) :=
    (hf.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hmem a ha))).differentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hfirst (a : ℝ) (ha : a ∈ Ico (0 : ℝ) R) :
      fderiv ℝ f (a, 0) (1, 0) = 0 := by
    have hd := (hdiff a ha).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a (0 : ℝ)))
    apply tendsto_nhds_unique hd.tendsto_slope_zero_right
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha.2)] with t ht
    have ht' : a + t ∈ Ico (0 : ℝ) R := ⟨by linarith [ha.1, ht.1], by linarith [ht.2]⟩
    simp [hzero a ha, hzero (a + t) ht']
  have hsecond (a : ℝ) (ha : a ∈ Ico (0 : ℝ) R) :
      fderiv ℝ f (a, 0) (0, 1) ≠ 0 := by
    intro he
    apply hnz a ha
    apply ContinuousLinearMap.ext
    intro w
    have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
    rw [hw, map_add, map_smul, map_smul, hfirst a ha, he]
    simp
  have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) R := ⟨le_rfl, hR⟩
  have h0neg : fderiv ℝ f (0, 0) (0, 1) < 0 := by
    have hd := (hdiff 0 h0mem).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0))
    have hle : fderiv ℝ f (0, 0) (0, 1) ≤ 0 := by
      apply le_of_tendsto hd.tendsto_slope_zero_right
      filter_upwards [hneg, self_mem_nhdsWithin] with b hb hbpos
      simp only [Function.comp_def, zero_add, hzero 0 h0mem, sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hbpos)) hb.le
    exact lt_of_le_of_ne hle (hsecond 0 h0mem)
  have hc : ContinuousOn (fun a ↦ fderiv ℝ f (a, 0) (0, 1)) (Ico (0 : ℝ) R) := by
    exact ((hf.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) (by simp)).comp
      (continuous_id.prodMk continuous_const).continuousOn hmem).clm_apply continuousOn_const
  intro a ha
  by_contra! hnonneg
  obtain ⟨b, hb, he⟩ := isPreconnected_Ico.intermediate_value h0mem ha hc
    (show (0 : ℝ) ∈ Icc (fderiv ℝ f (0, 0) (0, 1))
      (fderiv ℝ f (a, 0) (0, 1)) from ⟨h0neg.le, hnonneg⟩)
  exact hsecond b hb he

/-- The vertical-axis version of `regularAxisSide`, obtained by exchanging
the coordinates. Source: §2.4, outgoing-face orientation. -/
theorem regularAxisSide_vertical {f : (ℝ × ℝ) → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Ioo (-R) R ×ˢ Ioo (-R) R))
    (hzero : ∀ a ∈ Ico (0 : ℝ) R, f (0, a) = 0)
    (hnz : ∀ a ∈ Ico (0 : ℝ) R, fderiv ℝ f (0, a) ≠ 0)
    (hneg : ∀ᶠ b in 𝓝[>] (0 : ℝ), f (b, 0) < 0) :
    ∀ a ∈ Ico (0 : ℝ) R, fderiv ℝ f (0, a) (1, 0) < 0 := by
  let S := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hmem (a : ℝ) (ha : a ∈ Ico (0 : ℝ) R) :
      (0, a) ∈ Ioo (-R) R ×ˢ Ioo (-R) R := by
    exact ⟨⟨neg_neg_of_pos hR, hR⟩, by linarith [ha.1], ha.2⟩
  have hd (a : ℝ) (ha : a ∈ Ico (0 : ℝ) R) :
      fderiv ℝ (f ∘ S) (a, 0) =
        (fderiv ℝ f (0, a)).comp (S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    have hfd := (hf.contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hmem a ha))).differentiableAt (by simp)
    exact (hfd.hasFDerivAt.comp (a, 0) S.hasFDerivAt).fderiv
  have hs : ContDiffOn ℝ ∞ (f ∘ S) (Ioo (-R) R ×ˢ Ioo (-R) R) :=
    hf.comp S.contDiff.contDiffOn (fun _ hz ↦ ⟨hz.2, hz.1⟩)
  have hsnz (a : ℝ) (ha : a ∈ Ico (0 : ℝ) R) :
      fderiv ℝ (f ∘ S) (a, 0) ≠ 0 := by
    rw [hd a ha]
    intro he
    apply hnz a ha
    apply ContinuousLinearMap.ext
    intro w
    have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (S.symm w)) he
    change fderiv ℝ f (0, a) (S (S.symm w)) = 0 at hh
    simpa only [S.apply_symm_apply, zero_apply] using hh
  intro a ha
  have hh := regularAxisSide hR hs hzero hsnz hneg a ha
  rw [hd a ha] at hh
  exact hh

end Hilbert16
