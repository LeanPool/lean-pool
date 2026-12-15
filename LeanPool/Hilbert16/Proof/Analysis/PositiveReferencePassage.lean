/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ScalarPowerBarrier
public import LeanPool.Hilbert16.Proof.Analysis.CompactTrappedContinuation

/-! # A positive reference passage up to the exit
Source: corrected forward passage, manuscript §2.4, lines 265–267;
`coord/PROOF_ROUTE.md`, Section 2 item 4. -/

@[expose] public section

open Set
open scoped ContDiff
namespace Hilbert16

/-- Construct a full positive reference orbit before invoking smooth dependence.
Source: manuscript §2.4, lines 265–267, expanded by the corrected proof route.
Proof: on the positive-time domain use the compact rectangle
`[s,1] × [s^(R+M),1]` in time-state coordinates. The scalar power barrier traps every
existing initial segment there, because `s/y ≥ s` and `R+M > 0`. Apply compact trapped
continuation, restrict the resulting smooth solution to `[s,1]`, and use the positive
lower edge of the rectangle. No full reference orbit is an input.
-/
theorem positiveReferencePassage
    (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω)
    (hbox : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ Ω)
    (E : ℝ → ℝ → ℝ)
    (hE : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ E z.1 z.2) Ω)
    (r R M c : ℝ) (hr : 0 < r) (hrR : r ≤ R) (hM : 0 ≤ M) (hc : 0 < c)
    (hrate : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, c ≤ r - E x y)
    (herror : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |E x y| ≤ M * x * y)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ z : ℝ → ℝ, ContinuousOn z (Icc s 1) ∧ z s = 1 ∧
      (∀ y ∈ Icc s 1, 0 < z y ∧ (z y, y) ∈ Ω) ∧
      (∀ y ∈ Ioo s 1, HasDerivAt z (z y * (-r + E (z y) y) / y) y) := by
  let O : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ (z.2, z.1) ∈ Ω}
  let F : ℝ → ℝ → ℝ := fun y x ↦ x * (-r + E x y) / y
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      (hΩ.preimage (continuous_snd.prodMk continuous_fst))
  have hEs : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ E z.2 z.1) O :=
    hE.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun z hz ↦ hz.2)
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) O :=
    (contDiffOn_snd.mul (contDiffOn_const.add hEs)).div contDiffOn_fst
      (fun z hz ↦ ne_of_gt hz.1)
  have hA : 0 ≤ R + M := add_nonneg (hr.le.trans hrR) hM
  have hlo : 0 < s ^ (R + M) := Real.rpow_pos_of_pos hs.1 _
  have hhi : s ^ (R + M) ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le hA
  let K : Set (ℝ × ℝ) := Icc s 1 ×ˢ Icc (s ^ (R + M)) 1
  have hKO : K ⊆ O := by
    intro z hz
    exact ⟨hs.1.trans_le hz.1.1,
      hbox ⟨⟨hlo.le.trans hz.2.1, hz.2.2⟩, ⟨hs.1.le.trans hz.1.1, hz.1.2⟩⟩⟩
  have htrap : ∀ t ∈ Icc s 1, ∀ z : ℝ → ℝ,
      ContinuousOn z (Icc s t) → z s = 1 →
      (∀ u ∈ Icc s t, (u, z u) ∈ O) →
      (∀ u ∈ Ioo s t, HasDerivAt z (F u (z u)) u) →
      ∀ u ∈ Icc s t, (u, z u) ∈ K := by
    intro t ht z hz hzs hzO hzode u hu
    have hb := (scalarPowerBarrier Ω hΩ hbox E hE r R M c hr hrR hM hc
      hrate herror s t hs ht z hz hzs (fun y hy ↦ (hzO y hy).2) hzode).1 u hu
    have hy : 0 < u := hs.1.trans_le hu.1
    have hu1 : u ≤ 1 := hu.2.trans ht.2
    have hsy : s ≤ s / u := (le_div_iff₀ hy).2 (mul_le_of_le_one_right hs.1.le hu1)
    exact ⟨⟨hu.1, hu1⟩, (Real.rpow_le_rpow hs.1.le hsy hA).trans hb.2.1,
      hb.2.2.1.trans hb.2.2.2⟩
  obtain ⟨ε, z, hε, hJ, hzsmooth, hzs, hzO, hzode, hzK, _⟩ :=
    compactTrappedContinuation O F hO hF s 1 1 hs.2.le K
      (isCompact_Icc.prod isCompact_Icc) hKO ⟨⟨le_rfl, hs.2.le⟩, hhi, le_rfl⟩ htrap
  refine ⟨z, hzsmooth.continuousOn.mono hJ, hzs, ?_, ?_⟩
  · intro y hy
    exact ⟨hlo.trans_le (hzK y hy).2.1, (hzO y (hJ hy)).2⟩
  · intro y hy
    exact hzode y (hJ ⟨hy.1.le, hy.2.le⟩)

end Hilbert16
