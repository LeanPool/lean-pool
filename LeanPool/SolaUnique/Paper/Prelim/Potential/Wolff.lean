/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls

import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Library.Potential.WolffLower.Triple
import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate
import Mathlib.Data.EReal.Inv

/-! # Potential: Wolff -/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

private theorem memLpLoc_gradient_sub_one {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 2 < p) {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : MemLpLoc D p (by linarith) G) : MemLpLoc D (p - 1) (by linarith) G := by
  intro V hVc hVD
  let : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  exact (hG V hVc hVD).mono_exponent (ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one))

private theorem centered_structure {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) :
    (0 < ν ∧ ν ≤ Λ) ∧ Positive.StructureOn Q p ν Λ b ∧
      (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z w : Fin n → ℝ, z ≠ w →
        0 < dot (b x z - b x w) (z - w)) := by
  have hνΛ : 0 < ν ∧ ν ≤ Λ := ⟨hb.2.1, hb.2.2.1.trans hb.2.2.2.1⟩
  have hstr : Positive.StructureOn Q p ν Λ b := by
    refine ⟨by linarith, hb.1, ?_⟩
    filter_upwards [(fieldlem Q p hp hpn ν Λ b hb).1, hb.2.2.2.2] with x hx hg
    exact fun z => ⟨hx.2 z, (hg z z z).1⟩
  have hmono : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z w : Fin n → ℝ, z ≠ w →
      0 < dot (b x z - b x w) (z - w) := by
    filter_upwards [hb.2.2.2.2] with x hx z w hzw
    have hlen : 0 < len (z - w) :=
      (norm_pos_iff.mpr (sub_ne_zero.mpr hzw)).trans_le (norm_le_len _)
    exact (mul_pos hνΛ.1 (Real.rpow_pos_of_pos hlen _)).trans_le (hx z z w).2
  exact ⟨hνΛ, hstr, hmono⟩

private theorem positive_superharmonic {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hνΛ : 0 < ν ∧ ν ≤ Λ) (hstr : Positive.StructureOn Q p ν Λ b)
    (hmono : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z w : Fin n → ℝ, z ≠ w →
      0 < dot (b x z - b x w) (z - w))
    {hbc : IsCenteredField Q p hp hpn b} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p hp hpn b hbc u) : Positive.IsSuperharmonic Q p b u := by
  have hsuper : Positive.IsSuperharmonic Q p b u := by
    refine ⟨⟨ν, Λ, hνΛ.1, hνΛ.1.trans_le hνΛ.2, hstr, hmono⟩, hstr.1,
      hu.1, hu.2.1, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hyt⟩ := hu.2.2.1 x hx
      exact ⟨y, hy, hu.1 y (connectedComponentIn_subset _ _ hy), hyt⟩
    · intro D hDc hDQ f hf hsol hbd
      obtain ⟨G, ⟨_, hG, hsub⟩, ⟨_, _, hsup⟩⟩ := hsol
      refine hu.2.2.2 D hDc hDQ f hf ⟨G, hG, ?_⟩ hbd
      intro φ hφ hc hφD
      obtain ⟨χ, hχ, hχc, hχD, hχrange, U, _, hU, _, hχone⟩ :=
        exists_smooth_cutoff_eq_one D.isOpen hc hφD
      obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
      let ψ : (Fin n → ℝ) → ℝ := fun x => max M 0 * χ x
      have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul hχ
      have hψc : HasCompactSupport ψ := hχc.mul_left
      have hψD : tsupport ψ ⊆ (D : Set (Fin n → ℝ)) :=
        tsupport_mul_subset_right.trans hχD
      have hψ0 : ∀ x, 0 ≤ ψ x := fun x => mul_nonneg (le_max_right _ _) (hχrange x).1
      have hadd0 : ∀ x, 0 ≤ (φ + ψ) x := by
        intro x
        by_cases hx : x ∈ tsupport φ
        · have hbnd : -max M 0 ≤ φ x :=
            (neg_le_neg ((hM x).trans (le_max_left _ _))).trans (neg_abs_le _)
          change 0 ≤ φ x + max M 0 * χ x
          rw [hχone x (hU hx), mul_one]
          linarith only [hbnd]
        · change 0 ≤ φ x + ψ x
          rw [image_eq_zero_of_notMem_tsupport hx, zero_add]
          exact hψ0 x
      have haddD := (tsupport_add φ ψ).trans (Set.union_subset hφD hψD)
      have eψ := le_antisymm (hsub ψ hψ hψc hψD hψ0).2 (hsup ψ hψ hψc hψD hψ0).2
      have eadd := le_antisymm (hsub (φ + ψ) (hφ.add hψ) (hc.add hψc) haddD hadd0).2
        (hsup (φ + ψ) (hφ.add hψ) (hc.add hψc) haddD hadd0).2
      have hfint := integrable_flux
        (Positive.SR4_memLpLoc_flux (hνΛ.1.trans_le hνΛ.2).le
          (structureOn_mono hstr (subset_closure.trans hDQ))
          (memLpLoc_gradient_sub_one hp hG.2.1)) hφ hc hφD
      have he : (fun x => dot (b x (G x)) (fun i => fderiv ℝ (φ + ψ) x (Pi.single i 1))) =
          fun x => dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) +
            dot (b x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
        funext x
        rw [fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
        exact dot_add_right _ _ _
      rw [he, integral_add hfint (hsup ψ hψ hψc hψD hψ0).1, eψ, add_zero] at eadd
      exact eadd
  exact hsuper

private theorem wolffPotential_eq_wolff {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (μ : Measure Q) [IsLocallyFiniteMeasure μ]
    (x : Q) (r : ℝ) (hr : 0 < r)
    (hB : (euclidBall (x : Fin n → ℝ) r : Set (Fin n → ℝ)) ⊆ Q) :
    wolffPotential Q p hp hpn μ x r hr hB =
      PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r := by
  unfold wolffPotential PLaplace.wolff
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 r))] with t ht
  change _ = (((μ.map Subtype.val) (euclidBall (x : Fin n → ℝ) t : Set (Fin n → ℝ)) /
    (ENNReal.ofReal t) ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) / ENNReal.ofReal t
  rw [ENNReal.ofReal_rpow_of_pos ht.1,
    Measure.map_apply (μ := μ) measurable_subtype_coe (euclidBall (x : Fin n → ℝ)
        t).isOpen.measurableSet]

/-- `thm:potential#wolff`. One structural constant gives
both Wolff bounds for a nonnegative superharmonic function and its Riesz measure on the
triple ball. -/
theorem thm_potential.wolff (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    ∃ cW : ℝ, 1 ≤ cW ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b),
        let hbc : IsCenteredField Q p hp hpn b := ⟨ν, Λ, hb⟩
        ∀ (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
        (hB : (euclidBall x₀ (3 * r) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
        (u : (Fin n → ℝ) → EReal),
        IsSuperharmonic (euclidBall x₀ (3 * r)) p hp hpn b (IsCenteredField.mono hB hbc) u →
        (∀ x ∈ (euclidBall x₀ (3 * r) : Set (Fin n → ℝ)), 0 ≤ u x) →
        ∀ (μ : Measure (euclidBall x₀ (3 * r)))
          (hμ : Positive.IsRieszMeasure (euclidBall x₀ (3 * r)) b u μ),
          letI : IsLocallyFiniteMeasure μ := hμ.2.2.1
          let x₀' : euclidBall x₀ (3 * r) := ⟨x₀, mem_euclidBall_self x₀ (by linarith)⟩
          let W₁ := wolffPotential (euclidBall x₀ (3 * r)) p hp hpn μ x₀' r hr
            (euclidBall_mono x₀ (by linarith))
          let W₂ := wolffPotential (euclidBall x₀ (3 * r)) p hp hpn μ x₀' (2 * r) (by linarith)
            (euclidBall_mono x₀ (by linarith))
          ((cW⁻¹ : ℝ) : EReal) * (W₁ : EReal) ≤ u x₀ ∧
            u x₀ ≤ (cW : EReal) *
              ((⨅ y ∈ (euclidBall x₀ r : Set (Fin n → ℝ)), u y) + (W₂ : EReal)) := by
  by_cases h : 0 < ν ∧ 0 < Λ
  · obtain ⟨L, hL, hLower⟩ := PLaplace.exists_wolff_le_value p hp hpn ν Λ h.1 h.2
    obtain ⟨U, hU, hUpper⟩ := PLaplace.exists_value_le_inf_add_wolff p hp hpn ν Λ h.1 h.2
    let C := max L U
    have hC : 1 ≤ C := hL.trans (le_max_left _ _)
    have hCpos : 0 < C := zero_lt_one.trans_le hC
    refine ⟨C, hC, ?_⟩
    intro Q b hb hbc x r hr hBQ u hu hnonneg μ hμ
    obtain ⟨hνΛ, hstr, hmono⟩ := centered_structure hb
    have hsuper := positive_superharmonic hνΛ (structureOn_mono hstr hBQ)
      (ae_restrict_of_ae_restrict_of_subset hBQ hmono) hu
    have hlow := hLower Q b hstr hmono x r hr hBQ u μ hsuper hμ hnonneg
    have hupp := hUpper Q b hstr hmono x r hr hBQ u μ hsuper hμ hnonneg
    let : IsLocallyFiniteMeasure μ := hμ.2.2.1
    dsimp only
    have hinf : (⨅ y ∈ (euclidBall x r : Set (Fin n → ℝ)), u y) =
        (⨅ y : (euclidBall x r : Set (Fin n → ℝ)), u y) := by
      refine le_antisymm ?_ ?_
      · exact le_iInf fun y => (iInf_le _ (y : Fin n → ℝ)).trans (iInf_le _ y.2)
      · exact le_iInf fun y => le_iInf fun hy => iInf_le (fun z : (euclidBall x r : Set (Fin n →
          ℝ)) => u z) ⟨y, hy⟩
    rw [wolffPotential_eq_wolff, wolffPotential_eq_wolff, hinf]
    have hx : 0 ≤ u x := hnonneg x (mem_euclidBall_self x (by linarith))
    constructor
    · have hLC : (L : EReal) ≤ (C : EReal) := EReal.coe_le_coe_iff.mpr (le_max_left _ _)
      have hB := hlow.trans (mul_le_mul_of_nonneg_right hLC hx)
      have hinv : (0 : EReal) ≤ ((C⁻¹ : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (inv_nonneg.mpr hCpos.le)
      have hmul := mul_le_mul_of_nonneg_left hB hinv
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hCpos.ne', EReal.coe_one, one_mul] at hmul
      exact hmul
    · have hUC : (U : EReal) ≤ (C : EReal) := EReal.coe_le_coe_iff.mpr (le_max_right _ _)
      refine hupp.trans (mul_le_mul_of_nonneg_right hUC (add_nonneg ?_ (EReal.coe_ennreal_nonneg
          _)))
      exact le_iInf fun y => hnonneg y (euclidBall_mono x (by linarith) y.2)
  · refine ⟨1, le_rfl, ?_⟩
    intro Q b hb
    exact (h ⟨hb.2.1, zero_lt_one.trans_le hb.2.2.2.1⟩).elim

end PLaplace.Paper
