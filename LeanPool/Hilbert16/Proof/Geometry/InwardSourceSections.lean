/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeSaddleData

/-!
# Fixed inward sections for the source contour

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.4,
lines 185–213 and 239–274. DAG node: `G11_InwardSourceSections`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set HostSourceFamily HostSectionGaps

/-- Choose the physical inward section charts before the finite time-factor T.

Source: §§2.1–2.4, lines 185–213 and 239–274. This is the section-choice step
of G11_SectionGapRegularity, not an assumption on the final polynomial host.

Proof: choose position 1/2 on each oriented source edge. Its active factor F
vanishes and the other factors are strictly negative. The nonzero edge tangent
is a positive multiple of J grad F, so grad F is nonzero. Choose the affine
section p+t n with n=-grad F, transferred from real pairs to Plane. Its smooth
coordinate is dot(z-p,n)/dot(n,n) on all Plane. The positive denominator proves
the left-inverse identity and nonzero section derivative. Since the derivative
of F(p+t n) at zero is -dot(grad F,grad F)<0, F is negative for small positive
t. Continuity keeps both inactive factors negative; hence these positive section
points lie in the exact source domain. Choose a positive radius inside these
three neighborhoods. This construction uses only d, not T. For any T>0,
G11D_SourceEdgeSaddleData gives the zero-parameter field at the center as a
positive multiple of the original edge tangent. The determinant with n is
therefore nonzero. This proves the universal transversality clause on the same
fixed charts for every finite positive T. There are finitely many choices and
no uniform lower bound in T is asserted.
-/
theorem inwardSourceSections {s : ℕ} (d : HostSourceFamily.Data s) :
    ∃ (sections : Edge s → SeparatrixGap.SignedSection) (position : Edge s → ℝ),
      (∀ e, position e ∈ Ioo (0 : ℝ) 1) ∧
      (∀ e, (sections e).parametrization 0 = edgePoint d e (position e)) ∧
      (∀ e, ∀ t ∈ Ioo (0 : ℝ) (sections e).radius,
        finTwoArrowEquiv ℝ ((sections e).parametrization t) ∈ ChebyshevData.domain s) ∧
      ∀ T : ℝ, 0 < T → ∀ e,
        (deriv (sections e).parametrization 0) 0 *
            parameterField d T 0 (edgePoint d e (position e)) 1 -
          (deriv (sections e).parametrization 0) 1 *
            parameterField d T 0 (edgePoint d e (position e)) 0 ≠ 0 :=
  open Filter Hilbert16Target in by
  classical
  let E : (ℝ × ℝ) ≃L[ℝ] Plane := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hclosed : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hmid.1.le, hmid.2.le⟩
  have hfactor (i : Fin 3) : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat)
    (ChebyshevGeometry.factor s i) := by
    have hf := ChebyshevData.factor_derivatives s
    fin_cases i
    · exact hf.1
    · exact hf.2.1
    · exact hf.2.2.1
  have hone (e : Edge s) : ∃ S : SeparatrixGap.SignedSection,
      S.parametrization 0 = edgePoint d e (1 / 2) ∧
      (∀ t ∈ Ioo (0 : ℝ) S.radius,
        finTwoArrowEquiv ℝ (S.parametrization t) ∈ ChebyshevData.domain s) ∧
      ∀ T : ℝ, 0 < T →
        (deriv S.parametrization 0) 0 * parameterField d T 0 (edgePoint d e (1 / 2)) 1 -
        (deriv S.parametrization 0) 1 * parameterField d T 0 (edgePoint d e (1 / 2)) 0 ≠ 0 := by
    let p := d.labeling.geometry.edge e (1 / 2)
    let i := d.labeling.geometry.active e
    let g := ChebyshevGeometry.gradient s i p
    obtain ⟨a, ha, htan⟩ := d.labeling.geometry.edge_oriented e (1 / 2) hclosed
    have hg : g ≠ 0 := by
      intro hz
      apply d.labeling.geometry.edge_regular e (1 / 2) hclosed
      rw [htan]
      change a • ChebyshevData.J g = 0
      simp [hz, ChebyshevData.J]
    have hq : 0 < g.1 ^ 2 + g.2 ^ 2 := by
      have hne : g.1 ≠ 0 ∨ g.2 ≠ 0 := by
        by_contra! hz
        exact hg (Prod.ext hz.1 hz.2)
      rcases hne with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg g.2]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg g.1]
    let n : Plane := E (-g)
    let σ : ℝ → Plane := fun t ↦ E p + t • n
    let c : ℝ → ℝ × ℝ := fun t ↦ p + t • (-g)
    have hn : n ≠ 0 := by
      intro hz
      apply hg
      exact neg_eq_zero.mp (E.injective (hz.trans (map_zero E).symm))
    have hσ : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) σ := contDiff_const.add
      (contDiff_id.smul contDiff_const)
    have hdσ (t : ℝ) : HasDerivAt σ n t := by
      simpa only [σ, one_smul, id_eq] using ((hasDerivAt_id t).smul_const n).const_add (E p)
    have hc : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) c := contDiff_const.add
      (contDiff_id.smul contDiff_const)
    have hdc : HasDerivAt c (-g) 0 := by
      simpa only [c, one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const (-g)).const_add p
    have hσc (t : ℝ) : finTwoArrowEquiv ℝ (σ t) = c t := by
      change E.symm (E p + t • E (-g)) = p + t • (-g)
      simp
    have hzero : ChebyshevGeometry.factor s i p = 0 :=
      d.labeling.geometry.edge_factor_zero e (1 / 2) hclosed
    have hdf : HasDerivAt (fun t ↦ ChebyshevGeometry.factor s i (c t))
        (-(g.1 ^ 2 + g.2 ^ 2)) 0 := by
      have hd := (hfactor i).differentiable (by simp)
      have heq : fderiv ℝ (ChebyshevGeometry.factor s i) p (-g) =
          -(g.1 ^ 2 + g.2 ^ 2) := by
        have hv : -g = (-g.1) • ((1 : ℝ), (0 : ℝ)) +
            (-g.2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hv, map_add, map_smul, map_smul]
        change -g.1 * g.1 + -g.2 * g.2 = _
        ring
      simpa only [Function.comp_def, c, zero_smul, add_zero, heq] using
        hd.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hdc
    have hactive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ChebyshevGeometry.factor s i (c t) < 0 := by
      have hslope := hdf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
      have hevent := hslope.eventually (gt_mem_nhds (neg_neg_of_pos hq))
      filter_upwards [hevent, self_mem_nhdsWithin] with t ht hpos
      rw [slope_def_field] at ht
      simp only [c, zero_smul, add_zero, hzero, sub_zero] at ht
      simpa [c] using (div_lt_iff₀ hpos).mp ht
    have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ∀ j : Fin 3,
        ChebyshevGeometry.factor s j (c t) < 0 := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : j = i
      · simpa only [hj] using hactive
      · have hjneg := d.labeling.geometry.edge_other_negative e (1 / 2) hmid j hj
        have hcont := ((hfactor j).comp hc).continuous.continuousAt (x := 0)
        have hev : ∀ᶠ t in nhds (0 : ℝ), ChebyshevGeometry.factor s j (c t) < 0 :=
          hcont.eventually (gt_mem_nhds (by simpa [c, p] using hjneg))
        exact hev.filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hr, hrad⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
    let S : SeparatrixGap.SignedSection := {
      radius := r
      radius_pos := hr
      parametrization := σ
      parametrization_smooth := hσ.contDiffOn
      coordinateDomain := univ
      coordinateDomain_open := isOpen_univ
      coordinate := fun z ↦ ((z 0 - p.1) * (-g.1) + (z 1 - p.2) * (-g.2)) /
        (g.1 ^ 2 + g.2 ^ 2)
      coordinate_smooth := by
        apply ContDiff.contDiffOn
        fun_prop
      image_in_domain := fun _ _ ↦ mem_univ _
      left_inverse := by
        intro t _
        change (((p.1 + t * (-g.1)) - p.1) * (-g.1) +
          ((p.2 + t * (-g.2)) - p.2) * (-g.2)) / (g.1 ^ 2 + g.2 ^ 2) = t
        apply (div_eq_iff (ne_of_gt hq)).mpr
        ring
      regular := fun t _ ↦ (hdσ t).deriv.symm ▸ hn }
    refine ⟨S, ?_, ?_, ?_⟩
    · change E p + (0 : ℝ) • n = E p
      simp
    · intro t ht
      rw [hσc]
      have ht' := hrad ht
      exact ⟨ht' 0, ht' 1, ht' 2⟩
    · intro T hT
      obtain ⟨δ, hδ, _, ⟨D⟩⟩ := SourceEdgeSaddleData.sourceEdgeSaddleData d T hT
      have hτ : |(0 : ℝ)| < δ := by simpa using hδ
      have hb := D.speed_pos e 0 hτ (1 / 2) hmid
      have hv := D.tangent_identity e 0 hτ (1 / 2) hclosed
      have hde : deriv (edgePoint d e) (1 / 2) =
          E (deriv (d.labeling.geometry.edge e) (1 / 2)) :=
        (E.hasFDerivAt.comp_hasDerivAt (1 / 2)
          ((d.labeling.geometry.edge_smooth e (1 / 2) hclosed).differentiableAt
            (by simp)).hasDerivAt).deriv
      change (deriv σ 0) 0 * parameterField d T 0 (edgePoint d e (1 / 2)) 1 -
        (deriv σ 0) 1 * parameterField d T 0 (edgePoint d e (1 / 2)) 0 ≠ 0
      rw [(hdσ 0).deriv]
      rw [show (0 : Parameters s) = (0, 0) from rfl, hv, hde, htan]
      change (-g.1) * (D.speed e 0 (1 / 2) * (a * g.1)) -
        (-g.2) * (D.speed e 0 (1 / 2) * (a * (-g.2))) ≠ 0
      have hprod := mul_pos (mul_pos hb ha) hq
      intro hz
      apply ne_of_gt hprod
      nlinarith [hz]
  choose S hcenter hinward htrans using hone
  exact ⟨S, fun _ ↦ 1 / 2, fun _ ↦ hmid, hcenter, hinward,
    fun T hT e ↦ htrans e T hT⟩

end Hilbert16
