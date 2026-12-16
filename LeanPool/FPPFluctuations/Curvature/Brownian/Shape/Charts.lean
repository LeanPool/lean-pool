/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Extension of twice continuous differentiability across reciprocal and reflected charts. -/

public section

open Filter Set
open scoped Topology

namespace FPPCurvature

private theorem shape_inv_mem_chart {x : ℝ} (hx : 1 ≤ x) : x⁻¹ ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_trans (by norm_num) (inv_nonneg.mpr (by linarith)), inv_le_one_of_one_le₀ hx⟩

private theorem shape_deriv_reciprocal {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hs : ∀ x : ℝ, 0 < x → g x = x * g x⁻¹) {x : ℝ} (hx : 0 < x) :
    deriv g x = g x⁻¹ - x⁻¹ * deriv g x⁻¹ := by
  have hi := hasDerivAt_inv hx.ne'
  have h := (hasDerivAt_id x).fun_mul ((hg x⁻¹).hasDerivAt.comp x hi)
  have heq : (fun y : ℝ => y * g y⁻¹) =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (hs y hy).symm
  have he := (h.congr_of_eventuallyEq heq.symm).deriv
  simp only [id_eq, one_mul, Function.comp_apply] at he
  rw [he]
  field_simp
  ring

/-- Differentiability and a continuous second derivative on the interior of the slope chart
extend across its ends using reciprocal symmetry and reflection (pl:3318–3320). -/
theorem shape_contDiff_two_of_chart {g B : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hgc : Continuous (deriv g)) (hBc : ContinuousOn B (Icc (-1 : ℝ) 1))
    (hB : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv g) (B x) x)
    (hneg : ∀ x : ℝ, g (-x) = g x) (hrec : ∀ x : ℝ, 0 < x → g x = x * g x⁻¹) :
    ContDiff ℝ 2 g ∧ EqOn (iteratedDeriv 2 g) B (Icc (-1 : ℝ) 1) := by
  let D := fun x : ℝ => (x ^ 3)⁻¹ * B x⁻¹
  have hDc : ContinuousOn D (Ici 1) := by
    have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Ici 1) :=
      continuousOn_id.inv₀ (fun x hx => by change x ≠ 0; have : 1 ≤ x := hx; linarith)
    exact ((continuousOn_id.pow 3).inv₀ (fun x hx =>
      pow_ne_zero _ (by change x ≠ 0; have : 1 ≤ x := hx; linarith))).mul
      (hBc.comp hi (fun _ hx => shape_inv_mem_chart hx))
  have hD1 : D 1 = B 1 := by simp [D]
  have hD (x : ℝ) (hx : 1 < x) : HasDerivAt (deriv g) (D x) x := by
    have hxpos : 0 < x := by linarith
    have hi := hasDerivAt_inv hxpos.ne'
    have hxm : x⁻¹ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_trans (by norm_num) (inv_pos.mpr hxpos), inv_lt_one_of_one_lt₀ hx⟩
    have h := ((hg x⁻¹).hasDerivAt.comp x hi).fun_sub (hi.fun_mul ((hB _ hxm).comp x hi))
    have heq :
        (fun y : ℝ => g y⁻¹ - y⁻¹ * deriv g y⁻¹) =ᶠ[𝓝 x] deriv g := by
      filter_upwards [Ioi_mem_nhds hxpos] with y hy using
        (shape_deriv_reciprocal hg hrec hy).symm
    convert h.congr_of_eventuallyEq heq.symm using 1
    dsimp only [D, Function.comp_apply]
    field_simp
    ring
  have hBdiff : DifferentiableOn ℝ (deriv g) (Ioo (-1) 1) :=
    fun x hx => (hB x hx).differentiableAt.differentiableWithinAt
  have hDdiff : DifferentiableOn ℝ (deriv g) (Ioi 1) :=
    fun x hx => (hD x hx).differentiableAt.differentiableWithinAt
  have hleftset : Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
    have H := Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num)
    exact inter_mem (mem_nhdsWithin_of_mem_nhds H) self_mem_nhdsWithin
  have hrightset : Ioo (-1 : ℝ) 1 ∈ 𝓝[>] (-1 : ℝ) := by
    have H := Iio_mem_nhds (show (-1 : ℝ) < 1 by norm_num)
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds H)
  have hBlim1 : Tendsto (deriv (deriv g)) (𝓝[<] (1 : ℝ)) (𝓝 (B 1)) := by
    have hc := (hBc 1 (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)).mono_of_mem_nhdsWithin
      (mem_of_superset hleftset Ioo_subset_Icc_self)
    have heq : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), B x = deriv (deriv g) x :=
      by filter_upwards [hleftset] with x hx using (hB x hx).deriv.symm
    exact hc.congr' heq
  have hDlim1 : Tendsto (deriv (deriv g)) (𝓝[>] (1 : ℝ)) (𝓝 (B 1)) := by
    rw [← hD1]
    have hc := (hDc 1 (le_refl _)).mono Ioi_subset_Ici_self
    have heq : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), D x = deriv (deriv g) x :=
      by filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with x hx
         using (hD x hx).deriv.symm
    exact hc.congr' heq
  have hleft := hasDerivWithinAt_Iic_of_tendsto_deriv hBdiff
    hgc.continuousAt.continuousWithinAt hleftset hBlim1
  have hright := hasDerivWithinAt_Ici_of_tendsto_deriv hDdiff
    hgc.continuousAt.continuousWithinAt self_mem_nhdsWithin hDlim1
  have hAt1 : HasDerivAt (deriv g) (B 1) 1 := by
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  have hdcneg (x : ℝ) : deriv g (-x) = -deriv g x := by
    have h := (hg (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg
    have heq : (g ∘ Neg.neg) = g := funext hneg
    rw [heq] at h
    linarith [h.deriv]
  have hreflect {x d : ℝ} (h : HasDerivAt (deriv g) d (-x)) :
      HasDerivAt (deriv g) d x := by
    have h' := (h.comp x (hasDerivAt_id x).neg).neg
    have heq : (-deriv g ∘ Neg.neg) = deriv g :=
      funext fun y => by simp only [Function.comp_apply, Pi.neg_apply, hdcneg, neg_neg]
    simpa only [heq, mul_neg, mul_one, neg_neg] using h'
  have hnonneg (x : ℝ) (hx : 0 ≤ x) : DifferentiableAt ℝ (deriv g) x := by
    obtain (h | rfl | h) := lt_trichotomy x 1
    · exact (hB x ⟨by linarith, h⟩).differentiableAt
    · exact hAt1.differentiableAt
    · exact (hD x h).differentiableAt
  have hdiff : Differentiable ℝ (deriv g) := fun x => by
    by_cases hx : 0 ≤ x
    · exact hnonneg x hx
    · exact (hreflect (hnonneg (-x) (by linarith)).hasDerivAt).differentiableAt
  have hderneg (x : ℝ) : deriv (deriv g) (-x) = deriv (deriv g) x := by
    exact (hreflect (x := x) (hdiff (-x)).hasDerivAt).deriv.symm
  have hBL : Tendsto (deriv (deriv g)) (𝓝[>] (-1 : ℝ)) (𝓝 (B (-1))) := by
    have hc := (hBc (-1) (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)).mono_of_mem_nhdsWithin
      (mem_of_superset hrightset Ioo_subset_Icc_self)
    apply hc.congr'
    filter_upwards [hrightset] with x hx using (hB x hx).deriv.symm
  have hAtNeg1 := hasDerivWithinAt_Ici_of_tendsto_deriv hBdiff
    hgc.continuousAt.continuousWithinAt hrightset hBL
  have heqchart : EqOn (deriv (deriv g)) B (Icc (-1 : ℝ) 1) := by
    intro x hx
    obtain (h | rfl) := lt_or_eq_of_le hx.1
    · obtain (h' | rfl) := lt_or_eq_of_le hx.2
      · exact (hB x ⟨h, h'⟩).deriv
      · exact hAt1.deriv
    · exact ((hdiff (-1)).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ici (-1 : ℝ))).symm.trans
        (hAtNeg1.derivWithin (uniqueDiffWithinAt_Ici (-1 : ℝ)))
  have heqright : EqOn (deriv (deriv g)) D (Ici 1) := fun x hx => by
    obtain (h | rfl) := lt_or_eq_of_le (show 1 ≤ x from hx)
    · exact (hD x h).deriv
    · rw [hD1, hAt1.deriv]
  have hcontpos : ContinuousOn (deriv (deriv g)) (Ici 0) := by
    have he : Icc (0 : ℝ) 1 ∪ Ici 1 = Ici 0 := by
      ext x
      simp only [mem_union, mem_Icc, mem_Ici]
      constructor
      · rintro (h | h) <;> linarith
      · intro hx
        obtain (h | h) := le_total x 1
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h
    rw [← he]
    refine ((hBc.congr heqchart).mono ?_).union_of_isClosed (hDc.congr heqright)
      isClosed_Icc isClosed_Ici
    exact fun _ hx => ⟨by linarith [hx.1], hx.2⟩
  have hcontneg : ContinuousOn (deriv (deriv g)) (Iic 0) := by
    have hmap : MapsTo (fun x : ℝ => -x) (Iic 0) (Ici 0) := fun _ hx => neg_nonneg.mpr hx
    exact (hcontpos.comp continuous_neg.continuousOn hmap).congr (fun x _ => (hderneg x).symm)
  have hcont : Continuous (deriv (deriv g)) := by
    rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact hcontneg.union_of_isClosed hcontpos isClosed_Iic isClosed_Ici
  refine ⟨(contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨hg, by simp, contDiff_one_iff_deriv.mpr ⟨hdiff, hcont⟩⟩, ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact heqchart

end FPPCurvature
