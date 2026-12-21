/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Structure

/-! # Cutoffs and the localized flux of the Neumann form -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped NNReal

namespace LiYau.Interval

variable {U V : Set X}

lemma enlarge {K : Set X} (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ U := by
  obtain ⟨d,hd,h⟩ := hk.exists_cthickening_subset_open ho hs
  exact ⟨_,isOpen_thickening,self_subset_thickening hd K,
    (closure_thickening_subset_cthickening d K).trans h⟩

lemma local_cutoff (ho : IsOpen U) (hs : closure V ⊆ U) :
    ∃ (χ : X → ℝ) (k : ℝ≥0), LipschitzWith k χ ∧ tsupport χ ⊆ U ∧ ∀ x ∈ V, χ x = 1 := by
  rcases V.eq_empty_or_nonempty with rfl|hn
  · exact ⟨fun _ => 0,0,LipschitzWith.const _,by simp,by simp⟩
  obtain ⟨d,hd,h⟩ := (isClosed_closure (s := V)).isCompact.exists_cthickening_subset_open ho hs
  let χ := fun z => max (1 - infDist z (closure V) / d) 0
  refine ⟨χ,Real.toNNReal (1/d),?_,?_,fun x hx => by
    simp [χ,infDist_zero_of_mem (subset_closure hx)]⟩
  · apply LipschitzWith.max_const
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hl := (lipschitz_infDist_pt (closure V)).dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm] at hl
    rw [Real.dist_eq,Real.coe_toNNReal _ (by positivity),
      show (1 - infDist x (closure V) / d) - (1 - infDist y (closure V) / d) =
        (infDist y (closure V) - infDist x (closure V)) / d by ring,
      abs_div,abs_of_pos hd,show 1/d * dist x y = dist x y / d by ring]
    exact div_le_div_of_nonneg_right hl hd.le
  · refine (closure_mono ?_).trans ((closure_thickening_subset_cthickening d (closure V)).trans h)
    intro x hx
    rw [mem_thickening_iff_infDist_lt hn.closure]
    by_contra! hle
    exact hx (max_eq_right (sub_nonpos.mpr ((one_le_div hd).mpr hle)))

/-- The spatial test identity with arbitrary L² datum. -/
def LocalPoisson (U : Set X) (u : F) (b : H) : Prop :=
  ∀ v, form.Test U v → (∫ x, b x * form.j v x) + form.energy u v = 0

/-- A flux on an interior patch admits a global AC extension vanishing at
the physical endpoints. Only its values and derivative on the patch matter. -/
def FluxOn (V : Set X) (u : F) (b : H) : Prop :=
  ∃ p : ℝ → ℝ, AbsolutelyContinuousOnInterval p 0 1 ∧ p 0 = 0 ∧ p 1 = 0 ∧
    ∀ᵐ (x : X) ∂volume.restrict V, grad u x = p x ∧ deriv p x = b x

lemma cutoff_derivative {χ : X → ℝ} {k : ℝ≥0} (hl : LipschitzWith k χ) (w : H) :
    MemLp (fun x => slopeD χ x * w x) 2 volume := by
  have hb := (local_lipschitz isOpen_univ hl.lipschitzOnWith).2
  rw [Measure.restrict_univ] at hb
  apply ((Lp.memLp w).const_mul (k:ℝ)).mono
    ((slopeD_meas χ).aestronglyMeasurable.mul (Lp.memLp w).aestronglyMeasurable)
  filter_upwards [hb] with x hx
  have he := Real.sqrt_le_sqrt hx
  rw [gamma,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs] at he
  rw [Pi.mul_apply,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

lemma localize_flux {χ : X → ℝ} {k : ℝ≥0} (hl : LipschitzWith k χ)
    (hs : tsupport χ ⊆ U) {u : F} {b : H} (h : LocalPoisson U u b) :
    ∃ w d : H, (∀ᵐ x ∂volume, w x = χ x * grad u x ∧
      d x = χ x * b x + slopeD χ x * grad u x) ∧
      ∀ v : F, (∫ x, d x * form.j v x) + inner ℝ w (grad v) = 0 := by
  have hw := bounded_factor hl.continuous (grad u)
  have hd := (bounded_factor hl.continuous b).add (cutoff_derivative hl (grad u))
  refine ⟨hw.toLp _,hd.toLp _,hw.coeFn_toLp.and hd.coeFn_toLp,?_⟩
  intro v
  obtain ⟨_,hc⟩ := lipschitz_lift hl
  obtain ⟨⟨z,hz⟩,hp⟩ := product_lift (v := v) (g := ⇑(form.j v)) hc EventuallyEq.rfl
  have ht : form.Test U z := by
    refine ⟨tsupport χ,HasCompactSupport.of_compactSpace _,hs,?_⟩
    filter_upwards [hz] with x hx hn
    rw [hx,image_eq_zero_of_notMem_tsupport hn,zero_mul]
  have he := h z ht
  have hi (a b : H) : Integrable (fun x => a x * b x) volume :=
    (Lp.memLp a).integrable_mul (Lp.memLp b)
  rw [energy_integral,← integral_add (hi b (form.j z)) (hi (grad u) (grad z))] at he
  rw [L2.inner_def,← integral_add (hi (hd.toLp _) (form.j v))
    (L2.integrable_inner (hw.toLp _) (grad v)),← he]
  apply integral_congr_ae
  filter_upwards [hz,hp,slopeD_form hz,slopeD_form (u := v) EventuallyEq.rfl,
    hw.coeFn_toLp,hd.coeFn_toLp] with x a c e i j l
  rw [← e,c,i,a,j,l,Pi.add_apply,Real.inner_apply]
  ring

end LiYau.Interval
