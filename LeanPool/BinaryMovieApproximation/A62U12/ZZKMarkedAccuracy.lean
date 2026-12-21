/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZJStopError

/-! All-age length-weighted accuracy for the finite smoothed marked
Poisson sampler, with no conditional accuracy or marginal error input. -/

@[expose] public section
noncomputable section
namespace A62U12.Mark
open A62U12.Accuracy A62U12.Physical Real MeasureTheory Set Filter
open scoped NNReal
/-- Unit-rate exponential weight for entrance age. -/
def age (t : ℝ) := exp (-t)
/-- Positive-time integral of absolute row error against the weighted age density. -/
def loss (f g : ℝ → ℝ) := ∫ t : ℝ in Ioi 0, wt t*|f t-g t|
/-- Average a time-dependent mark weight against the exponential age density. -/
def marginal (f : ℝ → ℝ) := ∫ t : ℝ in Ioi 0, age t*f t
theorem age_areas : (∫ t : ℝ in Ioi 0,age t)=1 ∧ (∫ t : ℝ in Ioi 0,wt t)=2 := by
  have h0 : (∫ t : ℝ in Ioi 0,age t)=1 := by simpa [age] using gamma_age 0
  have h1 : (∫ t : ℝ in Ioi 0,t*age t)=1 := by simpa [age] using gamma_age 1
  have i0 : IntegrableOn age (Ioi 0) := by by_contra h; rw [integral_undef h] at h0; norm_num at h0
  have i1 : IntegrableOn (fun t => t*age t) (Ioi
    0) := by by_contra h; rw [integral_undef h] at h1; norm_num at h1
  refine ⟨h0,?_⟩
  rw [show wt=(fun t => age t+t*age t) by funext t; unfold wt age; ring,integral_add i0 i1,h0,h1];
  norm_num
theorem weight_int : IntegrableOn wt (Ioi 0) := by
  by_contra h; have a := age_areas.2; rw [integral_undef h] at a; norm_num at a
theorem age_int : IntegrableOn age (Ioi 0) := by
  by_contra h; have a := age_areas.1; rw [integral_undef h] at a; norm_num at a
theorem unit_diff {x y : ℝ} (hx : UnitI x) (hy : UnitI y) : UnitI |x-y| :=
  ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩⟩
theorem bounded_int {w f : ℝ → ℝ} (hw : IntegrableOn w (Ioi 0)) (w0 : ∀ t, 0 < t → 0 ≤ w t)
    (hm : Measurable w) (hf : Measurable f) (hu : ∀ t, UnitI (f t)) :
    IntegrableOn (fun t => w t*f t) (Ioi 0) := by
  apply hw.mono' (hm.mul hf).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  change ‖w t*f t‖≤w t
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (w0 t ht) (hu t).1)]
  exact mul_le_of_le_one_right (w0 t ht) (hu t).2
theorem raw_meas (B J : ℕ) (D : Finset ℝ) (p : ℝ) (g : ℝ → ℝ) :
    Measurable (fun t : ℝ => raw B J t.toNNReal D p g) := by
  have s (i b) (v : ℝ→ℝ) (h : Measurable v) :
      Measurable (fun t : ℝ => step B J i t.toNNReal D b p g (v t)) := by
    unfold step mean; apply Finset.measurable_fun_sum; intro k _
    apply (law_meas ..).mul
    unfold test mix; exact measurable_const.add (measurable_const.mul h)
  have c (k) (v : ℝ→ℝ) (h : Measurable v) :
      Measurable (fun t : ℝ => chain B J t.toNNReal D p g k (v t)) := by
    induction k generalizing v with
    | zero => exact h
    | succ k ih => exact ih _ (s k false v h)
  exact c J _ (s J true _ measurable_const)
theorem raw_unit (B J : ℕ) (t : ℝ≥0) (D : Finset ℝ) {p : ℝ} {g : ℝ → ℝ} (hp : UnitI p)
    (hg : ∀ r, UnitI (g r)) : UnitI (raw B J t D p g) := by
  have hw : UnitI (d (4*J)) := ⟨(d_pos _).le,d_one _⟩
  have s i last v (h : UnitI v) : UnitI (step B J i t D last p g v) :=
    mean_unit (mixed_law ..) (fun _ => mix_unit (pass_unit hw ..) (mix_unit hw (hg _) hp) h)
  have c (k v) (h : UnitI v) : UnitI (chain B J t D p g k v) := by
    induction k generalizing v with | zero => exact h | succ k ih => exact ih _ (s k false v h)
  exact c J _ (s J true p hp)
private theorem noise_schedule (J : ℕ) : ((J:ℝ)+1)*d (4*J) ≤ d J := by
  have h : J+1≤2^J := by induction J with | zero => norm_num | succ j ih => rw [pow_succ];omega
  have h' : (J:ℝ)+1≤(2:ℝ)^J := by exact_mod_cast h
  have b := mul_le_mul_of_nonneg_right h' (d_pos (4*J)).le
  apply b.trans
  calc
    _ = d (3*J) := by
      rw [show 4*J=J+3*J by omega,d_add]; unfold d; rw [←mul_assoc,←mul_pow];norm_num
    _ ≤ _ := d_anti (by omega)
/-- Explicit accuracy coefficient depending on the number of thresholds. -/
def markAccuracyConstant (D : Finset ℝ) := 6+2861*(D.card:ℝ)
theorem raw_loss (B J : ℕ) (hB : 2 ^ (4 * J) ≤ B) {D : Finset ℝ} {p : ℝ} {g : ℝ → ℝ}
    (hp : UnitI p) (hg : ∀ r, UnitI (g r)) (hm : Measurable g) (hc : Cells D g) :
    loss (fun t => raw B J t.toNNReal D p g) g ≤ markAccuracyConstant D * d J := by
  let e i b (t : ℝ) := wt t * charge B J i D t.toNNReal b
  have integ i b : IntegrableOn (e i b) (Ioi (0 : ℝ)) := by
    simp only [e, charge, Finset.mul_sum];
    exact integrable_finsetSum _ (fun _ _ => error_integrable ..)
  have ev i b :
    (∫ t : ℝ in Ioi 0, e i b t) =
      ∑ z ∈ D, error (B * 4 ^ i) (4 ^ i) z (margin b (width J i)) := by
    simp only [e, charge, Finset.mul_sum, error,
      integral_finsetSum _ (fun z _ => error_integrable ..)]
  let c := ((J : ℝ) + 1) * 3 * d (4 * J)
  have cr := weight_int.mul_const c
  have si := integrable_finsetSum (Finset.range J) (fun i _ => integ i false)
  have plus : IntegrableOn (fun t => wt t * c + ∑ i ∈ Finset.range J, e i false t) (Ioi 0) :=
    cr.add si
  have li :=
    bounded_int (f := fun t : ℝ => |raw B J t.toNNReal D p g - g t|) weight_int
      (fun _ h => (wt_bounds h.le).1) (by unfold wt; fun_prop)
      ((continuous_abs : Continuous (fun x : ℝ => |x|)).measurable.comp
        ((raw_meas B J D p g).sub hm))
      (fun t => unit_diff (raw_unit B J t.toNNReal D hp hg) (hg t))
  have bound :=
    integral_mono_ae li (plus.add (integ J true))
      (by
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ))
            measurableSet_Ioi] with
          t ht
        have u := raw_point B J t.toNNReal hp hg hc
        rw [Real.coe_toNNReal _ ht.out.le] at u
        simpa only [c, Pi.add_apply, e, mul_add, Finset.mul_sum] using
          mul_le_mul_of_nonneg_left u (wt_bounds ht.out.le).1)
  change loss _ g ≤ _ at bound
  apply le_trans bound
  simp only [Pi.add_apply]
  rw [integral_add plus (integ J true), integral_add cr si, integral_mul_const, age_areas.2,
    integral_finsetSum _ (fun i _ => integ i false)]
  simp_rw [ev]; rw [Finset.sum_comm]
  have s := Finset.sum_le_sum (s := D) (fun z _ => schedule_accuracy J hB z)
  simp only [layers, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at s
  simp only [margin, Bool.false_eq_true, ite_false, ite_true]
  dsimp only [c, markAccuracyConstant]; linarith only [s, noise_schedule J]
end A62U12.Mark
