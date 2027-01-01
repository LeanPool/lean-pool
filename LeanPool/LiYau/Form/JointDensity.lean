/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Density

/-! # Jointly measurable versions of energy densities along form-valued paths -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : EnergyStructure X}
  {D : FormData G.μ F}

lemma Compatible.rapid_density (hc : Compatible G D) (hd : D.IsDirichlet)
    {a : ℕ → F} {b : F} (h : ∀ n : ℕ, dist (a n) b < (1/2:ℝ)^n) :
    ∀ᵐ x ∂G.μ, Tendsto (fun n => G.Γ (D.j (a n)) x) atTop (𝓝 (G.Γ (D.j b) x)) := by
  let e (n : ℕ) := G.Γ (D.j (a n - b))
  have hi (n) : Integrable (e n) G.μ := (hc.1 (a n - b) _ EventuallyEq.rfl).2.1
  have hm (n) : AEMeasurable (fun x => ENNReal.ofReal (e n x)) G.μ :=
    (hi n).aemeasurable.ennreal_ofReal
  have hsum : (∫⁻ x, ∑' n, ENNReal.ofReal (e n x) ∂G.μ) < ⊤ := by
    rw [lintegral_tsum hm]
    refine lt_of_le_of_lt (b := ∑' n : ℕ, (ENNReal.ofReal ((1/2:ℝ)^2))^n)
      (tsum_le_tsum fun n => ?_) ?_
    · rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (G.Γ_nonneg _)),
        ← ENNReal.ofReal_pow (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh := pow_le_pow_left₀ dist_nonneg (h n).le 2
      rw [dist_eq_norm,hd.graph,← pow_mul,mul_comm n, pow_mul] at hh
      unfold e
      rw [← (hc.1 (a n-b) _ EventuallyEq.rfl).2.2]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans hh
    rw [ENNReal.tsum_geometric,ENNReal.inv_lt_top]
    exact (tsub_pos_of_lt (by norm_num : ENNReal.ofReal ((1/2:ℝ)^2) < 1))
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hsum.ne,
    ae_all_iff.mpr (fun n => hc.sqrt_diff (a n) b)] with x hx hdiff
  have he : Tendsto (fun n => e n x) atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal_zero_iff (f := fun n => ENNReal.ofReal (e n x))
      (fun _ => ENNReal.ofReal_ne_top)).mpr
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
    simpa only [e,ENNReal.toReal_ofReal (G.Γ_nonneg _ _)] using hh
  have hs : Tendsto (fun n => Real.sqrt (G.Γ (D.j (a n)) x)) atTop
      (𝓝 (Real.sqrt (G.Γ (D.j b) x))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh := he.sqrt
    rw [Real.sqrt_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hdiff n)
  simpa only [Real.sq_sqrt (G.Γ_nonneg _ _)] using hs.pow 2

/-- Only spatial measurability is needed. The output is a Borel function
on the product, with agreement for almost every time and almost every x. -/
theorem Compatible.joint_density (hc : Compatible G D) (hd : D.IsDirichlet)
    (hm : ∀ a : F, Measurable (G.Γ (D.j a))) {f : ℝ → F}
    (hf : AEStronglyMeasurable f volume) :
    ∃ g : ℝ × X → ℝ, Measurable g ∧
      ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂G.μ, g (t,x) = G.Γ (D.j (f t)) x := by
  classical
  let w := hf.stronglyMeasurable_mk
  let P (n i : ℕ) (t : ℝ) := dist (w.approx i t) (hf.mk f t) < (1/2:ℝ)^n
  have ex (n : ℕ) (t : ℝ) : ∃ i, P n i t :=
    (Metric.tendsto_nhds.mp (w.tendsto_approx t) ((1/2:ℝ)^n) (by positivity)).exists
  let a (n : ℕ) (t : ℝ) := w.approx (Nat.find (ex n t)) t
  let H (n : ℕ) (q : ℝ × X) := G.Γ (D.j (a n q.1)) q.2
  have m (n : ℕ) : Measurable (H n) := by
    have he (q : ℝ × X) : ∃ i, P n i q.1 := ex n q.1
    exact Measurable.find (f := fun i (q : ℝ × X) => G.Γ (D.j (w.approx i q.1)) q.2)
      (p := fun i q => P n i q.1)
      (fun i => ((w.approx i).comp Prod.fst measurable_fst).measurable_bind
        (fun b q => G.Γ (D.j b) q.2) (fun b => (hm b).comp measurable_snd))
      (fun i => measurableSet_lt (((w.approx i).stronglyMeasurable.dist w).measurable.comp
        measurable_fst) measurable_const) he
  refine ⟨_,Measurable.liminf m,?_⟩
  filter_upwards [hf.ae_eq_mk] with t ht
  rw [ht]
  exact (hc.rapid_density hd (a := fun n => a n t) (b := hf.mk f t)
    (fun n => Nat.find_spec (ex n t))).mono fun _ h => h.liminf_eq

end LiYau.FormData
