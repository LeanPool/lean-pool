/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Compact.Norm

/-!
# Sharp decay and the first eigenvalue

A bound at one time implies the same exponential rate at all times. First
iterate with a bounded loss, then remove the loss by repeated halving.
An extremizer remains extremal at intermediate times. Equality in the
self-adjointness estimate gives the pointwise eigenfunction identity.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology BoundedContinuousFunction

namespace LiYau.GradientKernel


variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [CompactSpace X] (G : GradientKernel X) [IsFiniteMeasure G.μ]

lemma decay_all {lam : ℝ} (hl : 0 < lam) (h : G.decay lam 1) (t : ℝ) (ht : 0 < t) :
    G.decay lam t := by
  have hm := G.compact_mass
  have crude (v : ℝ) (hv : 0 < v) (g : X → ℝ) (hg : Integrable g G.μ)
      (h2 : Integrable (fun z => g z ^ 2) G.μ) (hz : ∫ z, g z ∂G.μ = 0) :
      G.l2Sq (G.heat v g) ≤ Real.exp (-(2 * lam * (v-1))) * G.l2Sq g := by
    obtain ⟨n,hn⟩ := exists_nat_gt v
    induction n generalizing v with
    | zero => norm_num at hn; linarith
    | succ n ih =>
      by_cases hv1 : v ≤ 1
      · have hk := G.heat_contract hm hv (m := 0) (fun x y => (G.pos _ (add_pos hv hv) x y).le)
          hg h2 hz
        simp only [zero_mul, sub_zero, one_mul] at hk
        exact hk.trans (le_mul_of_one_le_left (G.l2Sq_nonneg _) (Real.one_le_exp
          (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)))))
      have hp : 0 < v-1 := by linarith
      obtain ⟨hi,he⟩ := G.heat_preserve hm hp hg
      have hh := h _ hi (G.heat_square hm hp hg).1 (he.trans hz)
      rw [G.heat_add one_pos hp hg, show 1+(v-1) = v by ring] at hh
      push_cast at hn
      refine hh.trans ((mul_le_mul_of_nonneg_left (ih (v-1) hp (by linarith))
        (Real.exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
  have weak (r : ℝ) (hr : r < lam) : G.decay r t := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (lam / ((lam-r)*t)) (by norm_num : (1:ℝ) < 2)
    have hlarge := (div_lt_iff₀ (mul_pos (sub_pos.mpr hr) ht)).mp hn
    have reduce (k : ℕ) : G.decay r (2^k*t) → G.decay r t := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show (2:ℝ)^(k+1)*t = 2^k*t + 2^k*t by ring]
        exact fun hh => ih (G.half_decay hm (by positivity) hh)
    apply reduce n
    intro g hg h2 hz
    refine (crude _ (by positivity) g hg h2 hz).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) (G.l2Sq_nonneg _))
    linarith
  intro g hg h2 hz
  have hc : Continuous (fun r : ℝ => Real.exp (-(2*r*t)) * G.l2Sq g) := by fun_prop
  exact ge_of_tendsto (hc.continuousWithinAt (s := Iio lam) (x := lam))
    (Eventually.mono self_mem_nhdsWithin fun r hr => weak r hr g hg h2 hz)

lemma norm_pos [Nontrivial X] {M : ℝ}
    (h : ∀ g : X → ℝ, Integrable g G.μ → Integrable (fun z => g z ^ 2) G.μ →
      (∫ z, g z ∂G.μ) = 0 → G.l2Sq (G.heat 1 g) ≤ M * G.l2Sq g) : 0 < M := by
  have := G.isOpenPosMeasure
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  have hμ : 0 < G.μ.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos G.μ univ_nonempty).ne' (measure_ne_top _ _)
  let a := (∫ z, dist z x ∂G.μ) / G.μ.real univ
  let f := fun z => dist z x - a
  have hf : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    simp only [Real.dist_eq, f, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul]
    exact abs_dist_sub_le z w x
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := G.μ)
    (HasCompactSupport.of_compactSpace _)
  have h2 := (hf.continuous.pow 2).integrable_of_hasCompactSupport (μ := G.μ)
    (HasCompactSupport.of_compactSpace _)
  have hz : ∫ z, f z ∂G.μ = 0 := by
    unfold f
    have hd : Integrable (fun z => dist z x) G.μ :=
      (show Continuous (fun z => dist z x) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hd (integrable_const a), integral_const, smul_eq_mul]
    unfold a
    rw [mul_div_cancel₀ _ hμ.ne', sub_self]
  by_contra! hM
  have h0 (t : ℝ) (ht : 0 < t) : G.heat t f =ᵐ[G.μ] 0 := by
    apply G.ae_zero_of_l2Sq_eq_zero (G.heat_square G.compact_mass ht hi).1
    refine le_antisymm ?_ (G.l2Sq_nonneg _)
    have hall (r : ℝ) (hr : 0 < r) := G.decay_all hr (fun g hg hq hzero =>
      (h g hg hq hzero).trans (mul_le_mul_of_nonneg_right
        (hM.trans (Real.exp_pos _).le) (G.l2Sq_nonneg _))) t ht f hi h2 hz
    by_contra! he
    let r := (G.l2Sq f + 1) / (2*t*G.l2Sq (G.heat t f))
    have hr : 0 < r := div_pos (by linarith [G.l2Sq_nonneg f]) (by positivity)
    have hb := hall r hr
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)] at hb
    have hd : 2*r*t*G.l2Sq (G.heat t f) = G.l2Sq f + 1 := by
      unfold r; field_simp
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*r*t)) he.le]
  have hl := (G.l2_strong f ⟨1,hf⟩ (HasCompactSupport.of_compactSpace _)).2
  have he : G.l2Sq f = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply integral_congr_ae
    filter_upwards [h0 t ht] with z hzz
    change f z ^ 2 = (G.heat t f z - f z)^2
    rw [hzz]; simp
  have heq := Measure.eq_of_ae_eq (G.ae_zero_of_l2Sq_eq_zero h2 he) hf.continuous continuous_const
  have hx := congrFun heq x
  have hy := congrFun heq y
  simp [f] at hx hy
  exact hxy (dist_eq_zero.mp (by linarith : dist y x = 0)).symm

lemma extremal_eigen {lam : ℝ} (hd : ∀ t > 0, G.decay lam t) (u : X →ᵇ ℝ)
    (hz : ∫ z, u z ∂G.μ = 0)
    (hmax : Real.exp (-(2 * lam * 1)) * G.l2Sq u ≤ G.l2Sq (G.heat 1 u)) :
    ∀ t > 0, G.heat t u = fun z => Real.exp (-(lam*t)) * u z := by
  have := G.isOpenPosMeasure
  have hi := u.integrable G.μ
  have h2 : Integrable (fun z => u z ^ 2) G.μ := (u ^ 2).integrable _
  have hm := G.compact_mass
  have mid (v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
      Real.exp (-(2*lam*v)) * G.l2Sq u ≤ G.l2Sq (G.heat v u) := by
    obtain ⟨hp,he⟩ := G.heat_preserve hm hv hi
    have hs := sub_pos.mpr hv1
    have hh := hd _ hs _ hp (G.heat_square hm hv hi).1 (he.trans hz)
    rw [G.heat_add hs hv hi, sub_add_cancel] at hh
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-(2*lam*(1-v))))
    rw [← mul_assoc, ← Real.exp_add, show -(2*lam*(1-v)) + -(2*lam*v) = -(2 * lam * 1) by ring]
    exact hmax.trans hh
  have small (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      G.heat t u = fun z => Real.exp (-(lam*t)) * u z := by
    let a := Real.exp (-(lam*t))
    have ha : 0 < a := Real.exp_pos _
    have ht2 : 0 < t/2 := by positivity
    have hb := mid (t/2) ht2 (by linarith)
    rw [(G.heat_square hm ht2 hi).2, add_halves, show -(2*lam*(t/2)) = -(lam*t) by ring] at hb
    have hu := hd t ht _ hi h2 hz
    rw [show -(2*lam*t) = -(lam*t) + -(lam*t) by ring, Real.exp_add] at hu
    have hq := (G.heat_square hm ht hi).1
    have hp := (G.heat_pairing ht hi hi).1
    let w := fun z => G.heat t u z - a * u z
    have hw : Continuous w := (G.heat_cont ht hi).sub (continuous_const.mul u.continuous)
    have hw2 := (hw.pow 2).integrable_of_hasCompactSupport (μ := G.μ)
      (HasCompactSupport.of_compactSpace _)
    have he : G.l2Sq w = 0 := by
      refine le_antisymm ?_ (G.l2Sq_nonneg w)
      have eq : (fun z => w z ^ 2) = fun z => G.heat t u z ^ 2 - 2*a*(u z * G.heat t u z)
          + a^2*u z ^ 2 := by funext z; unfold w; ring
      rw [l2Sq, eq, integral_add (hq.sub' (hp.const_mul (2*a))) (h2.const_mul (a^2)),
        integral_sub hq (hp.const_mul (2*a)), integral_const_mul, integral_const_mul]
      change a * G.l2Sq u ≤ _ at hb
      change G.l2Sq (G.heat t u) ≤ a*a*G.l2Sq u at hu
      unfold l2Sq at hu hb
      linarith [mul_le_mul_of_nonneg_left hb ha.le]
    have hw0 := Measure.eq_of_ae_eq (G.ae_zero_of_l2Sq_eq_zero hw2 he) hw continuous_const
    exact funext fun z => sub_eq_zero.mp (congrFun hw0 z)
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  induction n generalizing t with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases h : t ≤ 1
    · exact small t ht h
    push_cast at hn
    have hs : 0 < t-1 := by linarith
    have he := G.heat_add one_pos hs hi
    rw [show 1+(t-1) = t by ring] at he
    rw [← he, ih _ hs (by linarith), G.heat_mul, small 1 one_pos le_rfl]
    funext z
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf

/-- An eigenfunction of the heat semigroup, in its pointwise continuous version. -/
def HeatEigen (lam : ℝ) (f : X → ℝ) : Prop :=
  ∀ t > 0, G.heat t f = fun z => Real.exp (-(lam*t)) * f z

/-- The gap is attained on a continuous, mean-zero, nonzero eigenfunction. -/
theorem sharp_gap [Nontrivial X] :
    ∃ lam > 0, G.SpectralGap lam ∧ ∃ u : X →ᵇ ℝ, (∫ z, u z ∂G.μ) = 0 ∧
      0 < G.l2Sq u ∧ G.HeatEigen lam u := by
  obtain ⟨u,hz,hub,hmax⟩ := G.norm_max
  have hp := G.norm_pos hub
  have hi := u.integrable G.μ
  have h2 : Integrable (fun z => u z ^ 2) G.μ := (u^2).integrable _
  obtain ⟨r,hr,hg⟩ := G.exists_spectralGap
  have hlt : G.l2Sq u < 1 := by
    have h : G.l2Sq (G.heat 1 u) ≤ Real.exp (-(2*r*1)) * G.l2Sq u :=
      hg 1 one_pos _ u.continuous.measurable h2 hz
    rw [sq] at hmax
    exact (le_of_mul_le_mul_right (hmax.trans h) hp).trans_lt
      (Real.exp_lt_one_iff.mpr (by linarith))
  let lam := -Real.log (G.l2Sq u) / 2
  have hl : 0 < lam := by unfold lam; linarith [Real.log_neg hp hlt]
  have he : Real.exp (-(2 * lam * 1)) = G.l2Sq u := by
    rw [show -(2 * lam * 1) = Real.log (G.l2Sq u) by unfold lam; ring, Real.exp_log hp]
  have hd : G.decay lam 1 := by unfold decay; rw [he]; exact hub
  have hall := G.decay_all hl hd
  refine ⟨lam,hl,?_,u,hz,hp,G.extremal_eigen hall u hz (by rw [he, ← sq]; exact hmax)⟩
  intro t ht g hm hq hz'
  have hg' := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hq).integrable
    (by norm_num : (1:ENNReal) ≤ 2)
  exact hall t ht g hg' hq hz'

end LiYau.GradientKernel
