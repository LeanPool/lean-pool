/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZAllOrders

/-! Identify the CP10 uniform-fraction/length-biased origin with physical
microstate stationarity. Compare every residual-time survival threshold
and every register. This is not the Palm entrance at time zero. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open A62U12.Flow A62U12.Palm A62U12.Physical A62U12.Window A62U12.Bridge NormedSpace Matrix
  MeasureTheory Set
open scoped Matrix.Norms.Operator ENNReal NNReal
theorem fraction_residual (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ENNReal.ofReal t*uniformFraction {θ : Fraction | s<(1-(θ:ℝ))*t}=ENNReal.ofReal (t-s) := by
  by_cases h : s<t
  · have pt : 0<t := hs.trans_lt h
    let emb := MeasurableEmbedding.subtypeVal (measurableSet_Icc (a:=(0:ℝ)) (b:=1))
    have img : Subtype.val '' {θ : Fraction | s<(1-(θ:ℝ))*t}=Ico 0 (1-s/t) := by
      ext z
      constructor
      · rintro ⟨θ,hθ,rfl⟩; refine ⟨θ.property.1,?_⟩
        have lt := (div_lt_iff₀ pt).mpr hθ;linarith
      · rintro ⟨l,r⟩
        refine ⟨⟨z,l,by linarith [div_nonneg hs ht]⟩,?_,rfl⟩
        exact (div_lt_iff₀ pt).mp (by dsimp;linarith)
    rw [uniformFraction,emb.comap_apply,img,Real.volume_Ico,sub_zero,←ENNReal.ofReal_mul ht]
    congr 1;field_simp
  · have e : {θ : Fraction | s<(1-(θ:ℝ))*t}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro θ hh
      have le := mul_le_of_le_one_left ht (show 1-(θ:ℝ)≤1 by linarith [θ.property.1])
      exact h (hh.trans_le le)
    simp [e,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
theorem tail_tonelli (f : ℝ → ℝ≥0∞) (mf : Measurable f) (s : ℝ) :
    (∫⁻ x in Ioi s,∫⁻ y in Ioi x,f y)=∫⁻ y,f y*ENNReal.ofReal (y-s) := by
  let g (x y : ℝ) := if x<y then f y else 0
  have mg : Measurable (Function.uncurry g) := (mf.comp measurable_snd).ite (measurableSet_lt
    measurable_fst measurable_snd) measurable_const
  have eq (x : ℝ) : (∫⁻ y in Ioi x,f y)=∫⁻ y,g x y := (lintegral_indicator measurableSet_Ioi f).symm
  simp_rw [eq];rw [lintegral_lintegral_swap mg.aemeasurable]
  apply lintegral_congr;intro y
  change (∫⁻ x in Ioi s,(Iio y).indicator (fun _ => f y) x)=_
  rw [lintegral_indicator_const measurableSet_Iio,Measure.restrict_apply measurableSet_Iio]
  congr 1;rw [inter_comm];exact Real.volume_Ioo
theorem length_bias_tail (f : ℝ → ℝ≥0∞) (mf : Measurable f) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ t : ℝ≥0, f t*((t:ℝ≥0∞)*uniformFraction {θ : Fraction | s<(1-(θ:ℝ))*(t:ℝ)}) ∂clockVol)=
      ∫⁻ x in Ioi s,∫⁻ y in Ioi x,f y := by
  simp_rw [show ∀ t : ℝ≥0,(t:ℝ≥0∞)*uniformFraction {θ : Fraction | s<(1-(θ:ℝ))*(t:ℝ)}=ENNReal.ofReal
    ((t:ℝ)-s) from fun t => by simpa using fraction_residual s t hs t.val_nonneg]
  have meas : Measurable (fun t : ℝ≥0 => f t*ENNReal.ofReal
    ((t:ℝ)-s)) := (mf.comp measurable_coe_nnreal_real).mul (by fun_prop)
  rw [tail_tonelli f mf,clockVol,lintegral_map meas (by fun_prop)]
  rw [posVol,←lintegral_indicator measurableSet_Ioi];apply lintegral_congr;intro t
  by_cases ht : 0<t
  · simp [ht,Set.indicator_of_mem,max_eq_left ht.le]
  · have h0 : t-s≤0 := by linarith [le_of_not_gt ht]
    simp [ht,ENNReal.ofReal_of_nonpos h0]
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
theorem entrance_integrable (v : Site A → ℝ) (hv : ∀ x, 0 ≤ v x) (u : W) (s : ℝ) (hs : 0 ≤ s) :
    IntegrableOn (fun t => enter A u (silent A t v)) (Ioi s) := by
  let D l := A.D (A.mark u) l
  let b (l:L) := fun i : X (A.mark u) l => v ⟨(u,l),i⟩
  have h l := (residual_green (D l) (b l) (fun i => hv _) s hs).1
  have eq : (fun t => enter A u (silent A t v))=fun t => (∑ l,flux (D l) (D l).start
    (b l) t)/A.p (A.mark u) := by
    funext t;simp only [enter,Machine.entry,flux,silent_on,Finset.sum_div,div_mul_eq_mul_div,D,b]
  rw [eq];exact (integrable_finsetSum _ (fun l _ => h l)).div_const _
theorem entrance_nonneg (v : Site A → ℝ) (hv : ∀ x, 0 ≤ v x) (u : W) (t : ℝ) (ht : 0 ≤ t) :
    0≤enter A u (silent A t v) := by
  apply Finset.sum_nonneg;intro l _;apply Finset.sum_nonneg;intro i _
  apply mul_nonneg (div_nonneg (mul_nonneg ((A.D _ _).startNonneg _) ((A.D _ _).pos _).le)
    (A.ppos _).le)
  rw [silent_on];apply Finset.sum_nonneg;intro j _
  rw [killed_transition]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    ((transition_prob _ ⟨t,ht⟩ i).1 j)) ((A.D _ _).pos _).le) ((A.D _ _).pos _).le) (hv _)
theorem density_meas (u : W) : Measurable (density A u) := by
  have hcont (l : L) : Continuous (fun t : ℝ => exp (t • doobQ (A.D
    (A.mark u) l))) := continuous_prop _
  unfold density enter
  simp only [silent_on,testM]
  apply Finset.measurable_fun_sum;intro l _
  apply Finset.measurable_fun_sum;intro i _;apply measurable_const.mul
  apply Finset.measurable_fun_sum;
  intro j _;
  exact (((hcont l).matrix_elem i j).measurable).mul measurable_const
theorem stationary_origin_push (u : W) (s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal (atOrigin A u (micro A s []))=ENNReal.ofReal (A.ν u)*
      ∫⁻ t : ℝ≥0,ENNReal.ofReal (density A u t)*((t:ℝ≥0∞)*uniformFraction {θ :
        Fraction | s<(1-(θ:ℝ))*(t:ℝ)}) ∂clockVol := by
  have hv (x : Site A) : 0≤hazardVec A x := div_nonneg ((A.D _ _).exitNonneg _) ((A.D _ _).pos _).le
  have it (a : ℝ) (ha : 0≤a) : IntegrableOn (density A u) (Ioi a) := by
    change IntegrableOn (fun t => enter A u (silent A t (hazardVec A))) (Ioi a)
    exact entrance_integrable A _ hv u _ ha
  have it0 : IntegrableOn (survive A u) (Ioi s) := by
    change IntegrableOn (fun t => enter A u (silent A t (fun _ => 1))) (Ioi s)
    exact entrance_integrable A _ (fun _ => zero_le_one) u s hs
  have eq (a : ℝ) (ha : 0≤a) : ENNReal.ofReal (survive A u a)=∫⁻ z in Ioi a, ENNReal.ofReal (density
    A u z) := by
    rw [right_censor A u _ ha,ofReal_integral_eq_lintegral_ofReal (it a ha)]
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi a) measurableSet_Ioi] with z hz
    exact entrance_nonneg A _ hv u z (ha.trans hz.out.le)
  rw [length_bias_tail _ ((density_meas A u).ennreal_ofReal) _ hs,stationary_no_boundary A u s
    hs,ENNReal.ofReal_mul (A.nu0 _)]
  congr 1;rw [ofReal_integral_eq_lintegral_ofReal it0]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi s) measurableSet_Ioi] with z hz
    exact eq z (hs.trans hz.out.le)
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi s) measurableSet_Ioi] with z hz
    exact entrance_nonneg A _ (fun _ => zero_le_one) u z (hs.trans hz.out.le)
end A62U12.Path
