/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B145.RawClosure
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzpObservedPrice
public import LeanPool.BinaryMovieApproximation.A62U12.HTraffic
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The actual-jump axis in C195 Appendix A.1: finite stationary flux accounting,
scaled-bin geometry, finite-KL binary coarse graining, and fixed-window contrast.
No change to the source case or its definitions. -/

@[expose] public section

noncomputable section
namespace C195.ActualJump
open MeasureTheory InformationTheory Set A62U12.Ideal A62U12.Family A62U12.Path U12B145
open scoped ENNReal


variable {X : Type*} [Fintype X]

/-- The exact actual stationary state-change intensity. Self transitions are
zero by `StationaryRates.diagonal`; no uniformization is used. -/
def traffic (C : StationaryRates X) : ℝ :=
  ∑ i, ∑ j, C.π i * C.rate i j

/-- Stationary jump traffic between states that both carry the true label. -/
def centralTraffic (C : StationaryRates X) (b : X → Bool) : ℝ :=
  ∑ i, ∑ j, if b i = true ∧ b j = true then C.π i * C.rate i j else 0

/-- Stationary intensity of crossings from a false-labeled state to a true-labeled state. -/
def entrance (C : StationaryRates X) (b : X → Bool) : ℝ :=
  ∑ i, ∑ j, if b i = false ∧ b j = true then C.π i * C.rate i j else 0

theorem traffic_nonneg (C : StationaryRates X) : 0 ≤ traffic C :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (C.weight_nonneg i) (C.nonneg i j)

/-- Genuine incoming crossings plus central internal jumps are just
column sums on the central set and are bounded by the whole activity.
No irreducibility, reciprocal support or strictly positive masses/exits. -/
theorem central_add_entrance_le (C : StationaryRates X) (b : X → Bool) :
    centralTraffic C b + entrance C b ≤ traffic C := by
  unfold centralTraffic entrance traffic
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  cases hi : b i <;> cases hj : b j <;>
    simp [mul_nonneg (C.weight_nonneg i) (C.nonneg i j)]


/-- The unrestricted finite stationary chain may be restricted to its
positive-weight support without adding silent auxiliary jumps. -/
def supportRates (C : StationaryRates X) : StationaryRates (Support C) where
  π i := C.π i
  rate i j := C.rate i j
  weight_nonneg i := i.property.le
  total := (sum_support C C.π (fun _ h => weight_outside C h)).trans C.total
  nonneg i j := C.nonneg i j
  diagonal i := C.diagonal i
  stationary i := by
    rw [sum_support C (fun j => C.π i*C.rate i j)
          (fun _ h => by rw [rate_closed C i h, mul_zero]),
        sum_support C (fun j => C.π j*C.rate j i)
          (fun _ h => by rw [weight_outside C h, zero_mul])]
    exact C.stationary i

theorem traffic_support_eq (C : StationaryRates X) :
    traffic (supportRates C) = traffic C := by
  unfold traffic
  change (∑ i : Support C, ∑ j : Support C, C.π i*C.rate i j) = _
  rw [← sum_support C (fun i => ∑ j, C.π i*C.rate i j) (fun _ h => by simp [weight_outside C h])]
  apply Finset.sum_congr rfl
  intro i _
  exact sum_support C (fun j => C.π i*C.rate i j) (fun _ h => by rw [rate_closed C i h, mul_zero])

theorem support_exit_eq (C : StationaryRates X) (i : Support C) :
    (∑ j, (supportRates C).rate i j) = ∑ j, C.rate i j :=
  sum_support C (C.rate i) (fun _ h => rate_closed C i h)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Restricting observation to one measurable event cannot increase finite
KL. The Radon–Nikodym derivative agrees on that event. -/
theorem event_kl_le (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set Ω} (hE : MeasurableSet E) (hac : μ ≪ ν) :
    klDiv (μ.restrict E) (ν.restrict E) ≤ klDiv μ ν := by
  rw [klDiv_eq_lintegral_klFun_of_ac hac,
      klDiv_eq_lintegral_klFun_of_ac (hac.restrict E)]
  calc
    _ = ∫⁻ x in E, ENNReal.ofReal (klFun ((μ.rnDeriv ν x).toReal)) ∂ν := by
      apply lintegral_congr_ae
      have hd : (ν.restrict E).withDensity (μ.rnDeriv ν) = μ.restrict E := by
        rw [← restrict_withDensity hE, Measure.withDensity_rnDeriv_eq μ ν hac]
      have eq := Measure.rnDeriv_withDensity (ν.restrict E) (Measure.measurable_rnDeriv μ ν)
      rw [hd] at eq
      filter_upwards [eq] with x hx
      rw [hx]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- The Poisson/intensity part of binary coarse graining, with zero bins
handled before real-valued logs. For finite KL and positive late mass,
absolute continuity forces the compared early mass to be positive. -/
theorem poisson_event_le_budget (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set Ω} (hE : MeasurableSet E) {B : ℝ} (hB : 0 ≤ B)
    (budget : klDiv μ ν ≤ ENNReal.ofReal B) (hY : 0 < μ.real E) :
    0 < ν.real E ∧ A62U12.dP (μ.real E) (ν.real E) ≤ B := by
  have htop : klDiv μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top budget
  have hac := (klDiv_ne_top_iff.mp htop).1
  have pos : 0 < ν.real E := by
    apply ENNReal.toReal_pos _ (measure_ne_top ν E)
    intro eq
    have hz : μ.real E = 0 := by simp [measureReal_def, hac eq]
    exact hY.ne' hz
  have h := (event_kl_le μ ν hE hac).trans budget
  have hfin : klDiv (μ.restrict E) (ν.restrict E) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hh := klDiv_ne_top_iff.mp hfin
  have lo := mul_log_le_toReal_klDiv hh.1 hh.2
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hB] at hi
  have eq₁ : (μ.restrict E).real univ = μ.real E := by simp [measureReal_def]
  have eq₂ : (ν.restrict E).real univ = ν.real E := by simp [measureReal_def]
  rw [eq₁, eq₂] at lo
  exact ⟨pos, by unfold A62U12.dP; linarith⟩

/-- Exact geometric contraction of the printed late bin into the depleted
interval's equal-width edge bin. The endpoint b is included in the latter. -/
theorem scaled_late_bin_subset {B s : ℝ} (hB : 0 < B) (hs : 0 < s) :
    (fun t : ℝ => (B / (B+s))*t) '' Ioc B (B+s) ⊆ Ioc (B-s) B := by
  rintro _ ⟨t, ht, rfl⟩
  have p : 0 < B+s := by positivity
  have l : B-s < B/(B+s)*B := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ p]
    nlinarith only [sq_pos_of_ne_zero hs.ne']
  refine ⟨l.trans (mul_lt_mul_of_pos_left ht.1 (div_pos hB p)), ?_⟩
  calc
    B/(B+s)*t ≤ B/(B+s)*(B+s) := mul_le_mul_of_nonneg_left ht.2 (div_pos hB p).le
    _ = B := div_mul_cancel₀ B p.ne'

/-- Finite, real-valued genuine movie intensity estimates for the same CP30
window, with no competitor hypotheses beyond exact event-TV and finite
observed law. The duration masses come from the actual ray readout in the
following reconstruction layer, not from samples at a discrete grid. -/
theorem exact_window_contrast (k c hc u v z ε) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c)
    (he : 0 < ε) (hscale : 4 * ε / (u * perGuard k u v z c) < Real.log 2) :
    let L := reach k v z
    let R := outerR k u v z c
    let B := hi c
    let s := 4*ε/(u*perGuard k u v z c)
    let P := (idealFilm k c hc).map (readWindow id (-L) (L+R))
    ∀ (Q : Measure (Icc 0 (L+R) → Bool)) [IsFiniteMeasure Q],
      eventTV P Q ≤ ENNReal.ofReal ε →
      (Q.real (windowTest k u v z L R (times (B-s) B)))/u ≤ ε/u ∧
      3*(ε/u) ≤ (Q.real (windowTest k u v z L R (times B (B+s))))/u := by
  intro L R B s P Q _ tv
  have hm := perGuard_pos k hu hv hz (c:=c)
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨early, late⟩ := ordinary_tv_evidence k c hc u v z s hu hv hcut hz hshort hs hscale Q _ tv
  have earlyR := ENNReal.toReal_mono ENNReal.ofReal_ne_top early
  rw [ENNReal.toReal_ofReal he.le] at earlyR
  have finite := measure_ne_top Q (windowTest k u v z L R (times B (B+s)))
  have lateR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite, ENNReal.ofReal_ne_top⟩) late
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le,
      ENNReal.toReal_add finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal he.le] at lateR
  have coef : (gain k u v z c).toReal = u*perGuard k u v z c := by
    unfold perGuard; field_simp
  have prod : (u*perGuard k u v z c)*s = 4*ε := by
    dsimp [s]; field_simp
  rw [coef, prod] at lateR
  refine ⟨div_le_div_of_nonneg_right earlyR hu.le, ?_⟩
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hu]
  change 3*ε ≤ (Q (windowTest k u v z L R (times B (B+s)))).toReal
  linarith


variable {M : Type*} [MeasurableSpace M]

/-- C195 Appendix A.1's marked duration law, scaled only in the duration
coordinate, with the finite marked intensity measured before and after.
This theorem proves Eq. (70) from the explicit physical law/record
interfaces; it does not assert those interfaces follow from cylinders. -/
theorem actual_jump_floor_of_marked_budget (C : StationaryRates X) (b : X → Bool)
    (ν : Measure (ℝ × M)) [IsFiniteMeasure ν] (mark : Set M) (hmark : MeasurableSet mark)
    (k c hc u v z ε) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (he : 0 < ε)
    (hscale : 4 * ε / (u * perGuard k u v z c) < Real.log 2) :
    let L := reach k v z
    let R := outerR k u v z c
    let B := hi c
    let m := perGuard k u v z c
    let s := 4*ε/(u*m)
    let T := fun p : ℝ × M => ((B/(B+s))*p.1, p.2)
    ∀ (Q : Measure (Icc 0 (L+R) → Bool)) [IsFiniteMeasure Q],
      eventTV ((idealFilm k c hc).map (readWindow id (-L) (L+R))) Q ≤ ENNReal.ofReal ε →
      Q.real (windowTest k u v z L R (times (B-s) B)) = u*ν.real (Ioc (B-s) B ×ˢ mark) →
      Q.real (windowTest k u v z L R (times B (B+s))) = u*ν.real (Ioc B (B+s) ×ˢ mark) →
      klDiv (ν.map T) ν ≤ ENNReal.ofReal
        ((centralTraffic C b + entrance C b)*(Real.log (1+s/B)-(s/B)/(1+s/B))) →
      B^2*u*m^2*(3*Real.log 3-2)/(8*ε) ≤ traffic C := by
  intro L R B m s T Q _ tv eQ lQ budget
  have hm : 0 < m := perGuard_pos k hu hv hz
  have hs : 0 < s := by dsimp [s]; positivity
  have hc0 : 0 ≤ c := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3/2)).trans hc
  have hB : 0 < B := by
    change 0 < hi c; unfold hi; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have hT : Measurable T := by dsimp [T]; fun_prop
  let E := T ⁻¹' (Ioc (B-s) B ×ˢ mark)
  have hE : MeasurableSet E := (measurableSet_Ioc.prod hmark).preimage hT
  have late_sub : Ioc B (B+s) ×ˢ mark ⊆ E := by
    rintro ⟨t,j⟩ ⟨ht,hj⟩
    exact ⟨scaled_late_bin_subset hB hs ⟨t,ht,rfl⟩,hj⟩
  obtain ⟨hx,hy⟩ := exact_window_contrast k c hc u v z ε hu hv hcut hz hshort he hscale Q tv
  change Q.real (windowTest k u v z L R (times (B-s) B))/u ≤ ε/u at hx
  change 3*(ε/u) ≤ Q.real (windowTest k u v z L R (times B (B+s)))/u at hy
  rw [eQ, mul_comm u, mul_div_cancel_right₀ _ hu.ne'] at hx
  rw [lQ, mul_comm u, mul_div_cancel_right₀ _ hu.ne'] at hy
  -- Process the *early* test under the contracted law: its preimage contains
  -- the whole late bin. No equality with the whole early bin is assumed.
  have hy' : 3*(ε/u) ≤ (ν.map T).real (Ioc (B-s) B ×ˢ mark) := by
    have le := measure_mono (μ:=ν) late_sub
    have leR := ENNReal.toReal_mono (measure_ne_top ν E) le
    have e := Measure.map_apply (μ:=ν) hT (measurableSet_Ioc.prod hmark :
      MeasurableSet (Ioc (B-s) B ×ˢ mark))
    simp only [measureReal_def, e]
    exact hy.trans leR
  let penalty := Real.log (1+s/B)-(s/B)/(1+s/B)
  have p0 : 0 ≤ penalty := by
    change 0 ≤ Real.log (1+s/B)-(s/B)/(1+s/B)
    have hpos : 0 < 1+s/B := by positivity
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have e : (1+s/B)⁻¹ - 1 = -(s/B)/(1+s/B) := by field_simp; ring
    rw [e] at h
    rw [neg_div] at h
    exact sub_nonneg.mpr (neg_le_neg_iff.mp h)
  have K0 := traffic_nonneg C
  have joined : klDiv (ν.map T) ν ≤ ENNReal.ofReal (traffic C*penalty) :=
    budget.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (central_add_entrance_le C b) p0))
  obtain ⟨xpos, pois⟩ := poisson_event_le_budget (ν.map T) ν
    (measurableSet_Ioc.prod hmark : MeasurableSet (Ioc (B-s) B ×ˢ mark))
    (mul_nonneg K0 p0) joined ((by positivity : 0 < 3*(ε/u)).trans_le hy')
  have yp : 0 < (ν.map T).real (Ioc (B-s) B ×ˢ mark) :=
    ((by positivity : 0 < 3*(ε/u)).trans_le hy')
  exact A62U12.inverse_traffic_floor K0 hB hu hm he xpos yp rfl hx hy' pois


/-! Relative entropy of the actual holding-time density.  This lemma
requires a positive *actual* exit rate at a completed jump; an absorbing
state does not contribute a completed clock. -/
/-- Exponential holding-time density with rate `a`, valued in the extended nonnegative reals. -/
def holdDensity (a t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a*Real.exp (-a*t))

/-- Measure on strictly positive durations with the exponential density of rate `a`. -/
def holdLaw (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (holdDensity a)

theorem holdDensity_measurable (a : ℝ) : Measurable (holdDensity a) := by
  unfold holdDensity
  fun_prop

theorem hold_prob (a : ℝ) (ha : 0 < a) : IsProbabilityMeasure (holdLaw a) := by
  constructor
  rw [holdLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold holdDensity
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((exp_neg_integrableOn_Ioi (0:ℝ) ha).const_mul a) (ae_of_all _ (fun _ => by positivity)),
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  rw [mul_comm, div_mul_cancel₀ 1 ha.ne', ENNReal.ofReal_one]

theorem hold_first_moment (a : ℝ) (ha : 0 < a) :
    Integrable (id : ℝ → ℝ) (holdLaw a) ∧ ∫ t, t ∂holdLaw a = 1/a := by
  have h : IntegrableOn (fun t : ℝ => t * Real.exp (-a*t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
        (show (-1:ℝ) < 1 by norm_num) one_pos ha)
  have he : ∫ t : ℝ in Ioi 0, t*Real.exp (-a*t) = (1/a)^2 := by
    have e := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) ha
    rw [show (2:ℝ)-1=1 by norm_num] at e
    have g : Real.Gamma 2 = 1 := by
      convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
    simpa [Real.rpow_natCast, g, neg_mul] using e
  have formula (t : ℝ) : (holdDensity a t).toReal • t = a*(t*Real.exp (-a*t)) := by
    rw [holdDensity, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring
  constructor
  · unfold holdLaw
    apply (integrable_withDensity_iff_integrable_smul' (holdDensity_measurable a) (ae_of_all _
      (fun _ => ENNReal.ofReal_lt_top))).2
    simp_rw [id_eq, formula]
    exact h.const_mul a
  · unfold holdLaw
    rw [integral_withDensity_eq_integral_toReal_smul (holdDensity_measurable a)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp_rw [formula]
    rw [integral_const_mul, he]
    field_simp

/-- Pointwise likelihood ratio of the rate-`a` holding density to the rate-`b` density. -/
def holdTilt (a b t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((a/b)*Real.exp ((b-a)*t))

theorem holdTilt_measurable (a b : ℝ) : Measurable (holdTilt a b) := by
  unfold holdTilt
  fun_prop

theorem holdLaw_tilt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (holdLaw b).withDensity (holdTilt a b) = holdLaw a := by
  unfold holdLaw
  rw [← withDensity_mul _ (holdDensity_measurable b) (holdTilt_measurable a b)]
  congr 1
  ext t
  change holdDensity b t * holdTilt a b t = holdDensity a t
  unfold holdDensity holdTilt
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ b*Real.exp (-b*t))]
  congr 1
  calc
    b * Real.exp (-b*t) * (a/b * Real.exp ((b-a)*t))
      = a * (Real.exp (-b*t) * Real.exp ((b-a)*t)) := by field_simp
    _ = _ := by rw [← Real.exp_add, show -b*t+(b-a)*t = -a*t by ring]

theorem hold_llr {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    llr (holdLaw a) (holdLaw b) =ᵐ[holdLaw a]
      (fun t => Real.log (a/b)+(b-a)*t) := by
  let _ : IsProbabilityMeasure (holdLaw b) := hold_prob b hb
  have ac : holdLaw a ≪ holdLaw b := by
    rw [← holdLaw_tilt ha hb]
    apply withDensity_absolutelyContinuous
  have rd := Measure.rnDeriv_withDensity (holdLaw b) (holdTilt_measurable a b)
  rw [holdLaw_tilt ha hb] at rd
  filter_upwards [ac.ae_le rd] with t ht
  change Real.log (((holdLaw a).rnDeriv (holdLaw b) t).toReal) = _
  rw [ht, holdTilt, ENNReal.toReal_ofReal (by positivity),
    Real.log_mul (div_ne_zero ha.ne' hb.ne') (Real.exp_ne_zero _), Real.log_exp]

/-- Exact relative entropy between two positive-rate holding laws.
Taking a=b/c gives the per-clock dilation cost c-1-log c in Eq. (68). -/
theorem hold_kl_rate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    klDiv (holdLaw a) (holdLaw b) =
      ENNReal.ofReal (Real.log (a/b)+(b-a)/a) := by
  let _ : IsProbabilityMeasure (holdLaw a) := hold_prob a ha
  let _ : IsProbabilityMeasure (holdLaw b) := hold_prob b hb
  have I := (hold_first_moment a ha).1
  change Integrable (fun t : ℝ => t) (holdLaw a) at I
  have I' : Integrable (fun t => Real.log (a/b)+(b-a)*t) (holdLaw a) :=
    (integrable_const _).add (I.const_mul _)
  have ac : holdLaw a ≪ holdLaw b := by
    rw [← holdLaw_tilt ha hb]
    apply withDensity_absolutelyContinuous
  rw [klDiv_of_ac_of_integrable ac (I'.congr (hold_llr ha hb).symm),
    integral_congr_ae (hold_llr ha hb), integral_add (integrable_const _) (I.const_mul _),
    integral_const, integral_const_mul, (hold_first_moment a ha).2]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  ring_nf

theorem hold_kl_scale_rate {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    klDiv (holdLaw (b/c)) (holdLaw b) = ENNReal.ofReal (c-1-Real.log c) := by
  rw [hold_kl_rate (div_pos hb hc) hb]
  congr 1
  have e : (b/c)/b = c⁻¹ := by field_simp
  have f : (b-b/c)/(b/c) = c-1 := by field_simp
  rw [e, f, Real.log_inv]
  ring


/-- The pushforward is literally the holding law with the rate divided by
the dilation, not merely an abstract same-KL comparison. -/
theorem hold_map_mul (a c : ℝ) (hc : 0 < c) :
    (holdLaw a).map (c * ·) = holdLaw (a/c) := by
  let f : ℝ → ℝ := (c * ·)
  let V : Measure ℝ := volume.restrict (Ioi 0)
  change (V.withDensity (holdDensity a)).map f = V.withDensity (holdDensity (a/c))
  have fm : Measurable f := measurable_const_mul _
  have pre : f ⁻¹' Ioi (0:ℝ) = Ioi 0 := by
    ext t
    exact (mul_pos_iff_of_pos_left hc)
  have vmap : V.map f = ENNReal.ofReal c⁻¹ • V := by
    dsimp [V]
    rw [← pre, ← Measure.restrict_map fm measurableSet_Ioi, Real.map_volume_mul_left hc.ne',
      Measure.restrict_smul, pre, abs_of_pos (inv_pos.mpr hc)]
  ext1 E hE
  rw [Measure.map_apply fm hE, withDensity_apply _ (fm hE), withDensity_apply _ hE]
  have density (t : ℝ) : holdDensity a t =
      (fun y => ENNReal.ofReal (a*Real.exp (-(a/c)*y))) (f t) := by
    unfold holdDensity f
    congr 2
    field_simp
  simp_rw [density]
  rw [← setLIntegral_map (μ:=V) (f:=fun y : ℝ => ENNReal.ofReal (a*Real.exp (-(a/c)*y)))
    hE (by fun_prop) fm, vmap, setLIntegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro x
  unfold holdDensity
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hc).le]
  congr 1
  ring

theorem hold_kl_dilation {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    klDiv ((holdLaw a).map (c * ·)) (holdLaw a) =
      ENNReal.ofReal (c-1-Real.log c) := by
  rw [hold_map_mul a c hc, hold_kl_scale_rate ha hc]


/-- Independent probability factors have additive KL, including infinite
values. Proof uses the pinned Mathlib kernel chain rule and swap law. -/
theorem product_kl {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p q : Measure β) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    klDiv (μ.prod p) (ν.prod q) = klDiv μ ν + klDiv p q := by
  have symm (r t : Measure β) [IsProbabilityMeasure r] [IsProbabilityMeasure t] :
      klDiv (μ.prod r) (μ.prod t) = klDiv (r.prod μ) (t.prod μ) := by
    apply le_antisymm
    · have h := klDiv_map_le (r.prod μ) (t.prod μ) measurable_swap
      simpa only [Measure.prod_swap] using h
    · have h := klDiv_map_le (μ.prod r) (μ.prod t) measurable_swap
      simpa only [Measure.prod_swap] using h
  have fixed : klDiv (p.prod μ) (q.prod μ) = klDiv p q := by
    simpa only [Measure.compProd_const] using
      (klDiv_compProd_left p q (ProbabilityTheory.Kernel.const β μ))
  have eq := klDiv_compProd_eq_add μ ν (ProbabilityTheory.Kernel.const α p)
    (ProbabilityTheory.Kernel.const α q)
  simp only [Measure.compProd_const] at eq
  simpa only [symm p q, fixed] using eq

/-- Nested product of one real holding time per step, with the empty itinerary represented by
unit. -/
@[reducible] def HoldVector : ℕ → Type
  | 0 => Unit
  | n+1 => ℝ × HoldVector n

@[reducible] instance holdVectorSpace : (n : ℕ) → MeasurableSpace (HoldVector n)
  | 0 => ⊤
  | n+1 => @Prod.instMeasurableSpace ℝ (HoldVector n) inferInstance (holdVectorSpace n)

/-- Independent product of exponential holding laws with the rate at each itinerary position. -/
def itineraryHolds : (n : ℕ) → (Fin n → ℝ) → Measure (HoldVector n)
  | 0, _ => Measure.dirac ()
  | n+1, rate => (holdLaw (rate 0)).prod (itineraryHolds n (rate ∘ Fin.succ))

theorem itineraryHolds_prob (n : ℕ) (rate : Fin n → ℝ) (pos : ∀ i, 0 < rate i) :
    IsProbabilityMeasure (itineraryHolds n rate) := by
  induction n with
  | zero => exact ⟨Measure.dirac_apply_of_mem (mem_univ (():Unit))⟩
  | succ n ih =>
    let _ : IsProbabilityMeasure (holdLaw (rate 0)) := hold_prob (rate 0) (pos 0)
    let _ : IsProbabilityMeasure (itineraryHolds n (rate ∘ Fin.succ)) :=
      ih (rate ∘ Fin.succ) (fun i => pos i.succ)
    change IsProbabilityMeasure ((holdLaw (rate 0)).prod (itineraryHolds n (rate ∘ Fin.succ)))
    infer_instance

/-- Multiply the selected itinerary durations by `c` and leave the other coordinates fixed. -/
def itineraryScale : (n : ℕ) → (Fin n → Bool) → ℝ → HoldVector n → HoldVector n
  | 0, _, _ => id
  | n+1, chosen, c =>
      Prod.map (fun t => if chosen 0 then c*t else t) (itineraryScale n (chosen ∘ Fin.succ) c)

theorem itineraryScale_measurable (n : ℕ) (chosen : Fin n → Bool) (c : ℝ) :
    Measurable (itineraryScale n chosen c) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    rw [itineraryScale]
    exact (show Measurable (fun t : ℝ => if chosen 0 then c*t else t) from by
      by_cases h : chosen 0
      · simpa [h] using (measurable_const_mul c)
      · simpa [h] using (show Measurable (fun t : ℝ => t) from by fun_prop)) |>.prodMap (ih _)

/-- Divide the rates on selected legs by `c`, leaving the other legs unchanged. -/
def itineraryRates {n : ℕ} (rate : Fin n → ℝ) (chosen : Fin n → Bool) (c : ℝ) (i : Fin n) :=
  if chosen i then rate i/c else rate i

theorem itinerary_map (n : ℕ) (rate : Fin n → ℝ) (pos : ∀ i, 0 < rate i)
    (chosen : Fin n → Bool) {c : ℝ} (hc : 0 < c) :
    (itineraryHolds n rate).map (itineraryScale n chosen c) =
      itineraryHolds n (itineraryRates rate chosen c) := by
  induction n with
  | zero => simp [itineraryHolds, itineraryScale]
  | succ n ih =>
    have t : (itineraryRates rate chosen c) ∘ Fin.succ =
        itineraryRates (rate ∘ Fin.succ) (chosen ∘ Fin.succ) c := by rfl
    have hme : Measurable (fun t : ℝ => if chosen 0 then c*t else t) := by
      by_cases h : chosen 0
      · simpa [h] using (measurable_const_mul c)
      · simpa [h] using (show Measurable (fun t : ℝ => t) from by fun_prop)
    let _ : IsProbabilityMeasure (itineraryHolds n (rate ∘ Fin.succ)) :=
      itineraryHolds_prob n _ (fun i => pos i.succ)
    simp only [itineraryHolds, itineraryScale]
    rw [← Measure.map_prod_map _ _ hme (itineraryScale_measurable n _ c),
      ih (rate ∘ Fin.succ) (fun i => pos i.succ) (chosen ∘ Fin.succ), t]
    by_cases h : chosen 0
    · simp only [h, ite_true, itineraryRates]
      rw [hold_map_mul _ _ hc]
    · have eq : (fun t : ℝ => if chosen 0 then c*t else
      t) = id := by funext t; rw [ite_eq_right h]; rfl
      rw [eq, Measure.map_id, itineraryRates, ite_eq_right h]


/-- For a fixed finite embedded itinerary, scaling just the selected
completed holds costs one exact dilation penalty per selected clock.
Rates may differ from state to state. No uniformization. The independence
and rate identification for a random physical itinerary are a separate
disintegration theorem. -/
theorem itinerary_kl (n : ℕ) (rate : Fin n → ℝ) (pos : ∀ i, 0 < rate i)
    (chosen : Fin n → Bool) {c : ℝ} (hc : 0 < c) :
    klDiv ((itineraryHolds n rate).map (itineraryScale n chosen c)) (itineraryHolds n rate) =
      ∑ i, if chosen i then ENNReal.ofReal (c-1-Real.log c) else 0 := by
  rw [itinerary_map n rate pos chosen hc]
  induction n with
  | zero => simp [itineraryHolds]
  | succ n ih =>
    have t : (itineraryRates rate chosen c) ∘ Fin.succ =
        itineraryRates (rate ∘ Fin.succ) (chosen ∘ Fin.succ) c := by rfl
    have pos' (i : Fin (n+1)) : 0 < itineraryRates rate chosen c i := by
      unfold itineraryRates
      split
      · exact div_pos (pos i) hc
      · exact pos i
    let _ : IsProbabilityMeasure (holdLaw (itineraryRates rate chosen c 0)) := hold_prob _ (pos' 0)
    let _ : IsProbabilityMeasure (holdLaw (rate 0)) := hold_prob _ (pos 0)
    let _ : IsProbabilityMeasure (itineraryHolds n ((itineraryRates rate chosen c) ∘ Fin.succ)) :=
      itineraryHolds_prob n _ (fun i => pos' i.succ)
    let _ : IsProbabilityMeasure (itineraryHolds n (rate ∘ Fin.succ)) :=
      itineraryHolds_prob n _ (fun i => pos i.succ)
    simp only [itineraryHolds]
    rw [product_kl, t, ih (rate ∘ Fin.succ) (fun i=> pos i.succ) (chosen ∘ Fin.succ),
      Fin.sum_univ_succ]
    simp only [Function.comp_apply]
    by_cases h : chosen 0
    · simp [itineraryRates, h, hold_kl_scale_rate (pos 0) hc]
    · simp [itineraryRates, h]

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]

/-- The data-processing join from an actual marked microscopic record.
The same map forgets the hidden itinerary in both laws. The nonnegative
per-hold price multiplies the finite intensity of selected genuine holds,
not a uniformization rate. Supplying the record-law/count identities for
all raw CTMCs is a separate obligation. -/
theorem record_kl_pushdown (C : StationaryRates X) (b : X → Bool)
    (P : Measure Z) [IsFiniteMeasure P] (g : Z → Y) (hg : Measurable g)
    (S : Z → Z) (hS : Measurable S) (T : Y → Y) (hT : Measurable T)
    (Comm : g ∘ S = T ∘ g) {N φ : ℝ} (φ0 : 0 ≤ φ)
    (hN : N ≤ centralTraffic C b + entrance C b)
    (hKL : klDiv (P.map S) P ≤ ENNReal.ofReal (N * φ)) :
    klDiv ((P.map g).map T) (P.map g) ≤
      ENNReal.ofReal ((centralTraffic C b + entrance C b)*φ) := by
  rw [Measure.map_map hT hg, ← Comm, ← Measure.map_map hg hS]
  exact (klDiv_map_le (P.map S) P hg).trans (hKL.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hN φ0)))

end C195.ActualJump
