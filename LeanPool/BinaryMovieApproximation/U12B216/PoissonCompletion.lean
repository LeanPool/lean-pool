/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B216.ClockCompletion
public import LeanPool.BinaryMovieApproximation.U12B139.NativeGaps

/-! Exact independent finite Poisson side and center counts from the
same literal epoch law. This completes the whole unselected observed
word completion limit, without constructing bilateral arrival gaps. -/

@[expose] public section
namespace U12B216
open Set Filter MeasureTheory ProbabilityTheory U12B206 U12B213 U12B136 U12B139 U12B143
open A62U12.Ideal (Epochs epochLaw ticks ticks_end)
open scoped Topology ENNReal NNReal
noncomputable section




open scoped Classical in
/-- Length of the unit observation window together with two margins of width `m`. -/
def horizon (m : ℕ) : ℝ := 2*(m:ℝ)+1

open scoped Classical in
theorem horizon_pos (m : ℕ) : 0<horizon m := by unfold horizon;positivity

open scoped Classical in
/-- Partition the playback horizon at both endpoints of the central unit window. -/
def boxPartition (m : ℕ) : Partition 2 (horizon m) where
  time := ![0,(m:ℝ),(m:ℝ)+1,horizon m]
  monotone i j h := by
    fin_cases i <;> fin_cases j <;> norm_num [horizon] at * <;> linarith [Nat.cast_nonneg (α:=ℝ) m]
  zero := rfl
  last := rfl

open scoped Classical in
theorem box_gap_left (m : ℕ) (ω : Epochs) (g : strictEpochs (horizon m) ω) :
    gaps (boxPartition m) ω 0=ticks (horizon m) m ω := by
  change ticks (horizon m) m ω-ticks (horizon m) 0 ω=_
  rw [ticks_start g,Nat.sub_zero]

open scoped Classical in
theorem box_gap_mid (m : ℕ) (ω : Epochs) :
    ((gaps (boxPartition m) ω 1:ℕ):ℝ)=bandCount (horizon m) m ((m:ℝ)+1) ω := by
  rw [bandCount,timedRanks_count]
  rfl

open scoped Classical in
theorem box_gap_right (m : ℕ) (ω : Epochs) :
    gaps (boxPartition m) ω 2=ω.1-ticks (horizon m) ((m:ℝ)+1) ω := by
  change ticks (horizon m) (horizon m) ω-ticks (horizon m) ((m:ℝ)+1) ω=_
  rw [ticks_end (horizon_pos m).le]

open scoped Classical in
theorem box_widths (m : ℕ) :
    width (boxPartition m) 0=(m:ℝ) ∧ width (boxPartition m) 1=1 ∧ width (boxPartition
      m) 2=(m:ℝ) := by
  refine ⟨by change (m:ℝ)-0=m;ring,by change (m:ℝ)+1-m=1;ring,?_⟩
  change horizon m-((m:ℝ)+1)=m
  unfold horizon
  ring

open scoped Classical in
theorem poisson_nat_mean {h d : ℝ} (h0 : 0 < h) (dn : 0 ≤ d) :
    Integrable (fun n : ℕ=>(n:ℝ)) (poissonMeasure (d/h).toNNReal) ∧
      (∫ n : ℕ,(n:ℝ) ∂poissonMeasure (d/h).toNNReal)=d/h := by
  let ν := poissonMeasure (d/h).toNNReal
  have I : Integrable (centeredCount h
    d) ν := MemLp.integrable (by norm_num) (poisson_centered_L2 h0 dn)
  have J : Integrable (fun n : ℕ=>(n:ℝ)*h) ν := by
    have p : (fun n : ℕ=>centeredCount h d n+d)=(fun n : ℕ=>(n:ℝ)*h) := by
      funext n
      unfold centeredCount
      ring
    exact p ▸ I.add (integrable_const d)
  have K : Integrable (fun n : ℕ=>(n:ℝ)) ν := by
    have p : (fun n : ℕ=>((n:ℝ)*h)/h)=(fun n : ℕ=>(n:ℝ)) := by
      funext n
      exact mul_div_cancel_right₀ _ h0.ne'
    exact p ▸ J.div_const h
  refine ⟨K,?_⟩
  have Eq : ∫ n : ℕ,(n:ℝ)*h ∂ν=d := by
    have p : (fun n : ℕ=>(n:ℝ)*h)=(fun n : ℕ=>centeredCount h d n+d) := by
      funext n
      unfold centeredCount
      ring
    rw [p,integral_add I (integrable_const
      d),poisson_centered_mean h0 dn,integral_const,probReal_univ,
      one_smul,zero_add]
  have E := integral_mul_const h (f:=fun n : ℕ=>(n:ℝ)) (μ:=ν)
  change (∫ n : ℕ,(n:ℝ) ∂ν)=d/h
  exact (eq_div_iff h0.ne').mpr (E.symm.trans Eq)

open scoped Classical in
theorem poisson_nat_mean_en {h d : ℝ} (h0 : 0 < h) (dn : 0 ≤ d) :
    (∫⁻ n : ℕ,(n:ℝ≥0∞) ∂poissonMeasure (d/h).toNNReal)=ENNReal.ofReal (d/h) := by
  have p := poisson_nat_mean h0 dn
  have e (n : ℕ) : ENNReal.ofReal (n:ℝ)=(n:ℝ≥0∞) := by simp
  simp_rw [←e]
  rw [←ofReal_integral_eq_lintegral_ofReal p.1 (Eventually.of_forall fun n=>Nat.cast_nonneg _),p.2]

open scoped Classical in
/-- Poisson probability that a margin of length `m` contains at least `K` ticks at step size
`h`. -/
def enoughProb (h : ℝ) (K m : ℕ) : ℝ :=
  (poissonMeasure ((m:ℝ)/h).toNNReal).real (Ici K)

open scoped Classical in
theorem enoughProb_nonneg (h : ℝ) (K m : ℕ) : 0≤enoughProb h K m := ENNReal.toReal_nonneg

open scoped Classical in
theorem poisson_enough_tendsto {h : ℝ} (h0 : 0 < h) (K : ℕ) :
    Tendsto (enoughProb h K) atTop (𝓝 1) := by
  have S (m : ℕ) : enoughProb h K m =
      1-(∑ j∈Finset.range K,Real.exp (-((m:ℝ)/h))*((m:ℝ)/h)^j/(j.factorial:ℝ)) := by
    let ν := poissonMeasure ((m:ℝ)/h).toNNReal
    have t0 : 0≤(m:ℝ)/h := div_nonneg (Nat.cast_nonneg _) h0.le
    have e : (Ici K : Set ℕ)=(↑(Finset.range K):Set ℕ)ᶜ := by ext j; simp
    unfold enoughProb
    rw [e,measureReal_compl ((Set.to_countable (↑(Finset.range K) :
      Set ℕ)).measurableSet),probReal_univ]
    congr 1
    rw [←sum_measureReal_singleton]
    apply Finset.sum_congr rfl
    intro j _
    rw [Measure.real,poissonMeasure_singleton,ENNReal.toReal_ofReal (by positivity),
      Real.coe_toNNReal _ t0]
  have A : Tendsto (fun m : ℕ=>(m:ℝ)/h) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (inv_pos.mpr h0)
  have L (j : ℕ) :
      Tendsto (fun m : ℕ=>Real.exp (-((m:ℝ)/h))*((m:ℝ)/h)^j/(j.factorial:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_comm,zero_div,Function.comp_def] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp A).div_const (j.factorial:ℝ))
  have ls := tendsto_finsetSum (Finset.range K) (fun j _=>L j)
  have es : (fun m=>enoughProb h K m)=fun m : ℕ=>1-(∑ j∈Finset.range K,
      Real.exp (-((m:ℝ)/h))*((m:ℝ)/h)^j/(j.factorial:ℝ)) := funext S
  change Tendsto (fun m : ℕ=>enoughProb h K m) atTop (𝓝 1)
  rw [es]
  simpa only [Finset.sum_const_zero,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub ls

open scoped Classical in
theorem independent_completion_clock {h : ℝ} (h0 : 0 < h) (K m : ℕ) :
    ∫ ω,(clockCover K (horizon m) m ((m:ℝ)+1)).indicator
      (bandCount (horizon m) m ((m:ℝ)+1)) ω ∂epochLaw ((horizon m)/h).toNNReal=
      (enoughProb h K m)^2/h := by
  let T := horizon m
  let ν := epochLaw (T/h).toNNReal
  let C := clockCover K T m ((m:ℝ)+1)
  let B := bandCount T m ((m:ℝ)+1)
  let a := boxPartition m
  let FF (i : Fin 3) (j : ℕ) : ℝ≥0∞ :=
    if i=1 then (j:ℝ≥0∞) else (Ici K).indicator (fun _=>1) j
  have E : (fun ω=>ENNReal.ofReal (C.indicator B ω))=ᵐ[ν] fun ω=>∏ i,FF i (gaps a ω i) := by
    filter_upwards [strict_epoch_ae (horizon_pos m) (T/h).toNNReal] with ω strict
    rw [Fin.prod_univ_three]
    have Xi : ((gaps a ω 1:ℕ):ℝ)=B ω := box_gap_mid m ω
    have aa := box_gap_left m ω strict
    have bb := box_gap_right m ω
    have g0 : gaps a ω 0=ticks T (m:ℝ) ω := aa
    have g2 : gaps a ω 2=ω.1-ticks T ((m:ℝ)+1) ω := bb
    have ob : ENNReal.ofReal (B ω)=(gaps a ω 1:ℝ≥0∞) := by rw [←Xi,ENNReal.ofReal_natCast]
    simp only [FF,show (0:Fin 3)≠1 by decide,show (2:Fin 3)≠1 by decide,ite_false,ite_true,g0,g2]
    by_cases l : K≤ticks T (m:ℝ) ω <;> by_cases r : K≤ω.1-ticks T ((m:ℝ)+1) ω <;>
      simp [C,clockCover,l,r,ob]
  have I : Integrable (C.indicator B) ν := by
    apply (finite_clockNumber (horizon_pos m) h0).mono'
      ((bandCount_measurable _ _ _).indicator (clockCover_measurable ..)).aestronglyMeasurable
    refine Eventually.of_forall (fun ω=>?_ )
    by_cases p : ω∈C
    · rw [Set.indicator_of_mem p,Real.norm_eq_abs,abs_of_nonneg (bandCount_bounded _ _ _ ω).1]
      exact (bandCount_bounded _ _ _ ω).2
    · rw [Set.indicator_of_notMem p,norm_zero];exact Nat.cast_nonneg _
  have nn : 0≤ᵐ[ν] C.indicator B := Eventually.of_forall fun ω=>
    Set.indicator_nonneg (fun _ _=>(bandCount_bounded ..).1) _
  have f := gap_factor a (horizon_pos m) h FF
  have Q (d : ℝ) :
      (∫⁻ j : ℕ,(Ici K).indicator (fun _=> (1:ℝ≥0∞)) j ∂poissonMeasure (d/h).toNNReal)=
        (poissonMeasure (d/h).toNNReal) (Ici K) := by
    rw [lintegral_indicator measurableSet_Ici,setLIntegral_const,one_mul]
  have val : (∫⁻ ω,ENNReal.ofReal (C.indicator B ω) ∂ν)=
      ((poissonMeasure ((m:ℝ)/h).toNNReal) (Ici K))*
        ENNReal.ofReal (1/h)*((poissonMeasure ((m:ℝ)/h).toNNReal) (Ici K)) := by
    rw [lintegral_congr_ae E,f,Fin.prod_univ_three]
    rcases box_widths m with ⟨m0,m1,m2⟩
    simp only [FF,show (0:Fin 3)≠1 by decide,show (2:Fin 3)≠1 by decide,ite_true,
        ite_false,a,m0,m1,m2]
    rw [poisson_nat_mean_en h0 zero_le_one, Q]
  rw [←ofReal_integral_eq_lintegral_ofReal I nn] at val
  have real := congrArg ENNReal.toReal val
  simp only [ENNReal.toReal_ofReal (integral_nonneg_of_ae nn),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one h0.le)] at real
  change (∫ ω,C.indicator B ω ∂ν) = _
  unfold enoughProb Measure.real
  rw [real]
  ring

open scoped Classical in
theorem one_unit_clock_band {h : ℝ} (h0 : 0 < h) (m : ℕ) :
    ∫ ω,bandCount (horizon m) m ((m:ℝ)+1) ω ∂epochLaw ((horizon m)/h).toNNReal=1/h := by
  have e := independent_completion_clock h0 0 m
  have C : clockCover 0 (horizon m) m ((m:ℝ)+1)=Set.univ := by ext ω; simp [clockCover]
  have Q : enoughProb h 0 m=1 := by simp [enoughProb]
  rw [C,Q,Set.indicator_univ,one_pow] at e
  exact e

open scoped Classical in
/-- The genuine bounded physical completion counts recover the full
stationary observed oriented rate at every fixed positive mesh. -/
theorem whole_unselected_completion (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    {h : ℝ} (h0 : 0 < h) (l r : ℕ) :
    Tendsto (fun m : ℕ=>∫ p,fullTimed (horizon m) m ((m:ℝ)+1) l r Set.univ p
      ∂P.prod (epochLaw ((horizon m)/h).toNNReal)) atTop (𝓝 (P.real ingress/h)) := by
  let A (m : ℕ) := ∫ p,fullTimed (horizon m) m ((m:ℝ)+1) l r Set.univ p
    ∂P.prod (epochLaw ((horizon m)/h).toNNReal)
  let q := P.real ingress/h
  have upper (m : ℕ) : A m≤q := by
    have e := (completed_expectation_sandwich P st (horizon_pos m) h0 m ((m:ℝ)+1) 0 l r).2
      Set.univ MeasurableSet.univ
    rw [one_unit_clock_band h0 m] at e
    exact e.trans_eq (by unfold q;ring)
  have lower (K m : ℕ) : P.real (completeNear K l r)*((enoughProb h K m)^2/h)≤A m := by
    have e := (completed_expectation_sandwich P st (horizon_pos m) h0 m ((m:ℝ)+1) K l r).1
    rwa [independent_completion_clock h0 K m] at e
  apply tendsto_order.mpr
  constructor
  · intro y yq
    have a := ((grid_completion_probability P st l r).div_const h).eventually (Ioi_mem_nhds yq)
    obtain ⟨K,K0⟩:=a.exists
    have B := (((poisson_enough_tendsto h0 K).pow 2).div_const h).const_mul (P.real
      (completeNear K l r))
    have C : Tendsto (fun m=>P.real (completeNear K l r)*((enoughProb h K m)^2/h))
        atTop (𝓝 (P.real (completeNear K l r)/h)) := by
      simpa only [one_pow,div_eq_mul_inv,one_mul] using B
    exact (C.eventually (Ioi_mem_nhds K0)).mono (fun m e=>e.trans_le (lower K m))
  · intro y yq
    exact Eventually.of_forall fun m=>(upper m).trans_lt yq

end
end U12B216
