/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierMeasureTransfer
public import LeanPool.BeurlingHelson.WeakSelectionCore
public import LeanPool.BeurlingHelson.PhaseDefectBridge
public import LeanPool.BeurlingHelson.UniformPhaseLift

/-! # Mass drop under the eighth-power frequency map -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierMassDrop
open scoped BigOperators
open MeasureTheory FourierMeasureTransfer FourierHitCover

/-- The polynomial `7 + 6z + 5z^2 + 4z^3 + 3z^4 + 2z^5 + z^6`. -/
def poly7 (z : ℂ) : ℂ := 7+6*z+5*z^2+4*z^3+3*z^4+2*z^5+z^6
/-- The remainder `(z - 1) - (z^8 - 1) / 8`. -/
def residual8 (z : ℂ) : ℂ := (z-1)-(z^8-1)/8

theorem residual8_factor (z : ℂ) : residual8 z= -(z-1)^2*poly7 z/8 := by
  unfold residual8 poly7
  ring

theorem residual8_bound (z : ℂ) (hz : ‖z‖ = 1) : ‖residual8 z‖≤7*(1-z.re) := by
  have hpoly : ‖poly7 z‖≤28 := by
    have he : poly7 z=∑ i∈Finset.range 7,((7-i:ℕ):ℂ)*z^i := by
      simp [poly7,Finset.sum_range_succ]
    rw [he]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_natCast]
    norm_num [Finset.sum_range_succ]
  have hzsq : ‖z-1‖^2=2*(1-z.re) := by
    have h : z.re^2+z.im^2=1 := by
      have hc := Complex.sq_norm z
      rw [hz,Complex.normSq_apply] at hc
      nlinarith
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
    nlinarith
  rw [residual8_factor,norm_div,norm_mul,norm_neg,norm_pow]
  have h8 : ‖(8:ℂ)‖=8 := by norm_num
  rw [h8]
  calc
    _ ≤ ‖z-1‖^2*28/8 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)) (by norm_num)
    _ = _ := by rw [hzsq]; ring

theorem chi_eight (t y : ℝ) : χ (8*t) y=(χ t y)^8 := by
  unfold χ
  have he : (((8*t)*y:ℝ):ℂ)*Complex.I=(8:ℂ)*((t*y:ℝ)*Complex.I) := by push_cast; ring
  rw [he]
  exact Complex.exp_natCast_mul 8 _

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- The masked Fourier transform at `x` with real weight `W`. -/
def rawSignal (θ : ℝ → ℂ) (W : ℝ → ℝ) (x : ℝ) : ℂ :=
  maskedFourier ν θ (fun y=>(W y:ℂ)) x

/-- The integral `∫ W y * (1 - Re (χ t y))` with respect to `ν`. -/
def realDrop (W : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y,W y*(1-(χ t y).re) ∂ν

private theorem rawInt (θ : ℝ → ℂ) (W : ℝ → ℝ) (t : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hWm : Measurable W) (hW : ∀ y, 0 ≤ W y ∧ W y ≤ 1) :
    Integrable (fun y=>θ y*χ t y*(W y:ℂ)) ν := by
  apply (integrable_const (1:ℝ)).mono' ((hθm.mul (χ_measurable _)).mul
    (Complex.measurable_ofReal.comp hWm)).aestronglyMeasurable
  refine Filter.Eventually.of_forall (fun y=>?_ )
  change ‖θ y*χ t y*(W y:ℂ)‖≤1
  rw [norm_mul,norm_mul,χ_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hW y).1]
  simpa using mul_le_mul (hθ y) (hW y).2 (hW y).1 (by norm_num : (0:ℝ)≤1)

theorem drop_integrable (W : ℝ → ℝ) (t : ℝ) (hWm : Measurable W)
    (hW : ∀ y, 0 ≤ W y ∧ W y ≤ 1) :
    Integrable (fun y=>W y*(1-(χ t y).re)) ν := by
  have hm : Measurable (fun y=>W y*(1-(χ t y).re)) :=
    hWm.mul (measurable_const.sub (Complex.continuous_re.measurable.comp (χ_measurable _)))
  apply (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable
  refine Filter.Eventually.of_forall (fun y=>?_ )
  have hr := Complex.abs_re_le_norm (χ t y)
  rw [χ_norm] at hr
  have hb := abs_le.mp hr
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hW y).1 (by linarith [hb.2]))]
  nlinarith [mul_nonneg (sub_nonneg.mpr (hW y).2) (show 0≤1-(χ t y).re by linarith [hb.2])]

theorem raw_difference_bound (θ : ℝ → ℂ) (W : ℝ → ℝ) (x t : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hWm : Measurable W) (hW : ∀ y, 0 ≤ W y ∧ W y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ W v‖ ≤ 2) :
    ‖rawSignal ν θ W (x+t)-rawSignal ν θ W x‖≤1/2+7*realDrop ν W t := by
  let F := fun y=>θ y*χ x y*(W y:ℂ)
  let Z := fun y=>χ t y
  let res := fun y=>F y*residual8 (Z y)
  have hF (y : ℝ) : ‖F y‖≤W y := by
    dsimp [F]
    rw [norm_mul,norm_mul,χ_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hW y).1]
    simpa using mul_le_mul_of_nonneg_right (hθ y) (hW y).1
  have hR (y : ℝ) : ‖res y‖≤7*(W y*(1-(Z y).re)) := by
    have hz := residual8_bound (Z y) (χ_norm _ _)
    change ‖F y*residual8 (Z y)‖≤_
    rw [norm_mul]
    calc
      _ ≤ W y*‖residual8 (Z y)‖ := mul_le_mul_of_nonneg_right (hF y) (norm_nonneg _)
      _ ≤ W y*(7*(1-(Z y).re)) := mul_le_mul_of_nonneg_left hz (hW y).1
      _ = _ := by ring
  have hRm : Measurable res := by
    have hFm : Measurable F := (hθm.mul (χ_measurable _)).mul (Complex.measurable_ofReal.comp hWm)
    have hZm : Measurable Z := χ_measurable _
    have hres : Measurable (fun y=>residual8 (Z y)) := by
      unfold residual8
      exact (hZm.sub measurable_const).sub (((hZm.pow_const 8).sub measurable_const).div_const 8)
    exact hFm.mul hres
  have hRI : Integrable res ν := by
    apply ((drop_integrable ν W t hWm hW).const_mul 7).mono' hRm.aestronglyMeasurable
    exact Filter.Eventually.of_forall hR
  have hInt : ‖∫ y,res y ∂ν‖≤7*realDrop ν W t := by
    unfold realDrop
    rw [←integral_const_mul]
    exact norm_integral_le_of_norm_le ((drop_integrable ν W t hWm hW).const_mul 7)
        (Filter.Eventually.of_forall hR)
  have he : rawSignal ν θ W (x+t)-rawSignal ν θ W x =
      (rawSignal ν θ W (x+8*t)-rawSignal ν θ W x)/8+∫ y,res y ∂ν := by
    unfold rawSignal maskedFourier
    rw [←integral_sub (rawInt ν θ W (x+t) hθm hθ hWm hW) (rawInt ν θ W x hθm hθ hWm hW),
      ←integral_sub (rawInt ν θ W (x+8*t) hθm hθ hWm hW) (rawInt ν θ W x hθm hθ hWm hW)]
    rw [←integral_div]
    have hJ : Integrable (fun y=>(θ y*χ (x+8*t) y*(W y:ℂ)-θ y*χ x y*(W y:ℂ))/8) ν :=
      ((rawInt ν θ W (x+8*t) hθm hθ hWm hW).sub (rawInt ν θ W x hθm hθ hWm hW)).div_const 8
    rw [←integral_add hJ hRI]
    apply integral_congr_ae
    filter_upwards [] with y
    change θ y*χ (x+t) y*(W y:ℂ)-θ y*χ x y*(W y:ℂ)=
      (θ y*χ (x+8*t) y*(W y:ℂ)-θ y*χ x y*(W y:ℂ))/8+res y
    rw [χ_add_time,χ_add_time,chi_eight]
    dsimp [res,F,Z,residual8]
    ring
  rw [he]
  have h8 : ‖(rawSignal ν θ W (x+8*t)-rawSignal ν θ W x)/8‖≤1/2 := by
    rw [norm_div]
    have hh := (norm_sub_le (rawSignal ν θ W (x+8*t)) (rawSignal ν θ W x)).trans
      (add_le_add (hsup _) (hsup _))
    have h8 : ‖(8:ℂ)‖=8 := by norm_num
    rw [h8]
    linarith
  exact (norm_add_le _ _).trans (add_le_add h8 hInt)

theorem chord_implies_drop (θ : ℝ → ℂ) (W : ℝ → ℝ) (x t : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hWm : Measurable W) (hW : ∀ y, 0 ≤ W y ∧ W y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ W v‖ ≤ 2)
    (hchord : 1 < ‖rawSignal ν θ W (x + t) - rawSignal ν θ W x‖) :
    1/14<realDrop ν W t := by
  linarith only [hchord,raw_difference_bound ν θ W x t hθm hθ hWm hW hsup]

theorem odd_pi_in_interval (a b : ℝ) (h : a + 2 * Real.pi < b) :
    ∃ k : ℤ,a<Real.pi+2*Real.pi*(k:ℝ) ∧ Real.pi+2*Real.pi*(k:ℝ)<b := by
  let r := (a-Real.pi)/(2*Real.pi)
  let k := ⌊r⌋+1
  have hπ : 0<2*Real.pi := by positivity
  have h1 : r<(k:ℝ) := by
    dsimp [k]
    push_cast
    exact Int.lt_floor_add_one r
  have h2 : (k:ℝ)≤r+1 := by
    dsimp [k]
    push_cast
    linarith [Int.floor_le r]
  have h3 := (div_lt_iff₀ hπ).1 h1
  have h4 := mul_le_mul_of_nonneg_right h2 hπ.le
  have he : r*(2*Real.pi)=a-Real.pi := by dsimp [r]; field_simp
  rw [add_mul,he] at h4
  refine ⟨k,?_,?_⟩
  · nlinarith
  · nlinarith

theorem phaseDefect_antipode (q : ℝ → ℝ) (t : ℝ) (hq : Continuous q)
    (hdef : 2 * Real.pi < phaseDefect q t) :
    ∃ y,phaseExp (incr q t y)= -1 := by
  let f := incr q t
  have hf : Continuous f := (hq.comp (continuous_id.add continuous_const)).sub hq
  have hab : ∃ a b,f a+2*Real.pi<f b := by
    by_contra! bad
    apply not_lt_of_ge (defect_le_of_pair q t (2*Real.pi) _) hdef
    intro a b
    rw [abs_le]
    change -(2*Real.pi)≤f a-f b ∧ f a-f b≤2*Real.pi
    constructor <;> linarith [bad a b,bad b a]
  obtain ⟨a,b,hab⟩ := hab
  obtain ⟨k,hk1,hk2⟩ := odd_pi_in_interval (f a) (f b) hab
  obtain ⟨y,hy⟩ := intermediate_value_univ a b hf ⟨hk1.le,hk2.le⟩
  refine ⟨y,?_⟩
  change phaseExp (f y)= -1
  rw [hy]
  unfold phaseExp
  have he : (((Real.pi+2*Real.pi*(k:ℝ):ℝ):ℂ)*Complex.I)=
      (Real.pi:ℂ)*Complex.I+(k:ℂ)*(2*Real.pi*Complex.I) := by push_cast; ring
  rw [he,Complex.exp_add,Complex.exp_pi_mul_I,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem phaseDefect_chord (g : ℝ → ℂ) (q : ℝ → ℝ) (t : ℝ) (hq : Continuous q)
    (harg : ∀ y, g y = (‖g y‖ : ℂ) * phaseExp (q y))
    (hgood : ∀ y, (3 / 4 : ℝ) ≤ ‖g y‖)
    (hdef : 2 * Real.pi < phaseDefect q t) :
    ∃ y,1<‖g (y+t)-g y‖ := by
  obtain ⟨y,hy⟩ := phaseDefect_antipode q t hq hdef
  have he : phaseExp (q (y+t))=phaseExp (incr q t y)*phaseExp (q y) := by
    unfold phaseExp incr
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hy,neg_one_mul] at he
  refine ⟨y,?_⟩
  rw [harg (y+t),harg y,he,show ((‖g (y+t)‖:ℂ)*(-phaseExp (q y))-(‖g y‖:ℂ)*phaseExp (q y))=
      -((‖g (y+t)‖:ℂ)+(‖g y‖:ℂ))*phaseExp (q y) by ring,norm_mul,norm_neg]
  have hn : ‖phaseExp (q y)‖=1 := Complex.norm_exp_ofReal_mul_I _
  rw [hn,mul_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (by positivity)]
  linarith [hgood (y+t),hgood y]

theorem phaseDefect_implies_drop (θ : ℝ → ℂ) (W : ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hWm : Measurable W) (hW : ∀ y, 0 ≤ W y ∧ W y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ W v‖ ≤ 2)
    (hq : Continuous q)
    (harg : ∀ y, rawSignal ν θ W y = (‖rawSignal ν θ W y‖ : ℂ) * phaseExp (q y))
    (hgood : ∀ y, (3 / 4 : ℝ) ≤ ‖rawSignal ν θ W y‖)
    (hdef : 2 * Real.pi < phaseDefect q t) :
    1/14<realDrop ν W t := by
  obtain ⟨y,hy⟩ := phaseDefect_chord (rawSignal ν θ W) q t hq harg hgood hdef
  exact chord_implies_drop ν θ W y t hθm hθ hWm hW hsup hy

variable {τ : Type*} [Fintype τ]

theorem chi_sub_time (a b y : ℝ) : χ (a-b) y=χ a y*(starRingEnd ℂ) (χ b y) := by
  rw [sub_eq_add_neg,χ_add_time]
  congr 1
  have h := χ_conj (-b) y
  simpa using h.symm

theorem witness_pair_energy (p : τ → ℝ) (s : τ → ℝ) (y : ℝ) :
    ‖witnessMean p s y‖^2=∑ i,∑ j,p i*p j*(χ (s i-s j) y).re := by
  have he : ‖witnessMean p s y‖^2=
      (witnessMean p s y*(starRingEnd ℂ) (witnessMean p s y)).re := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [he]
  unfold witnessMean WeakVarianceCore.vecMean WeakVarianceCore.cmean
  rw [map_sum,Finset.sum_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [chi_sub_time,map_mul]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem witness_pair_drop (p : τ → ℝ) (s : τ → ℝ) (hp1 : ∑ i, p i = 1) (y : ℝ) :
    1-‖witnessMean p s y‖^2=∑ i,∑ j,p i*p j*(1-(χ (s i-s j) y).re) := by
  rw [witness_pair_energy]
  simp_rw [mul_sub,mul_one]
  have he : (∑ i,∑ j,p i*p j)=1 := by
    simp_rw [←Finset.mul_sum,hp1,mul_one]
    exact hp1
  simp_rw [Finset.sum_sub_distrib]
  rw [he]

theorem actual_mask_drop_pair (W : ℝ → ℝ) (p : τ → ℝ) (s : τ → ℝ)
    (hp1 : ∑ i, p i = 1) (hWm : Measurable W) (hW : ∀ y, 0 ≤ W y ∧ W y ≤ 1) :
    (∫ y,W y*(1-‖witnessMean p s y‖^2) ∂ν)=
      ∑ i,∑ j,p i*p j*realDrop ν W (s i-s j) := by
  have he : (fun y=>W y*(1-‖witnessMean p s y‖^2)) =
      fun y=>∑ i,∑ j,p i*p j*(W y*(1-(χ (s i-s j) y).re)) := by
    funext y
    rw [witness_pair_drop p s hp1 y,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp [integral_const_mul,realDrop]
    · intro j _
      exact (drop_integrable ν W (s i-s j) hWm hW).const_mul _
  · intro i _
    exact integrable_finsetSum _ (fun j _=>(drop_integrable ν W (s i-s j) hWm hW).const_mul _)

theorem actual_separated_mask_drop (θ : ℝ → ℂ) (W : ℝ → ℝ) (q : ℝ → ℝ)
    (p : τ → ℝ) (s : τ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hcollision : ∑ i, (p i) ^ 2 ≤ 1 / 20)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hWm : Measurable W) (hW : ∀ y, 0 ≤ W y ∧ W y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ W v‖ ≤ 2) (hq : Continuous q)
    (harg : ∀ y, rawSignal ν θ W y = (‖rawSignal ν θ W y‖ : ℂ) * phaseExp (q y))
    (hgood : ∀ y, (3 / 4 : ℝ) ≤ ‖rawSignal ν θ W y‖)
    (hsep : ∀ i j, i ≠ j → 0 < p i → 0 < p j → 2 * Real.pi < phaseDefect q (s i - s j)) :
    1/20≤∫ y,W y*(1-‖witnessMean p s y‖^2) ∂ν := by
  classical
  have hdrop (i j : τ) : (if i=j then 0 else p i*p j/14) ≤
      p i*p j*realDrop ν W (s i-s j) := by
    by_cases hi : p i=0
    · simp [hi]
    by_cases hj : p j=0
    · simp [hj]
    have hip : 0<p i := lt_of_le_of_ne (hp i) (Ne.symm hi)
    have hjp : 0<p j := lt_of_le_of_ne (hp j) (Ne.symm hj)
    by_cases he : i=j
    · rw [ite_eq_left he]
      apply mul_nonneg (mul_nonneg (hp i) (hp j))
      unfold realDrop
      apply integral_nonneg
      intro y
      have hb := Complex.abs_re_le_norm (χ (s i-s j) y)
      rw [χ_norm] at hb
      exact mul_nonneg (hW y).1 (by linarith [(abs_le.mp hb).2])
    · rw [ite_eq_right he]
      have hD := phaseDefect_implies_drop ν θ W q (s i-s j) hθm hθ hWm hW hsup hq harg hgood
        (hsep i j he hip hjp)
      exact (show p i*p j/14=p i*p j*(1/14) by ring).le.trans
        (mul_le_mul_of_nonneg_left hD.le (mul_nonneg (hp i) (hp j)))
  have hs := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hdrop i j))
  have he (i : τ) : (∑ j,if i=j then 0 else p i*p j/14)=
      (p i-(p i)^2)/14 := by
    have he' (j : τ) : (if i=j then 0 else p i*p j/14)=
        p i*p j/14-(if i=j then (p i)^2/14 else 0) := by
      by_cases h : i=j
      · subst j; simp; ring
      · simp [h]
    simp_rw [he']
    rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,hp1,mul_one]
    have hd : (∑ j,if i=j then p i^2/14 else 0)=(p i)^2/14 := by
      simp
    rw [hd]
    ring
  simp_rw [he] at hs
  rw [←Finset.sum_div,Finset.sum_sub_distrib,hp1] at hs
  rw [actual_mask_drop_pair ν W p s hp1 hWm hW]
  linarith only [hs,hcollision]

variable [DecidableEq τ]
open WeakSelectionCore

theorem uniform_collision20 (U : Finset τ) (hU : 20 ≤ U.card) :
    ∑ i,(uniformOn U i)^2≤1/20 := by
  classical
  have hU0 : 0<(U.card:ℝ) := by exact_mod_cast (show 0<U.card by omega)
  have hU20 : (20:ℝ)≤U.card := by exact_mod_cast hU
  have he (i : τ) : (uniformOn U i)^2=uniformOn U i/(U.card:ℝ) := by
    by_cases hi : i∈U
    · simp [uniformOn,hi,pow_two,div_eq_mul_inv]
    · simp [uniformOn,hi]
  simp_rw [he]
  rw [←Finset.sum_div,uniformOn_sum U (Finset.card_pos.mp (by omega))]
  exact (div_le_div_iff₀ hU0 (by norm_num : (0:ℝ)<20)).2 (by linarith)

theorem actual_uniform_separated_mask_drop (θ : ℝ → ℂ) (W : ℝ → ℝ) (q : ℝ → ℝ)
    (U : Finset τ) (s : τ → ℝ) (hU : 20 ≤ U.card)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hWm : Measurable W) (hW : ∀ y, 0 ≤ W y ∧ W y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ W v‖ ≤ 2) (hq : Continuous q)
    (harg : ∀ y, rawSignal ν θ W y = (‖rawSignal ν θ W y‖ : ℂ) * phaseExp (q y))
    (hgood : ∀ y, (3 / 4 : ℝ) ≤ ‖rawSignal ν θ W y‖)
    (hsep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 2 * Real.pi < phaseDefect q (s i - s j)) :
    1/20≤∫ y,W y*(1-‖witnessMean (uniformOn U) s y‖^2) ∂ν := by
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  apply actual_separated_mask_drop ν θ W q (uniformOn U) s (uniformOn_nonneg _)
      (uniformOn_sum _ hUne)
    (uniform_collision20 U hU) hθm hθ hWm hW hsup hq harg hgood
  intro i j hij hi hj
  have hiU : i∈U := by
    by_contra h; simp [uniformOn,h] at hi
  have hjU : j∈U := by
    by_contra h; simp [uniformOn,h] at hj
  exact hsep i hiU j hjU hij

end FourierMassDrop


end
end FourierBank
