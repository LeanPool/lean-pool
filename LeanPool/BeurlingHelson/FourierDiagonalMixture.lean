/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierDiagonalCovariance

/-! # Pointwise variance of mixtures -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierDiagonalMixture
open MeasureTheory WeakVarianceCore WeakMeasureCore StrongEntropySelector FourierStrongComposition
open FourierDiagonalCovariance
open scoped BigOperators
variable {X τ σ : Type*} [MeasurableSpace X] [Fintype τ] [Fintype σ]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The variance under `p` of the values `a t x` at the point `x`. -/
def pointVar (p : τ → ℝ) (a : τ → X → ℂ) (x : X) : ℝ:=variance p (fun t=>a t x)

omit [MeasurableSpace X] in
theorem pointVar_second (p : τ → ℝ) (a : τ → X → ℂ) (hp1 : ∑ t, p t = 1) (x : X) :
    pointVar p a x=(∑ t,p t*‖a t x‖^2)-‖vecMean p a x‖^2 := by
  unfold pointVar vecMean
  rw [variance_second_moment _ _ hp1]
  simp only [Complex.normSq_eq_norm_sq]

theorem pointVar_measurable (p : τ → ℝ) (a : τ → X → ℂ)
    (hp1 : ∑ t, p t = 1) (ham : ∀ t, Measurable (a t)) :
    Measurable (pointVar p a) := by
  have hsum : Measurable (fun x=>∑ t,p t*‖a t x‖^2) :=
    Finset.measurable_sum _ (fun t _=>measurable_const.mul ((ham t).norm.pow_const 2))
  have hmean := (strong_meanM p a ham).norm.pow_const 2
  have he : pointVar p a = fun x=>(∑ t,p t*‖a t x‖^2)-‖vecMean p a x‖^2:=funext
      (pointVar_second p a hp1)
  rw [he]
  exact hsum.sub hmean

omit [MeasurableSpace X] in
theorem pointVar_bounds (p : τ → ℝ) (a : τ → X → ℂ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (ha : ∀ t x, ‖a t x‖ ≤ 1) (x : X) :
    0≤pointVar p a x ∧ pointVar p a x≤1 := by
  constructor
  · unfold pointVar variance
    exact Finset.sum_nonneg (fun t _=>mul_nonneg (hp t) (Complex.normSq_nonneg _))
  · rw [pointVar_second p a hp1]
    have hsum : (∑ t,p t*‖a t x‖^2)≤1:=by
      calc
        _≤∑ t,p t*1:=Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left
          (by nlinarith [norm_nonneg (a t x),ha t x]) (hp t))
        _=1:=by simp [hp1]
    linarith [sq_nonneg ‖vecMean p a x‖]

omit [MeasurableSpace X] in
theorem pointVar_mixture (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → X → ℂ)
    (hq1 : ∑ s, q s = 1) (hp1 : ∀ s, ∑ t, p s t = 1) (x : X) :
    pointVar (joint q p) (fun st x=>a st.1 st.2 x) x=
      (∑ s,q s*pointVar (p s) (a s) x)+pointVar q (fun s=>vecMean (p s) (a s)) x :=
  variance_mixture_identity q p (fun s t=>a s t x) hq1 hp1

theorem diag_mixture (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → X → ℂ)
    (A : σ → X → ℝ) (B : X → ℝ) (DA : σ → ℝ) (DB : ℝ)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hp1 : ∀ s, ∑ t, p s t = 1)
    (ham : ∀ s t, Measurable (a s t)) (ha : ∀ s t x, ‖a s t x‖ ≤ 1)
    (hAm : ∀ s, Measurable (A s)) (hBm : Measurable B)
    (hAb : ∀ s x, |A s x| ≤ DA s) (hBb : ∀ x, |B x| ≤ DB)
    (hA : ∀ s, diagBound μ (p s) (a s) (A s))
    (hB : diagBound μ q (fun s => vecMean (p s) (a s)) B) :
    diagBound μ (joint q p) (fun st x=>a st.1 st.2 x)
      (fun x=>(∑ s,q s*A s x)+B x) := by
  intro h hm hhb
  obtain ⟨C,hC,hh⟩:=hhb
  let Z : σ→τ→ℂ:=fun s t=>mlin μ h (a s t)
  change variance (joint q p) (fun st=>Z st.1 st.2)≤_
  rw [variance_mixture_identity q p Z hq1 hp1]
  have hinner : (∑ s,q s*variance (p s) (Z s))≤∑ s,q s*(∫ x,‖h x‖^2*A s x ∂μ):=
    Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (hA s h hm ⟨C,hC,hh⟩) (hq s))
  have houter : variance q (fun s=>cmean (p s) (Z s))≤∫ x,‖h x‖^2*B x ∂μ := by
    have he : (fun s=>cmean (p s) (Z s))=fun s=>mlin μ h (vecMean (p s) (a s)):=by
      funext s
      exact (strong_mlin_mean μ h (p s) (a s) hm C hC hh (ham s) (ha s)).symm
    rw [he]
    exact hB h hm ⟨C,hC,hh⟩
  have hInt (s : σ) := diagonal_integrable μ h (A s) C (DA s) hC hh (hAb s) hm (hAm s)
  have hSumI : Integrable (fun x=>∑ s,q s*(‖h x‖^2*A s x)) μ:=
    integrable_finsetSum _ (fun s _=>(hInt s).const_mul _)
  calc
    _ ≤ (∑ s,q s*(∫ x,‖h x‖^2*A s x ∂μ))+(∫ x,‖h x‖^2*B x ∂μ):=add_le_add hinner houter
    _ = (∫ x,∑ s,q s*(‖h x‖^2*A s x) ∂μ)+(∫ x,‖h x‖^2*B x ∂μ):=by
      rw [integral_finsetSum _ (fun s _=>(hInt s).const_mul _)]
      simp only [integral_const_mul]
    _ = _ := by
      rw [←integral_add hSumI (diagonal_integrable μ h B C DB hC hh hBb hm hBm)]
      congr 1
      funext x
      simp only [mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      ring

/-- The weight `k * (pointVar p a x + e)`. -/
def varianceWeight (p : τ → ℝ) (a : τ → X → ℂ) (k e : ℝ) (x : X) : ℝ :=
  k*(pointVar p a x+e)

theorem varianceWeight_measurable (p : τ → ℝ) (a : τ → X → ℂ) (k e : ℝ)
    (hp1 : ∑ t, p t = 1) (ham : ∀ t, Measurable (a t)) :
    Measurable (varianceWeight p a k e) := by
  let V:=pointVar p a
  have hm : Measurable V:=pointVar_measurable p a hp1 ham
  change Measurable (fun x=>k*(V x+e))
  fun_prop

omit [MeasurableSpace X] in
theorem varianceWeight_bound (p : τ → ℝ) (a : τ → X → ℂ) (k e : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hk : 0 ≤ k) (he : 0 ≤ e) (x : X) : |varianceWeight p a k e x|≤k*(1+e) := by
  have hv:=pointVar_bounds p a hp hp1 ha x
  rw [varianceWeight,abs_of_nonneg (mul_nonneg hk (add_nonneg hv.1 he))]
  exact mul_le_mul_of_nonneg_left (by linarith [hv.2]) hk

omit [MeasurableSpace X] in
theorem variance_clip_mixture_identity (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → X → ℂ)
    (k e f : ℝ) (hq1 : ∑ s, q s = 1) (hp1 : ∀ s, ∑ t, p s t = 1) (x : X) :
    (∑ s,q s*varianceWeight (p s) (a s) k e x)+
      varianceWeight q (fun s=>vecMean (p s) (a s)) k f x=
      varianceWeight (joint q p) (fun st x=>a st.1 st.2 x) k (e+f) x := by
  unfold varianceWeight
  rw [pointVar_mixture q p a hq1 hp1]
  simp only [mul_add,Finset.sum_add_distrib]
  have he : (∑ s,q s*(k*pointVar (p s) (a s) x))=k*∑ s,q s*pointVar (p s) (a s) x:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [he,←Finset.sum_mul,hq1]
  ring

omit [MeasurableSpace X] in
theorem raw_clip_mixture_identity (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → X → ℂ)
    (k e f : ℝ) (hq1 : ∑ s, q s = 1) (x : X) :
    (∑ s,q s*diagWeight (p s) (a s) k e x)+
      varianceWeight q (fun s=>vecMean (p s) (a s)) k f x=
      diagWeight (joint q p) (fun st x=>a st.1 st.2 x) k (e+f) x := by
  unfold varianceWeight diagWeight
  rw [pointVar_second _ _ hq1]
  have hm : vecMean (joint q p) (fun st x=>a st.1 st.2 x) x=
      vecMean q (fun s=>vecMean (p s) (a s)) x:=
    joint_mean q p (fun s t=>a s t x)
  rw [hm]
  have he : (∑ s,q s*(k*(1-‖vecMean (p s) (a s) x‖^2+e)))=
      k*((∑ s,q s)-(∑ s,q s*‖vecMean (p s) (a s) x‖^2)+(∑ s,q s)*e):=by
    calc
      _ = ∑ s,(k*q s-k*(q s*‖vecMean (p s) (a s) x‖^2)+k*(q s*e)):=by
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul]
        ring
  rw [he,hq1]
  ring

theorem standardized_variance_mixture (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → X → ℂ)
    (k e f : ℝ) (hk : 0 ≤ k) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hp : ∀ s t, 0 ≤ p s t) (hp1 : ∀ s, ∑ t, p s t = 1)
    (ham : ∀ s t, Measurable (a s t)) (ha : ∀ s t x, ‖a s t x‖ ≤ 1)
    (hA : ∀ s, diagBound μ (p s) (a s) (varianceWeight (p s) (a s) k e))
    (hB : diagBound μ q (fun s => vecMean (p s) (a s))
      (varianceWeight q (fun s => vecMean (p s) (a s)) k f)) :
    diagBound μ (joint q p) (fun st x=>a st.1 st.2 x)
      (varianceWeight (joint q p) (fun st x=>a st.1 st.2 x) k (e+f)) := by
  have h := diag_mixture μ q p a (fun s=>varianceWeight (p s) (a s) k e)
    (varianceWeight q (fun s=>vecMean (p s) (a s)) k f) (fun _=>k*(1+e)) (k*(1+f))
    hq hq1 hp1 ham ha
    (fun s=>varianceWeight_measurable _ _ _ _ (hp1 s) (ham s))
    (varianceWeight_measurable _ _ _ _ hq1 (fun s=>strong_meanM _ _ (ham s)))
    (fun s=>varianceWeight_bound _ _ _ _ (hp s) (hp1 s) (ha s) hk he)
    (varianceWeight_bound _ _ _ _ hq hq1 (fun s=>vecMean_bound _ _ (hp s) (hp1 s) (ha s)) hk hf)
    hA hB
  have heq:=funext (variance_clip_mixture_identity q p a k e f hq1 hp1)
  rwa [heq] at h

theorem standardized_raw_mixture (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → X → ℂ)
    (k e f : ℝ) (hk : 0 ≤ k) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hp : ∀ s t, 0 ≤ p s t) (hp1 : ∀ s, ∑ t, p s t = 1)
    (ham : ∀ s t, Measurable (a s t)) (ha : ∀ s t x, ‖a s t x‖ ≤ 1)
    (hA : ∀ s, diagBound μ (p s) (a s) (diagWeight (p s) (a s) k e))
    (hB : diagBound μ q (fun s => vecMean (p s) (a s))
      (varianceWeight q (fun s => vecMean (p s) (a s)) k f)) :
    diagBound μ (joint q p) (fun st x=>a st.1 st.2 x)
      (diagWeight (joint q p) (fun st x=>a st.1 st.2 x) k (e+f)) := by
  have h := diag_mixture μ q p a (fun s=>diagWeight (p s) (a s) k e)
    (varianceWeight q (fun s=>vecMean (p s) (a s)) k f) (fun _=>k*(1+e)) (k*(1+f))
    hq hq1 hp1 ham ha
    (fun s=>diagWeight_measurable _ _ _ _ (ham s))
    (varianceWeight_measurable _ _ _ _ hq1 (fun s=>strong_meanM _ _ (ham s)))
    (fun s=>diagWeight_bound _ _ _ _ (hp s) (hp1 s) (ha s) hk he)
    (varianceWeight_bound _ _ _ _ hq hq1 (fun s=>vecMean_bound _ _ (hp s) (hp1 s) (ha s)) hk hf)
    hA hB
  have heq:=funext (raw_clip_mixture_identity q p a k e f hq1)
  rwa [heq] at h

section ActualHistory
open FourierMeasureTransfer
variable {ρ : Type*} [Fintype ρ]

/-- Both actual finite witness laws share the same center. The clips increase by one;
the covariance of primitive history is not confused with the raw character covariance. -/
theorem simultaneous_level_promotion (ν : Measure ℝ) [IsFiniteMeasure ν]
    (q : σ → ℝ) (p : σ → τ → ℝ) (r : σ → ρ → ℝ)
    (a : σ → τ → ℝ) (w : σ → ρ → ℝ → ℂ)
    (k ε : ℝ) (l : ℕ) (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hp : ∀ j t, 0 ≤ p j t) (hp1 : ∀ j, ∑ t, p j t = 1)
    (hr : ∀ j t, 0 ≤ r j t) (hr1 : ∀ j, ∑ t, r j t = 1)
    (hwm : ∀ j t, Measurable (w j t)) (hwb : ∀ j t x, ‖w j t x‖ ≤ 1)
    (hcenter : ∀ j, vecMean (p j) (fun t => χ (a j t)) = vecMean (r j) (w j))
    (hRaw : ∀ j, diagBound ν (p j) (fun t => χ (a j t))
      (diagWeight (p j) (fun t => χ (a j t)) k ((l + 2 : ℝ) * ε)))
    (hPrim : ∀ j, diagBound ν (r j) (w j) (varianceWeight (r j) (w j) k ((l : ℝ) * ε)))
    (hBetween : diagBound ν q (fun j => vecMean (p j) (fun t => χ (a j t)))
      (varianceWeight q (fun j => vecMean (p j) (fun t => χ (a j t))) k ε)) :
    (diagBound ν (joint q p) (fun st=>χ (a st.1 st.2))
      (diagWeight (joint q p) (fun st=>χ (a st.1 st.2)) k ((l+3:ℝ)*ε))) ∧
    (diagBound ν (joint q r) (fun st x=>w st.1 st.2 x)
      (varianceWeight (joint q r) (fun st x=>w st.1 st.2 x) k ((l+1:ℝ)*ε))) := by
  have he2 : 0≤(l+2:ℝ)*ε:=by positivity
  have he0 : 0≤(l:ℝ)*ε:=by positivity
  have hb' : diagBound ν q (fun j=>vecMean (r j) (w j))
      (varianceWeight q (fun j=>vecMean (r j) (w j)) k ε):=by
    simpa only [hcenter] using hBetween
  have h1 := standardized_raw_mixture ν q p (fun j t=>χ (a j t)) k ((l+2:ℝ)*ε) ε
    hk he2 hε hq hq1 hp hp1 (fun _ _=>χ_measurable _) (fun _ _ _=>(χ_norm _ _).le) hRaw hBetween
  have h2 := standardized_variance_mixture ν q r w k ((l:ℝ)*ε) ε hk he0 hε
    hq hq1 hr hr1 hwm hwb hPrim hb'
  have he1 : (l+2:ℝ)*ε+ε=(l+3:ℝ)*ε:=by ring
  have he3 : (l:ℝ)*ε+ε=(l+1:ℝ)*ε:=by ring
  exact ⟨by simpa only [he1] using h1,by simpa only [he3] using h2⟩

omit [MeasurableSpace X] in
theorem unit_varianceWeight_eq (p : τ → ℝ) (a : τ → X → ℂ) (k e : ℝ)
    (hp1 : ∑ t, p t = 1) (ha : ∀ t x, ‖a t x‖ = 1) :
    varianceWeight p a k e=diagWeight p a k e := by
  funext x
  unfold varianceWeight diagWeight
  rw [pointVar_second p a hp1]
  simp [ha,hp1]

theorem standardized_to_strong (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (a : τ → ℝ → ℂ) (M k e : ℝ) (hk : 0 ≤ k) (he : 0 ≤ e)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hd : diagBound ν p a (diagWeight p a k e)) :
    strongWeak ν p a M (k*(1+e)*M) := by
  apply (strong_weak_iff_variance ν _ _ _ _ ham ha hp hp1).2
  intro h hm hb hE
  obtain ⟨C,hC,hCb⟩:=hb
  have hI := diagonal_integrable ν h (diagWeight p a k e) C (k*(1+e)) hC hCb
    (diagWeight_bound p a k e hp hp1 ha hk he) hm (diagWeight_measurable p a k e ham)
  have hII := diagonal_integrable ν h (fun _=>k*(1+e)) C (k*(1+e)) hC hCb
    (fun _=>by rw [abs_of_nonneg (by positivity : 0≤k*(1+e))]) hm measurable_const
  have hle : ∀ x,diagWeight p a k e x≤k*(1+e):=fun x=>
    (le_abs_self _).trans (diagWeight_bound p a k e hp hp1 ha hk he x)
  calc
    _≤∫ x,‖h x‖^2*diagWeight p a k e x ∂ν:=hd h hm ⟨C,hC,hCb⟩
    _≤∫ x,‖h x‖^2*(k*(1+e)) ∂ν:=integral_mono hI hII
        (fun x=>mul_le_mul_of_nonneg_left (hle x) (sq_nonneg _))
    _≤_:=by
      rw [integral_mul_const]
      nlinarith [mul_le_mul_of_nonneg_right hE (by positivity : 0≤k*(1+e))]

theorem primitive_zero_level (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (s : τ → ℝ) (k ε : ℝ) (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hA : diagBound ν p (fun i => χ (s i))
      (varianceWeight p (fun i => χ (s i)) k ε)) :
    let q : τ×τ→ℝ:=joint p (fun _=>p)
    let a : τ×τ→ℝ→ℂ:=fun st=>χ (s st.2-s st.1)
    let w:=vecMean q a
    (∀ x,w x=(‖vecMean p (fun i=>χ (s i)) x‖^2:ℂ)) ∧
      diagBound ν q a (diagWeight q a k (2*ε)) ∧
      diagBound ν (fun _ : Unit=>1) (fun _=>w)
        (varianceWeight (fun _ : Unit=>1) (fun _=>w) k 0) := by
  dsimp only
  rw [unit_varianceWeight_eq p _ k ε hp1 (fun _ _=>χ_norm _ _)] at hA
  refine ⟨?_,standardized_square_witness ν p s k ε hk hε hp hp1 hA,?_⟩
  · intro x
    exact witness_square_exact p s x
  · intro h hm hb
    simp [variance,varianceWeight,pointVar,cmean]

end ActualHistory

end FourierDiagonalMixture

end
end FourierBank
