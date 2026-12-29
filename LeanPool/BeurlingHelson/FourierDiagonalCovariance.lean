/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierStrongComposition

/-! # Diagonal bounds on covariance forms -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierDiagonalCovariance
open MeasureTheory WeakVarianceCore WeakMeasureCore StrongEntropySelector FourierStrongComposition
open scoped BigOperators
variable {X τ σ : Type*} [MeasurableSpace X] [Fintype τ] [Fintype σ]

/-- For every bounded measurable `h`, the variance of its pairing with the family `a` is at most `∫
‖h‖^2 A`. -/
def diagBound (μ : Measure X) (p : τ → ℝ) (a : τ → X → ℂ) (A : X → ℝ) : Prop :=
  ∀ h : X→ℂ, Measurable h → (∃ C : ℝ,0≤C ∧ ∀ x,‖h x‖≤C) →
    variance p (fun t=>mlin μ h (a t))≤∫ x,‖h x‖^2*A x ∂μ

/-- The weight `k * (1 - ‖mean of a at x‖^2 + e)`. -/
def diagWeight (p : τ → ℝ) (a : τ → X → ℂ) (k e : ℝ) (x : X) : ℝ :=
  k*(1-‖vecMean p a x‖^2+e)

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem diagonal_integrable (h : X → ℂ) (A : X → ℝ) (C D : ℝ)
    (hC : 0 ≤ C) (hh : ∀ x, ‖h x‖ ≤ C) (hA : ∀ x, |A x| ≤ D)
    (hm : Measurable h) (hAm : Measurable A) :
    Integrable (fun x=>‖h x‖^2*A x) μ := by
  apply (integrable_const (C^2*D)).mono'
    ((hm.norm.pow_const 2).mul hAm).aestronglyMeasurable
  filter_upwards [] with x
  change ‖‖h x‖^2*A x‖≤C^2*D
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hh x)) (hA x) (abs_nonneg _) (sq_nonneg _)

theorem diag_mono (p : τ → ℝ) (a : τ → X → ℂ) (A B : X → ℝ)
    (hA : Measurable A) (hB : Measurable B)
    (DA DB : ℝ) (hAb : ∀ x, |A x| ≤ DA) (hBb : ∀ x, |B x| ≤ DB)
    (hAB : ∀ x, A x ≤ B x) (hd : diagBound μ p a A) :
    diagBound μ p a B := by
  intro h hm hh
  obtain ⟨C,hC,hCb⟩:=hh
  exact (hd h hm ⟨C,hC,hCb⟩).trans
    (integral_mono (diagonal_integrable μ h A C DA hC hCb hAb hm hA)
      (diagonal_integrable μ h B C DB hC hCb hBb hm hB)
      (fun x=>mul_le_mul_of_nonneg_left (hAB x) (sq_nonneg _)))

theorem diagWeight_measurable (p : τ → ℝ) (a : τ → X → ℂ) (k e : ℝ)
    (ham : ∀ t, Measurable (a t)) : Measurable (diagWeight p a k e) := by
  let m := vecMean p a
  have hm : Measurable m:=strong_meanM p a ham
  change Measurable (fun x=>k*(1-‖m x‖^2+e))
  fun_prop

omit [MeasurableSpace X] in
theorem diagWeight_bound (p : τ → ℝ) (a : τ → X → ℂ) (k e : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ha : ∀ t x, ‖a t x‖ ≤ 1) (hk : 0 ≤ k) (he : 0 ≤ e) (x : X) :
    |diagWeight p a k e x|≤k*(1+e) := by
  have hb:=vecMean_bound p a hp hp1 ha x
  have hpos : 0≤1-‖vecMean p a x‖^2+e:=by nlinarith [norm_nonneg (vecMean p a x)]
  rw [diagWeight,abs_of_nonneg (mul_nonneg hk hpos)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖vecMean p a x‖]) hk

omit [IsFiniteMeasure μ] in
theorem diag_conjugate (p : τ → ℝ) (a : τ → X → ℂ) (A : X → ℝ)
    (hd : diagBound μ p a A) :
    diagBound μ p (fun t x=>(starRingEnd ℂ) (a t x)) A := by
  intro h hm hb
  obtain ⟨C,hC,hCb⟩:=hb
  let g : X→ℂ:=fun x=>(starRingEnd ℂ) (h x)
  have hg : Measurable g:=Complex.continuous_conj.measurable.comp hm
  have hgb : ∀ x,‖g x‖≤C:=by intro x;simpa [g] using hCb x
  have he : (fun t=>mlin μ h (fun x=>(starRingEnd ℂ) (a t x))) =
      fun t=>(starRingEnd ℂ) (mlin μ g (a t)):=by
    funext t
    unfold mlin
    rw [←integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x=>by simp [g,map_mul])
  rw [he,variance_conj]
  simpa [g] using hd g hg ⟨C,hC,hgb⟩

/-- Schur product as conditional total covariance of independent bounded functions.
Unit second factors preserve the first diagonal exactly; the other is multiplied by squared mean. -/
theorem diag_product_unit (p : τ → ℝ) (q : σ → ℝ) (a : τ → X → ℂ) (b : σ → X → ℂ)
    (A B : X → ℝ) (DB : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (ham : ∀ t, Measurable (a t)) (hbm : ∀ s, Measurable (b s))
    (ha : ∀ t x, ‖a t x‖ ≤ 1) (hb : ∀ s x, ‖b s x‖ = 1)
    (hAm : Measurable A) (hBm : Measurable B) (DA : ℝ)
    (hAb : ∀ x, |A x| ≤ DA) (hBb : ∀ x, |B x| ≤ DB)
    (hA : diagBound μ p a A) (hB : diagBound μ q b B) :
    diagBound μ (joint q (fun _=>p)) (fun st x=>a st.2 x*b st.1 x)
      (fun x=>A x+‖vecMean p a x‖^2*B x) := by
  intro h hm hhb
  obtain ⟨C,hC,hh⟩:=hhb
  let Z : σ→τ→ℂ:=fun s t=>mlin μ h (fun x=>a t x*b s x)
  change variance (joint q (fun _=>p)) (fun st=>Z st.1 st.2)≤_
  rw [variance_mixture_identity q (fun _=>p) Z hq1 (fun _=>hp1)]
  have hinner (s : σ) : variance p (Z s)≤∫ x,‖h x‖^2*A x ∂μ := by
    have he : Z s = fun t=>mlin μ (fun x=>h x*b s x) (a t):=by
      funext t
      unfold Z mlin
      congr 1
      funext x
      ring
    rw [he]
    have hd:=hA (fun x=>h x*b s x) (hm.mul (hbm s))
      ⟨C,hC,strong_test_mul_bound h (b s) C hC hh (fun x=>(hb s x).le)⟩
    simpa only [norm_mul,hb,mul_one] using hd
  have hsum : (∑ s,q s*variance p (Z s))≤∫ x,‖h x‖^2*A x ∂μ := by
    calc
      _≤∑ s,q s*(∫ x,‖h x‖^2*A x ∂μ):=Finset.sum_le_sum
          (fun s _=>mul_le_mul_of_nonneg_left (hinner s) (hq s))
      _=_:=by rw [←Finset.sum_mul,hq1,one_mul]
  let m:=vecMean p a
  have hmm : Measurable m:=strong_meanM p a ham
  have hmb : ∀ x,‖m x‖≤1:=vecMean_bound p a hp hp1 ha
  have houter : variance q (fun s=>cmean p (Z s))≤∫ x,‖h x*m x‖^2*B x ∂μ := by
    have he : (fun s=>cmean p (Z s))=fun s=>mlin μ (fun x=>h x*m x) (b s):=by
      funext s
      have heq : Z s = fun t=>mlin μ (fun x=>h x*b s x) (a t) := by
        funext t
        unfold Z mlin
        congr 1
        funext x
        ring
      rw [heq,←strong_mlin_mean μ (fun x=>h x*b s x) p a (hm.mul (hbm s)) C hC
        (strong_test_mul_bound h (b s) C hC hh (fun x=>(hb s x).le)) ham ha]
      unfold mlin m
      congr 1
      funext x
      ring
    rw [he]
    exact hB _ (hm.mul hmm) ⟨C,hC,strong_test_mul_bound h m C hC hh hmb⟩
  calc
    _ ≤ (∫ x,‖h x‖^2*A x ∂μ)+(∫ x,‖h x*m x‖^2*B x ∂μ):=add_le_add hsum houter
    _ = _ := by
      rw [←integral_add (diagonal_integrable μ h A C DA hC hh hAb hm hAm)
        (diagonal_integrable μ (fun x=>h x*m x) B C DB hC
          (strong_test_mul_bound h m C hC hh hmb) hBb (hm.mul hmm) hBm)]
      congr 1
      funext x
      simp only [norm_mul]
      ring

omit [MeasurableSpace X] in
theorem product_mean (p : τ → ℝ) (q : σ → ℝ) (a : τ → X → ℂ) (b : σ → X → ℂ) (x : X) :
    vecMean (joint q (fun _=>p)) (fun st x=>a st.2 x*b st.1 x) x=
      vecMean p a x*vecMean q b x := by
  unfold vecMean
  rw [joint_mean q (fun _=>p) (fun s t=>a t x*b s x)]
  unfold cmean
  simp only [← mul_assoc,←Finset.sum_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem standardized_product (p : τ → ℝ) (q : σ → ℝ) (a : τ → X → ℂ) (b : σ → X → ℂ)
    (k e f : ℝ) (hk : 0 ≤ k) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (ham : ∀ t, Measurable (a t)) (hbm : ∀ s, Measurable (b s))
    (ha : ∀ t x, ‖a t x‖ ≤ 1) (hb : ∀ s x, ‖b s x‖ = 1)
    (hA : diagBound μ p a (diagWeight p a k e))
    (hB : diagBound μ q b (diagWeight q b k f)) :
    diagBound μ (joint q (fun _=>p)) (fun st x=>a st.2 x*b st.1 x)
      (diagWeight (joint q (fun _=>p)) (fun st x=>a st.2 x*b st.1 x) k (e+f)) := by
  let A:=diagWeight p a k e
  let B:=diagWeight q b k f
  let m:=vecMean p a
  let W:=fun x=>A x+‖m x‖^2*B x
  have ham' := diagWeight_measurable p a k e ham
  have hbm' := diagWeight_measurable q b k f hbm
  have hmm : Measurable m:=strong_meanM p a ham
  have hWm : Measurable W:=ham'.add (hmm.norm.pow_const 2 |>.mul hbm')
  have hAb:=diagWeight_bound p a k e hp hp1 ha hk he
  have hBb:=diagWeight_bound q b k f hq hq1 (fun s x=>(hb s x).le) hk hf
  have hmb:=vecMean_bound p a hp hp1 ha
  have hWb : ∀ x,|W x|≤k*(1+e)+k*(1+f):=by
    intro x
    have hs : ‖m x‖^2≤1:=by
      have := hmb x
      nlinarith [norm_nonneg (m x)]
    unfold W
    calc
      _≤|A x|+|‖m x‖^2*B x|:=abs_add_le _ _
      _ = |A x|+‖m x‖^2*|B x|:=by rw [abs_mul,abs_of_nonneg (sq_nonneg ‖m x‖)]
      _≤_ := add_le_add (hAb x) (by
        exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans_eq (one_mul _)
          |>.trans (hBb x))
  have hprodM (st : σ×τ) : Measurable (fun x=>a st.2 x*b st.1 x):=(ham st.2).mul (hbm st.1)
  have hprodB (st : σ×τ) (x : X) : ‖a st.2 x*b st.1 x‖≤1:=by
    rw [norm_mul,hb,mul_one]
    exact ha st.2 x
  have hj0 : ∀ st,0≤joint q (fun _=>p) st:=fun st=>mul_nonneg (hq st.1) (hp st.2)
  have hj1:=joint_sum_one q (fun _=>p) hq1 (fun _=>hp1)
  apply diag_mono μ _ _ W _ hWm (diagWeight_measurable _ _ _ _ hprodM)
    _ _ hWb (diagWeight_bound _ _ _ _ hj0 hj1 hprodB hk (add_nonneg he hf))
  · intro x
    have hmb2 : ‖m x‖^2≤1:=by
      have :=hmb x
      nlinarith [norm_nonneg (m x)]
    unfold W A B diagWeight
    rw [product_mean,norm_mul]
    have hle:=mul_le_mul_of_nonneg_right hmb2 hf
    have hh:=mul_le_mul_of_nonneg_left hle hk
    unfold m at *
    nlinarith
  · exact diag_product_unit μ p q a b A B _ hp hp1 hq hq1 ham hbm ha hb ham' hbm' _ hAb hBb hA hB

omit [IsFiniteMeasure μ] in
theorem standardized_conjugate (p : τ → ℝ) (a : τ → X → ℂ) (k e : ℝ)
    (h : diagBound μ p a (diagWeight p a k e)) :
    diagBound μ p (fun t x=>(starRingEnd ℂ) (a t x))
      (diagWeight p (fun t x=>(starRingEnd ℂ) (a t x)) k e) := by
  have he : diagWeight p (fun t x=>(starRingEnd ℂ) (a t x)) k e=diagWeight p a k e:=by
    funext x
    simp only [diagWeight,conjugate_mean,Complex.norm_conj]
  rw [he]
  exact diag_conjugate μ p a _ h

section ActualWitness
open FourierMeasureTransfer

theorem standardized_witness_product (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (q : σ → ℝ) (s : τ → ℝ) (t : σ → ℝ)
    (k e f : ℝ) (hk : 0 ≤ k) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hA : diagBound ν p (fun i => χ (s i)) (diagWeight p (fun i => χ (s i)) k e))
    (hB : diagBound ν q (fun j => χ (t j)) (diagWeight q (fun j => χ (t j)) k f)) :
    diagBound ν (joint q (fun _=>p)) (fun st=>χ (s st.2+t st.1))
      (diagWeight (joint q (fun _=>p)) (fun st=>χ (s st.2+t st.1)) k (e+f)) := by
  have hh:=standardized_product ν p q (fun i=>χ (s i)) (fun j=>χ (t j)) k e f hk he hf hp hp1 hq hq1
    (fun _=>χ_measurable _) (fun _=>χ_measurable _) (fun _ _=>(χ_norm _ _).le)
        (fun _ _=>χ_norm _ _) hA hB
  have heq : (fun st : σ×τ=>χ (s st.2+t st.1))=fun st x=>χ (s st.2) x*χ (t st.1) x:=by
    funext st x
    exact χ_add_time _ _ _
  simpa only [heq] using hh

theorem standardized_square_witness (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (s : τ → ℝ) (k e : ℝ) (hk : 0 ≤ k) (he : 0 ≤ e)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hA : diagBound ν p (fun i => χ (s i)) (diagWeight p (fun i => χ (s i)) k e)) :
    diagBound ν (joint p (fun _=>p)) (fun st : τ×τ=>χ (s st.2-s st.1))
      (diagWeight (joint p (fun _=>p)) (fun st : τ×τ=>χ (s st.2-s st.1)) k (2*e)) := by
  have hc:=standardized_conjugate ν p (fun i=>χ (s i)) k e hA
  have heq : (fun i=>χ (-s i))=fun i x=>(starRingEnd ℂ) (χ (s i) x):=by
    funext i x
    simpa only [neg_neg] using (χ_conj (-s i) x).symm
  have hh:=standardized_witness_product ν p p s (fun i=>-s i) k e e hk he he hp hp1 hp hp1 hA
    (by simpa only [heq] using hc)
  simpa only [←two_mul,←sub_eq_add_neg] using hh

end ActualWitness

end FourierDiagonalCovariance

end
end FourierBank
