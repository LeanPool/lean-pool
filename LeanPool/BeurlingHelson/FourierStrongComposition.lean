/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierActualHierarchy
public import LeanPool.BeurlingHelson.StrongEntropySelector

/-! # Products of families with strong variance bounds -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierStrongComposition
open MeasureTheory WeakVarianceCore WeakMeasureCore FourierActualHierarchy StrongEntropySelector
open scoped BigOperators
variable {X τ σ : Type*} [MeasurableSpace X] [Fintype τ] [Fintype σ]
variable (μ : Measure X) [IsFiniteMeasure μ]

theorem strongWeak_to_mweak (p : τ → ℝ) (a : τ → X → ℂ) (M V : ℝ)
    (hμ : μ.real Set.univ ≤ M) (hStrong : strongWeak μ p a M V) :
    mweak μ p a V := by
  intro h hm hb
  have hI := norm_square_integrable μ h 1 (by norm_num) hm hb
  have he : (∫ x,‖h x‖^2 ∂μ)≤M := by
    have hh := integral_mono hI (integrable_const (1:ℝ))
        (fun x=>by nlinarith [hb x,norm_nonneg (h x)])
    rw [integral_const,smul_eq_mul,mul_one] at hh
    exact hh.trans hμ
  exact hStrong h hm ⟨1,by norm_num,hb⟩ he

omit [MeasurableSpace X] in
theorem strong_test_mul_bound (h b : X → ℂ) (C : ℝ) (_hC : 0 ≤ C)
    (hh : ∀ x, ‖h x‖ ≤ C) (hb : ∀ x, ‖b x‖ ≤ 1) (x : X) :
    ‖h x*b x‖≤C := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)).trans (by simpa using hh x)

theorem strong_test_mul_energy (h b : X → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : Measurable h) (bm : Measurable b) (hh : ∀ x, ‖h x‖ ≤ C) (hb : ∀ x, ‖b x‖ ≤ 1) :
    (∫ x,‖h x*b x‖^2 ∂μ)≤∫ x,‖h x‖^2 ∂μ := by
  have hpI := norm_square_integrable μ (fun x=>h x*b x) C hC (hm.mul bm)
      (strong_test_mul_bound h b C hC hh hb)
  have hhI := norm_square_integrable μ h C hC hm hh
  exact integral_mono hpI hhI (fun x=>by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)).trans_eq (mul_one _))

theorem mstrong_product (p : τ → ℝ) (q : σ → ℝ) (a : τ → X → ℂ) (b : σ → X → ℂ) (M V W : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (ham : ∀ t, Measurable (a t)) (hbm : ∀ s, Measurable (b s))
    (ha : ∀ t x, ‖a t x‖ ≤ 1) (hb : ∀ s x, ‖b s x‖ ≤ 1)
    (hV : strongWeak μ p a M V) (hW : strongWeak μ q b M W) :
    strongWeak μ (joint q (fun _=>p)) (fun st x=>a st.2 x*b st.1 x) M (V+W) := by
  have hprodM : ∀ st : σ×τ,Measurable (fun x=>a st.2 x*b st.1 x) :=fun st=>(ham st.2).mul (hbm st.1)
  have hprodB : ∀ (st : σ×τ) x,‖a st.2 x*b st.1 x‖≤1 :=fun st=>strong_test_mul_bound (a st.2)
      (b st.1) 1 (by norm_num) (ha st.2) (hb st.1)
  have hj0 : ∀ st,0≤joint q (fun _=>p) st:=fun st=>mul_nonneg (hq st.1) (hp st.2)
  have hj1 : ∑ st,joint q (fun _=>p) st=1:=by
      simp [joint,Fintype.sum_prod_type,←Finset.mul_sum,hp1,hq1]
  apply (strong_weak_iff_variance μ _ _ _ _ hprodM hprodB hj0 hj1).2
  intro h hhm hhb hh2
  obtain ⟨C,hC,hh⟩:=hhb
  let Z : σ→τ→ℂ:=fun s t=>mlin μ h (fun x=>a t x*b s x)
  change variance (joint q (fun _=>p)) (fun st=>Z st.1 st.2)≤V+W
  rw [variance_mixture_identity q (fun _=>p) Z hq1 (fun _=>hp1)]
  have hinner (s : σ):variance p (Z s)≤V:=by
    have he : Z s = fun t=>mlin μ (fun x=>h x*b s x) (a t):=by
      funext t
      unfold Z mlin
      congr 1
      funext x
      ring
    rw [he]
    exact (strong_weak_iff_variance μ p a M V ham ha hp hp1).1 hV _ (hhm.mul (hbm s))
      ⟨C,hC,strong_test_mul_bound h (b s) C hC hh (hb s)⟩
      ((strong_test_mul_energy μ h (b s) C hC hhm (hbm s) hh (hb s)).trans hh2)
  have hmeanM:=strong_meanM p a ham
  have hmeanB := vecMean_bound p a hp hp1 ha
  have houter : variance q (fun s=>cmean p (Z s))≤W:=by
    have he : (fun s=>cmean p (Z s))=fun s=>mlin μ (fun x=>h x*vecMean p a x) (b s):=by
      funext s
      have heq : Z s = fun t=>mlin μ (fun x=>h x*b s x) (a t):=by
        funext t
        unfold Z mlin
        congr 1
        funext x
        ring
      rw [heq,←strong_mlin_mean μ (fun x=>h x*b s x) p a (hhm.mul (hbm s)) C hC
        (strong_test_mul_bound h (b s) C hC hh (hb s)) ham ha]
      unfold mlin
      congr 1
      funext x
      ring
    rw [he]
    exact (strong_weak_iff_variance μ q b M W hbm hb hq hq1).1 hW _ (hhm.mul hmeanM)
      ⟨C,hC,strong_test_mul_bound h (vecMean p a) C hC hh hmeanB⟩
      ((strong_test_mul_energy μ h (vecMean p a) C hC hhm hmeanM hh hmeanB).trans hh2)
  have hsum : (∑ s,q s*variance p (Z s))≤V:=by
    calc
      _≤∑ s,q s*V:=Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (hinner s) (hq s))
      _=V:=by rw [←Finset.sum_mul,hq1,one_mul]
  exact add_le_add hsum houter

theorem mstrong_mixture (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → X → ℂ) (M V W : ℝ)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (hp : ∀ s t, 0 ≤ p s t) (hp1 : ∀ s, ∑ t, p s t = 1)
    (ham : ∀ s t, Measurable (a s t)) (ha : ∀ s t x, ‖a s t x‖ ≤ 1)
    (hV : ∀ s, strongWeak μ (p s) (a s) M V)
        (hW : strongWeak μ q (fun s => vecMean (p s) (a s)) M W) :
    strongWeak μ (joint q p) (fun st x=>a st.1 st.2 x) M (V+W) := by
  have hj0 : ∀ st,0≤joint q p st:=fun st=>mul_nonneg (hq st.1) (hp st.1 st.2)
  have hj1 : ∑ st,joint q p st=1:=by simp [joint,Fintype.sum_prod_type,←Finset.mul_sum,hp1,hq1]
  apply (strong_weak_iff_variance μ _ _ _ _ (fun st=>ham st.1 st.2) (fun st=>ha st.1 st.2) hj0
      hj1).2
  intro h hhm hhb hh2
  obtain ⟨C,hC,hh⟩:=hhb
  let Z : σ→τ→ℂ:=fun s t=>mlin μ h (a s t)
  change variance (joint q p) (fun st=>Z st.1 st.2)≤V+W
  rw [variance_mixture_identity q p Z hq1 hp1]
  have hi : (∑ s,q s*variance (p s) (Z s))≤V:=by
    calc
      _≤∑ s,q s*V:=Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left
        ((strong_weak_iff_variance μ (p s) (a s) M V (ham s) (ha s) (hp s) (hp1 s)).1
          (hV s) h hhm ⟨C,hC,hh⟩ hh2) (hq s))
      _=V:=by rw [←Finset.sum_mul,hq1,one_mul]
  have ho : variance q (fun s=>cmean (p s) (Z s))≤W:=by
    have he : (fun s=>cmean (p s) (Z s))=fun s=>mlin μ h (vecMean (p s) (a s)):=by
      funext s
      exact (strong_mlin_mean μ h (p s) (a s) hhm C hC hh (ham s) (ha s)).symm
    rw [he]
    exact (strong_weak_iff_variance μ q _ M W (fun s=>strong_meanM (p s) (a s) (ham s))
      (fun s x=>vecMean_bound (p s) (a s) (hp s) (hp1 s) (ha s) x) hq hq1).1 hW h hhm ⟨C,hC,hh⟩ hh2
  exact add_le_add hi ho

section FourierWitness
open FourierMeasureTransfer

omit [MeasurableSpace X] in
theorem conjugate_mean (p : τ → ℝ) (a : τ → X → ℂ) (x : X) :
    vecMean p (fun t x=>(starRingEnd ℂ) (a t x)) x=(starRingEnd ℂ) (vecMean p a x) := by
  unfold vecMean cmean
  simp only [map_sum,map_mul,Complex.conj_ofReal]

omit [IsFiniteMeasure μ] in
theorem strong_conjugate (p : τ → ℝ) (a : τ → X → ℂ) (M V : ℝ)
    (hStrong : strongWeak μ p a M V) :
    strongWeak μ p (fun t x=>(starRingEnd ℂ) (a t x)) M V := by
  intro h hm hb hE
  let hc : X→ℂ:=fun x=>(starRingEnd ℂ) (h x)
  obtain ⟨C,hC,hCb⟩:=hb
  have hcm : Measurable hc:=Complex.continuous_conj.measurable.comp hm
  have hcb : ∀ x,‖hc x‖≤C:=by intro x;simpa [hc] using hCb x
  have hce : (∫ x,‖hc x‖^2 ∂μ)≤M:=by simpa [hc] using hE
  have he (t : τ):mlin μ h
      (fun x=>(starRingEnd ℂ) (a t x)-vecMean p (fun t x=>(starRingEnd ℂ) (a t x)) x)=
      (starRingEnd ℂ) (mlin μ hc (fun x=>a t x-vecMean p a x)) := by
    unfold mlin
    rw [←integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x=>by
      simp only [conjugate_mean,map_mul,map_sub,hc,Complex.conj_conj])
  simp only [he,Complex.norm_conj]
  exact hStrong hc hcm ⟨C,hC,hcb⟩ hce

omit [MeasurableSpace X] in
theorem witness_square_exact (p : τ → ℝ) (s : τ → ℝ) (x : ℝ) :
    witnessMean (joint p (fun _=>p)) (fun st : τ×τ=>s st.2-s st.1) x=
      (‖witnessMean p s x‖^2:ℂ) := by
  have hchar (a b : ℝ):χ (a-b) x=χ a x*(starRingEnd ℂ) (χ b x):=by
    rw [sub_eq_add_neg,χ_add_time]
    rw [show χ (-b) x=(starRingEnd ℂ) (χ b x) by simpa only [neg_neg] using (χ_conj (-b) x).symm]
  unfold witnessMean vecMean cmean joint
  simp only [hchar,Complex.ofReal_mul]
  rw [←Complex.ofReal_pow,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,Fintype.sum_prod_type,
      map_sum,Finset.sum_mul,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [map_mul,Complex.conj_ofReal]
  ring

theorem strong_square_witness (ν : Measure ℝ) [IsFiniteMeasure ν] (p : τ → ℝ) (s : τ → ℝ) (M V : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hStrong : strongWeak ν p (fun t => χ (s t)) M V) :
    strongWeak ν (joint p (fun _=>p)) (fun st : τ×τ=>χ (s st.2-s st.1)) M (V+V) := by
  have hc := strong_conjugate ν p (fun t=>χ (s t)) M V hStrong
  have h := mstrong_product ν p p (fun t=>χ (s t)) (fun t x=>(starRingEnd ℂ) (χ (s t) x)) M V V
    hp hp1 hp hp1 (fun _=>χ_measurable _)
        (fun _=>Complex.continuous_conj.measurable.comp (χ_measurable _))
    (fun _ _=>(χ_norm _ _).le) (fun _ _=>by rw [Complex.norm_conj,χ_norm]) hStrong hc
  have he : (fun st : τ×τ=>χ (s st.2-s st.1))=fun st x=>χ (s st.2) x*(starRingEnd ℂ)
      (χ (s st.1) x):=by
    funext st x
    rw [sub_eq_add_neg,χ_add_time]
    rw [show χ (-s st.1) x=(starRingEnd ℂ) (χ (s st.1) x) by
        simpa only [neg_neg] using (χ_conj (-s st.1) x).symm]
  rw [he]
  exact h

end FourierWitness
section RelativeBridge
open RelativeSelector RelativeMeasureEntropy

theorem relative_to_ordinary (p : τ → ℝ) (a : τ → X → ℝ) (M V : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, 0 ≤ a t x ∧ a t x ≤ 1)
    (hRel : relWeakComplex μ p a M V) :
    strongWeak μ p (fun t x=>(a t x:ℂ)) M V := by
  intro h hm hb hE
  obtain ⟨C,hC,hcb⟩:=hb
  let b : X→ℂ:=fun x=>(Real.sqrt (rmean p a x):ℂ)
  let g : X→ℂ:=fun x=>h x*b x
  have hbm : Measurable b:=Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (rmean_measurable p a ham))
  have hbb (x : X):‖b x‖≤1:=by
    unfold b
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt (rmean_bounds p a hp hp1 ha x).2
  have hg := hRel g (hm.mul hbm) ⟨C,hC,strong_test_mul_bound h b C hC hcb hbb⟩
    ((strong_test_mul_energy μ h b C hC hm hbm hcb hbb).trans hE)
  have hemean (x : X):vecMean p (fun t x=>(a t x:ℂ)) x=(rmean p a x:ℂ):=by
    unfold vecMean cmean rmean
    push_cast
    rfl
  have he (t : τ) (hpt : 0<p t) :
      mlin μ h (fun x=>(a t x:ℂ)-vecMean p (fun t x=>(a t x:ℂ)) x) =
        mlin μ g (fun x=>(vdev p a t x:ℂ)) := by
    unfold mlin g b
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x=>by
      change h x*((a t x:ℂ)-vecMean p (fun t x=>(a t x:ℂ)) x)=
        h x*(Real.sqrt (rmean p a x):ℂ)*(vdev p a t x:ℂ)
      rw [hemean,vdev,ite_eq_right hpt.ne']
      have hw := rmean_bounds p a hp hp1 ha x
      by_cases hz:rmean p a x=0
      · have hh:=rmean_dom p a hp ha t x
        rw [hz] at hh
        have haz : a t x=0:=by
          by_contra hne
          exact (not_lt_of_ge hh) (mul_pos hpt (lt_of_le_of_ne (ha t x).1 (Ne.symm hne)))
        simp [haz,hz,dev]
      · have hc : (Real.sqrt (rmean p a x):ℂ)≠0:=by
          exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne hw.1 (Ne.symm hz))).ne'
        rw [dev,ite_eq_right hz]
        push_cast
        field_simp)
  calc
    _=∑ t,p t*‖mlin μ g (fun x=>(vdev p a t x:ℂ))‖^2:=by
      apply Finset.sum_congr rfl
      intro t _
      by_cases hz:p t=0
      · simp [hz]
      · rw [he t (lt_of_le_of_ne (hp t) (Ne.symm hz))]
    _≤V:=hg

open FourierMeasureTransfer

theorem actual_hierarchy_ordinary {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (M V W : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
    (hStrong : ∀ t, strongWeak ν (q t) (fun i => χ (s t i)) M V)
    (hRel : relWeakComplex ν p (fun t x => ‖witnessMean (q t) (s t) x‖ ^ 2) M W) :
    strongWeak ν (joint p (fun t=>joint (q t) (fun _=>q t)))
      (fun st : τ×(ι×ι)=>χ (s st.1 st.2.2-s st.1 st.2.1)) M (V+V+W) := by
  let Q : τ→ι×ι→ℝ:=fun t=>joint (q t) (fun _=>q t)
  let A : τ→ι×ι→ℝ→ℂ:=fun t ij=>χ (s t ij.2-s t ij.1)
  let a : τ→ℝ→ℝ:=fun t x=>‖witnessMean (q t) (s t) x‖^2
  have hQ (t : τ) (ij : ι×ι):0≤Q t ij:=mul_nonneg (hq t ij.1) (hq t ij.2)
  have hQ1 (t : τ):∑ ij,Q t ij=1:=by simp [Q,joint,Fintype.sum_prod_type,←Finset.mul_sum,hq1]
  have hAm (t : τ) (ij : ι×ι):Measurable (A t ij):=χ_measurable _
  have hAb (t : τ) (ij : ι×ι) (x : ℝ):‖A t ij x‖≤1:=(χ_norm _ _).le
  have haM (t : τ):Measurable (a t):=by
    apply Measurable.pow_const _ 2
    apply Measurable.norm
    unfold witnessMean vecMean cmean
    exact Finset.measurable_sum _ (fun i _=>measurable_const.mul (χ_measurable _))
  have hab (t : τ) (x : ℝ):0≤a t x ∧ a t x≤1:=by
    refine ⟨sq_nonneg _,?_⟩
    have h:=vecMean_bound (q t) (fun i=>χ (s t i)) (hq t) (hq1 t) (fun _ _=>(χ_norm _ _).le) x
    change ‖witnessMean (q t) (s t) x‖≤1 at h
    exact pow_le_one₀ (norm_nonneg _) h
  have hW := relative_to_ordinary ν p a M W hp hp1 haM hab hRel
  have he : (fun t=>vecMean (Q t) (A t))=fun t x=>(a t x:ℂ):=by
    funext t x
    change witnessMean (Q t) (fun ij=>s t ij.2-s t ij.1) x=(a t x:ℂ)
    rw [show Q t=joint (q t) (fun _=>q t) from rfl,witness_square_exact,←Complex.ofReal_pow]
  have h := mstrong_mixture ν p Q A M (V+V) W hp hp1 hQ hQ1 hAm hAb
    (fun t=>strong_square_witness ν (q t) (s t) M V (hq t) (hq1 t) (hStrong t))
    (by rw [he];exact hW)
  exact h

theorem actual_hierarchy_raw_weak {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (M V W : ℝ)
    (hν : ν.real Set.univ ≤ M)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
    (hStrong : ∀ t, strongWeak ν (q t) (fun i => χ (s t i)) M V)
    (hRel : relWeakComplex ν p (fun t x => ‖witnessMean (q t) (s t) x‖ ^ 2) M W) :
    mweak ν (joint p (fun t=>joint (q t) (fun _=>q t)))
      (fun st : τ×(ι×ι)=>χ (s st.1 st.2.2-s st.1 st.2.1)) (V+V+W) :=
  strongWeak_to_mweak ν _ _ M _ hν
      (actual_hierarchy_ordinary ν p q s M V W hp hp1 hq hq1 hStrong hRel)

end RelativeBridge
end FourierStrongComposition

end
end FourierBank
