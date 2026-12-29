/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierActualM10
public import LeanPool.BeurlingHelson.AdaptivePromotion
public import LeanPool.BeurlingHelson.FourierMeasureEntropy

/-! # Adaptive compression of uniform mixtures -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierAdaptiveCompression
open MeasureTheory WeakVarianceCore WeakSelectionCore WeakMeasureCore StrongEntropySelector
open FourierMeasureSelfCharge FourierMeasureEntropy RelativeSelector RelativeMeasureEntropy
open FourierActualHierarchy FourierStrongComposition FourierActualM10 AdaptivePromotion
open scoped BigOperators
variable {X τ : Type*} [MeasurableSpace X] [Fintype τ] [DecidableEq τ]
variable (μ : Measure X) [IsFiniteMeasure μ]

theorem uniformOn_square_sum (T : Finset τ) (hT : T.Nonempty) :
    (∑ t,(uniformOn T t)^2)=1/(T.card:ℝ) := by
  classical
  have hne : (T.card:ℝ)≠0:=by exact_mod_cast hT.card_ne_zero
  have he (t : τ):(uniformOn T t)^2=if t∈T then (1/(T.card:ℝ))^2 else 0:=by
    by_cases ht:t∈T <;> simp [uniformOn,ht]
  simp_rw [he]
  rw [←Finset.sum_filter]
  have hf : (Finset.univ.filter (fun t=>t∈T))=T:=by ext t;simp
  rw [hf]
  simp only [Finset.sum_const,nsmul_eq_mul]
  field_simp

theorem uniformOn_square_bound (T : Finset τ) (hT : T.Nonempty) (hc : 20 ≤ T.card) :
    (∑ t,(uniformOn T t)^2)≤1/20 := by
  rw [uniformOn_square_sum T hT]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc)

omit [IsFiniteMeasure μ] in
theorem novelty_eq_root (R : X × X → ℝ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    novelty μ R w=rootNovelty μ R (fun x=>Real.sqrt (w x)) := by
  unfold novelty rootNovelty
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun xy=>by
    change R xy*Real.sqrt (w xy.1*w xy.2)=R xy*Real.sqrt (w xy.1)*Real.sqrt (w xy.2)
    rw [Real.sqrt_mul (hw _)]
    ring)

omit [DecidableEq τ] in
theorem root_novelty_weighted_concave (R : X × X → ℝ) (p : τ → ℝ) (w : τ → X → ℝ)
    (hRm : Measurable R) (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hwm : ∀ t, Measurable (w t)) (hwb : ∀ t x, 0 ≤ w t x ∧ w t x ≤ 1) :
    (∑ t,p t*rootNovelty μ R (fun x=>Real.sqrt (w t x)))≤rootNovelty μ R
      (fun x=>Real.sqrt (rmean p w x)) := by
  have h := novelty_concave μ R p w hRm hR hR1 hp hp1 hwm (fun t x=>(hwb t x).1)
      (fun t x=>(hwb t x).2)
  rw [novelty_eq_root μ R (avgMask p w) (fun x=>(avgMask_bounds p w hp hp1 (fun t x=>(hwb t x).1)
    (fun t x=>(hwb t x).2) x).1)] at h
  simp_rw [novelty_eq_root μ R (w _) (fun x=>(hwb _ x).1)] at h
  exact h

theorem retained_root_novelty (R : X × X → ℝ) (T : Finset τ) (hT : T.Nonempty) (w : τ → X → ℝ)
    (b : ℝ) (hRm : Measurable R) (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (hwm : ∀ t, Measurable (w t)) (hwb : ∀ t x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hold : ∀ t ∈ T, b ≤ rootNovelty μ R (fun x => Real.sqrt (w t x))) :
    b≤rootNovelty μ R (fun x=>Real.sqrt (rmean (uniformOn T) w x)) := by
  calc
    _=∑ t,uniformOn T t*b:=by rw [←Finset.sum_mul,uniformOn_sum _ hT,one_mul]
    _≤∑ t,uniformOn T t*rootNovelty μ R (fun x=>Real.sqrt (w t x)):=by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht:t∈T
      · exact mul_le_mul_of_nonneg_left (hold t ht) (uniformOn_nonneg _ _)
      · simp [uniformOn,ht]
    _≤_:=root_novelty_weighted_concave μ R (uniformOn T) w hRm hR hR1 (uniformOn_nonneg _)
        (uniformOn_sum _ hT) hwm hwb

/-- The integral `∫ U x * (1 - w x)`, the mass lost on multiplying the weight `U` by `w`. -/
def massDrop (U w : X → ℝ) : ℝ:=∫ x,U x*(1-w x) ∂μ

omit [DecidableEq τ] in
theorem massDrop_mean (p : τ → ℝ) (U : X → ℝ) (w : τ → X → ℝ)
    (_hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hUm : Measurable U) (hUb : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hwm : ∀ t, Measurable (w t)) (hwb : ∀ t x, 0 ≤ w t x ∧ w t x ≤ 1) :
    massDrop μ U (rmean p w)=∑ t,p t*massDrop μ U (w t) := by
  have hI (t : τ) : Integrable (fun x=>U x*(1-w t x)) μ:=by
    apply (integrable_const (1:ℝ)).mono'
        (hUm.mul (measurable_const.sub (hwm t))).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x=>by
      change ‖U x*(1-w t x)‖≤1
      rw [Real.norm_of_nonneg (mul_nonneg (hUb x).1 (by linarith [(hwb t x).2]))]
      simpa using mul_le_mul (hUb x).2 (by linarith [(hwb t x).1]:1-w t x≤1)
        (by linarith [(hwb t x).2]) (by norm_num : (0:ℝ)≤1))
  have he (x : X):U x*(1-rmean p w x)=∑ t,p t*(U x*(1-w t x)):=by
    unfold rmean
    symm
    calc
      _=U x*(∑ t,p t*(1-w t x)):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _=_:=by simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hp1]
  unfold massDrop
  rw [funext he,integral_finsetSum _ (fun t _=>(hI t).const_mul _)]
  simp only [integral_const_mul]

theorem retained_massDrop (T : Finset τ) (hT : T.Nonempty) (U : X → ℝ) (w : τ → X → ℝ)
    (γ : ℝ) (hUm : Measurable U) (hUb : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hwm : ∀ t, Measurable (w t)) (hwb : ∀ t x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hγ : ∀ t ∈ T, γ ≤ massDrop μ U (w t)) :
    γ≤massDrop μ U (rmean (uniformOn T) w) := by
  rw [massDrop_mean μ (uniformOn T) U w (uniformOn_nonneg _) (uniformOn_sum _ hT) hUm hUb hwm hwb]
  calc
    _=∑ t,uniformOn T t*γ:=by rw [←Finset.sum_mul,uniformOn_sum _ hT,one_mul]
    _≤_:=Finset.sum_le_sum (fun t _=>by
      by_cases ht:t∈T
      · exact mul_le_mul_of_nonneg_left (hγ t ht) (uniformOn_nonneg _ _)
      · simp [uniformOn,ht])

omit [DecidableEq τ] [IsFiniteMeasure μ] in
theorem relWeakComplex_mono (p : τ → ℝ) (w : τ → X → ℝ) (M V W : ℝ)
    (hVW : V ≤ W) (h : relWeakComplex μ p w M V) :
    relWeakComplex μ p w M W := by
  intro f hfm hfb hE
  exact (h f hfm hfb hE).trans hVW

theorem same_level_adaptive_promotion [LinearOrder τ] (w : τ → X → ℝ) (R : τ → X × X → ℝ)
    (S : Finset τ) (hS : S.Nonempty) (M θ : ℝ) (l : ℕ)
    (hM : 0 < M) (hθ : 0 < θ) (hμM : μ.real Set.univ ≤ M)
    (hwm : ∀ t, Measurable (w t)) (hwb : ∀ t x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hRm : ∀ t, Measurable (R t)) (hRb : ∀ t xy, 0 ≤ R t xy ∧ R t xy ≤ 1)
    (hself : ∀ t, rootNovelty μ (R t) (fun x => Real.sqrt (w t x)) ≤ 1 / 10000)
    (hnew : ∀ i j, i < j → 1 / 1000 ≤ rootNovelty μ (R i) (fun x => Real.sqrt (w j x)))
    (hpotential : ∀ t, (l : ℝ) * (1 / (100000 * M)) ≤ rootPotential μ (w t))
    (hsize : (20 : ℝ) ≤ (S.card : ℝ) * Real.exp
        (-(8192 * M / θ) * Real.log ((M + 1 / (100000 * M)) / (1 / (100000 * M))))) :
    ∃ T : Finset τ,T.Nonempty ∧ T⊆S ∧ 20≤T.card ∧
      let η:=1/(100000*M)
      let W:=rmean (uniformOn T) w
      let G:=rootPotential μ W-(l:ℝ)*η
      let k:=⌊G/η⌋₊
      1≤k ∧ (l+k)≤⌊M/η⌋₊ ∧ ((l+k:ℕ):ℝ)*η≤rootPotential μ W ∧
      relWeakComplex μ (uniformOn T) w M (θ*(k:ℝ)*η) ∧
      (Real.exp (-(8192*M/θ)*Real.log ((M+η)/η))≤(T.card:ℝ)/(S.card:ℝ)) := by
  let η : ℝ:=1/(100000*M)
  have hη : 0<η:=by unfold η;positivity
  let s : ℝ:=(l:ℝ)*η
  have hs0 : 0≤s:=by positivity
  obtain ⟨T,hT,hsub,hRel,hfrac⟩:=actual_adaptive_relative_selection μ w S hS
    M θ η s hM hθ hη hs0 hμM hwm hwb hpotential
  have hSpos : 0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have hT20 : (20:ℝ)≤(T.card:ℝ):=by
    exact hsize.trans (by rw [mul_comm];exact (le_div_iff₀ hSpos).1 hfrac)
  have hT20' : 20≤T.card:=by exact_mod_cast hT20
  let p:=uniformOn T
  have hp : ∀ t,0≤p t:=uniformOn_nonneg _
  have hp1 : ∑ t,p t=1:=uniformOn_sum _ hT
  let W:=rmean p w
  let G:=rootPotential μ W-s
  let k:=⌊G/η⌋₊
  have hdiag : ∑ t,(p t)^2≤1/20:=uniformOn_square_bound T hT hT20'
  have hJ:=m14_level_promotion μ p w R M hM hμM hp hp1 hdiag hwm
    (fun t x=>(hwb t x).1) (fun t x=>(hwb t x).2) hRm
    (fun t xy=>(hRb t xy).1) (fun t xy=>(hRb t xy).2) hself hnew
  change η≤rootPotential μ W-∑ t,p t*rootPotential μ (w t) at hJ
  have hsum : s≤∑ t,p t*rootPotential μ (w t):=by
    calc
      _=∑ t,p t*s:=by rw [←Finset.sum_mul,hp1,one_mul]
      _≤_:=Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left (hpotential t) (hp t))
  have hG : η≤G:=by unfold G;linarith
  have hWcap := (rootPotential_bounds μ W M hμM (rmean_measurable p w hwm)
    (rmean_bounds p w hp hp1 hwb)).2
  have hcap : (l:ℝ)*η+G≤M:=by unfold G s;linarith
  have hJbudget:=adaptive_jump_budget G η θ hη hθ.le hG l
  have hk : 1≤k:=hJbudget.1
  have hKcap : l+k≤⌊M/η⌋₊:=promotion_within_cap G η M hη hG l hcap
  have hKpot : ((l+k:ℕ):ℝ)*η≤rootPotential μ W:=by
    have hkg: (k:ℝ)*η≤G:=(gain_floor G η hη hG).2.1
    push_cast
    unfold G s at hkg
    nlinarith
  have hR' : relWeakComplex μ p w M (θ*(k:ℝ)*η):=relWeakComplex_mono μ p w M
    (θ*(G+η)/4) _ hJbudget.2.1 hRel
  exact ⟨T,hT,hsub,hT20',hk,hKcap,hKpot,hR',hfrac⟩

section PromotionWitness
open FourierMeasureTransfer FourierRootCovariance
variable {σ ι : Type*} [Fintype σ] [Fintype ι]

omit [DecidableEq τ] in
theorem adaptive_flat_relative_promotion (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → X → ℝ)
    (M θ η : ℝ) (l k : ℕ) (hM : 0 < M) (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hp : ∀ s t, 0 ≤ p s t) (hp1 : ∀ s, ∑ t, p s t = 1)
    (ham : ∀ s t, Measurable (a s t)) (hab : ∀ s t x, 0 ≤ a s t x ∧ a s t x ≤ 1)
    (hOld : ∀ s, relWeakComplex μ (p s) (a s) M (θ * (l : ℝ) * η))
    (hNew : relWeakComplex μ q (fun s => rmean (p s) (a s)) M (θ * (k : ℝ) * η)) :
    relWeakComplex μ (joint q p) (fun st : σ×τ=>a st.1 st.2) M (θ*((l+k:ℕ):ℝ)*η) := by
  have h:=actual_relative_composition μ q p a M (θ*(l:ℝ)*η) (θ*(k:ℝ)*η) hM
    (by positivity) (by positivity) hq hq1 hp hp1 ham hab hOld hNew
  have he : θ*(l:ℝ)*η+θ*(k:ℝ)*η=θ*((l+k:ℕ):ℝ)*η:=by push_cast;ring
  rwa [he] at h

omit [DecidableEq τ] in
theorem adaptive_raw_root_invariant (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (M c S : ℝ)
    (hM : 0 < M) (hν : ν.real Set.univ ≤ M) (hc : 0 ≤ c) (hS : 0 ≤ S) (hS1 : S ≤ M)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
    (hStrong : ∀ t, strongWeak ν (q t) (fun i => χ (s t i)) M ((c / M) ^ 2))
    (hRel : relWeakComplex ν p (fun t x => ‖witnessMean (q t) (s t) x‖ ^ 2) M
        ((c ^ 2 / M ^ 3) * S)) :
    strongWeak ν (flatWeights p q) (fun st=>χ (flatShifts s st)) M (3*c^2/M^2) ∧
      mweak ν (flatWeights p q) (fun st=>χ (flatShifts s st)) (3*c^2/M^2) ∧
      rootErrorEnergy ν (primitiveMask p q s)≤(3*c/M)^2 := by
  let α:=c/M
  let β:=Real.sqrt ((c^2/M^3)*S)
  have hα : 0≤α:=div_nonneg hc hM.le
  have hβ : 0≤β:=Real.sqrt_nonneg _
  have hβ2 : β^2=(c^2/M^3)*S:=Real.sq_sqrt (by positivity)
  have hRel' : relWeakComplex ν p (fun t x=>‖witnessMean (q t) (s t) x‖^2) M (β^2):=by rwa [hβ2]
  have hraw:=actual_hierarchy_ordinary ν p q s M (α^2) (β^2) hp hp1 hq hq1 hStrong hRel'
  have hbudget : α^2+α^2+β^2≤3*c^2/M^2:=by
    rw [hβ2,show α^2+α^2=2*(c/M)^2 by unfold α;ring]
    exact adaptive_raw_budget M c S hM hc hS1
  have hstrong : strongWeak ν (flatWeights p q) (fun st=>χ (flatShifts s st)) M (3*c^2/M^2):=by
    intro h hm hb he
    exact (hraw h hm hb he).trans hbudget
  have hWeak := strongWeak_to_mweak ν _ _ M _ hν hstrong
  have hPrWeak (t : τ) : mweak ν (q t) (fun i=>χ (s t i)) (α^2):=strongWeak_to_mweak ν _ _ M _ hν
      (hStrong t)
  have hRoot := actual_zero_weight_square_mask ν p q s α β M hα hβ hM hν hp hp1 hq hq1 hPrWeak hRel'
  have hbound : 2*α+β≤3*c/M:=adaptive_root_budget M c S hM hc hS1
  have hsq := (sq_le_sq₀ (by positivity : 0≤2*α+β) (by positivity : 0≤3*c/M)).mpr hbound
  exact ⟨hstrong,hWeak,hRoot.trans hsq⟩

omit [DecidableEq τ] in
theorem actual_adaptive_witness_promotion (ν : Measure ℝ) [IsFiniteMeasure ν]
    (q : σ → ℝ) (p : σ → τ → ℝ) (r : σ → τ → ι → ℝ) (s : σ → τ → ι → ℝ)
    (M c η : ℝ) (l k : ℕ) (hM : 0 < M) (hν : ν.real Set.univ ≤ M)
    (hc : 0 ≤ c) (hη : 0 ≤ η) (hCap : ((l + k : ℕ) : ℝ) * η ≤ M)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hp : ∀ j t, 0 ≤ p j t) (hp1 : ∀ j, ∑ t, p j t = 1)
    (hr : ∀ j t i, 0 ≤ r j t i) (hr1 : ∀ j t, ∑ i, r j t i = 1)
    (hStrong : ∀ j t, strongWeak ν (r j t) (fun i => χ (s j t i)) M ((c / M) ^ 2))
    (hOld : ∀ j, relWeakComplex ν (p j) (fun t x => ‖witnessMean (r j t) (s j t) x‖ ^ 2) M
        ((c ^ 2 / M ^ 3) * (l : ℝ) * η))
    (hNew : relWeakComplex ν q (fun j => primitiveMask (p j) (r j) (s j)) M
        ((c ^ 2 / M ^ 3) * (k : ℝ) * η)) :
    let P:=joint q p
    let Q:=fun jt:σ×τ=>r jt.1 jt.2
    let Z:=fun jt:σ×τ=>s jt.1 jt.2
    let W:=rmean q (fun j=>primitiveMask (p j) (r j) (s j))
    relWeakComplex ν P (fun jt x=>‖witnessMean (Q jt) (Z jt) x‖^2) M ((c^2/M^3)*((l+k:ℕ):ℝ)*η) ∧
    primitiveMask P Q Z=W ∧
    strongWeak ν (flatWeights P Q) (fun sti=>χ (flatShifts Z sti)) M (3*c^2/M^2) ∧
    mweak ν (flatWeights P Q) (fun sti=>χ (flatShifts Z sti)) (3*c^2/M^2) ∧
    rootErrorEnergy ν W≤(3*c/M)^2 := by
  classical
  let a:σ→τ→ℝ→ℝ:=fun j t x=>‖witnessMean (r j t) (s j t) x‖^2
  have ham (j : σ) (t : τ):Measurable (a j t):=by
    apply Measurable.pow_const _ 2
    apply Measurable.norm
    unfold witnessMean vecMean cmean
    exact Finset.measurable_sum _ (fun i _=>measurable_const.mul (χ_measurable _))
  have hab (j : σ) (t : τ) (x : ℝ):0≤a j t x ∧ a j t x≤1:=by
    refine ⟨sq_nonneg _,?_⟩
    have h:=vecMean_bound (r j t) (fun i=>χ (s j t i)) (hr j t) (hr1 j t)
        (fun _ _=>(χ_norm _ _).le) x
    change ‖witnessMean (r j t) (s j t) x‖≤1 at h
    exact pow_le_one₀ (norm_nonneg _) h
  have θ0 : 0≤c^2/M^3 := by positivity
  have hRel:=adaptive_flat_relative_promotion ν q p a M (c^2/M^3) η l k hM θ0 hη hq hq1 hp hp1 ham
      hab hOld hNew
  let P:=joint q p
  let Q:=fun jt:σ×τ=>r jt.1 jt.2
  let Z:=fun jt:σ×τ=>s jt.1 jt.2
  let W:=rmean q (fun j=>primitiveMask (p j) (r j) (s j))
  have he : primitiveMask P Q Z=W:=by
    funext x
    exact flattened_mean q p a x
  have hP (jt : σ×τ):0≤P jt:=mul_nonneg (hq _) (hp _ _)
  have hP1 : ∑ jt,P jt=1:=by simp [P,joint,Fintype.sum_prod_type,←Finset.mul_sum,hp1,hq1]
  have hRel' : relWeakComplex ν P (fun jt x=>‖witnessMean (Q jt) (Z jt) x‖^2) M
      ((c^2/M^3)*(((l+k:ℕ):ℝ)*η)):=by
    have heq : (c^2/M^3)*(((l+k:ℕ):ℝ)*η)=(c^2/M^3)*((l+k:ℕ):ℝ)*η:=by ring
    rw [heq]
    exact hRel
  have hh:=adaptive_raw_root_invariant ν P Q Z M c (((l+k:ℕ):ℝ)*η) hM hν hc (by positivity) hCap
    hP hP1 (fun jt=>hr jt.1 jt.2) (fun jt=>hr1 jt.1 jt.2) (fun jt=>hStrong jt.1 jt.2) hRel'
  rw [he] at hh
  exact ⟨hRel,he,hh⟩

end PromotionWitness
end FourierAdaptiveCompression

end
end FourierBank
