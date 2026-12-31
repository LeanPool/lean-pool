/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierStrongComposition

/-! # Flattening two-level witness mixtures into primitive masks -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierActualM10
open MeasureTheory WeakMeasureCore WeakVarianceCore FourierMeasureTransfer FourierRootCovariance
open FourierActualHierarchy FourierStrongComposition StrongEntropySelector RelativeSelector
    RelativeMeasureEntropy
open FourierMeasureSelfCharge FourierRelativeHierarchy
open scoped BigOperators
variable {τ ι : Type*} [Fintype τ] [Fintype ι]

/-- The `p`-average over `t` of the squared norms of the witness means of the laws `q t` with shifts
`s t`. -/
def primitiveMask (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) : ℝ→ℝ :=
  rmean p (fun t x=>‖witnessMean (q t) (s t) x‖^2)

/-- The weights on `τ × (ι × ι)` drawing `t` from `p` and then two indices independently from `q t`.
-/
def flatWeights (p : τ → ℝ) (q : τ → ι → ℝ) : τ×(ι×ι)→ℝ :=
  joint p (fun t=>joint (q t) (fun _=>q t))

/-- The difference `s t j - s t i` of the two shifts indexed by `(t, i, j)`. -/
def flatShifts (s : τ → ι → ℝ) : τ×(ι×ι)→ℝ :=
  fun st=>s st.1 st.2.2-s st.1 st.2.1

theorem primitive_mask_mean (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (x : ℝ) :
    witnessMean (flatWeights p q) (flatShifts s) x=(primitiveMask p q s x:ℂ) := by
  unfold witnessMean vecMean cmean flatWeights flatShifts joint primitiveMask rmean weightedMaskMean
  rw [Fintype.sum_prod_type]
  push_cast
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = (p t:ℂ)*(∑ ij : ι×ι,((q t ij.1*q t ij.2:ℝ):ℂ)*χ (s t ij.2-s t ij.1) x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ij _
          push_cast
          ring
    _ = _ := by
      have h := witness_square_exact (q t) (s t) x
      unfold witnessMean vecMean cmean joint at h
      rw [h]
      rfl

omit [Fintype τ] [Fintype ι] in
theorem flatWeights_nonneg (p : τ → ℝ) (q : τ → ι → ℝ) (hp : ∀ t, 0 ≤ p t) (hq : ∀ t i, 0 ≤ q t i)
    (st : τ × (ι × ι)) : 0≤flatWeights p q st :=
  mul_nonneg (hp _) (mul_nonneg (hq _ _) (hq _ _))

theorem flatWeights_sum (p : τ → ℝ) (q : τ → ι → ℝ) (hp1 : ∑ t, p t = 1)
    (hq1 : ∀ t, ∑ i, q t i = 1) :
    ∑ st,flatWeights p q st=1 := by
        simp [flatWeights,joint,Fintype.sum_prod_type,←Finset.mul_sum,hp1,hq1]

theorem primitive_mask_bounds (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
        (x : ℝ) :
    0≤primitiveMask p q s x ∧ primitiveMask p q s x≤1 := by
  apply rmean_bounds p _ hp hp1
  intro t x
  refine ⟨sq_nonneg _,?_⟩
  have h:=vecMean_bound (q t) (fun i=>χ (s t i)) (hq t) (hq1 t) (fun _ _=>(χ_norm _ _).le) x
  change ‖witnessMean (q t) (s t) x‖≤1 at h
  exact pow_le_one₀ (norm_nonneg _) h

theorem primitive_mask_zero (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ)
    (hp1 : ∑ t, p t = 1) (hq1 : ∀ t, ∑ i, q t i = 1) :
    primitiveMask p q s 0=1 := by
  have h (t : τ):witnessMean (q t) (s t) 0=1:=by
    unfold witnessMean vecMean cmean χ
    simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
    exact_mod_cast hq1 t
  simp [primitiveMask,rmean,weightedMaskMean,h,hp1]

theorem primitive_mask_continuous (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) :
    Continuous (primitiveMask p q s) := by
  unfold primitiveMask rmean weightedMaskMean
  apply continuous_finsetSum
  intro t _
  apply continuous_const.mul
  apply Continuous.pow _ 2
  have h : Continuous (witnessMean (q t) (s t)):=by
    unfold witnessMean vecMean cmean
    exact continuous_finsetSum _ (fun i _=>continuous_const.mul (by unfold χ;fun_prop))
  exact h.norm

theorem primitive_m10_combined (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (α M δ : ℝ) (l : ℕ)
    (hα : 0 ≤ α) (hM : 0 < M) (hν : ν.real Set.univ ≤ M)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hStrong : ∀ t, strongWeak ν (q t) (fun i => χ (s t i)) M (α ^ 2))
    (hRel : relWeakComplex ν p (fun t x => ‖witnessMean (q t) (s t) x‖ ^ 2) M ((l : ℝ) * α ^ 2)) :
    mweak ν (flatWeights p q) (fun st=>χ (flatShifts s st)) (((l:ℝ)+2)*α^2) ∧
    rootErrorEnergy ν (primitiveMask p q s)≤((2+Real.sqrt l)*α)^2 ∧
    rootNovelty ν (fun xy=>fullResidual (primitiveMask p q s xy.1) (primitiveMask p q s xy.2)
      (primitiveMask p q s (xy.1-xy.2)) δ) (fun x=>Real.sqrt (primitiveMask p q s x))≤
        M^2*Real.sqrt δ+2*M*((2+Real.sqrt l)*α) := by
  let β : ℝ:=Real.sqrt l*α
  have hβ : 0≤β:=mul_nonneg (Real.sqrt_nonneg _) hα
  have hβ2 : β^2=(l:ℝ)*α^2:=by unfold β;rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hRel' : relWeakComplex ν p (fun t x=>‖witnessMean (q t) (s t) x‖^2) M (β^2):=by rwa [hβ2]
  have hWeak (t : τ):mweak ν (q t) (fun i=>χ (s t i)) (α^2):=strongWeak_to_mweak ν _ _ M _ hν
      (hStrong t)
  have hraw := actual_hierarchy_raw_weak ν p q s M (α^2) (l*α^2) hν hp hp1 hq hq1 hStrong hRel
  have he : 2*α+β=(2+Real.sqrt l)*α:=by unfold β;ring
  have hroot := actual_zero_weight_square_mask ν p q s α β M hα hβ hM hν hp hp1 hq hq1 hWeak hRel'
  have hself := actual_hierarchy_self_bound ν p q s α β M δ hα hβ hM hν hp hp1 hq hq1 hδ hδ1 hWeak
      hRel'
  rw [he] at hroot hself
  refine ⟨?_,hroot,hself⟩
  have hrawEq : α^2+α^2+(l:ℝ)*α^2=((l:ℝ)+2)*α^2:=by ring
  rw [hrawEq] at hraw
  exact hraw

theorem m10_parameter_raw (M c : ℝ) (l L : ℕ) (hM : 1 ≤ M) (hl : l ≤ L) :
    ((l:ℝ)+2)*(c/(M*Real.sqrt ((L:ℝ)+2)))^2≤c^2/M^2 := by
  have hm : 0<M:=by linarith
  have hL : 0<Real.sqrt ((L:ℝ)+2):=by positivity
  have hL' : (Real.sqrt ((L:ℝ)+2))^2=(L:ℝ)+2:=Real.sq_sqrt (by positivity)
  have hll : (l:ℝ)+2≤(L:ℝ)+2:=by exact_mod_cast Nat.add_le_add_right hl 2
  calc
    _≤((L:ℝ)+2)*(c/(M*Real.sqrt ((L:ℝ)+2)))^2:=mul_le_mul_of_nonneg_right hll (sq_nonneg _)
    _=_:=by rw [div_pow,mul_pow, hL'];field_simp

theorem m10_parameter_self (M c : ℝ) (l L : ℕ) (hM : 1 ≤ M) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hl : l ≤ L) :
    M^2*Real.sqrt (1/(10^10*M^4))+2*M*((2+Real.sqrt l)*(c/(M*Real.sqrt ((L:ℝ)+2))))<1/10000 := by
  have hm : 0<M:=by linarith
  have h := root_covariance_budget M c l L hM hc hl
  have hdelta : Real.sqrt (1/(10^10*M^4))=1/(10^5*M^2) := by
    rw [Real.sqrt_div (by norm_num)]
    norm_num
    rw [show M^4=(M^2)^2 by ring,Real.sqrt_sq (sq_nonneg M)]
  rw [hdelta]
  have hd : M^2*(1/(10^5*M^2))=1/10^5:=by field_simp
  rw [hd]
  have hE:=mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤2*M)
  have hE' : 2*M*(3*c/M)=6*c:=by field_simp;ring
  rw [hE'] at hE
  linarith

theorem actual_M10_mask_invariant (ν : Measure ℝ) [IsFiniteMeasure ν]
    (θ : ℝ → ℂ) (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (M c : ℝ) (l L : ℕ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 10 ^ 6) (hl : l ≤ L)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
    (hStrong : ∀ t, strongWeak ν (q t) (fun i => χ (s t i)) M
      ((c / (M * Real.sqrt ((L : ℝ) + 2))) ^ 2))
    (hRel : relWeakComplex ν p (fun t x => ‖witnessMean (q t) (s t) x‖ ^ 2) M
      ((l : ℝ) * (c / (M * Real.sqrt ((L : ℝ) + 2))) ^ 2)) :
    Continuous (primitiveMask p q s) ∧
    (∀ x,0≤primitiveMask p q s x ∧ primitiveMask p q s x≤1) ∧ primitiveMask p q s 0=1 ∧
    (∀ x,witnessMean (flatWeights p q) (flatShifts s) x=(primitiveMask p q s x:ℂ)) ∧
    mweak ν (flatWeights p q) (fun st=>χ (flatShifts s st)) (c^2/M^2) ∧
    (∀ x,1-‖maskedFourier ν θ (fun y=>(primitiveMask p q s y:ℂ)) x‖^2≤c^2/M^2) ∧
    rootNovelty ν (fun xy=>fullResidual (primitiveMask p q s xy.1) (primitiveMask p q s xy.2)
      (primitiveMask p q s (xy.1-xy.2)) (1/(10^10*M^4)))
          (fun x=>Real.sqrt (primitiveMask p q s x))<1/10000 := by
  let α:=c/(M*Real.sqrt ((L:ℝ)+2))
  let δ:=1/(10^10*M^4)
  have hm : 0<M:=by linarith
  have hα : 0≤α:=div_nonneg hc (by positivity)
  have hδ : 0<δ:=by unfold δ;positivity
  have hδ1 : δ≤1:=by
    unfold δ
    apply (div_le_iff₀ (by positivity : (0:ℝ)<10^10*M^4)).2
    have hMP : 1≤M^4:=one_le_pow₀ hM
    nlinarith
  obtain ⟨hraw,hRoot,hSelf⟩:=primitive_m10_combined ν p q s α M δ l hα hm hν hp hp1 hq hq1 hδ hδ1
      hStrong hRel
  have hraw' : mweak ν (flatWeights p q) (fun st=>χ (flatShifts s st)) (c^2/M^2):=by
    intro h hm hb
    exact (hraw h hm hb).trans (m10_parameter_raw M c l L hM hl)
  have hmean := primitive_mask_mean p q s
  have hGood (x : ℝ) : 1-‖maskedFourier ν θ (fun y=>(primitiveMask p q s y:ℂ)) x‖^2≤c^2/M^2:=by
    rw [←show witnessMean (flatWeights p q) (flatShifts s)=(fun y=>(primitiveMask p q s y:ℂ))
        from funext hmean]
    exact raw_global_goodness ν θ (flatWeights p q) (flatShifts s) x _ hθm hθ
      (flatWeights_nonneg p q hp hq) (flatWeights_sum p q hp1 hq1) hunit hraw'
  exact ⟨primitive_mask_continuous p q s,primitive_mask_bounds p q s hp hp1 hq hq1,
    primitive_mask_zero p q s hp1 hq1,hmean,hraw',hGood,hSelf.trans_lt
        (m10_parameter_self M c l L hM hc hc1 hl)⟩

theorem actual_raw_nearunit (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ → ℂ)
    (p : τ → ℝ) (s : τ → ℝ) (x V ω : ℝ) (hV : 0 ≤ V) (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hne : ∀ t, |‖maskedFourier ν θ (fun _ => 1) t‖ - 1| ≤ ω)
    (hweak : mweak ν p (fun t => χ (s t)) V) :
    |‖maskedFourier ν θ (witnessMean p s) x‖^2-1|≤V+3*ω := by
  let Z : τ→ℂ:=fun t=>maskedFourier ν θ (fun _=>1) (x+s t)
  have hZm (t : τ):1-ω≤‖Z t‖ ∧ ‖Z t‖≤1+ω:=by
    have h:=abs_le.mp (hne (x+s t))
    constructor <;> linarith
  have he := (mweak_iff_variance ν p (fun t=>χ (s t)) V
    (fun _=>χ_measurable _) (fun _ _=>(χ_norm _ _).le) hp hp1).1 hweak
      (fun y=>θ y*χ x y) (hθm.mul (χ_measurable x))
      (fun y=>by rw [norm_mul,χ_norm,mul_one];exact hθ y)
  have hZ : (fun t=>mlin ν (fun y=>θ y*χ x y) (χ (s t)))=Z:=by
    funext t
    unfold mlin Z maskedFourier
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y=>by
      change θ y*χ x y*χ (s t) y=θ y*χ (x+s t) y*1
      rw [χ_add_time,mul_one]
      ring)
  rw [hZ,variance_second_moment p _ hp1] at he
  simp only [Complex.normSq_eq_norm_sq] at he
  have hlow : (1-ω)^2≤∑ t,p t*‖Z t‖^2:=by
    calc
      _=∑ t,p t*(1-ω)^2:=by rw [←Finset.sum_mul,hp1,one_mul]
      _≤_:=Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (by linarith) (norm_nonneg _)).mpr (hZm t).1) (hp t))
  have hmean : ‖cmean p Z‖≤1+ω:=by
    unfold cmean
    calc
      _≤∑ t,‖(p t:ℂ)*Z t‖:=norm_sum_le _ _
      _≤∑ t,p t*(1+ω):=Finset.sum_le_sum (fun t _=>by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp t)]
        exact mul_le_mul_of_nonneg_left (hZm t).2 (hp t))
      _=_:=by rw [←Finset.sum_mul,hp1,one_mul]
  have hhigh : ‖cmean p Z‖^2≤(1+ω)^2:=(sq_le_sq₀ (norm_nonneg _) (by linarith)).mpr hmean
  have heq : maskedFourier ν θ (witnessMean p s) x=cmean p Z:=masked_witness_mean ν θ p s x hθm hθ
  rw [heq]
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg ω]
  · nlinarith [mul_le_mul_of_nonneg_left hω1 hω]

end FourierActualM10

end
end FourierBank
