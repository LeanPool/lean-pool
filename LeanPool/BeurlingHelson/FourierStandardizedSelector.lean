/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.StrongEntropySelector
public import LeanPool.BeurlingHelson.RelativeSelector
public import LeanPool.BeurlingHelson.JointEntropyTree

/-! # Variance-standardized families and log potential -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierStandardizedSelector
open scoped BigOperators
open MeasureTheory WeakVarianceCore WeakMeasureCore WeakSelectionCore WeakMeasureSelection
open StrongEntropySelector EntropyMeasureSelection BinaryEntropy JointEntropyTree
variable {X τ β : Type*} [MeasurableSpace X] [Fintype τ] [DecidableEq τ] [DecidableEq β]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The variance under `p` of the values `a t x` at the point `x`. -/
def pointVariance (p : τ → ℝ) (a : τ → X → ℂ) (x : X) : ℝ :=
  variance p (fun t=>a t x)

/-- The centered value of `a t` at `x` divided by the square root of the pointwise variance plus
`ε`. -/
def normalizedFamily (p : τ → ℝ) (a : τ → X → ℂ) (ε : ℝ) (t : τ) (x : X) : ℂ :=
  (a t x-vecMean p a x)/(Real.sqrt (pointVariance p a x+ε):ℂ)

/-- The variance-normalized family satisfies the `strongWeak` bound with constants `M` and `lam`. -/
def standardized (p : τ → ℝ) (a : τ → X → ℂ) (M lam ε : ℝ) : Prop :=
  strongWeak μ p (normalizedFamily p a ε) M lam

/-- The integral of `log ((1+ε) / (pointVariance p a x + ε))`. -/
def logPotential (p : τ → ℝ) (a : τ → X → ℂ) (ε : ℝ) : ℝ :=
  ∫ x,Real.log ((1+ε)/(pointVariance p a x+ε)) ∂μ

omit [MeasurableSpace X] [DecidableEq τ] in
theorem pointVariance_nonneg (p : τ → ℝ) (a : τ → X → ℂ) (hp : ∀ t, 0 ≤ p t) (x : X) :
    0≤pointVariance p a x :=
  Finset.sum_nonneg (fun t _=>mul_nonneg (hp t) (Complex.normSq_nonneg _))

omit [MeasurableSpace X] [DecidableEq τ] in
theorem pointVariance_le_one (p : τ → ℝ) (a : τ → X → ℂ) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ha : ∀ t x, ‖a t x‖ ≤ 1) (x : X) : pointVariance p a x≤1 := by
  unfold pointVariance
  rw [variance_second_moment _ _ hp1]
  have H : ∑ t,p t*Complex.normSq (a t x)≤1:=by
    calc
      _ ≤ ∑ t,p t*1 := Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left
        (by rw [Complex.normSq_eq_norm_sq]; nlinarith [ha t x,norm_nonneg (a t x)]) (hp t))
      _ = _ := by simp [hp1]
  linarith [Complex.normSq_nonneg (cmean p (fun t=>a t x))]

omit [DecidableEq τ] in
theorem pointVariance_measurable (p : τ → ℝ) (a : τ → X → ℂ) (ham : ∀ t, Measurable (a t)) :
    Measurable (pointVariance p a) := by
  unfold pointVariance variance
  apply Finset.measurable_sum
  intro t _
  exact measurable_const.mul
      (Complex.continuous_normSq.measurable.comp ((ham t).sub (strong_meanM p a ham)))

omit [DecidableEq τ] in
theorem normalizedFamily_measurable (p : τ → ℝ) (a : τ → X → ℂ) (ε : ℝ)
    (ham : ∀ t, Measurable (a t)) (t : τ) :
    Measurable (normalizedFamily p a ε t) := by
  exact ((ham t).sub (strong_meanM p a ham)).div (Complex.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp
        ((pointVariance_measurable p a ham).add measurable_const)))

omit [MeasurableSpace X] [DecidableEq τ] in
theorem normalizedFamily_mean_zero (p : τ → ℝ) (a : τ → X → ℂ) (ε : ℝ) (hp1 : ∑ t, p t = 1) :
    vecMean p (normalizedFamily p a ε)=fun _=>0 := by
  funext x
  change (∑ t,(p t:ℂ)*((a t x-vecMean p a x)/(Real.sqrt (pointVariance p a x+ε):ℂ)))=0
  simp_rw [←mul_div_assoc]
  rw [←Finset.sum_div]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul]
  have hpc : ∑ t,(p t:ℂ)=1:=by exact_mod_cast hp1
  rw [hpc,one_mul]
  change (cmean p (fun t=>a t x)-vecMean p a x)/_=0
  simp [vecMean]

omit [MeasurableSpace X] [DecidableEq τ] in
theorem normalizedFamily_bound (p : τ → ℝ) (a : τ → X → ℂ) (ε : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (ha : ∀ t x, ‖a t x‖ ≤ 1) (he : 0 < ε) (t : τ)
    (x : X) :
    ‖normalizedFamily p a ε t x‖≤2/Real.sqrt ε := by
  have hden : 0<Real.sqrt (pointVariance p a x+ε):=Real.sqrt_pos.2
      (by linarith [pointVariance_nonneg p a hp x])
  have hn : ‖a t x-vecMean p a x‖≤2 :=
      (norm_sub_le _ _).trans (by linarith [ha t x,vecMean_bound p a hp hp1 ha x])
  unfold normalizedFamily
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hden.le]
  exact (div_le_div_of_nonneg_right hn hden.le).trans
    (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 he)
      (Real.sqrt_le_sqrt (by linarith [pointVariance_nonneg p a hp x])))

omit [DecidableEq τ] in
theorem logPotential_integrable (p : τ → ℝ) (a : τ → X → ℂ) (ε : ℝ) (he : 0 < ε)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (ham : ∀ t, Measurable (a t))
    (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    Integrable (fun x=>Real.log ((1+ε)/(pointVariance p a x+ε))) μ := by
  apply (integrable_const (Real.log ((1+ε)/ε))).mono'
  · exact (Real.measurable_log.comp
        (measurable_const.div
            ((pointVariance_measurable p a ham).add measurable_const))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    have hv0:=pointVariance_nonneg p a hp x
    have hv1:=pointVariance_le_one p a hp hp1 ha x
    have hv : 0<pointVariance p a x+ε:=by linarith
    have hratio : 1≤(1+ε)/(pointVariance p a x+ε):=(le_div_iff₀ hv).2 (by linarith)
    rw [Real.norm_of_nonneg (Real.log_nonneg hratio)]
    exact Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left (by positivity) he (by linarith))

omit [DecidableEq τ] in
theorem logPotential_range (p : τ → ℝ) (a : τ → X → ℂ) (M ε : ℝ) (he : 0 < ε)
    (hμ : μ.real Set.univ ≤ M) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    0≤logPotential μ p a ε ∧ logPotential μ p a ε≤M*Real.log ((1+ε)/ε) := by
  have hL0 : 0≤Real.log ((1+ε)/ε):=Real.log_nonneg ((le_div_iff₀ he).2 (by linarith))
  have hpoint (x : X) : 0≤Real.log ((1+ε)/(pointVariance p a x+ε)) ∧
      Real.log ((1+ε)/(pointVariance p a x+ε))≤Real.log ((1+ε)/ε):=by
    have hv0:=pointVariance_nonneg p a hp x
    have hv1:=pointVariance_le_one p a hp hp1 ha x
    have hv : 0<pointVariance p a x+ε:=by linarith
    have hr : 1≤(1+ε)/(pointVariance p a x+ε):=(le_div_iff₀ hv).2 (by linarith)
    exact ⟨Real.log_nonneg hr,Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by positivity) he (by linarith))⟩
  refine ⟨integral_nonneg (fun x=>(hpoint x).1),?_⟩
  unfold logPotential
  calc
    _ ≤ ∫ _ : X,Real.log ((1+ε)/ε) ∂μ :=
      integral_mono (logPotential_integrable μ p a ε he hp hp1 ham ha) (integrable_const _)
        (fun x=>(hpoint x).2)
    _ = μ.real Set.univ*Real.log ((1+ε)/ε) := by simp [integral_const,smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hμ hL0

omit [MeasurableSpace X] [DecidableEq τ] in
theorem normalizedFamily_child_mean (p q : τ → ℝ) (a : τ → X → ℂ) (ε : ℝ)
    (hq1 : ∑ t, q t = 1) (x : X) :
    vecMean q (normalizedFamily p a ε) x=
      (vecMean q a x-vecMean p a x)/(Real.sqrt (pointVariance p a x+ε):ℂ) := by
  change (∑ t,(q t:ℂ)*((a t x-vecMean p a x)/(Real.sqrt (pointVariance p a x+ε):ℂ)))=_
  simp_rw [←mul_div_assoc]
  rw [←Finset.sum_div]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul]
  have hqc : ∑ t,(q t:ℂ)=1:=by exact_mod_cast hq1
  rw [hqc,one_mul]
  rfl

omit [MeasurableSpace X] [DecidableEq τ] in
theorem vecMean_scale_real (p : τ → ℝ) (a : τ → X → ℂ) (k : ℝ) (x : X) :
    vecMean p (fun t x=>(k:ℂ)*a t x) x=(k:ℂ)*vecMean p a x := by
  unfold vecMean cmean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

omit [DecidableEq τ] [IsFiniteMeasure μ] in
theorem strongWeak_scale_iff (p : τ → ℝ) (a : τ → X → ℂ) (M V k : ℝ) (hk : 0 < k) :
    strongWeak μ p (fun t x=>(k:ℂ)*a t x) M (k^2*V) ↔ strongWeak μ p a M V := by
  have he (h : X→ℂ) (t : τ) :
      mlin μ h (fun x=>(k:ℂ)*a t x-vecMean p (fun s x=>(k:ℂ)*a s x) x)=
        (k:ℂ)*mlin μ h (fun x=>a t x-vecMean p a x) := by
    unfold mlin
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change h x*((k:ℂ)*a t x-vecMean p (fun s x=>(k:ℂ)*a s x) x)=(k:ℂ)*(h x*(a t x-vecMean p a x))
    rw [vecMean_scale_real p a k x]
    ring
  unfold strongWeak
  simp_rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le,mul_pow]
  have hsum (h : X→ℂ) : (∑ t,p t*(k^2*‖mlin μ h (fun x=>a t x-vecMean p a x)‖^2))=
      k^2*(∑ t,p t*‖mlin μ h (fun x=>a t x-vecMean p a x)‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  constructor <;> intro H h hm hb hE
  · have hh := H h hm hb hE
    rw [hsum] at hh
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hk)).mp hh
  · rw [hsum]
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hk)).mpr (H h hm hb hE)

omit [MeasurableSpace X] in
theorem pointVariance_partition (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty) (bin : τ → β)
    (x : X) :
    pointVariance (uniformOn S) a x =
      (∑ j : ↥(S.image bin),childProb S bin j*pointVariance (uniformOn (child S bin j.val)) a x) +
      ∑ j : ↥(S.image bin),childProb S bin j*
        ‖vecMean (uniformOn (child S bin j.val)) a x-vecMean (uniformOn S) a x‖^2 := by
  rw [pointVariance,←child_joint_variance S hS bin (fun t=>a t x)]
  rw [variance_mixture_identity _ _ (fun (_ : ↥(S.image bin)) t=>a t x) (childProb_sum S hS bin)
    (fun j=>uniformOn_sum _ (child_nonempty S bin j))]
  have he : cmean (childProb S bin) (fun j=>cmean (uniformOn (child S bin j.val)) (fun t=>a t x))=
      vecMean (uniformOn S) a x := by
    rw [←joint_mean]
    exact child_joint_mean S hS bin (fun t=>a t x)
  unfold pointVariance
  congr 1
  unfold variance
  rw [he]
  simp_rw [Complex.normSq_eq_norm_sq]
  rfl

theorem log_tangent_decrease (u v ε : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 < ε) :
    (v-u)/(v+ε)≤Real.log ((1+ε)/(u+ε))-Real.log ((1+ε)/(v+ε)) := by
  have hu0 : 0<u+ε:=by linarith
  have hv0 : 0<v+ε:=by linarith
  have h1 : 0<1+ε:=by linarith
  have H:=Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
  rw [Real.log_div hu0.ne' hv0.ne'] at H
  rw [Real.log_div h1.ne' hu0.ne',Real.log_div h1.ne' hv0.ne']
  have heq : (v-u)/(v+ε)=1-(u+ε)/(v+ε):=by field_simp; ring
  rw [heq]
  linarith

omit [MeasurableSpace X] in
theorem normalized_child_energy_point (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (bin : τ → β) (ε : ℝ) (he : 0 < ε) (x : X) :
    (∑ j : ↥(S.image bin),childProb S bin j*
      Complex.normSq (vecMean (uniformOn (child S bin j.val)) (normalizedFamily (uniformOn S) a ε)
          x)) =
      (pointVariance (uniformOn S) a x -
       ∑ j : ↥(S.image bin),childProb S bin j*pointVariance (uniformOn (child S bin j.val)) a x) /
        (pointVariance (uniformOn S) a x+ε) := by
  let p := uniformOn S
  let Q := childProb S bin
  let P := fun j : ↥(S.image bin)=>uniformOn (child S bin j.val)
  have hden : 0<pointVariance p a x+ε:=by linarith [pointVariance_nonneg p a (uniformOn_nonneg S) x]
  have hsqrt := Real.sqrt_pos.2 hden
  change (∑ j,Q j*Complex.normSq (vecMean (P j) (normalizedFamily p a ε) x))=_
  have hchild (j : ↥(S.image bin)) :
      Complex.normSq (vecMean (P j) (normalizedFamily p a ε) x)=
       ‖vecMean (P j) a x-vecMean p a x‖^2/(pointVariance p a x+ε) := by
    rw [normalizedFamily_child_mean p (P j) a ε
        (uniformOn_sum _ (child_nonempty S bin j)),Complex.normSq_eq_norm_sq,
      norm_div,Complex.norm_real,Real.norm_of_nonneg hsqrt.le,div_pow,Real.sq_sqrt hden.le]
  simp_rw [hchild,←mul_div_assoc]
  rw [←Finset.sum_div]
  congr 1
  have H := pointVariance_partition a S hS bin x
  change (∑ j : ↥(S.image bin), childProb S bin j * ‖vecMean (uniformOn (child S bin j.val)) a x
      - vecMean (uniformOn S) a x‖ ^ 2) =
    pointVariance (uniformOn S) a x - ∑ j : ↥(S.image bin),
        childProb S bin j * pointVariance (uniformOn (child S bin j.val)) a x
  linarith

omit [MeasurableSpace X] in
theorem log_child_point_charge (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (bin : τ → β) (ε : ℝ) (he : 0 < ε) (x : X) :
    (∑ j : ↥(S.image bin),childProb S bin j*
      Complex.normSq (vecMean (uniformOn (child S bin j.val)) (normalizedFamily (uniformOn S) a ε)
          x)) ≤
      (∑ j : ↥(S.image bin),childProb S bin j*Real.log
          ((1+ε)/(pointVariance (uniformOn (child S bin j.val)) a x+ε))) -
      Real.log ((1+ε)/(pointVariance (uniformOn S) a x+ε)) := by
  rw [normalized_child_energy_point a S hS bin ε he x]
  let p := uniformOn S
  let Q := childProb S bin
  let P := fun j : ↥(S.image bin)=>uniformOn (child S bin j.val)
  let V:=pointVariance p a x
  have hQ1 := childProb_sum S hS bin
  have hV := pointVariance_nonneg p a (uniformOn_nonneg S) x
  have HE : (V-∑ j,Q j*pointVariance (P j) a x)/(V+ε)=
      ∑ j,Q j*((V-pointVariance (P j) a x)/(V+ε)) := by
    simp_rw [←mul_div_assoc,mul_sub]
    rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.sum_mul,hQ1,one_mul]
  change (V-∑ j,Q j*pointVariance (P j) a x)/(V+ε)≤_
  rw [HE]
  calc
    _ ≤ ∑ j,Q j*(Real.log ((1+ε)/(pointVariance (P j) a x+ε))-Real.log ((1+ε)/(V+ε))) :=
      Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
        (log_tangent_decrease _ V ε (pointVariance_nonneg _ a (uniformOn_nonneg _) x) hV he)
        (childProb_nonneg S bin j))
    _ = _ := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,←Finset.sum_mul,hQ1,one_mul]

omit [DecidableEq τ] in
theorem normalized_mean_energy_integrable (p q : τ → ℝ) (a : τ → X → ℂ) (ε : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ t, 0 ≤ q t) (hq1 : ∑ t, q t = 1)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1) (he : 0 < ε) :
    Integrable (fun x=>Complex.normSq (vecMean q (normalizedFamily p a ε) x)) μ := by
  have hden : 0<Real.sqrt ε:=Real.sqrt_pos.2 he
  have hb (x : X) : ‖vecMean q (normalizedFamily p a ε) x‖≤2/Real.sqrt ε := by
    rw [normalizedFamily_child_mean p q a ε hq1]
    have hn : ‖vecMean q a x-vecMean p a x‖≤2 := (norm_sub_le (vecMean q a x) (vecMean p a x)).trans
      (by linarith [vecMean_bound q a hq hq1 ha x,vecMean_bound p a hp hp1 ha x])
    have hVp : 0<pointVariance p a x+ε:=by linarith [pointVariance_nonneg p a hp x]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) hden
          (Real.sqrt_le_sqrt (by linarith [pointVariance_nonneg p a hp x])))
  apply (integrable_const ((2/Real.sqrt ε)^2)).mono'
  · exact (Complex.continuous_normSq.measurable.comp
        (strong_meanM q _ (normalizedFamily_measurable p a ε ham))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hb x)

theorem log_potential_partition_charge (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (bin : τ → β) (ε : ℝ) (he : 0 < ε) (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    (∑ j : ↥(S.image bin),childProb S bin j*
      menergy μ (vecMean (uniformOn (child S bin j.val)) (normalizedFamily (uniformOn S) a ε))) ≤
      (∑ j : ↥(S.image bin),childProb S bin j*logPotential μ (uniformOn (child S bin j.val)) a ε) -
      logPotential μ (uniformOn S) a ε := by
  let p:=uniformOn S
  let Q:=childProb S bin
  let P:=fun j : ↥(S.image bin)=>uniformOn (child S bin j.val)
  have hI (j : ↥(S.image bin)) := normalized_mean_energy_integrable μ p (P j) a ε
    (uniformOn_nonneg _) (uniformOn_sum _ hS) (uniformOn_nonneg _)
    (uniformOn_sum _ (child_nonempty S bin j)) ham ha he
  have hJ (j : ↥(S.image bin)) := logPotential_integrable μ (P j) a ε he (uniformOn_nonneg _)
    (uniformOn_sum _ (child_nonempty S bin j)) ham ha
  have hK := logPotential_integrable μ p a ε he (uniformOn_nonneg S) (uniformOn_sum S hS) ham ha
  change (∑ j,Q j*menergy μ (vecMean (P j) (normalizedFamily p a ε)))≤
    (∑ j,Q j*logPotential μ (P j) a ε)-logPotential μ p a ε
  unfold menergy logPotential
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum _ (fun j _=>(hI j).const_mul _),←integral_finsetSum _
      (fun j _=>(hJ j).const_mul _),
    ←integral_sub (integrable_finsetSum _ (fun j _=>(hJ j).const_mul _)) hK]
  exact integral_mono (integrable_finsetSum _ (fun j _=>(hI j).const_mul _))
    ((integrable_finsetSum _ (fun j _=>(hJ j).const_mul _)).sub hK)
    (fun x=>log_child_point_charge a S hS bin ε he x)

omit [DecidableEq τ] [IsFiniteMeasure μ] in
theorem scaled_mean_energy (p : τ → ℝ) (a : τ → X → ℂ) (k : ℝ) :
    menergy μ (vecMean p (fun t x=>(k:ℂ)*a t x))=k^2*menergy μ (vecMean p a) := by
  unfold menergy
  rw [←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change Complex.normSq (vecMean p (fun t x=>(k:ℂ)*a t x) x)=k^2*Complex.normSq (vecMean p a x)
  rw [vecMean_scale_real p a k x,Complex.normSq_mul]
  simp [Complex.normSq_ofReal,pow_two]

theorem standardized_split_all (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (M lam ε : ℝ) (hM : 0 < M) (hlam : 0 < lam) (he : 0 < ε)
    (hμM : μ.real Set.univ ≤ M) (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hbad : ¬standardized μ (uniformOn S) a M lam ε) :
    ∃ A : Finset τ,
      let bin : τ→Bool := fun t=>decide (t∈A)
      let Q:=childProb S bin
      let E:=fun j : ↥(S.image bin)=>logPotential μ (uniformOn (child S bin j.val)) a ε
      S.image bin=Finset.univ ∧
      (∑ j,Q j*(-Real.log (Q j)))≤(16*M/lam)*
        ((∑ j,Q j*E j)-logPotential μ (uniformOn S) a ε) := by
  classical
  let p:=uniformOn S
  let n:=normalizedFamily p a ε
  let k:=Real.sqrt ε/2
  let b:=fun t x=>(k:ℂ)*n t x
  let α:=Real.sqrt (k^2*lam)
  have hk : 0<k:=div_pos (Real.sqrt_pos.2 he) (by norm_num)
  have hα : 0<α:=Real.sqrt_pos.2 (by positivity)
  have hα2 : α^2=k^2*lam:=Real.sq_sqrt (by positivity)
  have hbM (t : τ):Measurable (b t):=measurable_const.mul (normalizedFamily_measurable p a ε ham t)
  have hb (t : τ) (x : X):‖b t x‖≤1:=by
    unfold b
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le]
    have H:=mul_le_mul_of_nonneg_left (normalizedFamily_bound p a ε (uniformOn_nonneg S)
      (uniformOn_sum S hS) ha he t x) hk.le
    exact H.trans_eq (by dsimp [k]; field_simp)
  have hbad' : ¬strongWeak μ p b M (α^2):=by
    rw [hα2,strongWeak_scale_iff μ p n M lam k hk]
    exact hbad
  obtain ⟨A,hAF,hprice⟩:=actual_strong_entropy_split_all μ b S hS M α hM hα hμM hbM hb hbad'
  let bin : τ→Bool:=fun t=>decide (t∈A)
  let Q:=childProb S bin
  let P:=fun j : ↥(S.image bin)=>uniformOn (child S bin j.val)
  have hparent : menergy μ (vecMean p n)=0:=by
    rw [normalizedFamily_mean_zero p a ε (uniformOn_sum S hS)]
    simp [menergy]
  have hprice' : (∑ j,Q j*(-Real.log (Q j)))≤
      (16*M/(k^2*lam))*((∑ j,Q j*(k^2*menergy μ (vecMean (P j) n)))-k^2*menergy μ (vecMean p n)) :=
          by
    change (∑ j,Q j*(-Real.log (Q j)))≤(16*M/α^2)*((∑ j,Q j*menergy μ (vecMean (P j) b))-menergy μ
        (vecMean p b)) at hprice
    rw [hα2] at hprice
    simpa only [b,scaled_mean_energy] using hprice
  rw [hparent,mul_zero,sub_zero] at hprice'
  have heq : (∑ j,Q j*(k^2*menergy μ (vecMean (P j) n)))=
      k^2*(∑ j,Q j*menergy μ (vecMean (P j) n)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq,show 16*M/(k^2*lam)*(k^2*(∑ j,Q j*menergy μ (vecMean (P j) n)))=
      (16*M/lam)*(∑ j,Q j*menergy μ (vecMean (P j) n)) by field_simp] at hprice'
  exact ⟨A,hAF,hprice'.trans (mul_le_mul_of_nonneg_left
    (log_potential_partition_charge μ a S hS bin ε he ham ha) (by positivity))⟩

theorem standardized_entropy_selection (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (M lam ε : ℝ) (hM : 0 < M) (hlam : 0 < lam) (he : 0 < ε)
    (hμM : μ.real Set.univ ≤ M) (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    ∃ T : Finset τ,T.Nonempty ∧ T⊆S ∧ standardized μ (uniformOn T) a M lam ε ∧
      Real.exp (-(16*M^2/lam)*Real.log ((1+ε)/ε))≤(T.card:ℝ)/(S.card:ℝ) := by
  classical
  let E:=fun T : Finset τ=>if T.Nonempty then logPotential μ (uniformOn T) a ε else 0
  let good:=fun T : Finset τ=>standardized μ (uniformOn T) a M lam ε
  let C:=16*M/lam
  let B:=M*Real.log ((1+ε)/ε)
  have hC : 0≤C:=by dsimp [C];positivity
  have hB : 0≤B:=mul_nonneg hM.le (Real.log_nonneg ((le_div_iff₀ he).2 (by linarith)))
  have hE (T : Finset τ):0≤E T ∧ E T≤B:=by
    by_cases hT:T.Nonempty
    · simpa only [E,ite_eq_left hT] using logPotential_range μ (uniformOn T) a M ε he hμM
        (uniformOn_nonneg _) (uniformOn_sum _ hT) ham ha
    · simp [E,hT,hB]
  have step (T : Finset τ) (hT : T.Nonempty) (hbad : ¬good T) :
      ∃ U : Finset τ,U.Nonempty ∧ U⊂T ∧
        Real.log ((T.card:ℝ)/(U.card:ℝ))≤C*(E U-E T) := by
    obtain ⟨A,hAF,hprice⟩:=standardized_split_all μ a T hT M lam ε hM hlam he hμM ham ha hbad
    let bin : τ→Bool:=fun i=>decide (i∈A)
    let Q:=childProb T bin
    let U:=fun j : ↥(T.image bin)=>child T bin j.val
    have hU (j : ↥(T.image bin)):(U j).Nonempty:=child_nonempty T bin j
    have hQ:=childProb_nonneg T bin
    have hQ1 : ∑ j,Q j=1:=childProb_sum T hT bin
    have hprice' : (∑ j,Q j*(-Real.log (Q j)))≤∑ j,Q j*(C*(E (U j)-E T)):=by
      have hev (j : ↥(T.image bin)) : E (U j)=logPotential μ (uniformOn (U j)) a ε:=ite_eq_left
          (hU j)
      have heT : E T=logPotential μ (uniformOn T) a ε:=ite_eq_left hT
      have heq : (∑ j,Q j*(C*(E (U j)-E T)))=
          C*((∑ j,Q j*E (U j))-E T):=by
        calc
          _=∑ j,C*(Q j*(E (U j)-E T)):=by apply Finset.sum_congr rfl;intro j _;ring
          _=_:=by
              rw [←Finset.mul_sum]
              congr
                1;simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hQ1,one_mul]
      rw [heq,heT]; simp_rw [hev]
      exact hprice
    obtain ⟨j,hj,hjprice⟩:=exists_priced_child Q (fun j=>E (U j)) (E T) C hQ hQ1 hprice'
    have hsub : U j⊆T:=Finset.filter_subset _ _
    have hss : U j⊂T:=by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
      intro H
      let b : Bool:=!j.val
      have hb : b∈T.image bin:=by rw [hAF];exact Finset.mem_univ _
      obtain ⟨t,ht,hbt⟩:=Finset.mem_image.mp hb
      have htU : t∈U j:=by rw [H];exact ht
      have hbt' : bin t=j.val:=(Finset.mem_filter.mp htU).2
      rw [hbt'] at hbt
      dsimp [b] at hbt
      cases hval : j.val <;>
          simp only [hval,Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false] at hbt
    have hlog : Real.log ((T.card:ℝ)/((U j).card:ℝ))=-Real.log (Q j):=by
      change Real.log ((T.card:ℝ)/((U j).card:ℝ))=-Real.log (((U j).card:ℝ)/(T.card:ℝ))
      rw [show (T.card:ℝ)/((U j).card:ℝ)=(((U j).card:ℝ)/(T.card:ℝ))⁻¹ by field_simp,Real.log_inv]
    exact ⟨U j,hU j,hss,by rw [hlog];exact hjprice⟩
  obtain ⟨T,hT,hsub,hgood,hfrac⟩:=entropy_descent_fraction good E C B hC hE step S hS
  have heq : -C*B=-(16*M^2/lam)*Real.log ((1+ε)/ε):=by dsimp [C,B];ring
  rw [heq] at hfrac
  exact ⟨T,hT,hsub,hgood,hfrac⟩

theorem standardized_full_refinement (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (M lam ε : ℝ) (hM : 0 < M) (hlam : 0 < lam) (he : 0 < ε)
    (hμ : μ.real Set.univ ≤ M) (ham : ∀ i, Measurable (a i)) (ha : ∀ i x, ‖a i x‖ ≤ 1) :
    ∃ L : List (Finset τ),
      (∀ U∈L,U.Nonempty ∧ U⊆S ∧ standardized μ (uniformOn U) a M lam ε) ∧
      coverLinear S L ∧ spent S L≤(16*M/lam)*
        (leafValue (fun U=>logPotential μ (uniformOn U) a ε) L-
          (S.card:ℝ)*logPotential μ (uniformOn S) a ε) := by
  classical
  let good := fun U : Finset τ=>standardized μ (uniformOn U) a M lam ε
  let E := fun U : Finset τ=>logPotential μ (uniformOn U) a ε
  let C := 16*M/lam
  have step (F : Finset τ) (hF : F.Nonempty) (hbad : ¬good F) :
      ∃ V W : Finset τ,V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧ V∪W=F ∧
        (V.card:ℝ)*Real.log ((F.card:ℝ)/(V.card:ℝ))+
        (W.card:ℝ)*Real.log ((F.card:ℝ)/(W.card:ℝ)) ≤
        C*((V.card:ℝ)*E V+(W.card:ℝ)*E W-(F.card:ℝ)*E F) := by
    obtain ⟨A,hfull,hprice⟩ := standardized_split_all μ a F hF M lam ε hM hlam he hμ ham ha hbad
    let bin : τ→Bool := fun i=>decide (i∈A)
    let bt : ↥(F.image bin) := ⟨true,by rw [hfull]; simp⟩
    let bf : ↥(F.image bin) := ⟨false,by rw [hfull]; simp⟩
    let V := child F bin true
    let W := child F bin false
    have hV : V.Nonempty := child_nonempty F bin bt
    have hW : W.Nonempty := child_nonempty F bin bf
    have hD : Disjoint V W := by
      rw [Finset.disjoint_left]
      intro t htV htW
      have h1 : bin t=true := (Finset.mem_filter.mp htV).2
      have h2 : bin t=false := (Finset.mem_filter.mp htW).2
      rw [h1] at h2
      contradiction
    have hU : V∪W=F := by
      ext t
      change t∈(F.filter (fun i=>bin i=true))∪(F.filter (fun i=>bin i=false)) ↔ t∈F
      simp only [Finset.mem_union,Finset.mem_filter]
      constructor
      · rintro (⟨ht,_⟩|⟨ht,_⟩) <;> exact ht
      · intro ht
        cases h : bin t
        · exact Or.inr ⟨ht,rfl⟩
        · exact Or.inl ⟨ht,rfl⟩
    have hF0 : 0<(F.card:ℝ) := by exact_mod_cast hF.card_pos
    have hV0 : 0<(V.card:ℝ) := by exact_mod_cast hV.card_pos
    have hW0 : 0<(W.card:ℝ) := by exact_mod_cast hW.card_pos
    let Q := childProb F bin
    change (∑ j,Q j*(-Real.log (Q j)))≤C*((∑ j,Q j*E (child F bin j.val))-E F) at hprice
    rw [image_bool_sum F A hfull _ bt bf rfl rfl,image_bool_sum F A hfull _ bt bf rfl rfl] at hprice
    change ((V.card:ℝ)/(F.card:ℝ))*(-Real.log ((V.card:ℝ)/(F.card:ℝ)))+
       ((W.card:ℝ)/(F.card:ℝ))*(-Real.log ((W.card:ℝ)/(F.card:ℝ)))≤
       C*((((V.card:ℝ)/(F.card:ℝ))*E V+((W.card:ℝ)/(F.card:ℝ))*E W)-E F) at hprice
    have hh := mul_le_mul_of_nonneg_right hprice hF0.le
    have hv : -Real.log ((V.card:ℝ)/(F.card:ℝ))=Real.log ((F.card:ℝ)/(V.card:ℝ)) := by
      rw [Real.log_div hV0.ne' hF0.ne',Real.log_div hF0.ne' hV0.ne']; ring
    have hw : -Real.log ((W.card:ℝ)/(F.card:ℝ))=Real.log ((F.card:ℝ)/(W.card:ℝ)) := by
      rw [Real.log_div hW0.ne' hF0.ne',Real.log_div hF0.ne' hW0.ne']; ring
    rw [hv,hw] at hh
    have hleft : (((V.card:ℝ)/(F.card:ℝ))*Real.log ((F.card:ℝ)/(V.card:ℝ))+
       ((W.card:ℝ)/(F.card:ℝ))*Real.log ((F.card:ℝ)/(W.card:ℝ)))*(F.card:ℝ)=
       (V.card:ℝ)*Real.log ((F.card:ℝ)/(V.card:ℝ))+
       (W.card:ℝ)*Real.log ((F.card:ℝ)/(W.card:ℝ)) := by
      field_simp
    have hright : C*((((V.card:ℝ)/(F.card:ℝ))*E V+((W.card:ℝ)/(F.card:ℝ))*E W)-E F)*(F.card:ℝ)=
       C*((V.card:ℝ)*E V+(W.card:ℝ)*E W-(F.card:ℝ)*E F) := by
      field_simp
    rw [hleft,hright] at hh
    exact ⟨V,W,hV,hW,hD,hU,hh⟩
  exact full_binary_refinement good E C step S hS

theorem standardized_macro_refinement [Finite β] (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (bin : τ → β) (K M lam ε : ℝ) (hK : 0 < K) (hcount : ((S.image bin).card : ℝ) ≤ K)
    (hM : 0 < M) (hlam : 0 < lam) (he : 0 < ε) (hμ : μ.real Set.univ ≤ M)
    (ham : ∀ i, Measurable (a i)) (ha : ∀ i x, ‖a i x‖ ≤ 1) :
    ∃ L : List (Finset τ),
      (∀ U∈L,U.Nonempty ∧ U⊆S ∧ standardized μ (uniformOn U) a M lam ε ∧
        ∃ b∈S.image bin,U⊆child S bin b) ∧
      coverLinear S L ∧
      spent S L≤(S.card:ℝ)*Real.log K+(16*M/lam)*
       (leafValue (fun U=>logPotential μ (uniformOn U) a ε) L-
        leafValue (fun U=>logPotential μ (uniformOn U) a ε)
            ((S.image bin).toList.map fun b=>child S bin b)) := by
  cases nonempty_fintype β
  classical
  let B := (S.image bin).toList.map (fun b=>child S bin b)
  let E := fun U : Finset τ=>logPotential μ (uniformOn U) a ε
  let good := fun U=>standardized μ (uniformOn U) a M lam ε
  have hb := label_bins S bin
  change (∀ V∈B,V.Nonempty ∧ V⊆S ∧ ∃ b∈S.image bin,V=child S bin b) ∧ coverLinear S B ∧
      B.length=(S.image bin).card at hb
  obtain ⟨hB,hcover,hBcount⟩ := hb
  obtain ⟨L,hL,hLc,hLp⟩ := coverLinear_refined S B (16*M/lam) good E hS
    (fun V hV=>⟨(hB V hV).1,(hB V hV).2.1⟩)
    (fun V hV=>standardized_full_refinement μ a V hV M lam ε hM hlam he hμ ham ha)
  have cap := spent_bound_by_count S B K hS hK (by rw [hBcount]; exact hcount)
    (fun V hV=>(hB V hV).1) hcover
  refine ⟨L,?_,?_,?_⟩
  · intro U hU
    obtain ⟨hn,hs,hg,V,hVB,hUV⟩ := hL U hU
    obtain ⟨b,hb,he⟩ := (hB V hVB).2.2
    exact ⟨hn,hs,hg,b,hb,he ▸ hUV⟩
  · intro f
    rw [hLc f,hcover f]
  · change spent S L≤(S.card:ℝ)*Real.log K+(16*M/lam)*(leafValue E L-leafValue E B)
    exact hLp.trans (by linarith)

end FourierStandardizedSelector


end
end FourierBank
