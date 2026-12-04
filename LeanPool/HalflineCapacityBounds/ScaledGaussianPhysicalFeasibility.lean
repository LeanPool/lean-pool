/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.GaussianGraphMembership
public import LeanPool.HalflineCapacityBounds.DirichletGraphFourierPosition

/-! Scaled Gaussian Physical Feasibility for the accepted finite-energy statements. -/

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace CXS6105f.DirichletCore
open HalflineGround

/-- Dilation of the actual a=1 compact core approximants, with source normalization. -/
def scaledCutoffOrbital (a : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  Real.sqrt (Real.sqrt a) • cutoffOrbital n (Real.sqrt a*x)

lemma scaledCutoffOrbital_hasDerivAt (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (scaledCutoffOrbital a n)
      ((Real.sqrt (Real.sqrt a)*Real.sqrt a) • deriv (cutoffOrbital n) (Real.sqrt a*x)) x := by
  have hi : HasDerivAt (fun y : ℝ => Real.sqrt a*y) (Real.sqrt a) x := by
    convert (hasDerivAt_id x).const_mul (Real.sqrt a) using 1 <;> simp
  have h := ((cutoffOrbital_differentiable n (Real.sqrt a*x)).hasDerivAt.scomp x hi).const_smul
    (Real.sqrt (Real.sqrt a))
  convert h using 1
  · rfl
  · simp [mul_comm, mul_left_comm,mul_assoc]

lemma scaledCutoffOrbital_differentiable (a : ℝ) (n : ℕ) :
    Differentiable ℝ (scaledCutoffOrbital a n) :=
  fun x => (scaledCutoffOrbital_hasDerivAt a n x).differentiableAt

lemma scaledCutoffOrbital_deriv_continuous (a : ℝ) (n : ℕ) :
    Continuous (deriv (scaledCutoffOrbital a n)) := by
  rw [show deriv (scaledCutoffOrbital a n) = _ from
    funext (fun x => (scaledCutoffOrbital_hasDerivAt a n x).deriv)]
  have h := cutoffOrbital_deriv_continuous n
  fun_prop

lemma scaledCutoffOrbital_zero_outside {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ)
    (hx : x ∉ Ioo ((1 / cutoffScale n) / Real.sqrt a) ((2 * cutoffScale n) / Real.sqrt a)) :
    scaledCutoffOrbital a n x = 0 := by
  have hs := Real.sqrt_pos.mpr ha
  have hy : Real.sqrt a*x ∉ Ioo (1/cutoffScale n) (2*cutoffScale n) := by
    intro hy
    apply hx
    exact ⟨(div_lt_iff₀ hs).mpr (by simpa [mul_comm] using hy.1),
      (lt_div_iff₀ hs).mpr (by simpa [mul_comm] using hy.2)⟩
  simp [scaledCutoffOrbital,cutoffOrbital_zero_outside n _ hy]

lemma scaledCutoffOrbital_memLp {a : ℝ} (ha : 0 < a) (n : ℕ) :
    MemLp (scaledCutoffOrbital a n) 2 halfline ∧
    MemLp (fun x => x • scaledCutoffOrbital a n x) 2 halfline ∧
    MemLp (deriv (scaledCutoffOrbital a n)) 2 halfline := by
  apply smooth_core_memLp ((1/cutoffScale n)/Real.sqrt a) ((2*cutoffScale n)/Real.sqrt a)
    (by positivity [cutoffScale_pos n]) ?_ _
    (scaledCutoffOrbital_differentiable a n)
    (scaledCutoffOrbital_deriv_continuous a n)
    (scaledCutoffOrbital_zero_outside ha n)
  apply (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr ha)).mpr
  apply (div_le_iff₀ (cutoffScale_pos n)).mpr
  nlinarith [cutoffScale_ge_one n]

/-- The orbital, momentum multiple, and derivative of a cutoff scaled Gaussian in L². -/
def scaledCutoffGraphPoint (a : ℝ) (ha : 0 < a) (n : ℕ) : GraphPoint :=
  ((scaledCutoffOrbital_memLp ha n).1.toLp (scaledCutoffOrbital a n),
   (scaledCutoffOrbital_memLp ha n).2.1.toLp (fun x => x • scaledCutoffOrbital a n x),
   (scaledCutoffOrbital_memLp ha n).2.2.toLp (deriv (scaledCutoffOrbital a n)))

lemma scaledCutoffGraphPoint_mem_core {a : ℝ} (ha : 0 < a) (n : ℕ) :
    scaledCutoffGraphPoint a ha n ∈ smoothCoreGraph := by
  refine ⟨(1/cutoffScale n)/Real.sqrt a,(2*cutoffScale n)/Real.sqrt a,
    by positivity [cutoffScale_pos n],?_,scaledCutoffOrbital a n,
    scaledCutoffOrbital_differentiable a n,scaledCutoffOrbital_deriv_continuous a n,
    scaledCutoffOrbital_zero_outside ha n,?_,?_,?_⟩
  · apply (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr ha)).mpr
    apply (div_le_iff₀ (cutoffScale_pos n)).mpr
    nlinarith [cutoffScale_ge_one n]
  · exact MemLp.coeFn_toLp (scaledCutoffOrbital_memLp ha n).1
  · exact MemLp.coeFn_toLp (scaledCutoffOrbital_memLp ha n).2.1
  · exact MemLp.coeFn_toLp (scaledCutoffOrbital_memLp ha n).2.2

lemma memLp_scaledGaussian_weighted {a : ℝ} (ha : 0 < a) :
    MemLp (fun x => x • psiComplex a x) 2 halfline := by
  convert (memLp_u_psiA ha).ofReal (K := ℂ) using 1
  ext x
  simp [psiComplex,Complex.real_smul]

/-- Literal source orbital, its coordinate multiple, and its classical derivative. -/
def gaussianGraphPointA (a : ℝ) (ha : 0 < a) : GraphPoint :=
  ((memLp_psiComplex ha).toLp (psiComplex a),
   (memLp_scaledGaussian_weighted ha).toLp (fun x => x • psiComplex a x),
   (memLp_deriv_psiComplex ha).toLp (deriv (psiComplex a)))

lemma toLp_norm_difference_squared {F f : ℝ → ℂ}
    (hF : MemLp F 2 halfline) (hf : MemLp f 2 halfline) :
    ‖hF.toLp F-hf.toLp f‖^2 = ∫ x, ‖F x-f x‖^2 ∂halfline := by
  rw [l2_norm_squared]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hF.toLp F) (hf.toLp f),
    MemLp.coeFn_toLp hF,MemLp.coeFn_toLp hf] with x hx hy hz
  rw [hx]
  change ‖(hF.toLp F) x-(hf.toLp f) x‖^2 = _
  rw [hy,hz]

/-- Concrete L2 dilation transfer, proved by the exact half-line Jacobian.
All four actual representatives have their square integrability supplied or derived
separately; no Sobolev/domain-converse assertion enters the argument. -/
lemma scaled_L2_tendsto {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hF : ∀ n, MemLp (F n) 2 halfline) (hf : MemLp f 2 halfline)
    {a : ℝ} (ha : 0 < a) (c : ℝ)
    (hFa : ∀ n, MemLp (fun x => c • F n (Real.sqrt a * x)) 2 halfline)
    (hfa : MemLp (fun x => c • f (Real.sqrt a * x)) 2 halfline)
    (ht : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f))) :
    Tendsto (fun n => (hFa n).toLp (fun x => c • F n (Real.sqrt a*x))) atTop
      (𝓝 (hfa.toLp (fun x => c • f (Real.sqrt a*x)))) := by
  have hn := (tendsto_iff_norm_sub_tendsto_zero.mp ht).pow 2
  simp only [zero_pow (by decide : 2 ≠ 0)] at hn
  have he : Tendsto (fun n =>
      ‖(hFa n).toLp (fun x => c • F n (Real.sqrt a*x))-
        hfa.toLp (fun x => c • f (Real.sqrt a*x))‖^2) atTop (𝓝 0) := by
    have h := hn.const_mul (c^2*(Real.sqrt a)⁻¹)
    simp only [mul_zero] at h
    convert h using 1
    ext n
    rw [toLp_norm_difference_squared, toLp_norm_difference_squared]
    simp_rw [← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    rw [integral_const_mul,integral_dilate (fun x => ‖F n x-f x‖^2) ha]
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp he
  convert hs using 1
  · ext n
    dsimp
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · simp

lemma scaledGaussian_state_identity (a : ℝ) :
    psiComplex a = (fun x => Real.sqrt (Real.sqrt a) • (psi (Real.sqrt a*x) : ℂ)) := by
  ext x
  simp [psiComplex,psiA,Complex.real_smul]

lemma scaledGaussian_derivative_identity (a : ℝ) :
    deriv (psiComplex a) = (fun x => (Real.sqrt (Real.sqrt a)*Real.sqrt a) •
      (dpsi (Real.sqrt a*x) : ℂ)) := by
  ext x
  rw [(hasDerivAt_psiComplex a x).deriv]
  simp [dpsiA,Complex.real_smul]

lemma scaledCutoff_derivative_identity (a : ℝ) (n : ℕ) :
    deriv (scaledCutoffOrbital a n) =
      (fun x => (Real.sqrt (Real.sqrt a)*Real.sqrt a) • deriv (cutoffOrbital n) (Real.sqrt a*x)) :=
  funext (fun x => (scaledCutoffOrbital_hasDerivAt a n x).deriv)

lemma scaledCutoff_weighted_identity {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (fun x => x • scaledCutoffOrbital a n x) =
      (fun x => (Real.sqrt (Real.sqrt a)/Real.sqrt a) •
        ((Real.sqrt a*x) • cutoffOrbital n (Real.sqrt a*x))) := by
  ext x
  simp only [scaledCutoffOrbital,smul_smul]
  congr 1
  field_simp [(Real.sqrt_pos.mpr ha).ne']

lemma scaledGaussian_weighted_identity {a : ℝ} (ha : 0 < a) :
    (fun x => x • psiComplex a x) =
      (fun x => (Real.sqrt (Real.sqrt a)/Real.sqrt a) •
        ((Real.sqrt a*x) • (psi (Real.sqrt a*x) : ℂ))) := by
  rw [scaledGaussian_state_identity]
  ext x
  simp only [smul_smul]
  congr 1
  field_simp [(Real.sqrt_pos.mpr ha).ne']

lemma scaledCutoffGraphPoint_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (scaledCutoffGraphPoint a ha) atTop (𝓝 (gaussianGraphPointA a ha)) := by
  have hstate := scaled_L2_tendsto
    (fun n => (cutoffOrbital_memLp n).1) (memLp_psi.ofReal (K := ℂ)) ha
    (Real.sqrt (Real.sqrt a))
    (fun n => (scaledCutoffOrbital_memLp ha n).1)
    (by
      convert memLp_psiComplex ha using 1
      ext x
      simp [psiComplex,psiA,Complex.real_smul])
    cutoff_state_L2_tendsto
  have hweight := scaled_L2_tendsto
    (fun n => (cutoffOrbital_memLp n).2.1) memLp_base_gaussian_weighted ha
    (Real.sqrt (Real.sqrt a)/Real.sqrt a)
    (fun n => by simpa only [← scaledCutoff_weighted_identity ha n] using
      (scaledCutoffOrbital_memLp ha n).2.1)
    (by simpa only [← scaledGaussian_weighted_identity ha] using memLp_scaledGaussian_weighted ha)
    cutoff_weighted_L2_tendsto
  have hderiv := scaled_L2_tendsto
    (fun n => (cutoffOrbital_memLp n).2.2) (memLp_dpsi.ofReal (K := ℂ)) ha
    (Real.sqrt (Real.sqrt a)*Real.sqrt a)
    (fun n => by simpa only [← scaledCutoff_derivative_identity a n] using
      (scaledCutoffOrbital_memLp ha n).2.2)
    (by
      convert memLp_deriv_psiComplex ha using 1
      ext x
      rw [(hasDerivAt_psiComplex a x).deriv]
      simp [dpsiA,Complex.real_smul])
    cutoff_derivative_L2_tendsto
  have hs : Tendsto (fun n => (scaledCutoffGraphPoint a ha n).1) atTop
      (𝓝 (gaussianGraphPointA a ha).1) := by
    convert hstate using 1
    · funext n
      exact MemLp.toLp_congr (scaledCutoffOrbital_memLp ha n).1 _
        (Eventually.of_forall (fun x => rfl))
    · exact congrArg (fun u : HL2 => 𝓝 u)
        (MemLp.toLp_congr (memLp_psiComplex ha) _ (Eventually.of_forall
          (fun x => congrFun (scaledGaussian_state_identity a) x)))
  have hw : Tendsto (fun n => (scaledCutoffGraphPoint a ha n).2.1) atTop
      (𝓝 (gaussianGraphPointA a ha).2.1) := by
    simpa only [scaledCutoffGraphPoint,gaussianGraphPointA,
      ← scaledCutoff_weighted_identity ha,← scaledGaussian_weighted_identity ha] using hweight
  have hd : Tendsto (fun n => (scaledCutoffGraphPoint a ha n).2.2) atTop
      (𝓝 (gaussianGraphPointA a ha).2.2) := by
    convert hderiv using 1
    · funext n
      exact MemLp.toLp_congr (scaledCutoffOrbital_memLp ha n).2.2 _ (Eventually.of_forall
        (fun x => (scaledCutoffOrbital_hasDerivAt a n x).deriv))
    · exact congrArg (fun u : HL2 => 𝓝 u)
        (MemLp.toLp_congr (memLp_deriv_psiComplex ha) _ (Eventually.of_forall
          (fun x => congrFun (scaledGaussian_derivative_identity a) x)))
  exact hs.prodMk_nhds (hw.prodMk_nhds hd)

/-- Every a>0 source odd Gaussian is in the unchanged actual Dirichlet graph,
by explicit positive-support C1 compact approximants in all three L2 components. -/
theorem gaussianA_mem_dirichletGraph {a : ℝ} (ha : 0 < a) :
    gaussianGraphPointA a ha ∈ dirichletGraph :=
  mem_closure_of_tendsto (scaledCutoffGraphPoint_tendsto ha)
    (Eventually.of_forall (scaledCutoffGraphPoint_mem_core ha))


lemma gaussianGraphPointA_representatives {a : ℝ} (ha : 0 < a) :
    (∀ᵐ x ∂halfline, (gaussianGraphPointA a ha).1 x = psiComplex a x) ∧
    (∀ᵐ x ∂halfline, (gaussianGraphPointA a ha).2.1 x = x • psiComplex a x) ∧
    (∀ᵐ x ∂halfline, (gaussianGraphPointA a ha).2.2 x = deriv (psiComplex a) x) :=
  ⟨MemLp.coeFn_toLp (memLp_psiComplex ha),
   MemLp.coeFn_toLp (memLp_scaledGaussian_weighted ha),
   MemLp.coeFn_toLp (memLp_deriv_psiComplex ha)⟩

lemma gaussianGraphPointA_normalized {a : ℝ} (ha : 0 < a) :
    (∫ u, ‖(gaussianGraphPointA a ha).1 u‖^2 ∂halfline) = 1 := by
  rw [integral_congr_ae ((gaussianGraphPointA_representatives ha).1.mono
    (fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx))]
  exact normalizedComplex ha

/-- Actual momentum and physical position resources of graph states. The latter
uses the genuine normalized inverse L2 Fourier transform of literal zero extension. -/
def graphPhysicalE (g : GraphPoint) : ℝ := ∫ u, u^2*‖g.1 u‖^2 ∂halfline
/-- The position second moment of the Fourier wavefunction of the graph orbital. -/
def graphPhysicalQ (g : GraphPoint) : ℝ := ∫ q : ℝ, q^2*‖physicalWavefunction g.1 q‖^2

lemma gaussianGraphPointA_physicalE {a : ℝ} (ha : 0 < a) :
    graphPhysicalE (gaussianGraphPointA a ha) = 3/(2*a) := by
  unfold graphPhysicalE
  rw [integral_congr_ae ((gaussianGraphPointA_representatives ha).1.mono
    (fun x hx => congrArg (fun z : ℂ => x^2*‖z‖^2) hx))]
  exact energyComplex ha

lemma gaussianGraphPointA_physicalQ {a : ℝ} (ha : 0 < a) :
    graphPhysicalQ (gaussianGraphPointA a ha) = 3*a/2 := by
  unfold graphPhysicalQ
  have hQ := (graph_inverseFourier_position (gaussianA_mem_dirichletGraph ha)).2
  change (∫ q : ℝ, q^2*‖physicalWavefunction (gaussianGraphPointA a ha).1 q‖^2) = _ at hQ
  rw [hQ]
  rw [integral_congr_ae ((gaussianGraphPointA_representatives ha).2.2.mono
    (fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx))]
  exact derivative_resourceComplex ha

/-- Every a>0 source Gaussian gives a genuine normalized physical inverse-Fourier
state, with integrable actual E and Q, E=3/(2a), Q=3a/2, and EQ=9/4.
All graph membership and physical multiplier properties are conclusions. -/
theorem scaledGaussian_physical_certificate {a : ℝ} (ha : 0 < a) :
    gaussianGraphPointA a ha ∈ dirichletGraph ∧
    (∫ u, ‖(gaussianGraphPointA a ha).1 u‖^2 ∂halfline) = 1 ∧
    MemLp (physicalWavefunction (gaussianGraphPointA a ha).1) 2 volume ∧
    (∫ q : ℝ, ‖physicalWavefunction (gaussianGraphPointA a ha).1 q‖^2) = 1 ∧
    Integrable (fun u => u^2*‖(gaussianGraphPointA a ha).1 u‖^2) halfline ∧
    Integrable (fun q : ℝ => q^2*‖physicalWavefunction (gaussianGraphPointA a ha).1 q‖^2) volume ∧
    graphPhysicalE (gaussianGraphPointA a ha) = 3/(2*a) ∧
    graphPhysicalQ (gaussianGraphPointA a ha) = 3*a/2 ∧
    graphPhysicalE (gaussianGraphPointA a ha)*graphPhysicalQ (gaussianGraphPointA a ha) = 9/4 := by
  have hg := gaussianA_mem_dirichletGraph ha
  have hn := gaussianGraphPointA_normalized ha
  obtain ⟨hphysical,hphysicalnorm,hEint,hQint,-⟩ := normalized_graph_physical_certificate hg hn
  refine ⟨hg,hn,hphysical,hphysicalnorm,hEint,hQint,
    gaussianGraphPointA_physicalE ha,gaussianGraphPointA_physicalQ ha,?_⟩
  rw [gaussianGraphPointA_physicalE ha,gaussianGraphPointA_physicalQ ha]
  field_simp
  ring

/-- Source DRE9 Eq. (3.1), N=1, on the unchanged weighted Dirichlet graph:
finite positive momentum budget E0 admits an actual normalized physical state with
both moment budgets iff E0*Q0≥9/4. The sufficiency witness is the literal source
odd Gaussian at a=3/(2E0). This does not assert a full H1_0 domain converse. -/
theorem oneparticle_physical_budget_iff (E₀ Q₀ : ℝ) (hE₀ : 0 < E₀) :
    (∃ g : GraphPoint, g ∈ dirichletGraph ∧
      (∫ u, ‖g.1 u‖^2 ∂halfline) = 1 ∧
      MemLp (physicalWavefunction g.1) 2 volume ∧
      (∫ q : ℝ, ‖physicalWavefunction g.1 q‖^2) = 1 ∧
      Integrable (fun u => u^2*‖g.1 u‖^2) halfline ∧
      Integrable (fun q : ℝ => q^2*‖physicalWavefunction g.1 q‖^2) volume ∧
      graphPhysicalE g ≤ E₀ ∧ graphPhysicalQ g ≤ Q₀) ↔
    (9:ℝ)/4 ≤ E₀*Q₀ := by
  constructor
  · rintro ⟨g,hg,hn,-,-,-,-,hE,hQ⟩
    have hprod := (normalized_graph_physical_certificate hg hn).2.2.2.2
    have hQpos : 0 ≤ graphPhysicalQ g := by
      apply integral_nonneg
      intro q
      positivity
    exact hprod.trans (mul_le_mul hE hQ hQpos hE₀.le)
  · intro hbudget
    let a : ℝ := 3/(2*E₀)
    have ha : 0 < a := by dsimp [a]; positivity
    let g := gaussianGraphPointA a ha
    obtain ⟨hg,hn,hphysical,hphysicalnorm,hEint,hQint,hE,hQ,-⟩ :=
      scaledGaussian_physical_certificate ha
    refine ⟨g,hg,hn,hphysical,hphysicalnorm,hEint,hQint,?_,?_⟩
    · change graphPhysicalE (gaussianGraphPointA a ha) ≤ E₀
      rw [hE]
      dsimp [a]
      have heq : 3/(2*(3/(2*E₀))) = E₀ := by field_simp
      exact heq.le
    · change graphPhysicalQ (gaussianGraphPointA a ha) ≤ Q₀
      rw [hQ]
      dsimp [a]
      have heq : 3*(3/(2*E₀))/2 = 9/(4*E₀) := by ring
      rw [heq]
      apply (div_le_iff₀ (by positivity : 0 < 4*E₀)).mpr
      nlinarith

end CXS6105f.DirichletCore
