/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagModel
public import LeanPool.C182DirectionalRank.C182Physical.Plancherel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Private candidate for the first arbitrary-finite native abstraction from
C182 Original Pass B2, §§2–3. No void law and no directional-rank conclusion.
It uses the same continuum measure-restricted Fourier operator, not a model
chosen by specifying a desired covariance. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function ContinuousLinearMap FourierTransform
open scoped ENNReal InnerProductSpace ComplexConjugate FourierTransform Pointwise

namespace C182FiniteTag

open C182TriadOp
open U22V (apertureBandKernel)
variable {d m k : ℕ}

/-- An aperture point paired with its spin coordinate. -/
abbrev ApertureSite (d k : ℕ) := Fin k × Site d

/-- Exact spin-site aperture coordinates: count over all k components,
Lebesgue restricted to the given spatial aperture. -/
def spinMeasure (A : Set (Site d)) : Measure (ApertureSite d k) :=
  (Measure.count : Measure (Fin k)).prod (volume.restrict A)

theorem finite_probeMeasure_of_bounded (S : Finset (Fin m))
    (Ω : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i)) :
    IsFiniteMeasure (probeMeasure S Ω) := by
  unfold probeMeasure
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  let U := ⋃ i, Ω i
  have hU : Bornology.IsBounded U := Bornology.isBounded_iUnion.mpr hΩ
  have sub : {p : ProbePoint d S | p.2 ∈ Ω p.1.val} ⊆ Set.univ ×ˢ U :=
    fun p hp ↦ ⟨Set.mem_univ _, Set.mem_iUnion.mpr ⟨p.1.val, hp⟩⟩
  calc
    _ ≤ ((Measure.count : Measure S).prod volume) (Set.univ ×ˢ U) := measure_mono sub
    _ ≤ _ := (Measure.prod_prod _ _).le
    _ < ⊤ := ENNReal.mul_lt_top (measure_lt_top _ _) hU.measure_lt_top


theorem finite_spinMeasure {A : Set (Site d)}
    (hA : volume A ≠ ⊤) : IsFiniteMeasure (spinMeasure (k:=k) A) := by
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA
  exact inferInstanceAs (IsFiniteMeasure ((Measure.count : Measure (Fin k)).prod
    (volume.restrict A)))

/-- The exact unscaled-pocket, positively signed inverse Fourier amplitude
with physical dilation Jacobian sqrt((R/(2π))^d). -/
def spinAmplitude (u : Tags m k) (R : ℝ) {S : Finset (Fin m)}
    (p : ProbePoint d S) (y : ApertureSite d k) : ℂ :=
  (Real.sqrt ((R/(2*Real.pi))^d) : ℂ) * u p.1.val y.1 *
    Complex.exp (((R * ⟪y.2,p.2⟫_ℝ : ℝ) : ℂ)*Complex.I)

/-- The physical spin-amplitude kernel from marked points to aperture coordinates. -/
def taggedKernel (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (R : ℝ) : Kernel (ProbePoint d S) (ApertureSite d k) where
  amp := spinAmplitude u R
  continuous := by
    let lab := fun y : ProbePoint d S × ApertureSite d k => (y.1.1.val,y.2.1)
    have labels : Continuous lab := by dsimp [lab]; fun_prop
    have ht := (continuous_of_discreteTopology
      (f := fun ij : Fin m × Fin k => u ij.1 ij.2)).comp labels
    change Continuous (fun y : ProbePoint d S × ApertureSite d k =>
      (Real.sqrt ((R/(2*Real.pi))^d) : ℂ) * u y.1.1.val y.2.1 *
        Complex.exp (((R*⟪y.2.2,y.1.2⟫_ℝ : ℝ) : ℂ)*Complex.I))
    exact (continuous_const.mul ht).mul (by fun_prop)
  cap := Real.sqrt ((R/(2*Real.pi))^d)
  cap_nonneg := Real.sqrt_nonneg _
  norm_le p y := by
    have hu : ‖u p.1.val y.1‖ ≤ 1 :=
      (PiLp.norm_apply_le _ _).trans_eq (unit p.1.val)
    unfold spinAmplitude
    simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hu

/-- Continuum integral synthesis from marked pocket modes to every
spin component over the actual aperture. -/
def apertureX (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (hΩ : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤) (R : ℝ) :
    H2 (probeMeasure S Ω) →L[ℂ] H2 (spinMeasure (k:=k) A) :=
  let := finite_probeMeasure_of_bounded S Ω hΩ
  let := finite_spinMeasure (k:=k) hA
  (taggedKernel u unit S R).operator (probeMeasure S Ω) (spinMeasure A)

theorem apertureX_rep (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (hΩ : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤) (R : ℝ)
    (f : H2 (probeMeasure S Ω)) :
    ⇑(apertureX u unit S Ω A hΩ hA R f) =ᵐ[spinMeasure (k:=k) A]
      fun y => ∫ p, spinAmplitude u R p y * f p ∂probeMeasure S Ω := by
  let := finite_probeMeasure_of_bounded S Ω hΩ
  let := finite_spinMeasure (k:=k) hA
  exact (taggedKernel u unit S R).operator_rep
    (μ:=probeMeasure S Ω) (ν:=spinMeasure (k:=k) A) f

private theorem spinAmplitude_modeGram {S : Finset (Fin m)}
    (A : Set (EuclideanSpace ℝ (Fin d))) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (R : ℝ) (hR : 0 ≤ R)
    (p q : ProbePoint d S) :
    (taggedKernel u unit S R).modeKernel (spinMeasure A) p q =
      ⟪u p.1.val,u q.1.val⟫_ℂ * apertureBandKernel A R p.2 q.2 := by
  let c := (R / (2 * Real.pi)) ^ d
  let up := u p.1.val
  let uq := u q.1.val
  let wp (x : EuclideanSpace ℝ (Fin d)) (p' : EuclideanSpace ℝ (Fin d)) :=
    Complex.exp (((R * ⟪x, p'⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hc : 0 ≤ c := pow_nonneg (div_nonneg hR (by positivity)) _
  have hs : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hc
  have prodwave (x : EuclideanSpace ℝ (Fin d)) : conj (wp x p.2) * wp x q.2 = wp x (q.2-p.2) := by
    unfold wp
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp [inner_sub_right, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have tags : (∑ j, uq j * conj (up j)) = ⟪up,uq⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  unfold Kernel.modeKernel
  calc
    _ = ∫ y : ApertureSite d k, (uq y.1 * conj (up y.1)) * ((c : ℂ) * wp y.2 (q.2-p.2))
          ∂(Measure.count.prod (volume.restrict A)) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      change conj ((Real.sqrt c : ℂ) * up y.1 * wp y.2 p.2) *
        ((Real.sqrt c : ℂ) * uq y.1 * wp y.2 q.2) = _
      simp only [map_mul, Complex.conj_ofReal]
      rw [← prodwave, ← hs]
      ring
    _ = (∫ j : Fin k, uq j * conj (up j) ∂Measure.count) *
        ∫ x, (c : ℂ) * wp x (q.2-p.2) ∂volume.restrict A :=
          integral_prod_mul (L := ℂ) (μ := (Measure.count : Measure (Fin k))) (ν :=
              volume.restrict A)
            (fun j => uq j * conj (up j)) (fun x => (c : ℂ) * wp x (q.2-p.2))
    _ = _ := by rw [integral_count, tags, integral_const_mul]; rfl



private theorem apertureBandKernel_eq_occupied (A : Set (Site d)) {R : ℝ}
    (hR : 0 < R) (p q : Site d) :
    apertureBandKernel A R p q = occupiedBandKernel A R p q := by
  let c := R/(2*Real.pi)
  have hc : 0 < c := div_pos hR (by positivity)
  have hcR : 2*Real.pi*c = R := by dsimp [c]; field_simp [Real.pi_ne_zero]
  let g (y : Site d) := Complex.exp (((2*Real.pi*⟪y,p-q⟫_ℝ : ℝ):ℂ)*Complex.I)
  have phase (x : Site d) :
      g ((-c) • x) = Complex.exp (((R*⟪x,q-p⟫_ℝ : ℝ):ℂ)*Complex.I) := by
    have e : 2*Real.pi*⟪(-c) • x,p-q⟫_ℝ = R*⟪x,q-p⟫_ℝ := by
      rw [real_inner_smul_left,← mul_assoc,mul_neg,hcR]
      simp only [inner_sub_right]
      ring
    dsimp only [g]
    rw [e]
  have jac := Measure.setIntegral_comp_smul (volume : Measure (Site d)) g
    (R:=-c) A (neg_ne_zero.mpr hc.ne')
  rw [finrank_euclideanSpace_fin,abs_inv,abs_pow,abs_neg,abs_of_nonneg hc.le] at jac
  calc
    _ = ((c^d : ℝ):ℂ)*(∫ x in A, g ((-c) • x)) := by
      unfold apertureBandKernel
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => (phase x).symm)
    _ = _ := by
      change ((c^d : ℝ):ℂ)*(∫ x in A, g ((-c) • x)) = ∫ x in (-c) • A, g x
      have cInv : ((c^d : ℝ):ℂ)*((((c^d)⁻¹ : ℝ):ℂ)) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (pow_ne_zero d hc.ne')
      rw [jac,RCLike.real_smul_eq_coe_mul,← mul_assoc]
      change (((c^d:ℝ):ℂ) * ((((c^d)⁻¹:ℝ):ℂ))) * _ = _
      rw [cInv,one_mul]

/-- Exact physical local-probe covariance kernel. The scalar factor is the
original compressed −RA Fourier kernel in the stated convention, the spin
factor is the actual supplied tag inner product. No count law is assumed. -/
theorem actual_tagged_fourier_compression (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (hΩ : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 < R) (f : H2 (probeMeasure S Ω)) :
    let X := apertureX u unit S Ω A hΩ hA R
    ⇑(X.adjoint (X f)) =ᵐ[probeMeasure S Ω] fun p =>
      ∫ q, (⟪u p.1.val,u q.1.val⟫_ℂ * occupiedBandKernel A R p.2 q.2) * f q
        ∂probeMeasure S Ω := by
  let := finite_probeMeasure_of_bounded S Ω hΩ
  let := finite_spinMeasure (k:=k) hA
  have h := (taggedKernel u unit S R).mode_product
    (μ:=probeMeasure S Ω) (ν:=spinMeasure (k:=k) A) f
  simp only [spinAmplitude_modeGram A u unit R hR.le,
    apertureBandKernel_eq_occupied A hR] at h
  simpa only [apertureX] using h

private theorem taggedSet_measurable (S : Finset (Fin m)) (Ω : Fin m → Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) : MeasurableSet (taggedSet S Ω) := by
  have eq : taggedSet S Ω = ⋃ i : S, ({i} : Set S) ×ˢ Ω i.val := by
    ext p
    simp [taggedSet]
  rw [eq]
  exact MeasurableSet.iUnion fun i => (measurableSet_singleton i).prod (meas i.val)

private theorem probe_integral_fibers {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (meas : ∀ i, MeasurableSet (Ω i))
    (g : ProbePoint d S → F) (hg : Integrable g (probeMeasure S Ω)) :
    (∫ p, g p ∂probeMeasure S Ω) = ∑ i : S, ∫ x in Ω i.val, g (i,x) := by
  let B := taggedSet S Ω
  let M := (Measure.count : Measure S).prod (volume : Measure (Site d))
  have hB : MeasurableSet B := taggedSet_measurable S Ω meas
  have hi : Integrable (B.indicator g) M := (integrable_indicator_iff hB).2 hg
  change (∫ p in B, g p ∂M) = _
  rw [← integral_indicator hB, integral_prod _ hi, integral_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_indicator (meas i.val)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω i.val <;> simp [B,taggedSet,hx]

private theorem probe_integrable_fibers {F : Type*} [NormedAddCommGroup F]
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (meas : ∀ i, MeasurableSet (Ω i))
    (g : ProbePoint d S → F) (hg : Integrable g (probeMeasure S Ω)) (i : S) :
    Integrable ((Ω i.val).indicator (fun x => g (i,x))) volume := by
  let B := taggedSet S Ω
  let M := (Measure.count : Measure S).prod (volume : Measure (Site d))
  have hB : MeasurableSet B := taggedSet_measurable S Ω meas
  have hi : Integrable (B.indicator g) M := (integrable_indicator_iff hB).2 hg
  have h := Measure.ae_count_iff.mp hi.prod_right_ae i
  apply h.congr
  filter_upwards with x
  by_cases hx : x ∈ Ω i.val <;> simp [B,taggedSet,hx]

/-- Zero extension of the selected pocket L² field in its original
unscaled momentum coordinate. -/
def pocketZero {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (f : H2 (probeMeasure S Ω)) (i : S) : Site d → ℂ :=
  (Ω i.val).indicator (fun x => f (i,x))

private theorem pocketZero_integrable {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) (i : S) : Integrable (pocketZero f i) := by
  let := finite_probeMeasure_of_bounded S Ω bound
  exact probe_integrable_fibers S Ω meas f ((Lp.memLp f).integrable (by norm_num)) i

private theorem pocketZero_memLp {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) (i : S) : MemLp (pocketZero f i) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (pocketZero_integrable meas bound f i).aestronglyMeasurable]
  have fq := (Lp.memLp f).integrable_norm_pow (p := 2) (by decide)
  have q := probe_integrable_fibers S Ω meas _ fq i
  apply q.congr
  filter_upwards with x
  by_cases hx : x ∈ Ω i.val <;> simp [pocketZero,hx]

private theorem pocketZero_energy {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (f : H2 (probeMeasure S Ω)) :
    ‖f‖ ^ 2 = ∑ i : S, ∫ x, ‖pocketZero f i x‖ ^ 2 := by
  rw [energy_L2, probe_integral_fibers S Ω meas _ ((Lp.memLp f).integrable_norm_pow (p := 2)
      (by decide))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_indicator (meas i.val)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω i.val <;> simp [pocketZero,hx]

/-- Embed the tagged pockets into the full spin-vector momentum field.
No orthogonality of distinct spin tags is assumed. -/
def fusedMomentum {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (f : H2 (probeMeasure S Ω)) (u : Tags m k) (s : Fin k) (p : Site d) : ℂ :=
  ∑ i : S, u i.val s * pocketZero f i p

private theorem fusedMomentum_integrable {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) (u : Tags m k) (s : Fin k) : Integrable (fusedMomentum f u s) := by
  exact integrable_finsetSum _ (fun i _ => (pocketZero_integrable meas bound f i).const_mul _)

private theorem fusedMomentum_memLp {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) (u : Tags m k) (s : Fin k) : MemLp (fusedMomentum f u s) 2 := by
  exact memLp_finsetSum _ (fun i _ => (pocketZero_memLp meas bound f i).const_mul _)

theorem fusedMomentum_point_energy {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (f : H2 (probeMeasure S Ω)) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (p : Site d) :
    (∑ s : Fin k, ‖fusedMomentum f u s p‖ ^ 2) =
      ∑ i : S, ‖pocketZero f i p‖ ^ 2 := by
  classical
  by_cases occurs : ∃ i : S, p ∈ Ω i.val
  · obtain ⟨i,hi⟩ := occurs
    have zeros (j : S) (hj : j ≠ i) : pocketZero f j p = 0 := by
      have hj' : j.val ≠ i.val := fun e => hj (Subtype.ext e)
      have ho : p ∉ Ω j.val := fun h => Set.disjoint_left.mp (sep hj') h hi
      simp [pocketZero,ho]
    let tag := u i.val
    have one (s : Fin k) : fusedMomentum f u s p = tag s * pocketZero f i p := by
      exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        (fun j _ hji => by rw [zeros j hji,mul_zero])
    have norm : ∑ s : Fin k, ‖tag s‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, show ‖tag‖=1 from unit i.val]
      simp
    simp_rw [one,norm_mul,mul_pow,← Finset.sum_mul,norm,one_mul]
    symm
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hji => by rw [zeros j hji,norm_zero,zero_pow (by decide)])
  · have all (j : S) : pocketZero f j p = 0 := by
      simp [pocketZero,show p ∉ Ω j.val from fun hj => occurs ⟨j,hj⟩]
    simp [fusedMomentum,all]


/-- The unrestricted physical-space field, with the detector removed but
the original positive Fourier phase and square-root dilation factor kept. -/
def fullTaggedWave {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (f : H2 (probeMeasure S Ω)) (R : ℝ) (u : Tags m k) (s : Fin k) (x : Site d) : ℂ :=
  ∫ p, spinAmplitude u R p (s,x) * f p ∂probeMeasure S Ω

private theorem fullTaggedWave_repr {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) (R : ℝ) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (s : Fin k) (x : Site d) :
    fullTaggedWave f R u s x =
      (Real.sqrt ((R/(2*Real.pi))^d):ℂ) *
        (𝓕⁻ (fusedMomentum f u s)) ((R/(2*Real.pi)) • x) := by
  let a := R/(2*Real.pi)
  let C := (Real.sqrt (a^d):ℂ)
  let K : Kernel (ProbePoint d S) (ApertureSite d k) := taggedKernel u unit S R
  let := finite_probeMeasure_of_bounded S Ω bound
  have integr := K.integrable_form f (s,x)
  have hphase (p : Site d) : 2*Real.pi*⟪p,(R/(2*Real.pi)) • x⟫_ℝ = R*⟪x,p⟫_ℝ := by
    change 2*Real.pi*⟪p,a • x⟫_ℝ = _
    rw [real_inner_smul_right, ← mul_assoc,
      show 2*Real.pi*a=R by dsimp [a]; field_simp [Real.pi_ne_zero], real_inner_comm]
  let W (p : Site d) := Complex.exp (((R*⟪x,p⟫_ℝ:ℝ):ℂ)*Complex.I)
  have Wcont : Continuous W := by dsimp [W]; fun_prop
  have Wnorm (p : Site d) : ‖W p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  change Integrable (fun p => spinAmplitude u R p (s,x)*f p) (probeMeasure S Ω) at integr
  unfold fullTaggedWave
  rw [probe_integral_fibers S Ω meas _ integr, Real.fourierInv_eq']
  simp only [hphase, smul_eq_mul, fusedMomentum, Finset.mul_sum]
  have fi (i : S) : Integrable (fun p => W p * (u i.val s * pocketZero f i p)) := by
    exact ((pocketZero_integrable meas bound f i).const_mul (u i.val s)).bdd_mul
      (c := 1) Wcont.aestronglyMeasurable (Eventually.of_forall fun p => (Wnorm p).le)
  change (∑ i : S, ∫ p in Ω i.val, spinAmplitude u R (i,p) (s,x) * f (i,p)) =
    C * ∫ p, ∑ i : S, W p * (u i.val s * pocketZero f i p)
  rw [integral_finsetSum _ (fun i _ => fi i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_indicator (meas i.val), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p ∈ Ω i.val
  · simp only [pocketZero, indicator_of_mem h, spinAmplitude]
    change C * u i.val s * W p * f (i,p) = C * (W p * (u i.val s * f (i,p)))
    ring
  · simp [pocketZero,h]

/-- Pointwise normalization is exactly the Jacobian needed for the
Lebesgue L² identity, rather than a requested bound on an unknown norm. -/
private theorem fullTaggedWave_row_energy {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) {R : ℝ} (hR : 0 < R) (u : Tags m k) (unit : ∀ i,
        ‖u i‖ = 1) (s : Fin k) :
    (∫ x, ‖fullTaggedWave f R u s x‖ ^ 2) = ∫ p, ‖fusedMomentum f u s p‖ ^ 2 := by
  let a := R/(2*Real.pi)
  let C := Real.sqrt (a^d)
  have a0 : 0 < a := div_pos hR (by positivity)
  have j : 0 < a^d := pow_pos a0 _
  have c2 : C^2 = a^d := Real.sq_sqrt j.le
  let G := fun x : Site d => ‖𝓕⁻ (fusedMomentum f u s) x‖ ^ 2
  have h (x : Site d) : ‖fullTaggedWave f R u s x‖ ^ 2 = (a^d) * G (a • x) := by
    rw [fullTaggedWave_repr meas bound f R u unit, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),c2]
  simp_rw [h]
  rw [integral_const_mul]
  have jac := Measure.integral_comp_smul_of_nonneg (volume : Measure (Site d)) G a (hR := a0.le)
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at jac
  rw [jac, ← mul_assoc,mul_inv_cancel₀ j.ne',one_mul]
  exact C182TriadOp.fourier_inverse_energy (fusedMomentum_integrable meas bound f u s)
    (fusedMomentum_memLp meas bound f u s)

/-- The true Fourier-spin synthesis preserves the total full-space
energy before aperture restriction, even when the tags are not
mutually orthogonal. Disjointness is used on their physical pockets. -/
theorem fullTaggedWave_energy {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (f : H2 (probeMeasure S Ω)) {R : ℝ} (hR : 0 < R) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) :
    (∑ s : Fin k, ∫ x, ‖fullTaggedWave f R u s x‖ ^ 2) = ‖f‖^2 := by
  have sInt (s : Fin k) : Integrable (fun x => ‖fusedMomentum f u s x‖ ^ 2) :=
    (fusedMomentum_memLp meas bound f u s).integrable_norm_pow (p := 2) (by decide)
  have fInt (i : S) : Integrable (fun x => ‖pocketZero f i x‖ ^ 2) :=
    (pocketZero_memLp meas bound f i).integrable_norm_pow (p := 2) (by decide)
  simp_rw [fullTaggedWave_row_energy meas bound f hR u unit]
  rw [← integral_finsetSum _ (fun s _ => sInt s),pocketZero_energy meas,
      ← integral_finsetSum _ (fun i _ => fInt i)]
  exact integral_congr_ae (Eventually.of_forall (fusedMomentum_point_energy sep f u unit))

theorem actual_aperture_energy (S : Finset (Fin m)) (Ω : Fin m → Set (Site d))
    (A : Set (Site d)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (hA : volume A ≠ ⊤) (R : ℝ) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (f : H2 (probeMeasure S Ω)) :
    ‖apertureX u unit S Ω A bound hA R f‖ ^ 2 =
      ∑ s : Fin k, ∫ x in A, ‖fullTaggedWave f R u s x‖ ^ 2 := by
  let X := apertureX u unit S Ω A bound hA R
  let g := fun (y : ApertureSite d k) => ‖fullTaggedWave f R u y.1 y.2‖ ^ 2
  have eq : (fun y : ApertureSite d k => ‖X f y‖^2) =ᵐ[spinMeasure (k:=k) A] g := by
    filter_upwards [apertureX_rep u unit S Ω A bound hA R f] with y hy
    change X f y = _ at hy
    change ‖X f y‖^2 = ‖fullTaggedWave f R u y.1 y.2‖^2
    simp only [hy,fullTaggedWave,Prod.mk.eta]
  have gi : Integrable g (spinMeasure (k:=k) A) :=
    ((Lp.memLp (X f)).integrable_norm_pow (p := 2) (by decide)).congr eq
  change ‖X f‖^2 = _
  rw [energy_L2, integral_congr_ae eq]
  change (∫ y, g y ∂(Measure.count : Measure (Fin k)).prod (volume.restrict A)) = _
  rw [integral_prod _ gi, integral_count]


end C182FiniteTag
