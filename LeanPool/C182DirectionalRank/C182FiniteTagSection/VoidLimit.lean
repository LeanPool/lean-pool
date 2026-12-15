/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagConfig.SpatialLaw
import all LeanPool.C182DirectionalRank.C182FiniteTagLaw.Coefficients
import LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency
import LeanPool.C182DirectionalRank.C182Aperture.Column
import LeanPool.C182DirectionalRank.C182Ratio.DetBound
import LeanPool.C182DirectionalRank.C182Physical.Restriction
import LeanPool.C182DirectionalRank.Fredholm.DirectedFeatureLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Section-limit seam for the literal arbitrary finite-tag physical void
law of the original manuscript. No log-trace identity or subset consistency
is bundled as a premise or conclusion. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology Matrix
namespace C182FiniteTag
open C182TriadOp C182Rank
open C182Joint (Config)
open U22V (countMoment sampleDet)
variable {d m k : ℕ}

/-- The actual finite section of XX† in the fixed output space, using the same
aperture operator and index basis for every selected pocket subset. -/
def actualApertureSection {I : Type*} (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤) (R : ℝ)
    (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A))) (F : Finset I) : Matrix F F ℂ :=
  Matrix.gram ℂ (fun i : F => (apertureX u unit S Ω A bound hA R).adjoint (b i.val))

/-- For any one fixed output Hilbert basis, the literal finite covariance
determinants converge along finite sections to the actual zero atom of the
constructed physical tagged configuration law. Positivity is quantitative
from the actual trace and the actual strict spectral gap. -/
theorem actual_aperture_section_void_limit {I : Type*} [DecidableEq I]
    (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A))) :
    ∃ P : Measure (Config (ProbePoint d S)), IsProbabilityMeasure P ∧
      (∀ n, Integrable (fun j : ℕ => (j.choose n : ℝ)) (P.map Sigma.fst)) ∧
      (∀ n, countMoment (P.map Sigma.fst) n = modeCoefficient u S Ω A R n) ∧
      Tendsto (fun F : Finset I => (1-actualApertureSection u unit S Ω A bound hA R b F).det.re)
        atTop (𝓝 ((P.map Sigma.fst).real {0})) ∧
      Real.exp (-physicalTraceBudget S Ω A R /
        (1-‖apertureX u unit S Ω A bound hA R‖^2)) ≤ (P.map Sigma.fst).real {0} := by
  classical
  let μ := probeMeasure S Ω
  let ν := spinMeasure (k:=k) A
  let K : Kernel (ProbePoint d S) (ApertureSite d k) := taggedKernel u unit S R
  let : IsFiniteMeasure μ := finite_probeMeasure_of_bounded S Ω bound
  let : IsFiniteMeasure ν := finite_spinMeasure (k:=k) hA
  let X := apertureX u unit S Ω A bound hA R
  let T := X.adjoint
  let e := K.column ν
  let φ := frameCoefficient b e
  let B := (R/(2*Real.pi))^d * volume.real A
  have op : X = K.operator μ ν := by
    simp only [X,K,μ,ν,apertureX]
  have adj : T = K.flip.operator ν μ := by
    change X.adjoint = _
    rw [op,K.operator_adjoint]
  have rep (v : H2 ν) : ⇑(T v) =ᵐ[μ] fun p => ⟪e p,v⟫_ℂ := by
    rw [adj]
    exact (K.flip.operator_rep v).mono fun p hp => hp.trans (K.column_inner_form p v).symm
  have cross (v w : H2 ν) :
      (∫ p, ⟪v,e p⟫_ℂ * conj ⟪w,e p⟫_ℂ ∂μ) = ⟪T v,T w⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [rep v,rep w] with p hv hw
    simp only [hv,hw,RCLike.inner_apply',inner_conj_symm]
  have colB (p : ProbePoint d S) : ‖e p‖^2 ≤ B := by
    rw [normSq_of_rep _ (K.column_rep p)]
    exact (point_spin_energy u unit R hR p A).le
  have cφ (i : I) : Continuous (φ i) := continuous_const.inner K.continuous_column
  have bφ (F : Finset I) (p : ProbePoint d S) : (∑ i ∈ F, ‖φ i p‖^2) ≤ B :=
    (frameCoefficient_bessel b e F p).trans (colB p)
  have nφ (i : I) (p : ProbePoint d S) : ‖φ i p‖^2 ≤ B := by
    simpa only [Finset.sum_singleton] using bφ {i} p
  have iφ (i j : I) : Integrable (fun y => φ i y * conj (φ j y)) μ := by
    apply Integrable.of_bound ((cφ i).mul (Complex.continuous_conj.comp (cφ
        j))).aestronglyMeasurable B
    refine Eventually.of_forall fun p => ?_
    change ‖φ i p * conj (φ j p)‖ ≤ B
    rw [norm_mul,Complex.norm_conj]
    nlinarith only [nφ i p,nφ j p,sq_nonneg (‖φ i p‖-‖φ j p‖)]
  have eqG (F : Finset I) :
      C182Fredholm.sectionGram μ φ F = actualApertureSection u unit S Ω A bound hA R b F := by
    ext i j : 1
    exact cross (b i.val) (b j.val)
  have eqK (x y : ProbePoint d S) :
      ⟪e x,e y⟫_ℂ = ⟪u x.1.val,u y.1.val⟫_ℂ * occupiedBandKernel A R x.2 y.2 := by
    change ⟪K.column ν x,K.column ν y⟫_ℂ = _
    rw [K.column_inner]
    exact exact_mode_inner u unit S A R hR x y
  have eqC (n : ℕ) :
      C182Fredholm.coefficient μ (fun x y => ⟪e x,e y⟫_ℂ) n = modeCoefficient u S Ω A R n := by
    simp only [C182Fredholm.coefficient,C182Fredholm.corr,modeCoefficient,sampleDet,μ,eqK]
  obtain ⟨P,hP,hI,hM,hole⟩ := actual_tagged_spatial_count_law hd u unit S Ω A
    meas bound sep hA ma abound R hR
  have lim := C182Fredholm.directed_feature_det μ b e cφ iφ B bφ
  change Tendsto (fun F : Finset I => (1-C182Fredholm.sectionGram μ φ F).det.re) atTop
    (𝓝 (∑' n, (-1:ℝ)^n * C182Fredholm.coefficient μ (fun x y => ⟪e x,e y⟫_ℂ) n)) at lim
  simp only [eqG,eqC] at lim
  rw [hole.tsum_eq] at lim
  have gapX : ‖X‖ < 1 := actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma abound hR
      u unit
  have ng : ‖T‖ = ‖X‖ := LinearIsometryEquiv.norm_map _ X
  have gap2 : ‖T‖^2 < 1 := by
    rw [ng]
    simpa only [one_pow] using pow_lt_pow_left₀ gapX (norm_nonneg X) two_ne_zero
  have traceX (F : Finset I) : (∑ i ∈ F, ‖T (b i)‖^2) ≤ physicalTraceBudget S Ω A R := by
    rw [adj]
    have h := K.flip.finite_HS_energy (μ:=ν) (ν:=μ) b b.orthonormal F
    change _ ≤ ∫ p, ∫ y, ‖conj (K.amp p y)‖^2 ∂ν ∂μ at h
    have diag (p : ProbePoint d S) : (∫ y, ‖K.amp p y‖^2 ∂ν) = B :=
      point_spin_energy u unit R hR p A
    simp_rw [Complex.norm_conj,diag,integral_const,smul_eq_mul] at h
    simpa only [physicalTraceBudget,B,μ,mul_comm (μ.real univ)] using h
  have lower (F : Finset I) :
      Real.exp (-physicalTraceBudget S Ω A R / (1-‖T‖^2)) ≤
        (1-actualApertureSection u unit S Ω A bound hA R b F).det.re := by
    let v : F → H2 ν := fun i => b i.val
    let G := Matrix.gram ℂ (T ∘ v)
    let pos := Matrix.posSemidef_gram ℂ (T ∘ v)
    have hor : Orthonormal ℂ v := b.orthonormal.comp Subtype.val Subtype.val_injective
    have tr : G.trace.re ≤ physicalTraceBudget S Ω A R := by
      rw [Matrix.trace,Complex.re_sum]
      have ee (i : F) : (G.diag i).re = ‖T (b i.val)‖^2 := by
        change RCLike.re ⟪T (b i.val),T (b i.val)⟫_ℂ = _
        exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
      simp_rw [ee]
      rw [Finset.sum_coe_sort F (fun i => ‖T (b i)‖^2)]
      exact traceX F
    exact C182Ratio.finite_det_lower G pos _ _ gap2
      (C182Ratio.apertureGram_eigen_le T v hor) tr
  refine ⟨P,hP,hI,hM,lim,?_⟩
  have hbound := ge_of_tendsto lim (Eventually.of_forall lower)
  rw [ng] at hbound
  exact hbound

end C182FiniteTag
