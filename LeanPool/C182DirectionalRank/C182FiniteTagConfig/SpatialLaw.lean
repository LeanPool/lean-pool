/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagLaw.Coefficients
public import LeanPool.C182DirectionalRank.C182Joint.Configuration
import all LeanPool.C182DirectionalRank.C182FiniteTagLaw.Coefficients
import LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency
import LeanPool.C182DirectionalRank.C182Aperture.Column
import LeanPool.C182DirectionalRank.C182Physical.Restriction
import LeanPool.C182DirectionalRank.C182Rank.HilbertSchmidtCompact
import LeanPool.C182DirectionalRank.C182Rank.CompactDiagonalization
import LeanPool.C182DirectionalRank.C182Law.FeatureModes
import LeanPool.C182DirectionalRank.C182Joint.Physical
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The actual local Slater mixture for the printed arbitrary finite tag cut.
The feature is the same continuum spin-aperture column and not a hypothesized
factorial law. The retained generic finite-sector measure machinery is reused. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology
namespace C182FiniteTag
open C182TriadOp C182Rank C182Law
open C182Joint (Config configLaw config_card config_probability scaled_diagonal Ort scale)
open U22V (countMoment sampleDet)
variable {d m k : ℕ}

/-- The actual local detector on the selected tagged pockets has an explicit
continuum Slater configuration probability; the observed cardinality on that
same space has all binomial moments of the printed occupied-band determinant
and its actual zero event has the alternating determinant series. The result
does not identify an independently built infinite CAR state, nor assert
joint compatibility of configurations constructed for different selected S. -/
theorem actual_tagged_spatial_count_law
    (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) :
    ∃ P : Measure (Config (ProbePoint d S)), IsProbabilityMeasure P ∧
      (∀ n, Integrable (fun j : ℕ => (j.choose n : ℝ)) (P.map Sigma.fst)) ∧
      (∀ n, countMoment (P.map Sigma.fst) n = modeCoefficient u S Ω A R n) ∧
      HasSum (fun n => (-1:ℝ)^n * modeCoefficient u S Ω A R n) ((P.map Sigma.fst).real {0}) := by
  classical
  let μ := probeMeasure S Ω
  let ν := spinMeasure (k:=k) A
  let K : Kernel (ProbePoint d S) (ApertureSite d k) := taggedKernel u unit S R
  let : IsFiniteMeasure μ := finite_probeMeasure_of_bounded S Ω bound
  let : IsFiniteMeasure ν := finite_spinMeasure (k:=k) hA
  let X := K.operator μ ν
  let T := X.adjoint
  let G := T.adjoint.comp T
  let col := K.column ν
  have op : X = apertureX u unit S Ω A bound hA R := by
    simp only [X,K,μ,ν,apertureX]
  have gapX : ‖X‖ < 1 := by
    rw [op]
    exact actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma abound hR u unit
  have gap : ‖T‖ < 1 := by
    change ‖X.adjoint‖ < 1
    rw [LinearIsometryEquiv.norm_map]
    exact gapX
  have adj : T = K.flip.operator ν μ := K.operator_adjoint
  have hs {I : Type} (b : HilbertBasis I ℂ (H2 ν)) : Summable (fun i => ‖T (b i)‖^2) := by
    rw [adj]
    exact K.flip.summable_HS_energy (μ:=ν) (ν:=μ) b b.orthonormal
  obtain ⟨I0,b0,_⟩ := exists_hilbertBasis ℂ (H2 ν)
  have compact : IsCompactOperator T := isCompactOperator_of_hilbertBasis_sq_summable T b0 (hs b0)
  have cg : IsCompactOperator G := compact.clm_comp T.adjoint
  obtain ⟨I,b,x,eig⟩ := compact_real_eigenbasis G cg (isPositive_adjoint_comp_self T).isSymmetric
  have energy (i : I) : ‖T (b i)‖^2 = x i := by
    have hh := T.apply_norm_sq_eq_inner_adjoint_right (b i)
    change ‖T (b i)‖^2 = (⟪b i,G (b i)⟫_ℂ).re at hh
    rw [eig,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one] at hh
    simpa using hh
  have band (i : I) : 0 ≤ x i ∧ x i ≤ ‖T‖^2 := by
    rw [←energy]
    exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [b.orthonormal.norm_eq_one,mul_one] using T.le_opNorm (b i)) 2⟩
  have sx : Summable x := (hs b).congr energy
  have rep (v : H2 ν) :
      ⇑(T v) =ᵐ[μ] fun p => ⟪col p,v⟫_ℂ := by
    rw [adj]
    exact (K.flip.operator_rep v).mono fun p hp => hp.trans (K.column_inner_form p v).symm
  have cross (v w : H2 ν) :
      (∫ p, ⟪v,col p⟫_ℂ * conj ⟪w,col p⟫_ℂ ∂μ) = ⟪v,G w⟫_ℂ := by
    rw [show ⟪v,G w⟫_ℂ = ⟪T v,T w⟫_ℂ from (adjoint_inner_right T v (T w)),
      L2.inner_def]
    apply integral_congr_ae
    filter_upwards [rep v,rep w] with p hv hw
    simp only [hv,hw,RCLike.inner_apply',inner_conj_symm]
  have entries (i j : I) :
      (∫ p, frameCoefficient b col i p * conj (frameCoefficient b col j p) ∂μ) =
      if i=j then (x i : ℂ) else 0 := by
    change (∫ p, ⟪b i,col p⟫_ℂ * conj ⟪b j,col p⟫_ℂ ∂μ) = _
    rw [cross,eig,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
    split_ifs with h <;> simp_all
  let B := (R/(2*Real.pi))^d * volume.real A
  have colBound (p : ProbePoint d S) : ‖col p‖^2 ≤ B := by
    rw [normSq_of_rep _ (K.column_rep p)]
    exact (point_spin_energy u unit R hR p A).le
  have cc : Continuous col := K.continuous_column
  obtain ⟨U,hU,_outside,coefLim⟩ := active_coefficients μ col b cc colBound x entries
  let _ := hU.to_subtype
  let x' := fun i : U => x i.val
  let q := odds x'
  let φ := fun i : U => frameCoefficient b col i.val
  let f := fun (i : U) p => (scale (x' i):ℂ) * φ i p
  let P := configLaw μ f q
  have δ : 0 < 1 - ‖T‖^2 := by
    nlinarith only [mul_pos (sub_pos.mpr gap) (by positivity : 0 < 1+‖T‖)]
  have restrictBand (j : U) : 1-‖T‖^2 ≤ 1-x' j := sub_le_sub_left (band _).2 _
  have qn (j : U) : 0 ≤ q j := div_nonneg (band _).1 (δ.le.trans (restrictBand _))
  have qs : Summable q := odds_summable x' δ (fun i => (band _).1) restrictBand (sx.subtype (· ∈ U))
  have tr (j : U) : (1+q j)*x' j = q j := by
    have hj := δ.trans_le (restrictBand j)
    dsimp only [q,odds]
    field_simp
    ring
  have hφ : Ort μ φ x' := by
    intro i j
    dsimp only [φ,x']
    rw [entries]
    simp only [Subtype.ext_iff]
  have cφ (i : U) : Continuous (φ i) := continuous_const.inner cc
  have nφ (i : U) (p : ProbePoint d S) : ‖φ i p‖^2 ≤ B := by
    have h := (frameCoefficient_bessel b col {i.val} p).trans (colBound p)
    simpa only [Finset.sum_singleton] using h
  have iφ (i j : U) : Integrable (fun y => φ i y * conj (φ j y)) μ := by
    apply Integrable.of_bound ((cφ i).mul (Complex.continuous_conj.comp (cφ
        j))).aestronglyMeasurable B
    refine Eventually.of_forall fun p => ?_
    change ‖φ i p * conj (φ j p)‖ ≤ B
    rw [norm_mul,Complex.norm_conj]
    nlinarith only [nφ i p,nφ j p,sq_nonneg (‖φ i p‖-‖φ j p‖)]
  obtain ⟨hf,hF⟩ := scaled_diagonal μ φ x' (fun i => sub_pos.mp (δ.trans_le (restrictBand i))) iφ hφ
  have card : P.map Sigma.fst = countLaw q := config_card μ f q qn qs hf hF
  have prob : IsProbabilityMeasure P := config_probability μ f q qn qs hf hF
  have hp : IsProbabilityMeasure (P.map Sigma.fst) := by
    rw [card]
    exact countLaw_prob q qn qs
  let _ : IsProbabilityMeasure (P.map Sigma.fst) := hp
  have hI (n : ℕ) : Integrable (fun j : ℕ => (j.choose n : ℝ)) (P.map Sigma.fst) := by
    rw [card]
    exact countLaw_choose q qn qs n
  have fKernel : C182Full.featureKernel col = fun p q : ProbePoint d S =>
      ⟪u p.1.val,u q.1.val⟫_ℂ * occupiedBandKernel A R p.2 q.2 := by
    funext p q
    change ⟪K.column ν p,K.column ν q⟫_ℂ = _
    rw [K.column_inner]
    exact exact_mode_inner u unit S A R hR p q
  have hM (n : ℕ) : countMoment (P.map Sigma.fst) n = modeCoefficient u S Ω A R n := by
    rw [card]
    have eq := tendsto_nhds_unique (law_moment_limit q x' qn qs tr n) (coefLim n)
    simpa only [fKernel,C182Fredholm.coefficient,C182Fredholm.corr,modeCoefficient,
        sampleDet] using eq
  exact ⟨P,prob,hI,hM,actual_mode_void_series_of_factorial_law u unit S Ω A bound hA R hR _ hI hM⟩

end C182FiniteTag
