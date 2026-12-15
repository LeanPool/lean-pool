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
import LeanPool.C182DirectionalRank.C182FiniteTagSubset.Measure
import LeanPool.C182DirectionalRank.C182Window.Defect
import LeanPool.C182DirectionalRank.C182Window.NullSections
import LeanPool.C182DirectionalRank.Fredholm.DirectedFeatureLimit
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The actual local Slater mixture for the printed arbitrary finite tag cut.
The feature is the same continuum spin-aperture column and not a hypothesized
factorial law. The retained generic finite-sector measure machinery is reused. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set ContinuousLinearMap
open scoped ComplexConjugate ENNReal InnerProductSpace Topology
namespace C182FiniteTag
open C182TriadOp C182Rank C182Law
open C182Joint (Config configLaw config_card config_probability scaled_diagonal Ort scale)
open U22V (countMoment sampleDet)
variable {d m k : ℕ}

private theorem mark_avoidance_indicator {X : Type*} (D : Set X) (p : Config X) :
    C182Joint.mark (Dᶜ.indicator (1 : X → ℝ)) p =
      {q : Config X | ∀ i, q.2 i ∈ Dᶜ}.indicator (1 : Config X → ℝ≥0∞) p := by
  classical
  let a : X → ℝ := Dᶜ.indicator 1
  let E : Set (Config X) := {q | ∀ i, q.2 i ∈ Dᶜ}
  change C182Joint.mark a p = E.indicator 1 p
  by_cases hp : p ∈ E
  · simp [C182Joint.mark, a, show ∀ i, p.2 i ∈ Dᶜ from hp, hp]
  · obtain ⟨i, hi⟩ : ∃ i : Fin p.1, p.2 i ∈ D := by
      simpa [E] using hp
    have ab : a (p.2 i) = 0 := by simp [a, hi]
    have z : (∏ j : Fin p.1, a (p.2 j)^2) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [ab]
    simp [C182Joint.mark, z, hp]

/-- One actual tagged Slater configuration law realizes the full detector
factorial counts and every subset's literal zero event, on the same P.
Only the void events, not general positional projectivity, are asserted. -/
theorem actual_tagged_spatial_count_law_common_masks
    (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) :
    ∃ P : Measure (Config (ProbePoint d S)), IsProbabilityMeasure P ∧
      (∀ n, Integrable (fun j : ℕ => (j.choose n : ℝ)) (P.map Sigma.fst)) ∧
      (∀ n, countMoment (P.map Sigma.fst) n = modeCoefficient u S Ω A R n) ∧
      HasSum (fun n => (-1:ℝ)^n * modeCoefficient u S Ω A R n) ((P.map Sigma.fst).real {0}) ∧
      ∀ J ⊆ S, P.real {p | ∀ i, (p.2 i).1.val ∉ J} =
         ∑' n, (-1:ℝ)^n * modeCoefficient u J Ω A R n := by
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
  refine ⟨P,prob,hI,hM,actual_mode_void_series_of_factorial_law u unit S Ω A bound hA R hR _ hI hM,
      ?_⟩
  intro J hJS
  let D := subsetProbeMask (d:=d) J S
  let E : Set (Config (ProbePoint d S)) := {p | ∀ i, (p.2 i).1.val ∉ J}
  let a : ProbePoint d S → ℝ := Dᶜ.indicator 1
  let νJ := μ.restrict D
  let Φ := frameCoefficient b col
  let : IsFiniteMeasure νJ := inferInstanceAs (IsFiniteMeasure (μ.restrict D))
  have hD : MeasurableSet D := subsetProbeMask_measurable J S
  have hE : MeasurableSet E := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet ((fun p : Fin n → ProbePoint d S => (⟨n,p⟩ : Config _)) ⁻¹' E)
    exact (MeasurableSet.univ_pi (fun _ : Fin n =>
        hD.compl)).congr (by ext p; simp [E,D,subsetProbeMask])
  have ha : Measurable a := measurable_const.indicator hD.compl
  have a01 (p : ProbePoint d S) : a p ^ 2 = a p ∧ a p ≤ 1 := by
    by_cases h : p ∈ D <;> simp [a,h]
  have w (p : Config (ProbePoint d S)) :
      C182Joint.mark a p = E.indicator (1 : Config (ProbePoint d S) → ℝ≥0∞) p :=
    mark_avoidance_indicator D p
  have wI : (∫⁻ p, C182Joint.mark a p ∂P) = P E := by
    simp_rw [w]
    exact lintegral_indicator_one hE
  have defJ : C182Window.defect μ a = νJ := by
    unfold C182Window.defect
    have eq : (fun p => ENNReal.ofReal (1-a p)) =
        D.indicator (1 : ProbePoint d S → ℝ≥0∞) := by
      funext p
      by_cases h : p ∈ D <;> simp [a,h]
    rw [eq, withDensity_indicator_one hD]
  have cΦ (i : I) : Continuous (Φ i) := continuous_const.inner cc
  have bΦ (F : Finset I) (p : ProbePoint d S) : (∑ i ∈ F, ‖Φ i p‖^2) ≤ B :=
    (frameCoefficient_bessel b col F p).trans (colBound p)
  have nΦ (i : I) (p : ProbePoint d S) : ‖Φ i p‖^2 ≤ B := by
    simpa only [Finset.sum_singleton] using bΦ {i} p
  have iΦ (i j : I) : Integrable (fun p => Φ i p * conj (Φ j p)) νJ := by
    apply Integrable.of_bound ((cΦ i).mul (Complex.continuous_conj.comp (cΦ
        j))).aestronglyMeasurable B
    refine Eventually.of_forall fun p => ?_
    change ‖Φ i p * conj (Φ j p)‖ ≤ B
    rw [norm_mul,Complex.norm_conj]
    nlinarith only [nΦ i p,nΦ j p,sq_nonneg (‖Φ i p‖-‖Φ j p‖)]
  have off (i : I) (ho : i ∉ U) : ∀ᵐ p ∂νJ, Φ i p = 0 :=
    Eventually.of_forall fun p => congrFun (_outside i ho) p
  have sec := (C182Joint.normalized_sections μ f q qn qs hf hF a ha 1 (by positivity)
    (fun p => (a01 p).1.trans_le (a01 p).2)).2
  have pEq (F : Finset U) := C182Joint.pencil_normalization μ x' φ a
    (fun i => sub_pos.mp (δ.trans_le (restrictBand i))) F
  change Tendsto (fun F : Finset U =>
    (1+C182Fredholm.gramMatrix μ (fun j : F =>
      C182Joint.marked a (C182Joint.modeScaled x' φ) j.val)).det.re /
      (∏ i ∈ F, (1+odds x' i))) atTop (𝓝 ((∫⁻ p, C182Joint.mark a p ∂P).toReal)) at sec
  simp only [pEq,wI] at sec
  have defP (F : Finset U) := C182Window.pencil_defect μ φ x' iφ hφ a a ha ha
    (fun p => (a01 p).1) (fun p => (a01 p).2) F
  let pre (F : Finset I) := F.preimage (Subtype.val : U → I) Subtype.val_injective.injOn
  have preL : Tendsto pre atTop atTop := tendsto_finset_preimage_atTop_atTop Subtype.val_injective
  have finiteEq (F : Finset I) :
      (C182Joint.pencil μ x' φ a (pre F)).det.re =
      (1-C182Fredholm.sectionGram νJ Φ F).det.re := by
    rw [defP,defJ]
    exact C182Window.null_section_det νJ Φ U F iΦ off
  have lim := sec.comp preL
  change Tendsto (fun F : Finset I => (C182Joint.pencil μ x' φ a (pre F)).det.re)
    atTop (𝓝 (P E).toReal) at lim
  simp only [finiteEq] at lim
  have limK := C182Fredholm.directed_feature_det νJ b col cΦ iΦ B bΦ
  have eqCoeff (n : ℕ) :
      C182Fredholm.coefficient νJ (fun p q => ⟪col p,col q⟫_ℂ) n = modeCoefficient u J Ω A R n := by
    change C182Fredholm.coefficient νJ (C182Full.featureKernel col) n = _
    rw [fKernel]
    exact restricted_mode_coefficient hJS u unit Ω A meas bound hA R hR n
  change Tendsto (fun F : Finset I => (1-C182Fredholm.sectionGram νJ Φ F).det.re) atTop
    (𝓝 (∑' n, (-1:ℝ)^n * C182Fredholm.coefficient νJ (fun p q => ⟪col p,col q⟫_ℂ) n)) at limK
  simp only [eqCoeff] at limK
  exact tendsto_nhds_unique lim limK

end C182FiniteTag
