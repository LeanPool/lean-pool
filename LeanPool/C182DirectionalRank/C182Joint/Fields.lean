/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Joint.Congruence
public import LeanPool.C182DirectionalRank.C182Joint.Detectors

/-! Push arbitrary nonnegative detector fugacities onto the common ordered
configuration, also for overlapping detectors. The full finite-window distribution's
multivariate PGF is the normalized continuum limit of physical spectral pencils. -/

@[expose] public section
noncomputable section
open MeasureTheory Finset C182Full C182Law C182Fredholm C182Rank U22P Filter
open scoped Topology ENNReal
namespace C182Joint
variable {X : Type*} [MeasurableSpace X]
/-- Product of the fugacities of all detectors containing the site. -/
def siteField {m} (W : Fin m → Set X) (z : Fin m → ℝ) (y : X) : ℝ :=
  ∏ i, z i ^ (W i).indicator (fun _ => (1:ℕ)) y
/-- Square root of the combined detector fugacity at a site. -/
def fieldAmplitude {m} (W : Fin m → Set X) (z : Fin m → ℝ) (y : X) :=
  Real.sqrt (siteField W z y)
theorem field_measurable {m} {W : Fin m → Set X} (h : ∀ i, MeasurableSet (W i)) (z : Fin m → ℝ) :
    Measurable (fieldAmplitude W z) := by
  apply Real.continuous_sqrt.measurable.comp
  exact Finset.measurable_fun_prod _ fun i _ => measurable_const.pow (measurable_const.indicator
      (h i))
omit [MeasurableSpace X] in
theorem field_sq {m} (W : Fin m → Set X) (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i) (y : X) :
    (fieldAmplitude W z y)^2 = siteField W z y :=
  Real.sq_sqrt (Finset.prod_nonneg fun i _ => pow_nonneg (hz i) _)
omit [MeasurableSpace X] in
theorem field_bound {m} (W : Fin m → Set X) (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i) (y : X) :
    (fieldAmplitude W z y)^2 ≤ ∏ i, max 1 (z i) := by
  classical
  rw [field_sq W z hz]
  apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hz i) _)
  intro i _;by_cases h : y ∈ W i <;> simp [h]
omit [MeasurableSpace X] in
theorem mark_counts {m} (W : Fin m → Set X) (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i) (p : Config X) :
    mark (fieldAmplitude W z) p = ENNReal.ofReal (∏ i, (z i)^(counts W p i)) := by
  unfold mark; simp_rw [field_sq W z hz]
  unfold siteField;rw [Finset.prod_comm];congr 1
  apply Finset.prod_congr rfl;intro i _
  exact (Finset.prod_pow_eq_pow_sum _ _ _)
/-- Multivariate generating function obtained by integrating a fugacity monomial over the
count law. -/
def detectorPGF {m} (ρ : Measure (Fin m → ℕ)) (z : Fin m → ℝ) : ℝ≥0∞ :=
  ∫⁻ k, ENNReal.ofReal (∏ i, (z i)^(k i)) ∂ρ
theorem integral_detector_field (P : Measure (Config X)) {m} {W : Fin m → Set X} (hW : ∀ i,
    MeasurableSet (W i))
    (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i) :
    detectorPGF (detectorLaw P W) z = ∫⁻ p, mark (fieldAmplitude W z) p ∂P := by
  rw [detectorPGF,detectorLaw,lintegral_map (measurable_of_countable _) (counts_measurable hW)]
  exact lintegral_congr fun p => (mark_counts W z hz p).symm

theorem physical_detector_pgf {d : ℕ} {Ω A : Set (Site d)}
    (ho : MeasurableSet Ω) (fo : capMeasure d Ω < ⊤) (fa : capMeasure d A < ⊤)
    (gap : ‖exteriorRestriction d Ω A‖ < 1) :
    ∃ (I : Type) (b : HilbertBasis I ℂ (pocketSector d Ω)) (x : I → ℝ) (U : Set I),
      U.Countable ∧ (∀ i, gram (exteriorRestriction d Ω A) (b i) = (x i:ℂ) • b i) ∧
      (∀ i, 0≤x i ∧ x i<1) ∧ Summable x ∧ (∀ i ∉ U,x i=0) ∧
      let _ : DecidableEq U := Classical.decEq _
      let μ := (capMeasure d).restrict A
      let φ := fun i : U => frameCoefficient b (scalarE ho fo) i.val
      let ev := fun i : U => x i.val
      let P := configLaw μ (modeScaled ev φ) (odds ev)
      IsProbabilityMeasure P ∧ FactorialLaw μ (scalarK Ω) (P.map Sigma.fst) ∧
      ∀ (m : ℕ) (W : Fin m → Set (Site d)), (∀ i, MeasurableSet (W i)) → ∀ (z : Fin m → ℝ), (∀ i,
          0≤z i) →
        let L := detectorPGF (detectorLaw P W) z
        L ≠ ⊤ ∧ Tendsto (fun s : Finset U => (@pencil _ _ _ (Classical.decEq _) μ ev φ
            (fieldAmplitude W z) s).det.re)
          atTop (𝓝 L.toReal) := by
  classical
  obtain ⟨I,b,x,U,hu,eig,band,sm,out,hn,hs,hi,ht,hP,_,hF⟩ := physical_spatial_law ho fo fa gap
  let _ := hu.to_subtype
  let _ : DecidableEq U := Classical.decEq _
  let μ := (capMeasure d).restrict A
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr fa.ne
  let φ := fun i : U => frameCoefficient b (scalarE ho fo) i.val
  let ev := fun i : U => x i.val
  let f := modeScaled ev φ
  let q := odds ev
  let P := configLaw μ f q
  refine ⟨I,b,x,U,hu,eig,band,sm,out,hP,hF,?_⟩
  intro m W hW z hz
  have lim := normalized_sections μ f q hn hs hi ht (fieldAmplitude W z) (field_measurable hW z)
    (∏ i, max 1 (z i)) (Finset.prod_nonneg fun i _ => (hz i).trans (le_max_right ..))
    (field_bound W z hz)
  have eq (s : Finset U) := pencil_normalization μ ev φ (fieldAmplitude W z) (fun i => (band
      i.val).2) s
  rw [integral_detector_field P hW z hz]
  simpa only [f,q,eq] using lim
end C182Joint
