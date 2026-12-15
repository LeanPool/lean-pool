/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
import all LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
import LeanPool.C182DirectionalRank.C182Physical.Strict
import LeanPool.C182DirectionalRank.C182Rank.FourierRepresentative
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Same exact arbitrary finite tagged aperture, fixed-radius strictness
from the retained checked bounded-band shift floor. No measured void law. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function ContinuousLinearMap C182Rank FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform Pointwise
namespace C182FiniteTag

open C182TriadOp
variable {d m k : ℕ}

private theorem fullTaggedWave_row_energy_int {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) {R : ℝ} (hR : 0 < R) (u : Tags m k) (unit : ∀ i,
        ‖u i‖ = 1) (s : Fin k) :
    Integrable (fun x => ‖fullTaggedWave f R u s x‖ ^ 2) := by
  let a := R/(2*Real.pi)
  have a0 : 0 < a := div_pos hR (by positivity)
  have h := C182Rank.inverse_memLp_of_L1_L2 (fusedMomentum_integrable meas bound f u s)
    (fusedMomentum_memLp meas bound f u s)
  have hi := (h.integrable_norm_pow (p := 2) (by decide)).comp_smul a0.ne'
  apply (hi.const_mul (a^d)).congr
  filter_upwards with x
  rw [fullTaggedWave_repr meas bound f R u unit, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (pow_nonneg a0.le _)]


/-- Exact Plancherel energy partition for the **same** original continuum operator.
The exterior integral is over the literal complement of the original aperture. -/
private theorem actual_exterior_energy_split (S : Finset (Fin m))
    (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) {R : ℝ} (hR : 0 < R)
    (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (f : H2 (probeMeasure S Ω)) :
    ‖apertureX u unit S Ω A bound hA R f‖^2 +
        (∑ s : Fin k, ∫ x in Aᶜ, ‖fullTaggedWave f R u s x‖^2) = ‖f‖^2 := by
  rw [actual_aperture_energy, ← Finset.sum_add_distrib,
      ← fullTaggedWave_energy meas bound sep f hR u unit]
  apply Finset.sum_congr rfl
  intro s _
  exact integral_add_compl ma (fullTaggedWave_row_energy_int meas bound f hR u unit s)


/-- Complementary energy under the exact physical angular-Fourier scaling.
The aperture is dilated, not enlarged or substituted by a sample grid. -/
private theorem row_exterior_scaled {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (Site d)) (f : H2 (probeMeasure S Ω)) {R : ℝ} (hR : 0 < R)
    (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (s : Fin k) :
    (∫ x in Aᶜ, ‖fullTaggedWave f R u s x‖ ^ 2) =
      ∫ x in ((R/(2*Real.pi)) • A)ᶜ, ‖𝓕⁻ (fusedMomentum f u s) x‖ ^ 2 := by
  let a := R/(2*Real.pi)
  have a0 : 0 < a := div_pos hR (by positivity)
  let G := fun x : Site d => ‖𝓕⁻ (fusedMomentum f u s) x‖ ^ 2
  have h (x : Site d) : ‖fullTaggedWave f R u s x‖ ^ 2 = (a^d) * G (a • x) := by
    rw [fullTaggedWave_repr meas bound f R u unit, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (pow_nonneg a0.le _)]
  have cm : a • Aᶜ = (a • A)ᶜ := by
    ext z
    simp only [mem_smul_set_iff_inv_smul_mem₀ a0.ne',mem_compl_iff]
  change _ = ∫ x in (a • A)ᶜ, G x
  simp_rw [h]
  rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos _ _ _ a0,
    finrank_euclideanSpace_fin,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ a0.ne'),one_mul,cm]

private theorem actual_tagged_uniform_deficiency (hd : 0 < d) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (u : Tags m k) (unit : ∀ i, ‖u i‖=1) (f : H2 (probeMeasure S Ω)),
      c * ‖f‖^2 ≤ ‖f‖^2 - ‖apertureX u unit S Ω A bound hA R f‖^2 := by
  let a := R/(2*Real.pi)
  have a0 : 0 < a := div_pos hR (by positivity)
  let Q := a • A
  let P := ⋃ i, Ω i
  have hp : Bornology.IsBounded P := Bornology.isBounded_iUnion.mpr bound
  have qr : Q = (fun z : Site d => a⁻¹ • z) ⁻¹' A := by
    ext z
    exact mem_smul_set_iff_inv_smul_mem₀ a0.ne' A z
  have mq : MeasurableSet Q := by
    rw [qr]
    exact ma.preimage (continuous_const_smul _).measurable
  have bq : Bornology.IsBounded Q := by
    exact (LipschitzWith.of_dist_le_mul (K := ‖a‖₊) (f := (a • · : Site d → Site d))
      (fun x y => by simp [dist_eq_norm, ← smul_sub,norm_smul]) |>.isBounded_image abound)
  obtain ⟨c,c0,c1,hc⟩ := bounded_band_floor hd hp bq mq
  refine ⟨c,c0,c1,?_⟩
  intro u unit f
  have row (s : Fin k) :
      c * (∫ p, ‖fusedMomentum f u s p‖^2) ≤
        ∫ x in Aᶜ, ‖fullTaggedWave f R u s x‖^2 := by
    let g := fusedMomentum f u s
    have g1 : Integrable g := fusedMomentum_integrable meas bound f u s
    have g2 : MemLp g 2 := fusedMomentum_memLp meas bound f u s
    let v : SpatialL2 (Site d) := 𝓕⁻ (g2.toLp g)
    have supp : ∀ᵐ p ∂volume, p ∉ P → (𝓕 v : SpatialL2 (Site d)) p = 0 := by
      have er : ⇑(𝓕 v : SpatialL2 (Site d)) =ᵐ[volume] g := by
        dsimp only [v]
        rw [fourier_fourierInv_eq]
        exact g2.coeFn_toLp
      filter_upwards [er] with p he h
      rw [he]
      have zz (i : S) : pocketZero f i p = 0 := by
        have no : p ∉ Ω i.val := fun hm => h (mem_iUnion.mpr ⟨i.val,hm⟩)
        simp [pocketZero,no]
      simp [g,fusedMomentum,zz]
    have e : ‖v‖^2 = ∫ p, ‖g p‖ ^ 2 := by
      change ‖(Lp.fourierTransformₗᵢ (Site d) ℂ).symm (g2.toLp g)‖ ^ 2 = _
      rw [LinearIsometryEquiv.norm_map]
      exact normSq_of_rep _ g2.coeFn_toLp
    have aeq : ‖restrictL2 volume Qᶜ v‖ ^ 2 =
        ∫ x in Aᶜ, ‖fullTaggedWave f R u s x‖ ^ 2 := by
      rw [row_exterior_scaled meas bound A f hR u unit s]
      exact normSq_of_rep _ ((restrictL2_rep _ _ v).trans
        (ae_restrict_of_ae (C182Rank.unitary_eq_classical_inverse_ae g1 g2)))
    have cur := hc v supp
    rw [e,aeq] at cur
    exact cur
  have pr := Finset.sum_le_sum (fun s (_:s∈Finset.univ) => row s)
  have en : (∑ s : Fin k, ∫ p, ‖fusedMomentum f u s p‖^2) = ‖f‖^2 := by
    simpa only [fullTaggedWave_row_energy meas bound f hR u unit] using
      fullTaggedWave_energy meas bound sep f hR u unit
  rw [← Finset.mul_sum, en] at pr
  linarith only [pr,actual_exterior_energy_split S Ω A meas bound sep hA ma hR u unit f]


/-- The literal arbitrary finite tagged aperture at fixed positive radius is
strictly contractive. Uses the checked scalar bounded-band uncertainty on
each actual Fourier row, not a postulated nonzero density or separate law. -/
theorem actual_tagged_strict_contraction (hd : 0 < d) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    {R : ℝ} (hR : 0 < R) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) :
    ‖apertureX u unit S Ω A bound hA R‖ < 1 := by
  obtain ⟨c,c0,c1,hc⟩ := actual_tagged_uniform_deficiency (k:=k) hd S Ω A meas bound sep hA ma
      abound hR
  have rem : 0 ≤ 1-c := sub_nonneg.mpr c1
  have cap : ‖apertureX u unit S Ω A bound hA R‖ ≤ Real.sqrt (1-c) := by
    apply opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro f
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt rem]
    linarith only [hc u unit f]
  exact cap.trans_lt ((Real.sqrt_lt' one_pos).mpr (by linarith only [c0]))

end C182FiniteTag
