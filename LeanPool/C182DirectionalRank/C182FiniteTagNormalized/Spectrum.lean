/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
public import LeanPool.C182DirectionalRank.C182Normalized.Factor
import all LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
import all LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency
import LeanPool.C182DirectionalRank.C182LargeR.Normalized
import LeanPool.C182DirectionalRank.C182Rank.FourierRepresentative
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Literal normalized exterior B of C182, printed §3, on the same
arbitrary finite marked continuum aperture. This is not the still-open
transfer of its trace to the physical excess void logarithm. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set ContinuousLinearMap FourierTransform
open scoped CStarAlgebra ENNReal FourierTransform InnerProductSpace Pointwise
namespace C182FiniteTag
open C182TriadOp C182LargeR C182Rank
variable {d m k : ℕ}

/-- Orthogonal decomposition of the detector space by pocket mark. -/
def actualTagBlocks (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) :
    MarkedBlocks (ι:=S) (H:=H2 (probeMeasure S Ω)) where
  P := markProj
  selfAdjoint := markProj_selfAdjoint
  mul_eq := fun i j => markProj_mul i j
  sum_eq_one := sum_markProj

/-- Physical detector covariance obtained from the aperture synthesis. -/
def actualModeCovariance (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤) (R : ℝ) :
    H2 (probeMeasure S Ω) →L[ℂ] H2 (probeMeasure S Ω) :=
  let X := apertureX u unit S Ω A bound hA R
  X.adjoint.comp X

/-- The covariance Gram normalized relative to its mark-diagonal blocks. -/
def actualNormalizedB (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤) (R : ℝ) :
    H2 (probeMeasure S Ω) →L[ℂ] H2 (probeMeasure S Ω) :=
  (actualTagBlocks S Ω).normalizedGram (actualModeCovariance u unit S Ω A bound hA R)

private theorem raw_actual_exterior_form (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) {R : ℝ} (hR : 0 < R)
    (f : H2 (probeMeasure S Ω)) :
    (⟪f,(1-actualModeCovariance u unit S Ω A bound hA R) f⟫_ℂ).re =
       ∑ s : Fin k, ∫ x in Aᶜ, ‖fullTaggedWave f R u s x‖^2 := by
  let X := apertureX u unit S Ω A bound hA R
  have expart := actual_exterior_energy_split S Ω A meas bound sep hA ma hR u unit f
  have hK := X.apply_norm_sq_eq_inner_adjoint_right f
  change ‖X f‖^2 = (⟪f,X.adjoint (X f)⟫_ℂ).re at hK
  change (⟪f,f-X.adjoint (X f)⟫_ℂ).re = _
  have hf : (⟪f,f⟫_ℂ).re = ‖f‖^2 := by
    change RCLike.re ⟪f,f⟫_ℂ = _
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) f).symm
  rw [inner_sub_right,Complex.sub_re,← hK,hf]
  linarith only [expart]

private theorem raw_actual_shift_floor (hd : 0 < d) (u : Tags m k)
    (unit : ∀ i, ‖u i‖ = 1) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) {M L R : ℝ}
    (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hP : ∀ p ∈ ⋃ i, Ω i, ‖p‖ ≤ M) (hT : ∀ x ∈ A, ‖x‖ ≤ (2 * Real.pi) * L)
    (hR1 : 1 ≤ R) (f : H2 (probeMeasure S Ω)) :
    Real.exp (-(shiftRate M L)*R)*‖f‖^2 ≤
      (⟪f,(1-actualModeCovariance u unit S Ω A bound hA R) f⟫_ℂ).re := by
  let P := ⋃ i, Ω i
  have hR : 0 < R := zero_lt_one.trans_le hR1
  let a := R/(2*Real.pi)
  have a0 : 0 < a := div_pos hR (by positivity)
  let Q := a • A
  have qr : Q = (fun z : Site d => a⁻¹ • z) ⁻¹' A := by
    ext z
    exact mem_smul_set_iff_inv_smul_mem₀ a0.ne' A z
  have mq : MeasurableSet Q := by
    rw [qr]
    exact ma.preimage (continuous_const_smul _).measurable
  have hQ (x : Site d) (hx : x ∈ Q) : ‖x‖ ≤ L*R := by
    rw [qr] at hx
    change a⁻¹ • x ∈ A at hx
    have eq : a • (a⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ a0.ne',one_smul]
    calc
      _ = a*‖a⁻¹ • x‖ := by
        have hn := norm_smul a (a⁻¹ • x)
        rw [eq,Real.norm_of_nonneg a0.le] at hn
        exact hn
      _ ≤ a * ((2*Real.pi)*L) := mul_le_mul_of_nonneg_left (hT _ hx) a0.le
      _ = L*R := by dsimp [a]; field_simp [Real.pi_ne_zero]
  have row (s : Fin k) :
      Real.exp (-(shiftRate M L)*R) * (∫ p, ‖fusedMomentum f u s p‖^2) ≤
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
    have cur := finite_shift_exponential_floor hd hM hL hR1 hP hQ mq v supp
    rw [e,aeq] at cur
    exact cur
  have pr := Finset.sum_le_sum (fun s (_:s∈Finset.univ) => row s)
  have en : (∑ s : Fin k, ∫ p, ‖fusedMomentum f u s p‖^2) = ‖f‖^2 := by
    simpa only [fullTaggedWave_row_energy meas bound f hR u unit] using
      fullTaggedWave_energy meas bound sep f hR u unit
  rw [← Finset.mul_sum, en] at pr
  rw [raw_actual_exterior_form u unit S Ω A meas bound sep hA ma hR f]
  exact pr

/-- Literal CFC-whitened exterior form B on arbitrary finite physical
tags, with the printed uniform-in-R exponential spectral floor. One
shape exponent works for all unit tags and selected subsets. -/
theorem actual_normalized_native_floor (hd : 0 < d)
    (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ (S : Finset (Fin m))
      (u : Tags m k) (unit : ∀ i, ‖u i‖=1),
      let K := actualModeCovariance u unit S Ω A bound hA R
      let W := (actualTagBlocks S Ω).blockInverseRoot K
      let B := actualNormalizedB u unit S Ω A bound hA R
      (∀ f : H2 (probeMeasure S Ω), (⟪f,B f⟫_ℂ).re =
        ∑ s : Fin k, ∫ x in Aᶜ, ‖fullTaggedWave (W f) R u s x‖^2) ∧
      algebraMap ℝ (H2 (probeMeasure S Ω) →L[ℂ] H2 (probeMeasure S Ω))
        (Real.exp (-C*R)) ≤ B ∧
      ∀ x ∈ spectrum ℝ B, Real.exp (-C*R) ≤ x := by
  obtain ⟨N,hN⟩ := (Bornology.isBounded_iUnion.mpr bound).exists_norm_le
  obtain ⟨T,hT⟩ := abound.exists_norm_le
  let M := max N 1
  let L := max T 0 / (2*Real.pi)
  have hM : 1 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := div_nonneg (le_max_right _ _) (by positivity)
  have hP (p : Site d) (hp : p ∈ ⋃ i, Ω i) : ‖p‖ ≤ M := (hN p hp).trans (le_max_left _ _)
  have hA' (x : Site d) (hx : x ∈ A) : ‖x‖ ≤ (2*Real.pi)*L := by
    have e : (2*Real.pi)*L = max T 0 := by dsimp [L]; field_simp [Real.pi_ne_zero]
    rw [e]
    exact (hT x hx).trans (le_max_left _ _)
  refine ⟨shiftRate M L,shiftRate_pos hM hL,?_⟩
  intro R hR1 S u unit
  have hR : 0<R := zero_lt_one.trans_le hR1
  let K := actualModeCovariance u unit S Ω A bound hA R
  let W := (actualTagBlocks S Ω).blockInverseRoot K
  let X := apertureX u unit S Ω A bound hA R
  have hK : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hn : ‖K‖ < 1 := by
    change ‖X.adjoint.comp X‖ < 1
    rw [norm_adjoint_comp_self]
    simpa only [pow_two,one_mul] using
      (pow_lt_pow_left₀ (actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma abound hR
          u unit)
        (norm_nonneg _) two_ne_zero)
  have Wself : W.adjoint = W := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  refine ⟨fun f => ?_,?_⟩
  · change (⟪f,W ((1-K) (W f))⟫_ℂ).re = _
    rw [← Wself,adjoint_inner_right,Wself]
    exact raw_actual_exterior_form u unit S Ω A meas bound sep hA ma hR (W f)
  · exact whitened_lower_from_raw (actualTagBlocks S Ω) K hK hn (Real.exp_pos _).le
      (raw_actual_shift_floor hd u unit S Ω A meas bound sep hA ma hM hL hP hA' hR1)

end C182FiniteTag
