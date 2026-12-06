/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Physical.Contraction
public import LeanPool.C182DirectionalRank.C182Physical.Uncertainty
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Strict -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function ContinuousLinearMap C182Rank FourierTransform
open scoped ENNReal ComplexConjugate InnerProductSpace FourierTransform Pointwise
namespace C182TriadOp
open U22V

/-- A positive fixed-aperture floor for a genuine bounded Fourier band,
using only its support, true Haar shifts and their small Fourier phase.
The same constant works on every vector in this band. -/
theorem bounded_band_floor {d : ℕ} (hd : 0 < d) {P A : Set (Site d)}
    (pbound : Bornology.IsBounded P) (abound : Bornology.IsBounded A) (ma : MeasurableSet A) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ v : SpatialL2 (Site d),
      (∀ᵐ p ∂volume, p ∉ P → (𝓕 v : SpatialL2 (Site d)) p = 0) →
      c * ‖v‖^2 ≤ ‖restrictL2 volume Aᶜ v‖^2 := by
  obtain ⟨N,hN⟩ := pbound.exists_norm_le
  obtain ⟨T,hT⟩ := abound.exists_norm_le
  let M := max N 1
  let L := max T 0
  have M0 : 0 < M := zero_lt_one.trans_le (le_max_right N 1)
  have L0 : 0 ≤ L := le_max_right T 0
  let τ := 1 / (64 * Real.pi * M)
  have τ0 : 0 < τ := by dsimp [τ]; positivity
  let e : Site d := EuclideanSpace.single (⟨0,hd⟩:Fin d) 1
  have eu : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one _
  let a := τ • e
  have na : ‖a‖ = τ := by
    simp [a,norm_smul,abs_of_pos τ0,eu]
  obtain ⟨m,hm⟩ := exists_nat_gt (2*L/τ + 1)
  have hm1 : 1 ≤ m := by
    have ht : (1:ℝ) ≤ 2*L/τ + 1 := by linarith only [(by positivity : (0:ℝ) ≤ 2*L/τ)]
    exact_mod_cast ht.trans hm.le
  have far (q : ℕ) (hq : m ≤ q) : 2*L < (q:ℝ)*τ := by
    have h₁ : 2*L/τ < (q:ℝ) :=
      (lt_add_of_pos_right _ one_pos).trans (hm.trans_le (by exact_mod_cast hq))
    exact (div_lt_iff₀ τ0).mp h₁
  have escape (q : ℕ) (hq : m ≤ q) :
      (Aᶜ)ᶜ ⊆ (fun x : Site d => x+(q:ℝ) • a) ⁻¹' Aᶜ := by
    intro x hx
    rw [compl_compl] at hx
    change x + (q:ℝ) • a ∉ A
    intro hs
    have hxL : ‖x‖ ≤ L := (hT x hx).trans (le_max_left _ _)
    have hsL : ‖x + (q:ℝ) • a‖ ≤ L := (hT _ hs).trans (le_max_left _ _)
    have b := norm_sub_le (x + (q:ℝ) • a) x
    rw [add_sub_cancel_left, norm_smul, na, Real.norm_of_nonneg (by positivity)] at b
    linarith only [b,hxL,hsL,far q hq]
  have near (p : Site d) (hp : p ∈ P) : ‖1-translationPhase a p‖≤1/16 := by
    unfold translationPhase
    let w : ℂ := (((2*Real.pi*inner ℝ p a:ℝ):ℂ)*Complex.I)
    have wn : ‖w‖ ≤ 1/32 := by
      have hz : ‖p‖ ≤ M := (hN p hp).trans (le_max_left _ _)
      have hill : |⟪p,a⟫_ℝ| ≤ M*τ := by
        exact (abs_real_inner_le_norm p a).trans (na.symm ▸
          mul_le_mul_of_nonneg_right hz τ0.le)
      dsimp only [w]
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (by positivity : 0≤(2:ℝ)*Real.pi)]
      calc
        _ ≤ 2*Real.pi*(M*τ) := mul_le_mul_of_nonneg_left hill (by positivity)
        _ = 1/32 := by dsimp [τ]; field_simp [Real.pi_ne_zero,M0.ne']; ring
    rw [norm_sub_rev]
    change ‖Complex.exp w-1‖≤1/16
    have b := Complex.norm_exp_sub_one_le (x:=w) (wn.trans (by norm_num))
    linarith only [b,wn]
  let D := 2*(1+(16:ℝ)^m)
  have D0 : 0 < D := by dsimp [D]; positivity
  have D1 : 1 ≤ D := by dsimp [D]; nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤16) m]
  refine ⟨(D⁻¹)^2, pow_pos (inv_pos.mpr D0) _, pow_le_one₀ (inv_nonneg.mpr D0.le)
    (inv_le_one_of_one_le₀ D1), ?_⟩
  intro v supp
  have arc : ∀ᵐ p ∂volume, ‖1-translationPhase a p‖≤1/16 ∨ (𝓕 v : SpatialL2 (Site d)) p=0 := by
    filter_upwards [supp] with p h
    by_cases hp : p ∈ P
    · exact Or.inl (near p hp)
    · exact Or.inr (h hp)
  have h := finite_shift_uncertainty hm1 a ma.compl escape v arc
  have sub : D⁻¹ * ‖v‖ ≤ ‖restrictL2 volume Aᶜ v‖ := by
    rw [inv_mul_eq_div, div_le_iff₀ D0]
    exact h.trans_eq (mul_comm _ _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr D0.le) (norm_nonneg _)) sub 2

/-- Complementary energy under the exact physical angular-Fourier scaling.
The aperture is dilated, not enlarged or substituted by a sample grid. -/
theorem row_exterior_scaled {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (Site d)) (f : H2 (probeMeasure S Ω)) {R : ℝ} (hR : 0 < R)
    (θ : ℝ) (s : Fin 3) :
    (∫ x in Aᶜ, ‖fullTaggedWave f R θ s x‖ ^ 2) =
      ∫ x in ((R/(2*Real.pi)) • A)ᶜ, ‖𝓕⁻ (fusedMomentum f θ s) x‖ ^ 2 := by
  let a := R/(2*Real.pi)
  have a0 : 0 < a := div_pos hR (by positivity)
  let G := fun x : Site d => ‖𝓕⁻ (fusedMomentum f θ s) x‖ ^ 2
  have h (x : Site d) : ‖fullTaggedWave f R θ s x‖ ^ 2 = (a^d) * G (a • x) := by
    rw [fullTaggedWave_repr meas bound, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (pow_nonneg a0.le _)]
  have cm : a • Aᶜ = (a • A)ᶜ := by
    ext z
    simp only [mem_smul_set_iff_inv_smul_mem₀ a0.ne',mem_compl_iff]
  change _ = ∫ x in (a • A)ᶜ, G x
  simp_rw [h]
  rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos _ _ _ a0,
    finrank_euclideanSpace_fin,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ a0.ne'),one_mul,cm]

/-- A **uniform strict Gram deficiency** for the exact original tagged
continuum synthesis at each positive radius and each fixed bounded aperture.
The lower constant is independent of phase and input for these fixed data.
No desired spectral inverse, determinant, or analytical uncertainty estimate
is a premise. This does not give either large-radius paper asymptotic rate. -/
theorem actual_tagged_uniform_deficiency {d : ℕ} (hd : 0 < d) (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (θ : ℝ) (f : H2 (probeMeasure S Ω)),
      c * ‖f‖^2 ≤ ‖f‖^2 - ‖taggedFourierX S Ω A bound hA R θ f‖^2 := by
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
  intro θ f
  have row (s : Fin 3) :
      c * (∫ p, ‖fusedMomentum f θ s p‖^2) ≤
        ∫ x in Aᶜ, ‖fullTaggedWave f R θ s x‖^2 := by
    let g := fusedMomentum f θ s
    have g1 : Integrable g := fusedMomentum_integrable meas bound f θ s
    have g2 : MemLp g 2 := fusedMomentum_memLp meas bound f θ s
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
        ∫ x in Aᶜ, ‖fullTaggedWave f R θ s x‖ ^ 2 := by
      rw [row_exterior_scaled meas bound A f hR θ s]
      exact normSq_of_rep _ ((restrictL2_rep _ _ v).trans
        (ae_restrict_of_ae (C182Rank.unitary_eq_classical_inverse_ae g1 g2)))
    have cur := hc v supp
    rw [e,aeq] at cur
    exact cur
  have pr := Finset.sum_le_sum (fun s (_:s∈Finset.univ) => row s)
  have en : (∑ s : Fin 3, ∫ p, ‖fusedMomentum f θ s p‖^2) = ‖f‖^2 := by
    simpa only [fullTaggedWave_row_energy meas bound f hR θ] using
      fullTaggedWave_energy meas bound sep f hR θ
  rw [← Finset.mul_sum, en] at pr
  linarith only [pr,actual_exterior_energy_split S Ω A meas bound sep hA ma hR θ f]

/-- Uniform strict operator-norm bound on every actual triad phase,
and thus on its singleton specializations as well. -/
theorem actual_tagged_strict_contraction {d : ℕ} (hd : 0 < d) (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    {R : ℝ} (hR : 0 < R) :
    ∃ U : ℝ, U < 1 ∧ ∀ θ, ‖taggedFourierX S Ω A bound hA R θ‖ ≤ U := by
  obtain ⟨c,c0,c1,hc⟩ := actual_tagged_uniform_deficiency hd S Ω A meas bound sep hA ma abound hR
  have rem : 0 ≤ 1-c := sub_nonneg.mpr c1
  refine ⟨Real.sqrt (1-c), (Real.sqrt_lt' one_pos).mpr (by linarith only [c0]), ?_⟩
  intro θ
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt rem]
  linarith only [hc θ f]

/-- The literal Gram deficiency is invertible as a bounded operator
at every fixed positive radius, without a Fredholm determinant premise. -/
theorem actual_tagged_deficiency_isUnit {d : ℕ} (hd : 0 < d) (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    let X := taggedFourierX S Ω A bound hA R θ
    IsUnit (1 - X.adjoint.comp X) := by
  obtain ⟨U,U1,hU⟩ := actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma abound hR
  let X := taggedFourierX S Ω A bound hA R θ
  have hx : ‖X‖ < 1 := (hU θ).trans_lt U1
  change IsUnit (1 - X.adjoint.comp X)
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_adjoint_comp_self]
  simpa only [pow_two,one_mul] using pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero

end C182TriadOp
