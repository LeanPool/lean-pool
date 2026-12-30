/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Normalized.Actual
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Floor -/

@[expose] public section
noncomputable section

open MeasureTheory Set ContinuousLinearMap C182Rank U22P FourierTransform
open scoped FourierTransform InnerProductSpace ENNReal ComplexConjugate Pointwise CStarAlgebra
namespace C182LargeR

open C182TriadOp U22V


/-- The explicit normalization cost of the native Fourier shift filter.
M bounds the fixed band, and L·R bounds the dilated aperture. -/
def shiftRate (M L : ℝ) : ℝ :=
  (4*L*(64*Real.pi*M)+5)*Real.log 16

theorem shiftRate_pos {M L : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) : 0 < shiftRate M L := by
  unfold shiftRate
  have h : 0 ≤ 4*L*(64*Real.pi*M) := by positivity
  exact mul_pos (by linarith only [h]) (Real.log_pos (by norm_num))

/-- Track the cutoff witness in the checked finite-shift uncertainty proof.
The same explicit constant works for all R≥1 and all supported vectors. -/
theorem finite_shift_exponential_floor {d : ℕ} (hd : 0 < d) {M L R : ℝ}
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R) {P A : Set (Site d)}
    (hP : ∀ p ∈ P, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L * R)
    (ma : MeasurableSet A) (v : SpatialL2 (Site d))
    (supp : ∀ᵐ p ∂volume, p ∉ P → (𝓕 v : SpatialL2 (Site d)) p = 0) :
    Real.exp (-(shiftRate M L)*R) * ‖v‖^2 ≤ ‖restrictL2 volume Aᶜ v‖^2 := by
  have M0 : 0 < M := zero_lt_one.trans_le hM
  let τ := 1 / (64 * Real.pi * M)
  have τ0 : 0 < τ := by dsimp [τ]; positivity
  let e : Site d := EuclideanSpace.single (⟨0,hd⟩:Fin d) 1
  have eu : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one _
  let a := τ • e
  have na : ‖a‖ = τ := by
    simp [a,norm_smul,abs_of_pos τ0,eu]
  let r := 2*(L*R)/τ + 1
  have r1 : 1 ≤ r := le_add_of_nonneg_left (by positivity)
  let m := ⌈r⌉₊
  have hm_low : r ≤ (m:ℝ) := Nat.le_ceil _
  have hm_high : (m:ℝ) < r+1 := Nat.ceil_lt_add_one (zero_le_one.trans r1)
  have hm1 : 1 ≤ m := by exact_mod_cast r1.trans hm_low
  have far (q : ℕ) (hq : m ≤ q) : 2*(L*R) < (q:ℝ)*τ := by
    have qcast : (m:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
    have e : 2*(L*R)/τ < (q:ℝ) := by
      dsimp only [r] at hm_low
      linarith only [hm_low,qcast]
    exact (div_lt_iff₀ τ0).mp e
  have escape (q : ℕ) (hq : m ≤ q) :
      (Aᶜ)ᶜ ⊆ (fun x : Site d => x+(q:ℝ) • a) ⁻¹' Aᶜ := by
    intro x hx
    rw [compl_compl] at hx
    change x + (q:ℝ) • a ∉ A
    intro hs
    have hxL := hA x hx
    have hsL := hA (x+(q:ℝ) • a) hs
    have b := norm_sub_le (x + (q:ℝ) • a) x
    rw [add_sub_cancel_left, norm_smul, na, Real.norm_of_nonneg (by positivity)] at b
    linarith only [b,hxL,hsL,far q hq]
  have near (p : Site d) (hp : p ∈ P) : ‖1-translationPhase a p‖≤1/16 := by
    unfold translationPhase
    let w : ℂ := (((2*Real.pi*inner ℝ p a:ℝ):ℂ)*Complex.I)
    have wn : ‖w‖ ≤ 1/32 := by
      have hill : |⟪p,a⟫_ℝ| ≤ M*τ := by
        exact (abs_real_inner_le_norm p a).trans (na.symm ▸
          mul_le_mul_of_nonneg_right (hP p hp) τ0.le)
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
  have arc : ∀ᵐ p ∂volume, ‖1-translationPhase a p‖≤1/16 ∨ (𝓕 v : SpatialL2 (Site d)) p=0 := by
    filter_upwards [supp] with p h
    by_cases hp : p ∈ P
    · exact Or.inl (near p hp)
    · exact Or.inr (h hp)
  have h := finite_shift_uncertainty hm1 a ma.compl escape v arc
  have sub : D⁻¹ * ‖v‖ ≤ ‖restrictL2 volume Aᶜ v‖ := by
    rw [inv_mul_eq_div, div_le_iff₀ D0]
    exact h.trans_eq (mul_comm _ _)
  have hD16 : D ≤ 4*(16:ℝ)^m := by
    have hm16 : (1:ℝ) ≤ 16^m := one_le_pow₀ (by norm_num)
    dsimp only [D]
    linarith only [hm16]
  have hr_exp : (2*(m:ℝ)+1)*Real.log 16 ≤ shiftRate M L * R := by
    have hm_upper : (m:ℝ) ≤ 2*(L*R)*(64*Real.pi*M)+2 := by
      dsimp only [r,τ] at hm_high
      rw [div_div_eq_mul_div,div_one] at hm_high
      linarith only [hm_high]
    have hl : 2*(m:ℝ)+1 ≤ (4*L*(64*Real.pi*M)+5)*R := by nlinarith only [hm_upper,hR]
    unfold shiftRate
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hl (Real.log_pos (by norm_num)).le
  have he : D^2 ≤ Real.exp (shiftRate M L * R) := by
    calc
      _ ≤ (4*(16:ℝ)^m)^2 := pow_le_pow_left₀ D0.le hD16 _
      _ = (16:ℝ)^(2*m+1) := by
        rw [pow_add,pow_one,mul_pow,← pow_mul, Nat.mul_comm m 2]; norm_num; ring
      _ = Real.exp ((2*(m:ℝ)+1)*Real.log 16) := by
        rw [show 2*(m:ℝ)+1 = ((2*m+1:ℕ):ℝ) by push_cast; ring,
          Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr hr_exp
  have hcoeff : Real.exp (-(shiftRate M L)*R) ≤ (D⁻¹)^2 := by
    rw [neg_mul,Real.exp_neg,inv_pow]
    exact inv_anti₀ (pow_pos D0 _) he
  calc
    _ ≤ (D⁻¹)^2*‖v‖^2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    _ = (D⁻¹*‖v‖)^2 := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr D0.le) (norm_nonneg _)) sub _


/-- Explicit radius law for the exact original reflected-band deficiency.
One M bounds the fixed pockets, and 2π L bounds the fixed aperture.
The same rate works for all phases and original tag subsets. -/
theorem original_native_deficiency_exp_floor_of_bounds {d : ℕ} (hd : 0 < d)
    {Ω : Fin 3 → Set (Site d)} {A : Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) {M L R : ℝ}
    (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hP : ∀ p ∈ ⋃ i, Ω i, ‖p‖ ≤ M) (hT : ∀ x ∈ A, ‖x‖ ≤ (2 * Real.pi) * L)
    (hR1 : 1 ≤ R) (S : Finset (Fin 3)) (θ : ℝ) (f : H2 (probeMeasure S Ω)) :
    let X := taggedFourierX S Ω A bound hA R θ
    Real.exp (-(shiftRate M L)*R)*‖f‖^2 ≤ (⟪f,f-X.adjoint (X f)⟫_ℂ).re := by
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
  have row (s : Fin 3) :
      Real.exp (-(shiftRate M L)*R) * (∫ p, ‖fusedMomentum f θ s p‖^2) ≤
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
    have cur := finite_shift_exponential_floor hd hM hL hR1 hP hQ mq v supp
    rw [e,aeq] at cur
    exact cur
  have pr := Finset.sum_le_sum (fun s (_:s∈Finset.univ) => row s)
  have en : (∑ s : Fin 3, ∫ p, ‖fusedMomentum f θ s p‖^2) = ‖f‖^2 := by
    simpa only [fullTaggedWave_row_energy meas bound f hR θ] using
      fullTaggedWave_energy meas bound sep f hR θ
  rw [← Finset.mul_sum, en] at pr
  dsimp only
  rw [actual_deficiency_form_eq_exterior S Ω A meas bound sep hA ma hR θ f]
  exact pr


/-- The exact bound with the fixed shape bounds determined from boundedness. -/
theorem original_native_deficiency_exp_floor {d : ℕ} (hd : 0 < d)
    {Ω : Fin 3 → Set (Site d)} {A : Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ (S : Finset (Fin 3)) (θ : ℝ)
      (f : H2 (probeMeasure S Ω)),
        let X := taggedFourierX S Ω A bound hA R θ
        Real.exp (-C*R)*‖f‖^2 ≤ (⟪f,f-X.adjoint (X f)⟫_ℂ).re := by
  have bp : Bornology.IsBounded (⋃ i, Ω i) := Bornology.isBounded_iUnion.mpr bound
  obtain ⟨N,hN⟩ := bp.exists_norm_le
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
  exact ⟨shiftRate M L,shiftRate_pos hM hL,
    fun R hR S θ f => original_native_deficiency_exp_floor_of_bounds hd meas bound sep
      hA ma hM hL hP hA' hR S θ f⟩

end C182LargeR
