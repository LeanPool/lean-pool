/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41InputLog

/-!
# Loewner bounds for noisy preparation

Compare noisy preparations before lifting the qubit matrices to helper blocks.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace C149.DRE41.NoisyOutputOrder
variable {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

/-- B is bounded above and below by positive fixed scalar multiples of A. -/
def Comparable (A B : Matrix H H ℂ) : Prop :=
  ∃ l : ℝ, 0 < l ∧ ∃ u : ℝ, 0 < u ∧ l • A ≤ B ∧ B ≤ u • A

omit [Fintype H] [DecidableEq H] in
theorem real_scale_mono {A B : Matrix H H ℂ} {t : ℝ}
    (ht : 0 ≤ t) (h : A ≤ B) : t • A ≤ t • B := by
  change (t • B - t • A).PosSemidef
  simpa only [smul_sub] using h.smul ht

omit [Fintype H] [DecidableEq H] in
theorem real_scalar_mono {A : Matrix H H ℂ} (hA : A.PosSemidef)
    {s t : ℝ} (h : s ≤ t) : s • A ≤ t • A := by
  change (t • A - s • A).PosSemidef
  simpa only [sub_smul] using hA.smul (sub_nonneg.mpr h)

omit [DecidableEq H] [Fintype J] [DecidableEq J] in
theorem matrix_congruence_mono {A B : Matrix H H ℂ} (h : A ≤ B)
    (V : Matrix J H ℂ) : V * A * Vᴴ ≤ V * B * Vᴴ := by
  change (V * B * Vᴴ - V * A * Vᴴ).PosSemidef
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.mul_mul_conjTranspose_same V

omit [Fintype H] [DecidableEq H] in
theorem comparable_refl (A : Matrix H H ℂ) : Comparable A A := by
  exact ⟨1, by norm_num, 1, by norm_num, by simp, by simp⟩

omit [Fintype H] [DecidableEq H] in
theorem comparable_trans {A B C : Matrix H H ℂ}
    (hAB : Comparable A B) (hBC : Comparable B C) : Comparable A C := by
  rcases hAB with ⟨l, hl, u, hu, hlo, hhi⟩
  rcases hBC with ⟨l', hl', u', hu', hlo', hhi'⟩
  refine ⟨l'*l, mul_pos hl' hl, u'*u, mul_pos hu' hu, ?_, ?_⟩
  · simpa only [smul_smul] using (real_scale_mono hl'.le hlo).trans hlo'
  · simpa only [smul_smul] using hhi'.trans (real_scale_mono hu'.le hhi)

omit [Fintype H] [DecidableEq H] in
theorem comparable_symm {A B : Matrix H H ℂ}
    (hAB : Comparable A B) : Comparable B A := by
  rcases hAB with ⟨l, hl, u, hu, hlo, hhi⟩
  refine ⟨u⁻¹, inv_pos.mpr hu, l⁻¹, inv_pos.mpr hl, ?_, ?_⟩
  · simpa only [smul_smul, inv_mul_cancel₀ hu.ne', one_smul] using
      real_scale_mono (inv_nonneg.mpr hu.le) hhi
  · simpa only [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] using
      real_scale_mono (inv_nonneg.mpr hl.le) hlo

omit [DecidableEq H] [Fintype J] [DecidableEq J] in
theorem comparable_congruence {A B : Matrix H H ℂ}
    (hAB : Comparable A B) (V : Matrix J H ℂ) :
    Comparable (V*A*Vᴴ) (V*B*Vᴴ) := by
  rcases hAB with ⟨l, hl, u, hu, hlo, hhi⟩
  exact ⟨l, hl, u, hu,
    by simpa only [Matrix.mul_smul, Matrix.smul_mul] using matrix_congruence_mono hlo V,
    by simpa only [Matrix.mul_smul, Matrix.smul_mul] using matrix_congruence_mono hhi V⟩

omit [Fintype H] [DecidableEq H] in
theorem comparable_add {A B C D : Matrix H H ℂ}
    (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hAB : Comparable A B) (hCD : Comparable C D) : Comparable (A+C) (B+D) := by
  rcases hAB with ⟨l, hl, u, hu, hlo, hhi⟩
  rcases hCD with ⟨l', hl', u', hu', hlo', hhi'⟩
  refine ⟨min l l', lt_min hl hl', max u u', lt_max_of_lt_left hu, ?_, ?_⟩
  · simpa only [smul_add] using add_le_add
      ((real_scalar_mono hA (min_le_left _ _)).trans hlo)
      ((real_scalar_mono hC (min_le_right _ _)).trans hlo')
  · simpa only [smul_add] using add_le_add
      (hhi.trans (real_scalar_mono hA (le_max_left _ _)))
      (hhi'.trans (real_scalar_mono hC (le_max_right _ _)))

private theorem norm_order {D : Matrix H H ℂ} (hD : D.IsHermitian)
    {r : ℝ} (hn : ‖D‖ ≤ r) :
    -r • (1 : Matrix H H ℂ) ≤ D ∧ D ≤ r • (1 : Matrix H H ℂ) := by
  have hs : ‖D‖ • (1 : Matrix H H ℂ) ≤ r • (1 : Matrix H H ℂ) :=
    real_scalar_mono Matrix.PosSemidef.one hn
  have hlo := hD.isSelfAdjoint.neg_algebraMap_norm_le_self
  have hhi := hD.isSelfAdjoint.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hlo hhi
  exact ⟨(by simpa only [neg_smul] using (neg_le_neg hs).trans hlo), hhi.trans hs⟩

/-- The preparation comparison uses the actual norm error and faithful floor.
It imposes no commutation or common preparation shape. -/
theorem preparation_sandwich {P σ : Matrix H H ℂ} {δ κ K : ℝ}
    (hP : P.PosSemidef) (hσ : σ.PosSemidef)
    (hδ : 0 ≤ δ) (hκ : 0 < κ) (hK : 0 < K)
    (hfloor : (κ * δ) • (1 : Matrix H H ℂ) ≤ σ)
    (hnorm : ‖σ - P‖ ≤ K * δ) :
    (κ/(κ+K+1)) • (P+δ • (1 : Matrix H H ℂ)) ≤ σ ∧
    σ ≤ (1+K) • (P+δ • (1 : Matrix H H ℂ)) := by
  have hn := norm_order (hσ.isHermitian.sub hP.isHermitian) hnorm
  have hLo : (σ - P+(K * δ) • (1 : Matrix H H ℂ)).PosSemidef := by
    have h := hn.1
    change (σ - P-(-(K * δ) • (1 : Matrix H H ℂ))).PosSemidef at h
    simpa only [neg_smul, sub_neg_eq_add] using h
  have hHi : (P+(K * δ) • (1 : Matrix H H ℂ)-σ).PosSemidef := by
    have h := hn.2
    change ((K * δ) • (1 : Matrix H H ℂ)-(σ - P)).PosSemidef at h
    convert h using 1
    abel
  have hκ0 : κ+K+1 ≠ 0 := by positivity
  constructor
  · have hcert := (hLo.smul (div_nonneg hκ.le (by positivity : 0 ≤ κ+K+1))).add
      (hfloor.smul (div_nonneg (by positivity : 0 ≤ K+1) (by positivity : 0 ≤ κ+K+1)))
    have hsum : κ/(κ+K+1)+(K+1)/(κ+K+1)=1 := by
      field_simp
      ring
    have hδeq : (κ/(κ+K+1))*(K * δ)-((K+1)/(κ+K+1))*(κ * δ) =
        -(κ/(κ+K+1))*δ := by ring
    have he : (κ/(κ+K+1)) • (σ - P+(K * δ) • (1 : Matrix H H ℂ))+
        ((K+1)/(κ+K+1)) • (σ-(κ * δ) • (1 : Matrix H H ℂ)) =
        (κ/(κ+K+1)+(K+1)/(κ+K+1)) • σ-(κ/(κ+K+1)) • P+
          ((κ/(κ+K+1))*(K * δ)-((K+1)/(κ+K+1))*(κ * δ)) • 1 := by module
    rw [he, hsum, hδeq] at hcert
    change (σ-(κ/(κ+K+1)) • (P+δ • (1 : Matrix H H ℂ))).PosSemidef
    convert hcert using 1
    module
  · have hcert := (hHi.add (hP.smul hK.le)).add
      (Matrix.PosSemidef.one.smul hδ)
    change ((1+K) • (P+δ • (1 : Matrix H H ℂ))-σ).PosSemidef
    convert hcert using 1
    module

/-- Sum coordinates for the actual qubit/helper tensor product. -/
def coordinate : H ⊕ H → Fin 2 × H := Sum.elim (fun i => (0,i)) (fun i => (1,i))

/-- Express the qubit-helper tensor product in sum coordinates. -/
def lift (σ : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix H H ℂ) :
    Matrix (H ⊕ H) (H ⊕ H) ℂ := (σ ⊗ₖ A).submatrix coordinate coordinate

omit [Fintype H] [DecidableEq H] in
theorem lift_posSemidef {σ : Matrix (Fin 2) (Fin 2) ℂ} {A : Matrix H H ℂ}
    (hσ : σ.PosSemidef) (hA : A.PosSemidef) : (lift σ A).PosSemidef :=
  (hσ.kronecker hA).submatrix coordinate

omit [Fintype H] [DecidableEq H] in
theorem lift_left_mono {σ ρ : Matrix (Fin 2) (Fin 2) ℂ}
    {A : Matrix H H ℂ} (h : σ ≤ ρ) (hA : A.PosSemidef) : lift σ A ≤ lift ρ A := by
  change (lift ρ A-lift σ A).PosSemidef
  convert lift_posSemidef h hA using 1
  ext i j
  simp only [lift, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    sub_mul]

omit [Fintype H] [DecidableEq H] in
theorem lift_left_smul (r : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix H H ℂ) : lift (r • σ) A = r • lift σ A := by
  ext i j
  simp [lift, Matrix.kroneckerMap_apply, mul_assoc]

omit [Fintype H] [DecidableEq H] in
theorem lift_left_add (σ ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix H H ℂ) : lift (σ+ρ) A = lift σ A+lift ρ A := by
  ext i j
  simp [lift, Matrix.kroneckerMap_apply, add_mul]

omit [Fintype H] [DecidableEq H] in
theorem lift_right_add (σ : Matrix (Fin 2) (Fin 2) ℂ)
    (A B : Matrix H H ℂ) : lift σ (A+B) = lift σ A+lift σ B := by
  ext i j
  simp [lift, Matrix.kroneckerMap_apply, mul_add]

omit [Fintype H] [DecidableEq H] in
theorem lift_right_smul (r : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix H H ℂ) : lift σ (r • A) = r • lift σ A := by
  ext i j
  simp [lift, Matrix.kroneckerMap_apply, mul_left_comm]

/-- The actual noisy measure/prepare output on pinched helper blocks. -/
def preparedOutput (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ) (A₀ A₁ : Matrix H H ℂ) :
    Matrix (H ⊕ H) (H ⊕ H) ℂ := lift σ₀ A₀+lift σ₁ A₁

omit [Fintype H] [DecidableEq H] in
/-- Arbitrary preparation shapes are compared uniformly before any frame algebra. -/
theorem preparedOutput_sandwich {P₀ P₁ σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ}
    {A₀ A₁ : Matrix H H ℂ} {δ₀ δ₁ κ K : ℝ}
    (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef)
    (hσ₀ : σ₀.PosSemidef) (hσ₁ : σ₁.PosSemidef)
    (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁) (hκ : 0 < κ) (hK : 0 < K)
    (hf₀ : (κ * δ₀) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀)
    (hf₁ : (κ * δ₁) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁)
    (hn₀ : ‖σ₀ - P₀‖ ≤ K * δ₀) (hn₁ : ‖σ₁ - P₁‖ ≤ K * δ₁) :
    (κ/(κ+K+1)) • (preparedOutput P₀ P₁ A₀ A₁+
      lift 1 (δ₀ • A₀+δ₁ • A₁)) ≤ preparedOutput σ₀ σ₁ A₀ A₁ ∧
    preparedOutput σ₀ σ₁ A₀ A₁ ≤ (1+K) • (preparedOutput P₀ P₁ A₀ A₁+
      lift 1 (δ₀ • A₀+δ₁ • A₁)) := by
  have h₀ := preparation_sandwich hP₀ hσ₀ hδ₀ hκ hK hf₀ hn₀
  have h₁ := preparation_sandwich hP₁ hσ₁ hδ₁ hκ hK hf₁ hn₁
  have he : lift (P₀+δ₀ • 1) A₀+lift (P₁+δ₁ • 1) A₁ =
      preparedOutput P₀ P₁ A₀ A₁+lift 1 (δ₀ • A₀+δ₁ • A₁) := by
    simp only [lift_left_add, lift_left_smul, lift_right_add, lift_right_smul,
      preparedOutput]
    abel
  constructor
  · have h := add_le_add (lift_left_mono h₀.1 hA₀) (lift_left_mono h₁.1 hA₁)
    simpa only [lift_left_smul, ← smul_add, he, preparedOutput] using h
  · have h := add_le_add (lift_left_mono h₀.2 hA₀) (lift_left_mono h₁.2 hA₁)
    simpa only [lift_left_smul, ← smul_add, he, preparedOutput] using h



end C149.DRE41.NoisyOutputOrder
