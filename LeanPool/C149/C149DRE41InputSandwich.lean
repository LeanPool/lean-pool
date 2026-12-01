/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41PhysicalWitness

/-!
# Schur gap and input sandwich

The results establish a fixed Schur gap and a Loewner sandwich for the
physical high blocks.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

namespace C149.DRE41.InputSandwich

variable {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

/-- Orthogonal complement of an ordinary orthonormal frame. -/
def complement (U : Matrix H J ℂ) : Matrix H H ℂ := 1 - U * Uᴴ

/-- Physical low-frame left dual. -/
def dual (τ : Matrix H H ℂ) (U : Matrix H J ℂ) : Matrix H J ℂ :=
  τ * U * (Uᴴ * τ * U)⁻¹

/-- The unperturbed physical high matrix. -/
def schurHigh (τ : Matrix H H ℂ) (U : Matrix H J ℂ) : Matrix H H ℂ :=
  τ - dual τ U * (Uᴴ * τ * U) * (dual τ U)ᴴ

omit [DecidableEq H] in
private theorem frame_projection (U : Matrix H J ℂ) (hU : Uᴴ * U = 1) :
    IsStarProjection (U * Uᴴ) := by
  refine isStarProjection_iff'.2 ⟨?_, ?_⟩
  · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U Uᴴ, hU, Matrix.one_mul]
  · change (U * Uᴴ)ᴴ = U * Uᴴ
    simp

theorem complement_posSemidef (U : Matrix H J ℂ) (hU : Uᴴ * U = 1) :
    (complement U).PosSemidef := by
  exact ((frame_projection U hU).one_sub.nonneg).posSemidef

private theorem complement_idem (U : Matrix H J ℂ) (hU : Uᴴ * U = 1) :
    complement U * complement U = complement U :=
  ((frame_projection U hU).one_sub).isIdempotentElem

omit [DecidableEq H] in
theorem dual_leftInverse {τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    (hG : (Uᴴ * τ * U).PosDef) : Uᴴ * dual τ U = 1 := by
  let : Invertible (Uᴴ * τ * U) :=
    Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
  simpa only [dual, ← Matrix.mul_assoc] using Matrix.mul_inv_of_invertible (Uᴴ * τ * U)

omit [DecidableEq H] in
private theorem dual_mul_gram {τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    (hG : (Uᴴ * τ * U).PosDef) : dual τ U * (Uᴴ * τ * U) = τ * U := by
  let : Invertible (Uᴴ * τ * U) :=
    Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
  unfold dual
  rw [Matrix.mul_assoc (τ * U) _ _, Matrix.inv_mul_of_invertible, Matrix.mul_one]

omit [DecidableEq H] in
private theorem gram_mul_dualStar {τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    (hτ : τ.IsHermitian) (hG : (Uᴴ * τ * U).PosDef) :
    (Uᴴ * τ * U) * (dual τ U)ᴴ = Uᴴ * τ := by
  have h := congrArg Matrix.conjTranspose (dual_mul_gram hG)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hτ.eq, hG.isHermitian.eq] using h

theorem schurHigh_factor {τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    (hτ : τ.IsHermitian) (hG : (Uᴴ * τ * U).PosDef) :
    schurHigh τ U = (1 - dual τ U * Uᴴ) * τ * (1 - dual τ U * Uᴴ)ᴴ := by
  let L := dual τ U
  have hleft : L * (Uᴴ * τ) = L * (Uᴴ * τ * U) * Lᴴ := by
    calc
      L * (Uᴴ * τ) = L * ((Uᴴ * τ * U) * Lᴴ) :=
        congrArg (fun A : Matrix J H ℂ => L * A) (gram_mul_dualStar hτ hG).symm
      _ = L * (Uᴴ * τ * U) * Lᴴ := (Matrix.mul_assoc _ _ _).symm
  have hright : τ * U * Lᴴ = L * (Uᴴ * τ * U) * Lᴴ := by
    rw [dual_mul_gram hG]
  unfold schurHigh
  change τ - L * (Uᴴ * τ * U) * Lᴴ = (1 - L * Uᴴ) * τ * (1 - L * Uᴴ)ᴴ
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc
    τ - L * (Uᴴ * τ * U) * Lᴴ =
        τ - L * (Uᴴ * τ) - τ * U * Lᴴ + L * (Uᴴ * τ * U) * Lᴴ := by
      rw [hleft, hright]
      abel
    _ = (1 - L * Uᴴ) * τ * (1 - U * Lᴴ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      abel

omit [DecidableEq H] in
theorem schurHigh_annihilates {τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    (hG : (Uᴴ * τ * U).PosDef) : schurHigh τ U * U = 0 := by
  have hd := dual_leftInverse hG
  have hds : (dual τ U)ᴴ * U = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hd
  calc
    schurHigh τ U * U =
        τ * U - (dual τ U * (Uᴴ * τ * U)) * ((dual τ U)ᴴ * U) := by
      simp only [schurHigh, Matrix.sub_mul, Matrix.mul_assoc]
    _ = τ * U - dual τ U * (Uᴴ * τ * U) := by rw [hds, Matrix.mul_one]
    _ = 0 := by rw [dual_mul_gram hG, sub_self]

/-- A source-faithful fixed gap. It is independent of perturbation eigenvalues,
their separation and the smallest eventual reference eigenvalue. -/
theorem schurHigh_fixedGap {τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    {m : ℝ} (hm : 0 ≤ m) (hτ : τ.IsHermitian)
    (hU : Uᴴ * U = 1) (hG : (Uᴴ * τ * U).PosDef)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) :
    m • complement U ≤ schurHigh τ U := by
  let L := dual τ U
  let K := L - U
  let F := 1 - L * Uᴴ
  have hFF : F * Fᴴ = complement U + K * Kᴴ := by
    dsimp [F, K, complement]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hUU : L * Uᴴ * U * Lᴴ = L * Lᴴ := by
      simp only [Matrix.mul_assoc, hU, Matrix.one_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc] at hUU ⊢
    rw [hUU]
    abel
  have hpos : (τ - m • (1 : Matrix H H ℂ)).PosSemidef := hfloor
  have hcong := hpos.mul_mul_conjTranspose_same F
  have hk := (Matrix.posSemidef_self_mul_conjTranspose K).smul hm
  have hcert := hcong.add hk
  change (schurHigh τ U - m • complement U).PosSemidef
  convert hcert using 1
  rw [schurHigh_factor hτ hG]
  change F * τ * Fᴴ - m • complement U =
    F * (τ - m • (1 : Matrix H H ℂ)) * Fᴴ + m • (K * Kᴴ)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hFF]
  module

theorem schurHigh_upper {τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    {M : ℝ} (hτ : τ.IsHermitian) (hU : Uᴴ * U = 1)
    (hG : (Uᴴ * τ * U).PosDef) (hceil : τ ≤ M • (1 : Matrix H H ℂ)) :
    schurHigh τ U ≤ M • complement U := by
  have hBU := schurHigh_annihilates hG
  have hBherm : (schurHigh τ U).IsHermitian := by
    rw [schurHigh_factor hτ hG]
    exact Matrix.isHermitian_mul_mul_conjTranspose _ hτ
  have hUB : Uᴴ * schurHigh τ U = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
      hBherm.eq] using congrArg Matrix.conjTranspose hBU
  have hRstar : (complement U)ᴴ = complement U :=
    ((frame_projection U hU).one_sub).isSelfAdjoint.star_eq
  have hRBR : complement U * schurHigh τ U * (complement U)ᴴ = schurHigh τ U := by
    rw [hRstar]
    simp only [complement, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, hUB, Matrix.mul_zero, sub_zero]
    rw [← Matrix.mul_assoc, hBU, Matrix.zero_mul, sub_zero]
  rw [hRstar] at hRBR
  have hLpos := hG.posSemidef.mul_mul_conjTranspose_same (dual τ U)
  have hBτ : schurHigh τ U ≤ τ := by
    change (τ - schurHigh τ U).PosSemidef
    simpa only [schurHigh, sub_sub_cancel] using hLpos
  have hc := (show (M • (1 : Matrix H H ℂ) - schurHigh τ U).PosSemidef from
    hBτ.trans hceil).mul_mul_conjTranspose_same (complement U)
  change (M • complement U - schurHigh τ U).PosSemidef
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hRstar, complement_idem U hU, hRBR] using hc


open C149.DRE41.PhysicalWitness

omit [DecidableEq H] in
private theorem projection_star {W : Matrix H J ℂ} (hG : (gram W).PosDef) :
    IsStarProjection (projection W) := by
  let : Invertible (gram W) :=
    Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
  refine isStarProjection_iff'.2 ⟨?_, ?_⟩
  · calc
      projection W * projection W =
          W * ((gram W)⁻¹ * gram W * (gram W)⁻¹) * Wᴴ := by
        simp only [projection, gram, Matrix.mul_assoc]
      _ = projection W := by simp [Matrix.inv_mul_of_invertible, projection]
  · change (projection W)ᴴ = projection W
    exact (Matrix.isHermitian_mul_mul_conjTranspose W hG.inv.isHermitian).eq

omit [DecidableEq H] in
private theorem low_add_high' {W : Matrix H J ℂ} (d : J → ℝ)
    (hG : (gram W).PosDef) : low W d + high W d = projection W := by
  let : Invertible (gram W) :=
    Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
  have hmid :
      (gram W)⁻¹ * (Matrix.diagonal fun j => (d j : ℂ)) * (gram W)⁻¹ +
      (gram W)⁻¹ * (gram W - Matrix.diagonal fun j => (d j : ℂ)) * (gram W)⁻¹ =
      (gram W)⁻¹ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    have hadd : (Matrix.diagonal fun j => (d j : ℂ)) +
        (gram W - Matrix.diagonal fun j => (d j : ℂ)) = gram W := by abel
    rw [hadd, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  simpa only [low, high, projection, Matrix.add_mul, Matrix.mul_add] using
    congrArg (fun M => W * M * Wᴴ) hmid

omit [DecidableEq H] in
theorem low_nonneg {W : Matrix H J ℂ} {d : J → ℝ}
    (hG : (gram W).PosDef) (hd : ∀ j, 0 ≤ d j) : 0 ≤ low W d := by
  have hD : (Matrix.diagonal fun j => (d j : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j => (Complex.zero_le_real).2 (hd j)
  have hg := hD.conjTranspose_mul_mul_same (gram W)⁻¹
  have hp := hg.mul_mul_conjTranspose_same W
  apply Matrix.PosSemidef.nonneg
  simpa only [low, hG.inv.isHermitian.eq] using hp

omit [DecidableEq H] in
theorem low_le_halfProjection {W : Matrix H J ℂ} {d : J → ℝ}
    (hG : (gram W).PosDef)
    (hD : Matrix.diagonal (fun j => (d j : ℂ)) ≤ (1 / 2 : ℝ) • gram W) :
    low W d ≤ (1 / 2 : ℝ) • projection W := by
  let : Invertible (gram W) :=
    Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
  have hg := (show ((1 / 2 : ℝ) • gram W -
      Matrix.diagonal (fun j => (d j : ℂ))).PosSemidef from hD)
  have hc := hg.conjTranspose_mul_mul_same (gram W)⁻¹
  have hp := hc.mul_mul_conjTranspose_same W
  have hmid : (gram W)⁻¹ * gram W * (gram W)⁻¹ = (gram W)⁻¹ := by
    rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have heq : W * ((gram W)⁻¹ * ((1 / 2 : ℝ) • gram W -
      Matrix.diagonal (fun j => (d j : ℂ))) * (gram W)⁻¹) * Wᴴ =
      (1 / 2 : ℝ) • projection W - low W d := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmid]
    simp only [projection, low]
  change ((1 / 2 : ℝ) • projection W - low W d).PosSemidef
  rw [← heq]
  simpa only [hG.inv.isHermitian.eq] using hp

variable {J₁ : Type*} [Fintype J₁] [DecidableEq J₁]

/-- Literal high part of reference label 0, before the outer square roots. -/
def highEffect (W₀ : Matrix H J ℂ) (W₁ : Matrix H J₁ ℂ) (d₁ : J₁ → ℝ) :
    Matrix H H ℂ := high W₁ d₁ + (1 / 2 : ℝ) • remainder W₀ W₁

private theorem remainder_nonneg {W₀ : Matrix H J ℂ} {W₁ : Matrix H J₁ ℂ}
    (hG₀ : (gram W₀).PosDef) (hG₁ : (gram W₁).PosDef)
    (horth : W₀ᴴ * W₁ = 0) : 0 ≤ remainder W₀ W₁ := by
  have hQorth : projection W₀ * projection W₁ = 0 := by
    calc
      projection W₀ * projection W₁ =
          W₀ * (gram W₀)⁻¹ * (W₀ᴴ * W₁) * (gram W₁)⁻¹ * W₁ᴴ := by
        simp only [projection, Matrix.mul_assoc]
      _ = 0 := by simp [horth]
  exact (((projection_star hG₀).add (projection_star hG₁) hQorth).one_sub).nonneg

/-- Actual high effect versus the fixed complement, with no rate separation
or perturbative estimate relative to a smallest eigenvalue. -/
theorem highEffect_sandwich {W₀ : Matrix H J ℂ} {W₁ : Matrix H J₁ ℂ}
    {d₁ : J₁ → ℝ} (hG₀ : (gram W₀).PosDef) (hG₁ : (gram W₁).PosDef)
    (horth : W₀ᴴ * W₁ = 0) (hd₁ : ∀ j, 0 ≤ d₁ j)
    (hD₁ : Matrix.diagonal (fun j => (d₁ j : ℂ)) ≤ (1 / 2 : ℝ) • gram W₁) :
    (1 / 2 : ℝ) • (1 - projection W₀) ≤ highEffect W₀ W₁ d₁ ∧
      highEffect W₀ W₁ d₁ ≤ 1 - projection W₀ := by
  have hlow := low_nonneg hG₁ hd₁
  have hhalf := low_le_halfProjection hG₁ hD₁
  have hrem := remainder_nonneg hG₀ hG₁ horth
  have hhigh : high W₁ d₁ = projection W₁ - low W₁ d₁ := by
    calc
      high W₁ d₁ = (low W₁ d₁ + high W₁ d₁) - low W₁ d₁ := by abel
      _ = projection W₁ - low W₁ d₁ := by rw [low_add_high' d₁ hG₁]
  constructor
  · change (highEffect W₀ W₁ d₁ - (1 / 2 : ℝ) • (1 - projection W₀)).PosSemidef
    convert (show ((1 / 2 : ℝ) • projection W₁ - low W₁ d₁).PosSemidef from hhalf)
      using 1
    simp only [highEffect, hhigh, remainder]
    module
  · change (1 - projection W₀ - highEffect W₀ W₁ d₁).PosSemidef
    have hrhalf := hrem.posSemidef.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    convert hlow.posSemidef.add hrhalf using 1
    simp only [highEffect, hhigh, remainder]
    module

theorem highEffect_annihilates {W₀ : Matrix H J ℂ} {W₁ : Matrix H J₁ ℂ}
    {d₁ : J₁ → ℝ} (hG₀ : (gram W₀).PosDef) (horth : W₀ᴴ * W₁ = 0) :
    highEffect W₀ W₁ d₁ * W₀ = 0 := by
  let : Invertible (gram W₀) :=
    Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hG₀.isUnit)
  have horth' : W₁ᴴ * W₀ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose horth
  have hQ₀ : projection W₀ * W₀ = W₀ := by
    calc
      projection W₀ * W₀ = W₀ * ((gram W₀)⁻¹ * gram W₀) := by
        simp only [projection, gram, Matrix.mul_assoc]
      _ = W₀ := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hQ₁ : projection W₁ * W₀ = 0 := by
    calc
      projection W₁ * W₀ = (W₁ * (gram W₁)⁻¹) * (W₁ᴴ * W₀) := by
        simp only [projection, Matrix.mul_assoc]
      _ = 0 := by rw [horth', Matrix.mul_zero]
  have hhigh : high W₁ d₁ * W₀ = 0 := by
    calc
      high W₁ d₁ * W₀ = (W₁ * ((gram W₁)⁻¹ *
        (gram W₁ - Matrix.diagonal fun j => (d₁ j : ℂ)) * (gram W₁)⁻¹)) *
          (W₁ᴴ * W₀) := by simp only [high, Matrix.mul_assoc]
      _ = 0 := by rw [horth', Matrix.mul_zero]
  have hrem : remainder W₀ W₁ * W₀ = 0 := by
    simp only [remainder, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, hQ₀, hQ₁,
      add_zero, sub_self]
  simp only [highEffect, Matrix.add_mul, Matrix.smul_mul, hhigh, hrem,
    smul_zero, add_zero]


omit [DecidableEq H] [Fintype J] [DecidableEq J] in
theorem root_gram {S τ : Matrix H H ℂ} (hS : S.IsHermitian) (hSS : S * S = τ)
    (U : Matrix H J ℂ) : gram (S * U) = Uᴴ * τ * U := by
  simp only [gram, Matrix.conjTranspose_mul, hS.eq]
  rw [← hSS]
  simp only [Matrix.mul_assoc]

theorem schurHigh_root {S τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.IsHermitian)
    (hG : (Uᴴ * τ * U).PosDef) :
    schurHigh τ U = S * (1 - projection (S * U)) * S := by
  have hcalc : S * projection (S * U) * S =
      τ * U * (Uᴴ * τ * U)⁻¹ * Uᴴ * τ := by
    rw [projection, root_gram hS hSS]
    simp only [Matrix.conjTranspose_mul, hS.eq]
    rw [← hSS]
    simp only [Matrix.mul_assoc]
  have hcalcL : dual τ U * (Uᴴ * τ * U) * (dual τ U)ᴴ =
      τ * U * (Uᴴ * τ * U)⁻¹ * Uᴴ * τ := by
    rw [dual_mul_gram hG]
    simp only [dual, Matrix.conjTranspose_mul, hτ.eq]
    rw [hG.inv.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  rw [schurHigh, hcalcL, ← hcalc]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSS]

omit [Fintype J] in
theorem diagonal_le_halfGram {τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    {m : ℝ} (hU : Uᴴ * U = 1) (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    {d : J → ℝ} (hd : ∀ j, d j ≤ m / 2) :
    Matrix.diagonal (fun j => (d j : ℂ)) ≤ (1 / 2 : ℝ) • (Uᴴ * τ * U) := by
  have hf := (show (τ - m • (1 : Matrix H H ℂ)).PosSemidef from hfloor)
  have hc := hf.conjTranspose_mul_mul_same U
  have hcf : (Uᴴ * τ * U - m • (1 : Matrix J J ℂ)).PosSemidef := by
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU] using hc
  have hdg : (Matrix.diagonal fun j => ((m / 2 - d j : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j => (Complex.zero_le_real).2 (sub_nonneg.2 (hd j))
  have hdgeq : Matrix.diagonal (fun j => ((m / 2 - d j : ℝ) : ℂ)) =
      (m / 2) • (1 : Matrix J J ℂ) - Matrix.diagonal (fun j => (d j : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hdgeq] at hdg
  have hs := (hcf.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)).add hdg
  change ((1 / 2 : ℝ) • (Uᴴ * τ * U) - Matrix.diagonal (fun j => (d j : ℂ))).PosSemidef
  convert hs using 1
  module

/-- Literal outer-congruent high block of the source reference state. -/
def physicalHigh (S : Matrix H H ℂ) (U₀ : Matrix H J ℂ) (U₁ : Matrix H J₁ ℂ)
    (d₁ : J₁ → ℝ) : Matrix H H ℂ := S * highEffect (S * U₀) (S * U₁) d₁ * S

/-- The actual high piece has the exact source kernel and a fixed gap. -/
theorem physicalHigh_kernel_gap {S τ : Matrix H H ℂ}
    {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ} {d₁ : J₁ → ℝ} {m M : ℝ}
    (hm : 0 ≤ m) (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.IsHermitian)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hG₀ : (U₀ᴴ * τ * U₀).PosDef) (hG₁ : (U₁ᴴ * τ * U₁).PosDef)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hd₁ : ∀ j, 0 ≤ d₁ j ∧ d₁ j ≤ m / 2) :
    physicalHigh S U₀ U₁ d₁ * U₀ = 0 ∧
    (m / 2) • complement U₀ ≤ physicalHigh S U₀ U₁ d₁ ∧
    physicalHigh S U₀ U₁ d₁ ≤ M • complement U₀ := by
  have hWG₀ : (gram (S * U₀)).PosDef := by rw [root_gram hS hSS]; exact hG₀
  have hWG₁ : (gram (S * U₁)).PosDef := by rw [root_gram hS hSS]; exact hG₁
  have horth : (S * U₀)ᴴ * (S * U₁) = 0 := by
    calc
      (S * U₀)ᴴ * (S * U₁) = U₀ᴴ * τ * U₁ := by
        simp only [Matrix.conjTranspose_mul, hS.eq]
        rw [← hSS]
        simp only [Matrix.mul_assoc]
      _ = 0 := hcompat
  have hD₁ : Matrix.diagonal (fun j => (d₁ j : ℂ)) ≤
      (1 / 2 : ℝ) • gram (S * U₁) := by
    rw [root_gram hS hSS]
    exact diagonal_le_halfGram hU₁ hfloor (fun j => (hd₁ j).2)
  have hs := highEffect_sandwich hWG₀ hWG₁ horth (fun j => (hd₁ j).1) hD₁
  have hlo := (show (highEffect (S * U₀) (S * U₁) d₁ -
      (1 / 2 : ℝ) • (1 - projection (S * U₀))).PosSemidef from hs.1)
  have hhi := (show (1 - projection (S * U₀) -
      highEffect (S * U₀) (S * U₁) d₁).PosSemidef from hs.2)
  have hhalfB : (1 / 2 : ℝ) • schurHigh τ U₀ ≤ physicalHigh S U₀ U₁ d₁ := by
    change (physicalHigh S U₀ U₁ d₁ - (1 / 2 : ℝ) • schurHigh τ U₀).PosSemidef
    rw [schurHigh_root hS hSS hτ hG₀]
    simpa only [physicalHigh, hS.eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul] using hlo.mul_mul_conjTranspose_same S
  have hHupper : physicalHigh S U₀ U₁ d₁ ≤ schurHigh τ U₀ := by
    change (schurHigh τ U₀ - physicalHigh S U₀ U₁ d₁).PosSemidef
    rw [schurHigh_root hS hSS hτ hG₀]
    simpa only [physicalHigh, hS.eq, Matrix.mul_sub, Matrix.sub_mul] using
      hhi.mul_mul_conjTranspose_same S
  refine ⟨?_, ?_, hHupper.trans (schurHigh_upper hτ hU₀ hG₀ hceil)⟩
  · calc
      physicalHigh S U₀ U₁ d₁ * U₀ =
          S * (highEffect (S * U₀) (S * U₁) d₁ * (S * U₀)) := by
        simp only [physicalHigh, Matrix.mul_assoc]
      _ = 0 := by rw [highEffect_annihilates hWG₀ horth, Matrix.mul_zero]
  · have hg := (show (schurHigh τ U₀ - m • complement U₀).PosSemidef from
        schurHigh_fixedGap hm hτ hU₀ hG₀ hfloor).smul
          (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have hgap : (m / 2) • complement U₀ ≤ (1 / 2 : ℝ) • schurHigh τ U₀ := by
      change ((1 / 2 : ℝ) • schurHigh τ U₀ - (m / 2) • complement U₀).PosSemidef
      convert hg using 1
      module
    exact hgap.trans hhalfB


omit [DecidableEq H] in
theorem physicalLow_factor {S τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.IsHermitian)
    (hG : (Uᴴ * τ * U).PosDef) (d : J → ℝ) :
    S * low (S * U) d * S =
      dual τ U * Matrix.diagonal (fun j => (d j : ℂ)) * (dual τ U)ᴴ := by
  simp only [low, root_gram hS hSS, Matrix.conjTranspose_mul, hS.eq, dual, hτ.eq]
  rw [hG.inv.isHermitian.eq]
  rw [← hSS]
  simp only [Matrix.mul_assoc]

/-- Exact native source split, with the actual low left dual and high piece. -/
theorem reference_source_split {S τ : Matrix H H ℂ}
    {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.IsHermitian)
    (hG₀ : (U₀ᴴ * τ * U₀).PosDef) (hG₁ : (U₁ᴴ * τ * U₁).PosDef)
    (d₀ : J → ℝ) (d₁ : J₁ → ℝ) :
    S * referenceEffect (S * U₀) (S * U₁) d₀ d₁ * S =
      dual τ U₀ * Matrix.diagonal (fun j => (d₀ j : ℂ)) * (dual τ U₀)ᴴ +
        physicalHigh S U₀ U₁ d₁ ∧
    S * (1 - referenceEffect (S * U₀) (S * U₁) d₀ d₁) * S =
      dual τ U₁ * Matrix.diagonal (fun j => (d₁ j : ℂ)) * (dual τ U₁)ᴴ +
        physicalHigh S U₁ U₀ d₀ := by
  have hWG₀ : (gram (S * U₀)).PosDef := by rw [root_gram hS hSS]; exact hG₀
  have hWG₁ : (gram (S * U₁)).PosDef := by rw [root_gram hS hSS]; exact hG₁
  constructor
  · simp only [referenceEffect, Matrix.add_mul, Matrix.mul_add,
      physicalLow_factor hS hSS hτ hG₀]
    simp only [physicalHigh, highEffect, Matrix.add_mul, Matrix.mul_add, add_assoc]
  · have hcomplement : 1 - referenceEffect (S * U₀) (S * U₁) d₀ d₁ =
        high (S * U₀) d₀ + low (S * U₁) d₁ +
          (1 / 2 : ℝ) • remainder (S * U₀) (S * U₁) := by
      have h₀ := low_add_high' d₀ hWG₀
      have h₁ := low_add_high' d₁ hWG₁
      unfold referenceEffect remainder
      rw [← h₀, ← h₁]
      module
    rw [hcomplement]
    simp only [Matrix.add_mul, Matrix.mul_add, physicalLow_factor hS hSS hτ hG₁]
    simp only [physicalHigh, highEffect, remainder, Matrix.add_mul, Matrix.mul_add]
    rw [add_comm (projection (S * U₁)) (projection (S * U₀))]
    abel

/-- A fixed-basis diagonal model. It includes every unused helper direction. -/
def diagonalModel (U : Matrix H J ℂ) (D : Matrix J J ℂ) : Matrix H H ℂ :=
  U * D * Uᴴ + complement U

omit [Fintype H] [DecidableEq H] in
/-- Elementary shear comparison. In particular no ratio of perturbation
eigenvalues occurs in either constant. The lower bound is left in an equivalent
positive-scaled form, avoiding an artificial division premise. -/
theorem shear_sandwich {U L K : Matrix H J ℂ} {D : Matrix J J ℂ}
    {R B : Matrix H H ℂ} {g k M : ℝ}
    (hg : 0 ≤ g) (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hL : L = U + K) (hD : D.PosSemidef) (hD1 : D ≤ 1)
    (hR : R.PosSemidef) (hK : K * Kᴴ ≤ k • R)
    (hBlo : g • R ≤ B) (hBhi : B ≤ M • R) :
    g • (U * D * Uᴴ + R) ≤
        (2 * g + 2 * k + 1) • (L * D * Lᴴ + B) ∧
    L * D * Lᴴ + B ≤ (2 + 2 * k + M) • (U * D * Uᴴ + R) := by
  let P := U * D * Uᴴ
  let A := L * D * Lᴴ
  let T := K * D * Kᴴ
  have hP : P.PosSemidef := hD.mul_mul_conjTranspose_same U
  have hA : A.PosSemidef := hD.mul_mul_conjTranspose_same L
  have hB : B.PosSemidef := ((hR.smul hg).nonneg.trans hBlo).posSemidef
  have hT1 : T ≤ K * Kᴴ := by
    change (K * Kᴴ - T).PosSemidef
    have hs := (show ((1 : Matrix J J ℂ) - D).PosSemidef from hD1)
    simpa only [T, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] using
      hs.mul_mul_conjTranspose_same K
  have hTk : (k • R - T).PosSemidef := hT1.trans hK
  have hUp : ((2 : ℝ) • P + (2 : ℝ) • T - A).PosSemidef := by
    have hs := hD.mul_mul_conjTranspose_same (U - K)
    convert hs using 1
    dsimp [P, T, A]
    rw [hL]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, two_smul ℝ]
    abel
  have hLo : ((2 : ℝ) • A + (2 : ℝ) • T - P).PosSemidef := by
    have hs := hD.mul_mul_conjTranspose_same (L + K)
    have hU : U = L - K := by rw [hL]; abel
    convert hs using 1
    dsimp [P, T, A]
    rw [hU]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, two_smul ℝ]
    abel
  constructor
  · have h1 := hLo.smul hg
    have h2 := (show (B - g • R).PosSemidef from hBlo).smul (by linarith : 0 ≤ 2*k+1)
    have h3 := hTk.smul (by linarith : 0 ≤ 2*g)
    have h4 := hA.smul (by linarith : 0 ≤ 2*k+1)
    have h5 := hB.smul (by linarith : 0 ≤ 2*g)
    have hc := (((h1.add h2).add h3).add h4).add h5
    change ((2*g+2*k+1) • (A+B) - g • (P+R)).PosSemidef
    convert hc using 1
    module
  · have h1 := hUp.add (hTk.smul (by norm_num : (0 : ℝ) ≤ 2))
    have h2 : (M • R - B).PosSemidef := hBhi
    have h3 := hP.smul (by positivity : 0 ≤ 2*k+M)
    have h4 := hR.smul (by norm_num : (0 : ℝ) ≤ 2)
    have hc := ((h1.add h2).add h3).add h4
    change ((2+2*k+M) • (P+R) - (A+B)).PosSemidef
    convert hc using 1
    module


/-- The graph constant in the shear comparison is derived from tau itself. -/
theorem dualGraph_bound {τ : Matrix H H ℂ} {U : Matrix H J ℂ} {m M : ℝ}
    (hm : 0 < m) (hτ : τ.PosSemidef) (hU : Uᴴ * U = 1)
    (hG : (Uᴴ * τ * U).PosDef)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ)) :
    (dual τ U - U) * (dual τ U - U)ᴴ ≤ (M / m) • complement U := by
  let L := dual τ U
  let K := L - U
  let R := complement U
  have hΓ := (show (τ - m • (1 : Matrix H H ℂ)).PosSemidef from hfloor)
  have hΓfloor : (Uᴴ * τ * U - m • (1 : Matrix J J ℂ)).PosSemidef := by
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU] using hΓ.conjTranspose_mul_mul_same U
  have hlow : m • (L * Lᴴ) ≤ L * (Uᴴ * τ * U) * Lᴴ := by
    change (L * (Uᴴ * τ * U) * Lᴴ - m • (L * Lᴴ)).PosSemidef
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one] using hΓfloor.mul_mul_conjTranspose_same L
  have hBpos : (schurHigh τ U).PosSemidef := by
    rw [schurHigh_factor hτ.isHermitian hG]
    exact hτ.mul_mul_conjTranspose_same _
  have hlowτ : L * (Uᴴ * τ * U) * Lᴴ ≤ τ := hBpos
  have hLL : m • (L * Lᴴ) ≤ M • (1 : Matrix H H ℂ) :=
    (hlow.trans hlowτ).trans hceil
  have hRstar : Rᴴ = R := ((frame_projection U hU).one_sub).isSelfAdjoint.star_eq
  have hRid : R * R = R := complement_idem U hU
  have hRL : R * L = K := by
    dsimp [R, complement, K, L]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, dual_leftInverse hG,
      Matrix.mul_one]
  have hLR : Lᴴ * R = Kᴴ := by
    simpa only [Matrix.conjTranspose_mul, hRstar] using
      congrArg Matrix.conjTranspose hRL
  have hRLL : R * (L * Lᴴ) * R = K * Kᴴ := by
    calc
      R * (L * Lᴴ) * R = (R * L) * (Lᴴ * R) := by simp only [Matrix.mul_assoc]
      _ = K * Kᴴ := by rw [hRL, hLR]
  have hc := (show (M • (1 : Matrix H H ℂ) - m • (L * Lᴴ)).PosSemidef from hLL)
  have hc' : (M • R - m • (K * Kᴴ)).PosSemidef := by
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hRstar, hRid, hRLL] using hc.mul_mul_conjTranspose_same R
  have hs := hc'.smul (inv_nonneg.mpr hm.le)
  change ((M / m) • R - K * Kᴴ).PosSemidef
  simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hm.ne', one_smul,
    div_eq_mul_inv, mul_comm m⁻¹ M] using hs

omit [DecidableEq H] [Fintype J] in
private theorem frame_gram_posDef {τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    (hτ : τ.PosDef) (hU : Uᴴ * U = 1) : (Uᴴ * τ * U).PosDef := by
  classical
  apply Matrix.posDef_iff_submatrix_finset.mpr
  intro s
  let V := U.submatrix id ((↑) : s → J)
  have hV : Vᴴ * V = 1 := by
    change (Uᴴ * U).submatrix ((↑) : s → J) ((↑) : s → J) = 1
    rw [hU, Matrix.submatrix_one _ Subtype.coe_injective]
  have hinj : Function.Injective V.mulVec := by
    intro x y hxy
    have h := congrArg (fun z => Vᴴ *ᵥ z) hxy
    simpa only [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] using h
  exact hτ.conjTranspose_mul_mul_same hinj

/-- Source-faithful diagonal-model comparison for the actual physical block 0.
The comparison constants depend only on the fixed helper bounds. Swapping the
frames gives block 1 through `reference_source_split`. The perturbations can
be arbitrarily separated and no common exponent cap occurs. -/
theorem physicalReference_sandwich {S τ : Matrix H H ℂ}
    {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    {d₀ : J → ℝ} {d₁ : J₁ → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hd₀ : ∀ j, 0 ≤ d₀ j ∧ d₀ j ≤ 1)
    (hd₁ : ∀ j, 0 ≤ d₁ j ∧ d₁ j ≤ m / 2) :
    (m / 2) • diagonalModel U₀ (Matrix.diagonal fun j => (d₀ j : ℂ)) ≤
      (2 * (m / 2) + 2 * (M / m) + 1) •
        (S * referenceEffect (S * U₀) (S * U₁) d₀ d₁ * S) ∧
    S * referenceEffect (S * U₀) (S * U₁) d₀ d₁ * S ≤
      (2 + 2 * (M / m) + M) •
        diagonalModel U₀ (Matrix.diagonal fun j => (d₀ j : ℂ)) := by
  have hG₀ := frame_gram_posDef hτ hU₀
  have hG₁ := frame_gram_posDef hτ hU₁
  have hhigh := physicalHigh_kernel_gap hm.le hS hSS hτ.isHermitian hU₀ hU₁
    hG₀ hG₁ hcompat hfloor hceil hd₁
  have hD : (Matrix.diagonal fun j => (d₀ j : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j => (Complex.zero_le_real).2 (hd₀ j).1
  have hD1 : Matrix.diagonal (fun j => (d₀ j : ℂ)) ≤ (1 : Matrix J J ℂ) := by
    have hp : (Matrix.diagonal fun j => ((1 - d₀ j : ℝ) : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun j => (Complex.zero_le_real).2 (sub_nonneg.2 (hd₀ j).2)
    change ((1 : Matrix J J ℂ) - Matrix.diagonal (fun j => (d₀ j : ℂ))).PosSemidef
    convert hp using 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hL : dual τ U₀ = U₀ + (dual τ U₀ - U₀) := by abel
  have hs := shear_sandwich (div_nonneg hm.le (by norm_num)) (div_nonneg hM hm.le)
    hM hL hD hD1 (complement_posSemidef U₀ hU₀)
    (dualGraph_bound hm hτ.posSemidef hU₀ hG₀ hfloor hceil) hhigh.2.1 hhigh.2.2
  rw [(reference_source_split hS hSS hτ.isHermitian hG₀ hG₁ d₀ d₁).1]
  exact hs


end C149.DRE41.InputSandwich
