/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113GenericCPContinuity

/-! Literal finite tensor subsystem left untouched by a GKSL generator.
This is the spatial witness ingredient, not a general thermal truncation theorem. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator Kronecker
namespace C113.UntouchedSite
variable {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k]
  [Fintype m] [DecidableEq m]

/-- The base matrix block between two specified site coordinates. -/
def block (u v : m) (X : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ :=
  fun i j => X (i,u) (j,v)

/-- Extend a matrix to act as identity on the untouched site. -/
def lift (A : Matrix n n ℂ) : Matrix (n × m) (n × m) ℂ :=
  A ⊗ₖ (1 : Matrix m m ℂ)

omit [DecidableEq n] in
lemma block_lift_mul (u v : m) (A : Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    block u v (lift A * X) = A * block u v X := by
  ext i j
  simp [block, lift, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply]

omit [DecidableEq n] in
lemma block_mul_lift (u v : m) (A : Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    block u v (X * lift A) = block u v X * A := by
  ext i j
  simp [block, lift, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply]

omit [Fintype n] [DecidableEq n] [Fintype m] in
@[simp] lemma lift_star (A : Matrix n n ℂ) : (lift (m := m) A)ᴴ = lift Aᴴ := by
  simp [lift, Matrix.conjTranspose_kronecker]

omit [DecidableEq n] in
@[simp] lemma lift_mul (A C : Matrix n n ℂ) : lift (m := m) A * lift C = lift (A*C) := by
  rw [lift, lift, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

omit [Fintype n] [DecidableEq n] [Fintype m] in
lemma lift_hermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (lift (m := m) A).IsHermitian := by
  change (lift A)ᴴ = lift A
  rw [lift_star, hA.eq]

omit [DecidableEq n] in
lemma block_generator (u v : m) (B : Matrix n n ℂ) (K : k → Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    block u v (generator (lift B) (fun a => lift (K a)) X) =
      generator B K (block u v X) := by
  have hQ : jumpIntensity (fun a => lift (m := m) (K a)) = lift (jumpIntensity K) := by
    simp only [jumpIntensity, lift_star, lift_mul]
    ext i j
    simp [lift, Finset.sum_mul, Matrix.sum_apply]
  have hbadd (Y Z : Matrix (n × m) (n × m) ℂ) :
      block u v (Y + Z) = block u v Y + block u v Z := rfl
  have hbsub (Y Z : Matrix (n × m) (n × m) ℂ) :
      block u v (Y - Z) = block u v Y - block u v Z := rfl
  have hbsmul (z : ℂ) (Y : Matrix (n × m) (n × m) ℂ) :
      block u v (z • Y) = z • block u v Y := rfl
  have hbsum (Y : k → Matrix (n × m) (n × m) ℂ) :
      block u v (∑ a, Y a) = ∑ a, block u v (Y a) := by
    ext i j
    simp [block, Matrix.sum_apply]
  simp only [generator, hQ, hbadd, hbsub, hbsmul, noiseMap, hbsum,
    lift_star, block_lift_mul, block_mul_lift]


open scoped C113 Matrix.Norms.Elementwise

/-- An endomorphism encoding a site's diagonal block trace. -/
def blockTraceProjection (u : m) :
    Matrix (n × m) (n × m) ℂ →L[ℂ] Matrix (n × m) (n × m) ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun X := Matrix.trace (block u u X) • 1
    map_add' X Y := by simp [block, Matrix.trace, Matrix.diag, Finset.sum_add_distrib, add_smul]
    map_smul' z X := by simp [block, Matrix.trace, Matrix.diag, Finset.mul_sum, smul_smul] }

omit [DecidableEq n] in
theorem block_trace_conserved [Nonempty n] (u : m)
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (K : k → Matrix n n ℂ)
    (t : ℝ) (X : Matrix (n × m) (n × m) ℂ) :
    Matrix.trace (block u u (gkslChannel (lift B) (fun a => lift (K a)) t X)) =
      Matrix.trace (block u u X) := by
  classical
  let P := blockTraceProjection (n := n) u
  let G := gkslOperator (lift (m := m) B) (fun a => lift (K a))
  let A := Matrix (n × m) (n × m) ℂ →L[ℂ] Matrix (n × m) (n × m) ℂ
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hPG : P * G = 0 := by
    ext Y i j
    change (Matrix.trace (block u u (generator (lift B) (fun a => lift (K a)) Y)) •
      (1 : Matrix (n × m) (n × m) ℂ)) i j = 0
    rw [block_generator, generator_trace_preserving hB K]
    simp
  have hs : SemiconjBy P ((t : ℂ) • G) (0 : A) := by
    change P * ((t : ℂ) • G) = 0 * P
    rw [zero_mul]
    change P.comp ((t : ℂ) • G) = 0
    rw [ContinuousLinearMap.comp_smul]
    change (t : ℂ) • (P * G) = 0
    rw [hPG]
    ext Y i j
    simp
  have he : P * gkslChannel (lift B) (fun a => lift (K a)) t = P := by
    have hexp := hs.exp_right
    unfold SemiconjBy at hexp
    erw [NormedSpace.exp_zero, one_mul] at hexp
    exact hexp
  obtain ⟨i⟩ := ‹Nonempty n›
  have hv := congrArg (fun T : A => T X (i,u) (i,u)) he
  change (Matrix.trace (block u u (gkslChannel (lift B) (fun a => lift (K a)) t X)) •
      (1 : Matrix (n × m) (n × m) ℂ)) (i,u) (i,u) =
      (Matrix.trace (block u u X) • (1 : Matrix (n × m) (n × m) ℂ)) (i,u) (i,u) at hv
  simpa [Matrix.one_apply] using hv

/-- Actual trace norm dominates any pair of block-trace observations. -/
theorem block_trace_pair_le {X : Matrix (n × m) (n × m) ℂ}
    (hX : X.IsHermitian) {u v : m} (huv : u ≠ v) :
    |(Matrix.trace (block u u X)).re| + |(Matrix.trace (block v v X)).re| ≤
      SchattenOne.norm X := by
  obtain ⟨hP, hQ, hPQ, hcost⟩ := SchattenOne.jordan_trace hX
  have hdiag (w : m) :
      |(Matrix.trace (block w w X)).re| ≤
        (Matrix.trace (block w w X⁺)).re + (Matrix.trace (block w w X⁻)).re := by
    have hp : 0 ≤ (Matrix.trace (block w w X⁺)).re := by
      exact (RCLike.nonneg_iff.mp (hP.submatrix (fun i => (i,w))).trace_nonneg).1
    have hq : 0 ≤ (Matrix.trace (block w w X⁻)).re := by
      exact (RCLike.nonneg_iff.mp (hQ.submatrix (fun i => (i,w))).trace_nonneg).1
    have hx : (Matrix.trace (block w w X)).re =
        (Matrix.trace (block w w X⁺)).re - (Matrix.trace (block w w X⁻)).re := by
      conv_lhs => rw [← hPQ]
      simp [block, Matrix.trace, Matrix.diag, Finset.sum_sub_distrib]
    rw [hx]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht {Y : Matrix (n × m) (n × m) ℂ} (hY : Y.PosSemidef) :
      (Matrix.trace (block u u Y)).re + (Matrix.trace (block v v Y)).re ≤
        (Matrix.trace Y).re := by
    let f : m → ℝ := fun w => (Matrix.trace (block w w Y)).re
    have hf (w : m) : 0 ≤ f w :=
      (RCLike.nonneg_iff.mp (hY.submatrix (fun i => (i,w))).trace_nonneg).1
    have hs : f u + f v ≤ ∑ w, f w := by
      have hh := Finset.sum_le_sum_of_subset_of_nonneg (s := {u,v}) (t := Finset.univ)
        (by simp) (fun i _ _ => hf i)
      simpa [huv] using hh
    have he : (Matrix.trace Y).re = ∑ w, f w := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, block, f, Complex.re_sum]
      exact Finset.sum_comm
    rw [he]
    exact hs
  have hp := ht hP
  have hq := ht hQ
  have hu := hdiag u
  have hv := hdiag v
  linarith

/-- The rank-one projector onto a basis label of the untouched site. -/
def sitePure (u : m) : Matrix m m ℂ :=
  Matrix.diagonal (fun w => if w=u then 1 else 0)

/-- The product of the base state and a basis state of the untouched site. -/
def siteState (ρ : Matrix n n ℂ) (u : m) : Matrix (n × m) (n × m) ℂ :=
  ρ ⊗ₖ sitePure u

omit [Fintype m] in
lemma sitePure_posSemidef (u : m) : (sitePure u).PosSemidef := by
  rw [sitePure, Matrix.posSemidef_diagonal_iff]
  intro w
  split_ifs <;> simp

lemma sitePure_trace (u : m) : Matrix.trace (sitePure u) = 1 := by
  simp [sitePure, Matrix.trace, Matrix.diag]

omit [DecidableEq n] in
lemma siteState_density {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (htrace : Matrix.trace ρ = 1) (u : m) :
    (siteState ρ u).PosSemidef ∧ Matrix.trace (siteState ρ u) = 1 := by
  exact ⟨hρ.kronecker (sitePure_posSemidef u), by
    simp [siteState, Matrix.trace_kronecker, htrace, sitePure_trace]⟩

omit [DecidableEq n] [Fintype m] in
lemma siteState_block_trace (ρ : Matrix n n ℂ) (u w : m) :
    Matrix.trace (block w w (siteState ρ u)) =
      if w=u then Matrix.trace ρ else 0 := by
  by_cases h : w=u
  · subst w
    simp [siteState, sitePure, block, Matrix.trace, Matrix.diag]
  · simp [siteState, sitePure, block, Matrix.trace, Matrix.diag, h]

/-- Exact full trace-norm two witness, for any finite untouched site admitting
any two distinct orthogonal basis states. No dynamical separation is assumed. -/
theorem untouched_site_separation [Nonempty n] {B : Matrix n n ℂ}
    (hB : B.IsHermitian) (K : k → Matrix n n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    {u v : m} (huv : u ≠ v) {t : ℝ} (ht : 0 ≤ t) :
    SchattenOne.norm (gkslChannel (lift B) (fun a => lift (K a)) t (siteState ρ u) -
      gkslChannel (lift B) (fun a => lift (K a)) t (siteState ρ v)) = 2 := by
  let : Nonempty m := ⟨u⟩
  let T := gkslChannel (lift (m := m) B) (fun a => lift (K a)) t
  obtain ⟨hXu, htu⟩ := siteState_density hρ htrace u
  obtain ⟨hXv, htv⟩ := siteState_density hρ htrace v
  have hp := SchattenOne.gksl_posSemidef (lift_hermitian hB) (fun a => lift (K a)) ht hXu
  have hq := SchattenOne.gksl_posSemidef (lift_hermitian hB) (fun a => lift (K a)) ht hXv
  have hlow := block_trace_pair_le (hp.isHermitian.sub hq.isHermitian) huv
  have he (w : m) : Matrix.trace (block w w (T (siteState ρ u) - T (siteState ρ v))) =
      Matrix.trace (block w w (siteState ρ u)) - Matrix.trace (block w w (siteState ρ v)) := by
    have hb : block w w (T (siteState ρ u) - T (siteState ρ v)) =
        block w w (T (siteState ρ u)) - block w w (T (siteState ρ v)) := rfl
    rw [hb, Matrix.trace_sub]
    exact congrArg₂ (· - ·) (block_trace_conserved w hB K t _) (block_trace_conserved w hB K t _)
  change SchattenOne.norm (T (siteState ρ u) - T (siteState ρ v)) = 2
  apply le_antisymm
  · have hh := SchattenOne.norm_sub_le_trace_add hp hq
    rw [gksl_exponential_trace_preserving (lift_hermitian hB),
      gksl_exponential_trace_preserving (lift_hermitian hB), htu, htv] at hh
    norm_num at hh
    exact hh
  · change |(Matrix.trace (block u u (T (siteState ρ u) - T (siteState ρ v)))).re| +
      |(Matrix.trace (block v v (T (siteState ρ u) - T (siteState ρ v)))).re| ≤ _ at hlow
    simp only [he, siteState_block_trace, htrace, ite_true, ite_false, huv,
      Ne.symm huv] at hlow
    norm_num at hlow
    exact hlow

end C113.UntouchedSite
