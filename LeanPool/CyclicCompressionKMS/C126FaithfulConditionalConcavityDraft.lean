/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FaithfulJointConvexityDraft
public import LeanPool.CyclicCompressionKMS.C126QuantumBinaryMixingUpperDraft
public import LeanPool.CyclicCompressionKMS.C126QuantumEntropySubadditivityTypedPinchingPilot

/-!
# Faithful conditional entropy concavity

The proof specializes joint convexity to (R_i, I_A tensor (R_i)_B), then
evaluates the same trace relative entropy as -S(A|B). It requires faithful
input states. The argument uses neither partial-trace data processing nor a
Klein inequality, common eigenbasis, strong subadditivity, or assumed entropy
inequality.
-/

@[expose] public section

noncomputable section
open Matrix C126TypedCyclicDraft C126QuantumEntropy
open C126ModularHSCertificatesDraft C126FaithfulJointConvexityDraft
open C126ModularLogTraceDraft
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
attribute [local instance] Classical.propDecidable

namespace C126FaithfulConditionalConcavityDraft

variable {A B : Type} [Fintype A] [Fintype B]

/-- A genuine unital star algebra homomorphism, with A first and all of B
retained. This is a matrix embedding, not a product-log identity premise. -/
def identityTensorHom [DecidableEq A] [DecidableEq B] :
    Matrix B B ℂ →⋆ₐ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun Y := (1 : Matrix A A ℂ) ⊗ₖ Y
  map_zero' := Matrix.kronecker_zero _
  map_one' := Matrix.one_kronecker_one
  map_add' Y Z := Matrix.kronecker_add _ Y Z
  map_mul' Y Z := by
    simpa only [Matrix.one_mul] using
      (Matrix.mul_kronecker_mul (1 : Matrix A A ℂ) 1 Y Z)
  commutes' z := by
    apply Matrix.ext
    rintro ⟨a,b⟩ ⟨c,d⟩
    by_cases ha : a = c <;> by_cases hb : b = d <;>
      simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal, ha, hb, Prod.mk.injEq]
  map_star' Y := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]

/-- Finite-spectrum naturality proves log(I_A tensor Y) exactly. Global
continuity of Real.log at zero is neither needed nor claimed. -/
theorem log_identityTensor [DecidableEq A] [DecidableEq B]
    (Y : Matrix B B ℂ) (hY : Y.IsHermitian) :
    CFC.log ((1 : Matrix A A ℂ) ⊗ₖ Y) =
      (1 : Matrix A A ℂ) ⊗ₖ CFC.log Y := by
  let φ := identityTensorHom (A := A) (B := B)
  have hself : IsSelfAdjoint Y := hY
  have hc : Continuous φ := by
    apply continuous_pi
    intro p
    apply continuous_pi
    intro q
    change Continuous (fun Z : Matrix B B ℂ =>
      (1 : Matrix A A ℂ) p.1 q.1 * Z p.2 q.2)
    fun_prop
  have hm := StarAlgHomClass.map_cfc φ Real.log Y
    (matrix_spectrum_continuousOn Real.log Y) hc hself (hself.map φ)
  exact hm.symm

/-- Exact finite trace pairing against the literal whole-B marginal. It is
proved before entropy rewriting, avoiding the old pinching/whnf tactic. -/
theorem trace_mul_identityTensor [DecidableEq A]
    (R : Matrix (A × B) (A × B) ℂ) (K : Matrix B B ℂ) :
    Matrix.trace (R * ((1 : Matrix A A ℂ) ⊗ₖ K)) =
      Matrix.trace (Matrix.of (leftTrace R) * K) := by
  classical
  calc
    Matrix.trace (R * ((1 : Matrix A A ℂ) ⊗ₖ K)) =
        ∑ a : A, ∑ b : B, ∑ c : B, R (a,b) (a,c) * K c b := by
      simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    _ = ∑ b : B, ∑ c : B, (∑ a : A, R (a,b) (a,c)) * K c b := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = Matrix.trace (Matrix.of (leftTrace R) * K) := by
      simp [Matrix.trace, Matrix.mul_apply, leftTrace]

omit [Fintype B] in
/-- A faithful joint matrix has a faithful marginal when A is nonempty.
The actual marginal is the sum of faithful injective principal submatrices. -/
theorem leftTrace_posDef [Nonempty A]
    (R : Matrix (A × B) (A × B) ℂ) (hR : R.PosDef) :
    (Matrix.of (leftTrace R)).PosDef := by
  classical
  have he : Matrix.of (leftTrace R) =
      ∑ a : A, R.submatrix (fun b => (a,b)) (fun b => (a,b)) := by
    apply Matrix.ext
    intro b c
    simp [leftTrace, Matrix.sum_apply]
  rw [he]
  exact Matrix.posDef_sum Finset.univ_nonempty fun a _ =>
    hR.submatrix (by intro b c hbc; exact (Prod.mk.inj hbc).2)

/-- The entropy definition agrees with the totalized trace x log x even on
singular Hermitian matrices. This identity does NOT give continuity of D. -/
theorem entropy_eq_neg_trace_mul_log {I : Type} [Fintype I] [DecidableEq I]
    (R : Matrix I I ℂ) (hR : R.IsHermitian) :
    entropy R = -(Matrix.trace (R * CFC.log R)).re := by
  have hself : IsSelfAdjoint R := hR
  have hid : cfc (fun x : ℝ => x) R = R := cfc_id' ℝ R hself
  unfold entropy
  rw [Real.negMulLog_eq_neg, cfc_neg,
    cfc_mul (fun x : ℝ => x) Real.log R
      (matrix_spectrum_continuousOn _ R) (matrix_spectrum_continuousOn _ R),
    hid]
  change (Matrix.trace (-(R * CFC.log R))).re = _
  simp only [Matrix.trace_neg, Complex.neg_re]

/-- Exact D(R || I_A tensor R_B)=-S(A|B), for the same actual density entropy
and whole-B marginal. There is no normalization or commutation premise. -/
theorem relativeEntropy_conditioning_eq_neg_conditional [Nonempty A]
    (R : Matrix (A × B) (A × B) ℂ) (hR : R.PosDef) :
    relativeEntropy R ((1 : Matrix A A ℂ) ⊗ₖ Matrix.of (leftTrace R)) =
      -conditionalEntropy R := by
  classical
  have hB := leftTrace_posDef R hR
  unfold relativeEntropy conditionalEntropy
  rw [log_identityTensor _ hB.isHermitian, trace_mul_identityTensor]
  rw [entropy_eq_neg_trace_mul_log R hR.isHermitian,
    entropy_eq_neg_trace_mul_log _ hB.isHermitian]
  simp only [Complex.sub_re]
  ring

omit [Fintype B] in
/-- Whole-B marginal commutes with this actual finite weighted sum. -/
theorem leftTrace_weighted (q : Fin 2 → ℝ)
    (Ri : Fin 2 → Matrix (A × B) (A × B) ℂ) :
    Matrix.of (leftTrace (weighted q Ri)) =
      weighted q (fun i => Matrix.of (leftTrace (Ri i))) := by
  classical
  apply Matrix.ext
  intro b c
  change (∑ a : A, ∑ i : Fin 2, q i • Ri i (a,b) (a,c)) =
    ∑ i : Fin 2, q i • ∑ a : A, Ri i (a,b) (a,c)
  simp only [Finset.smul_sum]
  exact Finset.sum_comm

omit [Fintype A] [Fintype B] in
/-- The same tensor embedding commutes with the finite real weighted sum. -/
theorem identityTensor_weighted (q : Fin 2 → ℝ)
    (Yi : Fin 2 → Matrix B B ℂ) :
    (1 : Matrix A A ℂ) ⊗ₖ weighted q Yi =
      weighted q (fun i => (1 : Matrix A A ℂ) ⊗ₖ Yi i) := by
  classical
  apply Matrix.ext
  intro p r
  change (1 : Matrix A A ℂ) p.1 r.1 * (∑ i, q i • Yi i p.2 r.2) =
    ∑ i, q i • ((1 : Matrix A A ℂ) p.1 r.1 * Yi i p.2 r.2)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_smul_comm _ _ _

/-- The smallest central join: faithful conditional superadditivity under
positive binary weights. Normalization is unnecessary for the trace identity.
All positivity facts of S_i=I_A tensor (R_i)_B are derived here. -/
theorem faithful_conditional_weighted [Nonempty A]
    (q : Fin 2 → ℝ) (Ri : Fin 2 → Matrix (A × B) (A × B) ℂ)
    (hq : ∀ i, 0 < q i) (hRi : ∀ i, (Ri i).PosDef) :
    (∑ i, q i * conditionalEntropy (Ri i)) ≤
      conditionalEntropy (weighted q Ri) := by
  classical
  let Si : Fin 2 → Matrix (A × B) (A × B) ℂ :=
    fun i => (1 : Matrix A A ℂ) ⊗ₖ Matrix.of (leftTrace (Ri i))
  have hSi (i : Fin 2) : (Si i).PosDef :=
    Matrix.PosDef.one.kronecker (leftTrace_posDef (Ri i) (hRi i))
  have hR : (weighted q Ri).PosDef := weighted_posDef q Ri hq hRi
  have hS : weighted q Si =
      (1 : Matrix A A ℂ) ⊗ₖ Matrix.of (leftTrace (weighted q Ri)) := by
    rw [leftTrace_weighted, identityTensor_weighted]
  have hj := faithful_binary_joint_convexity q Ri Si hq hRi hSi
  rw [hS, relativeEntropy_conditioning_eq_neg_conditional _ hR] at hj
  have hi (i : Fin 2) : relativeEntropy (Ri i) (Si i) =
      -conditionalEntropy (Ri i) :=
    relativeEntropy_conditioning_eq_neg_conditional _ (hRi i)
  simp only [hi, mul_neg, Finset.sum_neg_distrib] at hj
  exact neg_le_neg_iff.mp hj

/-- Normalized faithful binary density specialization, with no explicit
nonempty premise: trace one supplies it. Zero weights are deferred, as are
singular states. The target A remains first and B is the entire conditioner. -/
theorem faithful_conditional_concave_density
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (X Y : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosDef) (hY : Y.PosDef)
    (htX : Matrix.trace X = 1) (_htY : Matrix.trace Y = 1) :
    p * conditionalEntropy X + (1-p) * conditionalEntropy Y ≤
      conditionalEntropy (p • X + (1-p) • Y) := by
  classical
  let : Nonempty A := Fintype.card_pos_iff.mp
    (C126QuantumEntropy.SubadditivityDraft.density_marginal_dimensions_pos X htX).1
  let q : Fin 2 → ℝ := ![p, 1-p]
  let Ri : Fin 2 → Matrix (A × B) (A × B) ℂ := ![X,Y]
  have hq : ∀ i, 0 < q i := by
    intro i
    fin_cases i <;> simp [q, hp, sub_pos.mpr hp1]
  have hRi : ∀ i, (Ri i).PosDef := by
    intro i
    fin_cases i <;> simp [Ri, hX, hY]
  simpa [weighted, Fin.sum_univ_two, q, Ri] using
    faithful_conditional_weighted q Ri hq hRi



end C126FaithfulConditionalConcavityDraft
