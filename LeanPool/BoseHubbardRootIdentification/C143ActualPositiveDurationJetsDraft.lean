/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualFiniteFockCutoffDraft
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Data.Fin.Tuple.Basic

/-!
Unit C: the actual finite normalized occupation matrices, fixed chronological
K0/K1/K2 controls, and genuine mixed right duration derivatives.
The first word letter is the first chronological interval and the outermost
commutator. No time reversal, derivative interchange or factorial divisor is
used. Q,R cutoffs below are sufficient bounds and are not sharp.
-/

@[expose] public section

noncomputable section
namespace AbPhLean.C143ActualFiniteFockJets
open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualRootProgram
open AbPhLean.C143ActualPermittedAdjointWords
open AbPhLean.C143ActualFiniteFock
open AbPhLean.C143ActualFiniteFockCutoff
open scoped BigOperators ComplexConjugate Matrix
open scoped Matrix.Norms.Operator
universe u v
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The cutoff occupation profiles form a finite subtype. -/
local instance (Q : ℕ) : Fintype (Occ V Q) := by
  classical
  change Fintype {m : Option V → Fin (Q + 1) // ∑ i : Option V, (m i).val ≤ Q}
  exact Subtype.fintype _

/-- Vacuum entry evaluation as a continuous real-linear map. -/
def vacCLM (Q : ℕ) : Mat V Q →L[ℝ] ℂ where
  toLinearMap :=
    { toFun := vacEntry Q
      map_add' := by intro A B; rfl
      map_smul' := by intro r A; rfl }
  cont := continuous_id.matrix_elem (vacIndex Q) (vacIndex Q)

/-- The finite Schrödinger evolution for one constant setting and duration. -/
def segment {Q : ℕ} (K : Mat V Q) (t : ℝ) : Mat V Q :=
  NormedSpace.exp (t • (-Complex.I • K))

/-- The evolution of a finite observable by the two opposite exponentials. -/
def conjugateAt {Q : ℕ} (K : Mat V Q) (t : ℝ) (A : Mat V Q) : Mat V Q :=
  NormedSpace.exp (t • (Complex.I • K)) * A * segment K t

/-- Compose the finite segment operators in chronological order. -/
def propagator {Q : ℕ} (K : Setting → Mat V Q) :
    (w : Word) → (Fin w.length → ℝ) → Mat V Q
  | [], _ => 1
  | k :: w, t => propagator K w (fun i => t i.succ) * segment (K k) (t 0)

/-- The vacuum expectation of an observable after a finite setting history. -/
def signal (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) (A : Mat V Q) (t : Fin w.length → ℝ) : ℂ :=
  let W := propagator (settingMatrix Q G J U) w t
  vacEntry Q (Wᴴ * A * W)

/-- The iterated two-sided mixed derivative at zero durations. -/
def mixedTwo : (n : ℕ) → ((Fin n → ℝ) → ℂ) → ℂ
  | 0, F => F Fin.elim0
  | n + 1, F => deriv (fun t : ℝ => mixedTwo n (fun s => F (Fin.cons t s))) 0

/-- The iterated right mixed derivative at zero durations. -/
def mixedRight : (n : ℕ) → ((Fin n → ℝ) → ℂ) → ℂ
  | 0, F => F Fin.elim0
  | n + 1, F => derivWithin
      (fun t : ℝ => mixedRight n (fun s => F (Fin.cons t s))) (Set.Ici 0) 0

/-- The two-sided mixed derivative of the finite vacuum signal at zero durations. -/
def jetTwo (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) (A : Mat V Q) : ℂ := mixedTwo w.length (signal Q G J U w A)

/-- The right mixed derivative of the finite vacuum signal at zero durations. -/
def jetRight (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) (A : Mat V Q) : ℂ := mixedRight w.length (signal Q G J U w A)

/-- Recombine the two quadrature jets with the normalization for a setting word. -/
def wordResponse (Q R : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) (w : Word) : ℂ :=
  (Complex.I ^ w.length)⁻¹ * (Real.sqrt (R : ℝ) : ℂ) *
    (jetRight Q G J U w (qMatrix Q R) + Complex.I * jetRight Q G J U w (pMatrix Q R))

/-- The weighted sum of word responses selected by the compiled recipe. -/
def recipeResponse (Q R : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (P : Recipe) : ℂ :=
  ((recipeWords (J : ℂ) (U : ℂ) P).map
    (fun t => t.1 * wordResponse Q R G J U t.2)).sum

theorem segment_deriv (Q : ℕ) (K : Mat V Q) (t : ℝ) :
  HasDerivAt (segment K) (segment K t * (-Complex.I • K)) t := by
  exact hasDerivAt_exp_smul_const (-Complex.I • K) t

theorem segment_adjoint (Q : ℕ) (K : Mat V Q) (hK : K.IsHermitian) (t : ℝ) :
  (segment K t)ᴴ = NormedSpace.exp (t • (Complex.I • K)) := by
  unfold segment
  rw [← Matrix.exp_conjTranspose]
  congr 1
  simp [Matrix.conjTranspose_smul, hK.eq]

theorem segment_unitary (Q : ℕ) (K : Mat V Q) (hK : K.IsHermitian) (t : ℝ) :
  (segment K t)ᴴ * segment K t = 1 ∧ segment K t * (segment K t)ᴴ = 1 := by
  simp only [segment_adjoint Q K hK t]
  unfold segment
  have hneg : t • (Complex.I • K) = -(t • (-Complex.I • K)) := by simp
  simp only [hneg]
  constructor
  · simpa only [neg_add_cancel, NormedSpace.exp_zero] using
      (Matrix.exp_add_of_commute (-(t • (-Complex.I • K)))
        (t • (-Complex.I • K))
        (Commute.refl (t • (-Complex.I • K))).neg_left).symm
  · simpa only [add_neg_cancel, NormedSpace.exp_zero] using
      (Matrix.exp_add_of_commute (t • (-Complex.I • K))
        (-(t • (-Complex.I • K)))
        (Commute.refl (t • (-Complex.I • K))).neg_right).symm

theorem conjugate_deriv (Q : ℕ) (K A : Mat V Q) (t : ℝ) :
  HasDerivAt (fun s => conjugateAt K s A)
    (Complex.I • conjugateAt K t (matComm K A)) t := by
  have hp := hasDerivAt_exp_smul_const (Complex.I • K) t
  have hm := hasDerivAt_exp_smul_const' (-Complex.I • K) t
  have h := (hp.mul_const A).mul hm
  have hminus : (-Complex.I : ℂ) • K = -(Complex.I • K) := by
    ext i j
    change (-Complex.I) * K i j = -(Complex.I * K i j)
    ring
  have heq :
      ((NormedSpace.exp (t • (Complex.I • K)) * (Complex.I • K)) * A) *
          NormedSpace.exp (t • (-Complex.I • K)) +
        (NormedSpace.exp (t • (Complex.I • K)) * A) *
          ((-Complex.I • K) * NormedSpace.exp (t • (-Complex.I • K))) =
      Complex.I • conjugateAt K t (matComm K A) := by
    simp only [conjugateAt, segment, matComm]
    rw [hminus]
    simp only [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_neg, Matrix.mul_assoc]
  exact h.congr_deriv heq

theorem signal_cons (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (k : Setting) (w : Word) (A : Mat V Q) (t : ℝ) (s : Fin w.length → ℝ) :
  signal Q G J U (k :: w) A (Fin.cons t s) =
    vacEntry Q (conjugateAt (settingMatrix Q G J U k) t
      ((propagator (settingMatrix Q G J U) w s)ᴴ * A *
        propagator (settingMatrix Q G J U) w s)) := by
  simp only [signal, propagator, Fin.cons_succ, Fin.cons_zero,
    Matrix.conjTranspose_mul, segment_adjoint Q _ (setting_hermitian Q G J U k),
    conjugateAt, mul_assoc]

/- The induction carries arbitrary fixed left/right matrices. Its tail
   identity is established for every real head duration; only then do we
   form the actual scalar HasDerivAt witnesses and take their derivatives. -/
theorem mixed_sandwich (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) (A L R : Mat V Q) :
  mixedRight w.length (fun t : Fin w.length → ℝ =>
    let W := propagator (settingMatrix Q G J U) w t
    vacEntry Q (L * (Wᴴ * A * W) * R)) =
      Complex.I ^ w.length * vacEntry Q (L * matrixWord (settingMatrix Q G J U) w A * R) ∧
  mixedTwo w.length (fun t : Fin w.length → ℝ =>
    let W := propagator (settingMatrix Q G J U) w t
    vacEntry Q (L * (Wᴴ * A * W) * R)) =
      Complex.I ^ w.length * vacEntry Q (L * matrixWord (settingMatrix Q G J U) w A * R) := by
    have hScalarType (f : ℝ → ℂ) (d : ℂ) (x : ℝ) :
        (@HasDerivAt ℝ (inferInstance : NontriviallyNormedField ℝ) ℂ
          Complex.instNormedAddCommGroup.toAddCommGroup
          instInnerProductSpaceRealComplex.toModule
          (inferInstance : TopologicalSpace ℂ) (inferInstance : ContinuousSMul ℝ ℂ)
          f d x) =
        (@HasDerivAt ℝ (inferInstance : NontriviallyNormedField ℝ) ℂ
          Complex.addCommGroup
          instInnerProductSpaceRealComplex.toModule
          (inferInstance : TopologicalSpace ℂ) (inferInstance : ContinuousSMul ℝ ℂ)
          f d x) := by
      with_reducible_and_instances rfl
    have hComplexFieldAdd :
        Complex.instNormedField.toNormedCommRing.toAddCommGroup = Complex.addCommGroup := by
      with_reducible_and_instances rfl
    have hComplexModule :
        (NormedAlgebra.toNormedSpace ℂ : NormedSpace ℝ ℂ).toModule =
          instInnerProductSpaceRealComplex.toModule := by
      with_reducible_and_instances rfl
    induction w generalizing A L R with
    | nil => simp [mixedRight, mixedTwo, propagator, matrixWord]
    | cons k w ih =>
      let K := settingMatrix Q G J U k
      let B := matrixWord (settingMatrix Q G J U) w A
      have htail (r : ℝ) :
          mixedRight w.length (fun s : Fin w.length → ℝ =>
            let W := propagator (settingMatrix Q G J U) (k :: w) (Fin.cons r s)
            vacEntry Q (L * (Wᴴ * A * W) * R)) =
            Complex.I ^ w.length * vacEntry Q (L * conjugateAt K r B * R) ∧
          mixedTwo w.length (fun s : Fin w.length → ℝ =>
            let W := propagator (settingMatrix Q G J U) (k :: w) (Fin.cons r s)
            vacEntry Q (L * (Wᴴ * A * W) * R)) =
            Complex.I ^ w.length * vacEntry Q (L * conjugateAt K r B * R) := by
        have ht := ih A (L * (segment K r)ᴴ) (segment K r * R)
        simpa only [propagator, Fin.cons_zero, Fin.cons_succ, Matrix.conjTranspose_mul,
          segment_adjoint Q K (setting_hermitian Q G J U k) r,
          conjugateAt, K, B, mul_assoc] using ht
      have hd (r : ℝ) :
          HasDerivAt (fun x : ℝ =>
            Complex.I ^ w.length * vacEntry Q (L * conjugateAt K x B * R))
            (Complex.I ^ w.length *
              vacEntry Q (L * (Complex.I • conjugateAt K r (matComm K B)) * R)) r := by
        have hmat := ((conjugate_deriv Q K B r).const_mul L).mul_const R
        have hv := (vacCLM (V := V) Q).hasFDerivAt.comp_hasDerivAt r hmat
        have hv' : HasDerivAt (fun x : ℝ => vacEntry Q (L * conjugateAt K x B * R))
            (vacEntry Q (L * (Complex.I • conjugateAt K r (matComm K B)) * R)) r := by
          have hvNorm :
              @HasDerivAt ℝ (inferInstance : NontriviallyNormedField ℝ) ℂ
                Complex.instNormedAddCommGroup.toAddCommGroup
                instInnerProductSpaceRealComplex.toModule
                (inferInstance : TopologicalSpace ℂ) (inferInstance : ContinuousSMul ℝ ℂ)
                (fun x : ℝ => vacEntry Q (L * conjugateAt K x B * R))
                (vacEntry Q (L * (Complex.I • conjugateAt K r (matComm K B)) * R)) r := by
            with_unfolding_all exact hv
          exact Eq.mp (hScalarType _ _ _) hvNorm
        with_reducible_and_instances
          simpa +instances only [hComplexFieldAdd, hComplexModule] using
            hv'.const_mul (Complex.I ^ w.length)
      have hright :
          HasDerivAt (fun r : ℝ => mixedRight w.length
            (fun s : Fin w.length → ℝ =>
              let W := propagator (settingMatrix Q G J U) (k :: w) (Fin.cons r s)
              vacEntry Q (L * (Wᴴ * A * W) * R)))
            (Complex.I ^ w.length *
              vacEntry Q (L * (Complex.I • matComm K B) * R)) 0 := by
        have heq : (fun r : ℝ => mixedRight w.length
            (fun s : Fin w.length → ℝ =>
              let W := propagator (settingMatrix Q G J U) (k :: w) (Fin.cons r s)
              vacEntry Q (L * (Wᴴ * A * W) * R))) =
            (fun r : ℝ => Complex.I ^ w.length * vacEntry Q (L * conjugateAt K r B * R)) :=
          funext fun r => (htail r).1
        rw [heq]
        simpa [conjugateAt, segment] using hd 0
      have htwo :
          HasDerivAt (fun r : ℝ => mixedTwo w.length
            (fun s : Fin w.length → ℝ =>
              let W := propagator (settingMatrix Q G J U) (k :: w) (Fin.cons r s)
              vacEntry Q (L * (Wᴴ * A * W) * R)))
            (Complex.I ^ w.length *
              vacEntry Q (L * (Complex.I • matComm K B) * R)) 0 := by
        have heq : (fun r : ℝ => mixedTwo w.length
            (fun s : Fin w.length → ℝ =>
              let W := propagator (settingMatrix Q G J U) (k :: w) (Fin.cons r s)
              vacEntry Q (L * (Wᴴ * A * W) * R))) =
            (fun r : ℝ => Complex.I ^ w.length * vacEntry Q (L * conjugateAt K r B * R)) :=
          funext fun r => (htail r).2
        rw [heq]
        simpa [conjugateAt, segment] using hd 0
      have hvalue :
          Complex.I ^ w.length * vacEntry Q (L * (Complex.I • matComm K B) * R) =
          Complex.I ^ (k :: w).length *
            vacEntry Q (L * matrixWord (settingMatrix Q G J U) (k :: w) A * R) := by
        simp only [List.length_cons, pow_succ, matrixWord, B, K,
          mul_smul_comm, smul_mul_assoc, vacEntry, Matrix.smul_apply, smul_eq_mul]
        ring
      constructor
      · change derivWithin _ (Set.Ici 0) 0 = _
        exact (hright.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.mpr le_rfl))).trans hvalue
      · change deriv _ 0 = _
        exact htwo.deriv.trans hvalue

theorem mixed_head_hasDerivAt (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (k : Setting) (w : Word) (A : Mat V Q) (t : ℝ) :
  HasDerivAt
    (fun r : ℝ => mixedRight w.length
      (fun s => signal Q G J U (k :: w) A (Fin.cons r s)))
    ((Complex.I ^ w.length) * vacEntry Q
      (Complex.I • conjugateAt (settingMatrix Q G J U k) t
        (matComm (settingMatrix Q G J U k) (matrixWord (settingMatrix Q G J U) w A)))) t := by
    have hScalarType (f : ℝ → ℂ) (d : ℂ) (x : ℝ) :
        (@HasDerivAt ℝ (inferInstance : NontriviallyNormedField ℝ) ℂ
          Complex.instNormedAddCommGroup.toAddCommGroup
          instInnerProductSpaceRealComplex.toModule
          (inferInstance : TopologicalSpace ℂ) (inferInstance : ContinuousSMul ℝ ℂ)
          f d x) =
        (@HasDerivAt ℝ (inferInstance : NontriviallyNormedField ℝ) ℂ
          Complex.addCommGroup
          instInnerProductSpaceRealComplex.toModule
          (inferInstance : TopologicalSpace ℂ) (inferInstance : ContinuousSMul ℝ ℂ)
          f d x) := by
      with_reducible_and_instances rfl
    have hComplexFieldAdd :
        Complex.instNormedField.toNormedCommRing.toAddCommGroup = Complex.addCommGroup := by
      with_reducible_and_instances rfl
    have hComplexModule :
        (NormedAlgebra.toNormedSpace ℂ : NormedSpace ℝ ℂ).toModule =
          instInnerProductSpaceRealComplex.toModule := by
      with_reducible_and_instances rfl
    let K := settingMatrix Q G J U k
    let B := matrixWord (settingMatrix Q G J U) w A
    have heq : (fun r : ℝ => mixedRight w.length
        (fun s => signal Q G J U (k :: w) A (Fin.cons r s))) =
        (fun r : ℝ => Complex.I ^ w.length * vacEntry Q (conjugateAt K r B)) := by
      funext r
      have ht := (mixed_sandwich Q G J U w A (segment K r)ᴴ (segment K r)).1
      simpa only [signal, propagator, Fin.cons_succ, Fin.cons_zero,
        Matrix.conjTranspose_mul, segment_adjoint Q K (setting_hermitian Q G J U k) r,
        conjugateAt, K, B, mul_assoc] using ht
    rw [heq]
    have hv := (vacCLM (V := V) Q).hasFDerivAt.comp_hasDerivAt t
      (conjugate_deriv Q K B t)
    have hv' : HasDerivAt (fun r : ℝ => vacEntry Q (conjugateAt K r B))
        (vacEntry Q (Complex.I • conjugateAt K t (matComm K B))) t := by
      have hvNorm :
          @HasDerivAt ℝ (inferInstance : NontriviallyNormedField ℝ) ℂ
            Complex.instNormedAddCommGroup.toAddCommGroup
            instInnerProductSpaceRealComplex.toModule
            (inferInstance : TopologicalSpace ℂ) (inferInstance : ContinuousSMul ℝ ℂ)
            (fun r : ℝ => vacEntry Q (conjugateAt K r B))
            (vacEntry Q (Complex.I • conjugateAt K t (matComm K B))) t := by
        with_unfolding_all exact hv
      exact Eq.mp (hScalarType _ _ _) hvNorm
    with_reducible_and_instances
      simpa +instances only [hComplexFieldAdd, hComplexModule, K, B] using
        hv'.const_mul (Complex.I ^ w.length)

theorem jet_formula (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) (A : Mat V Q) :
  jetRight Q G J U w A =
    Complex.I ^ w.length * vacEntry Q (matrixWord (settingMatrix Q G J U) w A) ∧
  jetTwo Q G J U w A =
    Complex.I ^ w.length * vacEntry Q (matrixWord (settingMatrix Q G J U) w A) := by
    have hsignal : signal Q G J U w A =
        (fun t : Fin w.length → ℝ =>
          let W := propagator (settingMatrix Q G J U) w t
          vacEntry Q (Wᴴ * A * W)) := by
      funext t
      simp only [signal]
    unfold jetRight jetTwo
    rw [hsignal]
    simpa +instances only [one_mul, mul_one] using mixed_sandwich Q G J U w A 1 1

theorem signal_readouts_real (Q R : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) (t : Fin w.length → ℝ) :
  (signal Q G J U w (qMatrix Q R) t).im = 0 ∧
  (signal Q G J U w (pMatrix Q R) t).im = 0 := by
  have hreal (A : Mat V Q) (hA : A.IsHermitian) :
      (signal Q G J U w A t).im = 0 := by
    have hh := Matrix.isHermitian_conjTranspose_mul_mul
      (propagator (settingMatrix Q G J U) w t) hA
    have hz := hh.apply (vacIndex Q) (vacIndex Q)
    change conj (signal Q G J U w A t) = signal Q G J U w A t at hz
    have hi := congrArg Complex.im hz
    simp only [Complex.conj_im] at hi
    linarith
  exact ⟨hreal _ (readout_hermitian Q R).1, hreal _ (readout_hermitian Q R).2⟩

theorem readout_jets_real (Q R : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) :
  (jetRight Q G J U w (qMatrix Q R)).im = 0 ∧
  (jetRight Q G J U w (pMatrix Q R)).im = 0 := by
  have hHerm : ∀ (w : Word) (A : Mat V Q), A.IsHermitian →
      (Complex.I ^ w.length • matrixWord (settingMatrix Q G J U) w A).IsHermitian := by
    intro w
    induction w with
    | nil => intro A hA; simpa only [List.length_nil, pow_zero, one_smul, matrixWord] using hA
    | cons k w ih =>
      intro A hA
      let K := settingMatrix Q G J U k
      let B := Complex.I ^ w.length • matrixWord (settingMatrix Q G J U) w A
      have hB : B.IsHermitian := ih A hA
      have hK : K.IsHermitian := setting_hermitian Q G J U k
      have hc : (Complex.I • matComm K B).IsHermitian := by
        unfold Matrix.IsHermitian matComm
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_mul, hB.eq, hK.eq]
        ext i j
        simp [Matrix.smul_apply, Matrix.sub_apply]
        ring
      have heq : Complex.I ^ (k :: w).length •
          matrixWord (settingMatrix Q G J U) (k :: w) A = Complex.I • matComm K B := by
        simp only [List.length_cons, pow_succ, matrixWord, K, B, matComm,
          smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul,
          mul_comm (Complex.I ^ w.length) Complex.I]
      rw [heq]
      exact hc
  have hreal (A : Mat V Q) (hA : A.IsHermitian) : (jetRight Q G J U w A).im = 0 := by
    have hh := hHerm w A hA
    have hz := hh.apply (vacIndex Q) (vacIndex Q)
    change conj (Complex.I ^ w.length *
      vacEntry Q (matrixWord (settingMatrix Q G J U) w A)) =
      Complex.I ^ w.length * vacEntry Q (matrixWord (settingMatrix Q G J U) w A) at hz
    simp only [← (jet_formula Q G J U w A).1] at hz
    have hi := congrArg Complex.im hz
    simp only [Complex.conj_im] at hi
    linarith
  exact ⟨hreal _ (readout_hermitian Q R).1, hreal _ (readout_hermitian Q R).2⟩

theorem segment_physical_time (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (k : Setting) (t : ℝ) :
  NormedSpace.exp (t • (-Complex.I • ((J : ℂ) • settingMatrix Q G J U k))) =
    segment (settingMatrix Q G J U k) (J * t) := by
  unfold segment
  congr 1
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  ring

theorem physical_derivative_scaling (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (_hJ : 0 < J) (w : Word) (A : Mat V Q) :
  mixedRight w.length (fun t : Fin w.length → ℝ =>
    signal Q G J U w A (fun i => J * t i)) =
    (J : ℂ) ^ w.length * jetRight Q G J U w A := by
  /- The positivity hypothesis fixes forward physical time. The algebraic computation itself remains
     valid at other real J; no negative-time substitution enters the proof. -/
    have hScalarType (f : ℝ → ℂ) (d : ℂ) (x : ℝ) :
        (@HasDerivAt ℝ (inferInstance : NontriviallyNormedField ℝ) ℂ
          Complex.instNormedAddCommGroup.toAddCommGroup
          instInnerProductSpaceRealComplex.toModule
          (inferInstance : TopologicalSpace ℂ) (inferInstance : ContinuousSMul ℝ ℂ)
          f d x) =
        (@HasDerivAt ℝ (inferInstance : NontriviallyNormedField ℝ) ℂ
          Complex.addCommGroup
          instInnerProductSpaceRealComplex.toModule
          (inferInstance : TopologicalSpace ℂ) (inferInstance : ContinuousSMul ℝ ℂ)
          f d x) := by
      with_reducible_and_instances rfl
    have hComplexFieldAdd :
        Complex.instNormedField.toNormedCommRing.toAddCommGroup = Complex.addCommGroup := by
      with_reducible_and_instances rfl
    have hComplexModule :
        (NormedAlgebra.toNormedSpace ℂ : NormedSpace ℝ ℂ).toModule =
          instInnerProductSpaceRealComplex.toModule := by
      with_reducible_and_instances rfl
    have hs : ∀ (w : Word) (A L R : Mat V Q),
        mixedRight w.length (fun t : Fin w.length → ℝ =>
          let W := propagator (settingMatrix Q G J U) w (fun i => J * t i)
          vacEntry Q (L * (Wᴴ * A * W) * R)) =
        ((J : ℂ) * Complex.I) ^ w.length *
          vacEntry Q (L * matrixWord (settingMatrix Q G J U) w A * R) := by
      intro w
      induction w with
      | nil => intro A L R; simp [mixedRight, propagator, matrixWord]
      | cons k w ih =>
        intro A L R
        let K := settingMatrix Q G J U k
        let B := matrixWord (settingMatrix Q G J U) w A
        have ht (r : ℝ) :
            mixedRight w.length (fun s : Fin w.length → ℝ =>
              let W := propagator (settingMatrix Q G J U) (k :: w)
                (fun i => J * (Fin.cons (n := w.length) (α := fun _ => ℝ) r s i))
              vacEntry Q (L * (Wᴴ * A * W) * R)) =
            ((J : ℂ) * Complex.I) ^ w.length *
              vacEntry Q (L * conjugateAt K (J * r) B * R) := by
          have hi := ih A (L * (segment K (J * r))ᴴ) (segment K (J * r) * R)
          simpa only [propagator, Fin.cons_succ, Fin.cons_zero, Matrix.conjTranspose_mul,
            segment_adjoint Q K (setting_hermitian Q G J U k) (J * r),
            conjugateAt, K, B, mul_assoc] using hi
        have hm : HasDerivAt (fun r : ℝ => conjugateAt K (J * r) B)
            (J • (Complex.I • conjugateAt K (J * 0) (matComm K B))) 0 := by
          have hChain :=
            (conjugate_deriv Q K B (J * 0)).scomp 0 (hasDerivAt_const_mul J)
          with_unfolding_all exact hChain
        have hmLR := (hm.const_mul L).mul_const R
        have hv := (vacCLM (V := V) Q).hasFDerivAt.comp_hasDerivAt 0 hmLR
        have hv' : HasDerivAt
            (fun r : ℝ => vacEntry Q (L * conjugateAt K (J * r) B * R))
            (vacEntry Q (L *
              (J • (Complex.I • conjugateAt K (J * 0) (matComm K B))) * R)) 0 := by
          have hvNorm :
              @HasDerivAt ℝ (inferInstance : NontriviallyNormedField ℝ) ℂ
                Complex.instNormedAddCommGroup.toAddCommGroup
                instInnerProductSpaceRealComplex.toModule
                (inferInstance : TopologicalSpace ℂ) (inferInstance : ContinuousSMul ℝ ℂ)
                (fun r : ℝ => vacEntry Q (L * conjugateAt K (J * r) B * R))
                (vacEntry Q (L *
                  (J • (Complex.I • conjugateAt K (J * 0) (matComm K B))) * R)) 0 := by
            with_unfolding_all exact hv
          exact Eq.mp (hScalarType _ _ _) hvNorm
        have hzero : conjugateAt K (J * 0) (matComm K B) = matComm K B := by
          simp only [mul_zero, conjugateAt, segment, zero_smul,
            NormedSpace.exp_zero, one_mul, mul_one]
        rw [hzero] at hv'
        have hd : HasDerivAt
            (fun r : ℝ => ((J : ℂ) * Complex.I) ^ w.length *
              vacEntry Q (L * conjugateAt K (J * r) B * R))
            (((J : ℂ) * Complex.I) ^ w.length *
              vacEntry Q (L * (J • (Complex.I • matComm K B)) * R)) 0 := by
          with_reducible_and_instances
            simpa +instances only [hComplexFieldAdd, hComplexModule] using
              hv'.const_mul (((J : ℂ) * Complex.I) ^ w.length)
        have heq : (fun r : ℝ => mixedRight w.length
            (fun s : Fin w.length → ℝ =>
              let W := propagator (settingMatrix Q G J U) (k :: w)
                (fun i => J * (Fin.cons (n := w.length) (α := fun _ => ℝ) r s i))
              vacEntry Q (L * (Wᴴ * A * W) * R))) =
            (fun r : ℝ => ((J : ℂ) * Complex.I) ^ w.length *
              vacEntry Q (L * conjugateAt K (J * r) B * R)) := funext ht
        change derivWithin _ (Set.Ici 0) 0 = _
        rw [heq, hd.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.mpr le_rfl))]
        simp only [List.length_cons, pow_succ, matrixWord, B, K,
          mul_smul_comm, smul_mul_assoc, vacEntry, Matrix.smul_apply,
          Complex.real_smul, smul_eq_mul]
        ring
    have hh := hs w A 1 1
    have hsignal : (fun t : Fin w.length → ℝ =>
        signal Q G J U w A (fun i => J * t i)) =
        (fun t : Fin w.length → ℝ =>
          let W := propagator (settingMatrix Q G J U) w (fun i => J * t i)
          vacEntry Q (Wᴴ * A * W)) := by
      funext t
      simp only [signal]
    rw [hsignal, (jet_formula Q G J U w A).1]
    simpa +instances only [one_mul, mul_one, mul_pow, mul_assoc] using hh

theorem wordResponse_eq (Q R : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) (hQ : w.length + 1 ≤ Q) (hR : w.length + 1 ≤ R) :
  wordResponse Q R G J U w =
    vacuum (wordAction (setting G (J : ℂ) (U : ℂ)) w (a : Op V)) := by
  have hlin : ∀ (w : Word) (X Y : Mat V Q) (z : ℂ),
      matrixWord (settingMatrix Q G J U) w (X + z • Y) =
        matrixWord (settingMatrix Q G J U) w X +
          z • matrixWord (settingMatrix Q G J U) w Y := by
    intro w
    induction w with
    | nil => intro X Y z; rfl
    | cons k w ih =>
      intro X Y z
      rw [matrixWord, ih, matrixWord, matrixWord]
      simp only [matComm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
  have hsmul : ∀ (w : Word) (z : ℂ) (X : Mat V Q),
      matrixWord (settingMatrix Q G J U) w (z • X) =
        z • matrixWord (settingMatrix Q G J U) w X := by
    intro w
    induction w with
    | nil => intro z X; rfl
    | cons k w ih =>
      intro z X
      rw [matrixWord, ih, matrixWord]
      simp only [matComm, mul_smul_comm, smul_mul_assoc, smul_sub]
  have hrecon := readout_reconstruct (V := V) Q R (by omega : 0 < R)
  have hword := congrArg (matrixWord (settingMatrix Q G J U) w) hrecon
  rw [hsmul, hlin] at hword
  have hv := congrArg (vacEntry Q) hword
  change (Real.sqrt (R : ℝ) : ℂ) *
      (vacEntry Q (matrixWord (settingMatrix Q G J U) w (qMatrix Q R)) +
        Complex.I * vacEntry Q (matrixWord (settingMatrix Q G J U) w (pMatrix Q R))) =
      vacEntry Q (matrixWord (settingMatrix Q G J U) w (readoutAnn Q R)) at hv
  unfold wordResponse
  rw [(jet_formula Q G J U w (qMatrix Q R)).1,
    (jet_formula Q G J U w (pMatrix Q R)).1]
  calc
    _ = (Real.sqrt (R : ℝ) : ℂ) *
        (vacEntry Q (matrixWord (settingMatrix Q G J U) w (qMatrix Q R)) +
          Complex.I * vacEntry Q (matrixWord (settingMatrix Q G J U) w (pMatrix Q R))) := by
      have hi : Complex.I ^ w.length ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      field_simp [hi]
    _ = vacEntry Q (matrixWord (settingMatrix Q G J U) w (readoutAnn Q R)) := hv
    _ = vacuum (wordAction (setting G (J : ℂ) (U : ℂ)) w (a : Op V)) :=
      word_vacuum_ann Q R w hQ hR G J U

theorem recipeResponse_eq (Q R : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) (P : Recipe)
    (hQ : aDegree P + 10 ≤ Q) (hR : aDegree P + 10 ≤ R) :
  recipeResponse Q R G J U P = -vacuum (Recipe.eval G (J : ℂ) (U : ℂ) P) := by
  have hlist : ∀ L : WordList,
      (∀ t ∈ L, t.2.length + 1 ≤ Q) → (∀ t ∈ L, t.2.length + 1 ≤ R) →
      (L.map (fun t => t.1 * wordResponse Q R G J U t.2)).sum =
        vacEntry Q (matrixWords (settingMatrix Q G J U) L (readoutAnn Q R)) := by
    intro L
    induction L with
    | nil => intro _ _; simp [matrixWords, vacEntry]
    | cons t L ih =>
      rcases t with ⟨z, w⟩
      intro hLQ hLR
      have hw := wordResponse_eq Q R G J U w
        (hLQ (z, w) List.mem_cons_self) (hLR (z, w) List.mem_cons_self)
      have ht := ih (fun t ht => hLQ t (List.mem_cons_of_mem _ ht))
        (fun t ht => hLR t (List.mem_cons_of_mem _ ht))
      simp only [List.map_cons, List.sum_cons, matrixWords]
      rw [hw, ht, ← word_vacuum_ann Q R w
        (hLQ (z, w) List.mem_cons_self) (hLR (z, w) List.mem_cons_self) G J U]
      rfl
  unfold recipeResponse
  rw [hlist (recipeWords (J : ℂ) (U : ℂ) P)
    (fun t ht => by have hb := recipeWords_length (J : ℂ) (U : ℂ) P t ht; omega)
    (fun t ht => by have hb := recipeWords_length (J : ℂ) (U : ℂ) P t ht; omega)]
  exact recipe_cutoff Q R G J U hJ hU P hQ hR

theorem same_recipeResponse_both_hosts
    {W : Type v} [Fintype W]
    (G : SimpleGraph (Option V)) (G' : SimpleGraph (Option W))
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) (P : Recipe) :
  let d := aDegree P + 9
  let L := recipeWords (J : ℂ) (U : ℂ) P
  recipeResponse (d + 1) (d + 1) G J U P =
    -vacuum (Recipe.eval G (J : ℂ) (U : ℂ) P) ∧
  recipeResponse (d + 1) (d + 1) G' J U P =
    -vacuum (Recipe.eval G' (J : ℂ) (U : ℂ) P) ∧
  (∀ t ∈ L, t.2.length ≤ d) := by
  dsimp only
  exact ⟨recipeResponse_eq _ _ G J U hJ hU P (by omega) (by omega),
    recipeResponse_eq _ _ G' J U hJ hU P (by omega) (by omega),
    recipeWords_length (J : ℂ) (U : ℂ) P⟩

end AbPhLean.C143ActualFiniteFockJets
