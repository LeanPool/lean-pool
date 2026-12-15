/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143FiniteCorner
public import LeanPool.BoseHubbardRootIdentification.C143ActualPositiveDurationJetsDraft

/-!
# Finite physical corner limit for the driven C143 model

The chronological finite Fock signal used by rooted reconstruction has the
capped limit needed in Appendix B.4. The time scaling uses the common
physical coupling and the limit equals the previously verified mixed jet.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace AbPhLean.C143ActualFiniteFockJets

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualPermittedAdjointWords
open AbPhLean.C143ActualFiniteFock
open AbPhLean.C143ActualFiniteFockCutoff
open C143FiniteCorner C143MarkedCutoffTransfer

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The finite occupation index set for the cap-`Q` matrix signal. -/
local instance (Q : ℕ) : Fintype (Occ V Q) := by
  classical
  change Fintype {m : Option V → Fin (Q + 1) // ∑ i : Option V, (m i).val ≤ Q}
  exact Subtype.fintype _

private def leftTime {Q : ℕ} (K : Setting → Mat V Q) (c : ℝ) (k : Setting) (t : ℝ) :
    Mat V Q := NormedSpace.exp ((c * t) • (Complex.I • K k))

private def rightTime {Q : ℕ} (K : Setting → Mat V Q) (c : ℝ) (k : Setting) (t : ℝ) :
    Mat V Q := segment (K k) (c * t)

private theorem propagator_sandwich (Q : ℕ) (K : Setting → Mat V Q)
    (hK : ∀ k, (K k).IsHermitian) (c : ℝ) (A : Mat V Q) (w : Word)
    (t : Fin w.length → ℝ) :
    (propagator K w (fun i => c * t i))ᴴ * A * propagator K w (fun i => c * t i) =
      sandwich (leftTime K c) (rightTime K c) A w t := by
  induction w with
  | nil => simp [propagator, sandwich]
  | cons k w ih =>
    simp only [propagator, sandwich, Matrix.conjTranspose_mul,
      segment_adjoint Q (K k) (hK k), leftTime, rightTime, ← ih, mul_assoc]

private theorem wordDerivative_matrixWord (Q : ℕ) (K : Setting → Mat V Q)
    (a : ℂ) (A : Mat V Q) (w : Word) :
    wordDerivative (fun k => a • K k) (fun k => -a • K k) A w =
      a ^ w.length • matrixWord K w A := by
  induction w with
  | nil => simp [wordDerivative, matrixWord]
  | cons k w ih =>
    rw [wordDerivative, ih, matrixWord]
    simp only [matComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg, List.length_cons, pow_succ]
    rw [mul_comm a (a ^ w.length)]

/-- Exact finite-capped corner limit in physical time, in the existing
normalized setting convention. The formula holds for every readout matrix. -/
theorem finitePhysicalCorner_tendsto_scaled (Q : ℕ) (G : SimpleGraph (Option V))
    (J U c : ℝ) (w : Word) (A : Mat V Q) :
    Tendsto (rectangularDifference (fun t => signal Q G J U w A (fun i => c * t i)))
      (𝓝[>] 0) (𝓝 ((c : ℂ) ^ w.length * jetRight Q G J U w A)) := by
  let K := settingMatrix Q G J U
  let a := (c : ℂ) * Complex.I
  let v := vacCLM (V := V) Q
  have hl (k : Setting) : HasDerivAt (leftTime K c k) (a • K k) 0 := by
    have h := (hasDerivAt_exp_smul_const (Complex.I • K k) (c * 0)).scomp 0
      (hasDerivAt_const_mul c)
    have heq : c • (Complex.I • K k) = a • K k := by
      rw [← smul_assoc, Complex.real_smul]
    simp only [Function.comp_def, mul_zero, zero_smul, NormedSpace.exp_zero, one_mul, heq] at h
    with_unfolding_all exact h
  have hr (k : Setting) : HasDerivAt (rightTime K c k) (-a • K k) 0 := by
    have h := (segment_deriv Q (K k) (c * 0)).scomp 0 (hasDerivAt_const_mul c)
    have heq : c • (-Complex.I • K k) = -a • K k := by
      rw [← smul_assoc, Complex.real_smul, mul_neg]
    simp only [Function.comp_def, mul_zero, segment, zero_smul, NormedSpace.exp_zero,
      one_mul, heq] at h
    with_unfolding_all exact h
  have hc := tendsto_difference (leftTime K c) (rightTime K c)
    (fun k => a • K k) (fun k => -a • K k)
    (fun k => by simp [leftTime]) (fun k => by simp [rightTime, segment]) hl hr A w
  rw [wordDerivative_matrixWord Q K a A w] at hc
  have hv : Tendsto (fun h => v (difference (sandwich (leftTime K c) (rightTime K c) A w) h))
      (𝓝[>] 0) (𝓝 (v (a ^ w.length • matrixWord K w A))) :=
    (v.continuous.tendsto _).comp hc
  have hsig : (fun t => signal Q G J U w A (fun i => c * t i)) =
      fun t => v (sandwich (leftTime K c) (rightTime K c) A w t) := by
    funext t
    have h := propagator_sandwich Q K (setting_hermitian Q G J U) c A w t
    exact congrArg (vacEntry Q) h
  have hdiff : rectangularDifference (fun t => signal Q G J U w A (fun i => c * t i)) =
      fun h => v (difference (sandwich (leftTime K c) (rightTime K c) A w) h) := by
    funext h
    rw [hsig, ← difference_complex]
    exact difference_map v.toLinearMap _ h
  have hval : v (a ^ w.length • matrixWord K w A) =
      (c : ℂ) ^ w.length * jetRight Q G J U w A := by
    rw [(jet_formula Q G J U w A).1]
    change vacEntry Q (a ^ w.length • matrixWord K w A) = _
    simp only [vacEntry, Matrix.smul_apply, smul_eq_mul, a, K, mul_pow, mul_assoc]
  rw [hdiff, ← hval]
  exact hv

/-- The printed physical-time specialization uses the common drive coupling. -/
theorem finitePhysicalCorner_tendsto (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (w : Word) (A : Mat V Q) :
    Tendsto (rectangularDifference (fun t => signal Q G J U w A (fun i => J * t i)))
      (𝓝[>] 0) (𝓝 ((J : ℂ) ^ w.length * jetRight Q G J U w A)) :=
  finitePhysicalCorner_tendsto_scaled Q G J U J w A

/-- The exact normalized jet is also the right limit of finite nonnegative
observations before physical-time rescaling. -/
theorem finiteCorner_tendsto (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (w : Word) (A : Mat V Q) :
    Tendsto (rectangularDifference (signal Q G J U w A))
      (𝓝[>] 0) (𝓝 (jetRight Q G J U w A)) := by
  have h := finitePhysicalCorner_tendsto_scaled Q G J U 1 w A
  simpa using h

end AbPhLean.C143ActualFiniteFockJets
