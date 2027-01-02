/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Teleportation.History
public import LeanPool.C19Teleportation.QuantumAlgComparison
meta import LeanPoolLinters.Challenge

/-! # Teleportation algebra from cubical Bell readouts -/

challenge_pair

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open LeanEinstein.Stage1 C19Bell C19Teleportation
open C19Heisenberg (shellEnergy)
open C19Bell.OneWord (Coeff)
open scoped ComplexConjugate

public theorem problem_teleportation_orthonormal :
    ∀ {z : ℂ} (_hz : balanced z) (a b : Fin 4),
    overlap (bell z a) (bell z b) = if a = b then 1 else 0 :=
  _root_.C19Teleportation.orthonormal

public theorem problem_teleportation_decomposition :
    ∀ {z : ℂ} (_hz : balanced z) (y : ℂ) (v : UniformCell2)
    (i j k : Fin 2),
    v i * pair y j k =
      ∑ a, bell z a i j *
        ((if a = 0 then -(conj z * y) else conj z * y) * rotor a v k) :=
  _root_.C19Teleportation.decomposition

public theorem problem_teleportation_recoverable_iff :
    ∀ {z : ℂ} (_hz : z ≠ 0) (R : Coeff),
    Function.Injective (idle z R) ↔ detPair R ≠ 0 :=
  _root_.C19Teleportation.recoverable_iff

public theorem problem_teleportation_exact_recovery :
    ∀ {z y : ℂ} (_hz : balanced z) (_hy : balanced y)
    (v : UniformCell2) (a : Fin 4),
    conj (residual z y) • ((2 : ℂ) • corrected z y v a) = v :=
  _root_.C19Teleportation.exact_recovery

public theorem problem_teleportation_line_capacity :
    ∀ {z : ℂ} (_hz : balanced z) {M : Type} [Fintype M]
    (send : Fin 4 → M) (D : M → UniformCell2 → UniformCell2)
    (_h : restoresLine z send D),
    4 ≤ Fintype.card M :=
  _root_.C19Teleportation.line_capacity

public theorem problem_teleportation_decoupling :
    ∀ {n : ℕ} {z y : ℂ} (_hz : balanced z) (_hy : balanced y)
    (V : Register n) (r s : Fin n) (i j : Fin 2),
    mixture (tagged z y V) r s i j =
      if i = j then marginal V r s / 2 else 0 :=
  _root_.C19Teleportation.decoupling

public theorem problem_teleportation_reference_channel :
    ∀ {n : ℕ} {z y : ℂ} (_hz : balanced z) (_hy : balanced y)
    (V : Register n) (r s : Fin n) (i j : Fin 2),
    mixture (output z y V) r s i j = V r i * conj (V s j) :=
  _root_.C19Teleportation.reference_channel

public theorem problem_teleportation_teleportation :
    ∀ {h : ℝ} (_hh : 0 < h) {k l : LatticeMomentum}
    (_ne : shellEnergy k ≠ shellEnergy l) (w : CubicalCell8) (_hw : w 0 = 1),
    let W := OneWord.output h k l w
    FreelyEvolves h (Unequal.path h k l 1 1) ∧
    W 6 ≠ 0 ∧
    (∀ a b, overlap (onFirst a (OneWord.unit W)) (onFirst b (OneWord.unit W)) =
      if a = b then 1 else 0) ∧
    (∀ v, assemble (scale W) (recordColumn W v) = attach v (OneWord.unit W)) ∧
    (∀ v a, weight (recordColumn W v a) = weight v / 4 ∧
      decode (label (bits a)) (recordColumn W v a) = v) ∧
    (∀ v i j, (∑ a, cross (recordColumn W v a) (recordColumn W v a) i j) =
      if i = j then (weight v : ℂ) / 2 else 0) ∧
    (∀ v u i j, (∑ a, cross (rotor a (recordColumn W v a))
      (rotor a (recordColumn W u a)) i j) = v i * conj (u j)) :=
  _root_.C19Teleportation.teleportation

public theorem problem_teleportation_native_channel :
    ∀ {h : ℝ} (_hh : 0 < h) {k l : LatticeMomentum}
    (_ne : shellEnergy k ≠ shellEnergy l) (w : CubicalCell8) (_hw : w 0 = 1),
    let z := scale (OneWord.output h k l w)
    (∀ n (V : Register n) r s i j, mixture (tagged z z V) r s i j =
      if i = j then marginal V r s / 2 else 0) ∧
    (∀ n (V : Register n) r s i j, mixture (output z z V) r s i j =
      V r i * conj (V s j)) ∧
    (∀ a, (-2 : ℂ) • output z z (pair z) a = pair z) ∧
    (∀ u v, pair z ≠ productPair u v) ∧
    (∀ send D, ¬ restoresLine z (send : Fin 4 → Bool) D) ∧
    restoresLine z bits (fun b => decode (label b)) :=
  _root_.C19Teleportation.native_channel

public theorem problem_teleportation_example_launch :
    ∀ (h t : ℝ) (_hh : 0 < h) (_ht : 0 < t),
    let k : LatticeMomentum := ![t, 0, 0]
    let l : LatticeMomentum := ![-2 * t, 0, 0]
    let w : CubicalCell8 := fun _ => 1
    let W := OneWord.output h k l w
    FreelyEvolves h (Unequal.path h k l 1 1) ∧
    ∀ v a, weight (recordColumn W v a) = weight v / 4 ∧
      decode (label (bits a)) (recordColumn W v a) = v :=
  _root_.C19Teleportation.example_launch

open QuantumAlg QuantumAlg.PureState QuantumAlg.Gate
open Complex (I)

public theorem problem_native_branch_eq_external :
    ∀ (z y : ℂ) (v : UniformCell2) (a : Fin 4),
    externalVector (branch z y v a) =
      externalFactor z y a •
        (teleportBranchGate (externalBits a).1 (externalBits a).2).applyVec
          (externalVector v) :=
  _root_.C19Teleportation.native_branch_eq_external

public theorem problem_native_external_factor_norm :
    ∀ {z y : ℂ} (_hz : balanced z) (_hy : balanced y) (a : Fin 4),
    Complex.normSq (externalFactor z y a) = 1 / 4 :=
  _root_.C19Teleportation.native_external_factor_norm

public theorem problem_native_external_correction :
    ∀ {z y : ℂ} (_hz : balanced z) (_hy : balanced y)
      (v : UniformCell2) (a : Fin 4),
    (externalFactor z y a)⁻¹ •
      (teleportCorrection (externalBits a).1 (externalBits a).2).applyVec
        (externalVector (branch z y v a)) = externalVector v :=
  _root_.C19Teleportation.native_external_correction

public theorem problem_native_external_matched_decode :
    ∀ {z : ℂ} (_hz : balanced z) (v : UniformCell2) (a : Fin 4),
    (externalFactor z z a)⁻¹ •
      (teleportCorrection (externalBits a).1 (externalBits a).2).applyVec
        (externalVector (branch z z v a)) =
      externalVector (decode a (branch z z v a)) :=
  _root_.C19Teleportation.native_external_matched_decode

public theorem problem_native_pair_eq_external_bell :
    ∀ (z : ℂ),
    externalPair (pair z) = (z / QuantumAlg.PureState.invSqrt2) •
      (Gate.tensor (1 : Gate 1) (X * Z)).applyVec (QuantumAlg.bell : StateVector 2) :=
  _root_.C19Teleportation.native_pair_eq_external_bell
