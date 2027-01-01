/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bell.Comparison
public import LeanPool.C19Bell.MathlibCHSHBridge
public import LeanPool.C19Bell.MathlibJointBridge
meta import LeanPoolLinters.Challenge

/-! # Bell bounds and singlet correlations from cubical spin readouts -/

challenge_pair

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open LeanEinstein.Stage1 C19Born.Angles
open C19Heisenberg (shellEnergy)
open C19Bell C19Bell.Origin C19Bell.CommonTurn C19Bell.FixedPair
open C19Bell.OneWord (Coeff unit entry localWord output)
open C19Bell.SpinTest (partner)

public theorem problem_bell_separated :
    ∀ {n : ℕ} {A B : Set Site} (t : Trial n A B) (h : ℝ) (a b : Bool),
    traceAt n A (t.history h a b) = traceAt n A (t.history h a false) ∧
    traceAt n B (t.history h a b) = traceAt n B (t.history h false b) :=
  _root_.C19Bell.Trial.separated

public theorem problem_bell_memory_bound :
    ∀ {n : ℕ} {A B : Set Site} {Ω : Type}
      (h : ℝ) (t : Ω → Trial n A B)
    (L : Ω → Meter n A) (R : Ω → Meter n B)
    (μ : Average Ω),
    |score (fun a b => μ.eval (fun i => product h (t i) (L i) (R i) a b))| ≤ 2 :=
  _root_.C19Bell.memory_bound

public theorem problem_bell_invariant_iff :
    ∀ (T : Coeff),
    invariantLine T ↔ T = 0 ∨ Origin.singlet T :=
  _root_.C19Bell.CommonTurn.invariant_iff

public theorem problem_bell_unique_project :
    ∃! F : Coeff →ₗ[ℂ] Coeff, selectsFixed F :=
  _root_.C19Bell.CommonTurn.unique_project

public theorem problem_bell_verdict :
    ∀ {h : ℝ} (_hh : 0 < h) {k l : LatticeMomentum}
    (_ne : shellEnergy k ≠ shellEnergy l) (w : CubicalCell8) (_hw : w 0 = 1),
    let f := Unequal.path h k l 1 1
    let first := localWord (f 0) (f 1) 0 w
    let second := output h k l w
    FreelyEvolves h f ∧
    singlet (entry first) ∧ singlet (entry second) ∧
    sameRay (unit first) (unit second) ∧
    (∀ m n x, ¬ singlet (ordered ((f m).psi x) ((f n).psi x))) ∧
    (∀ m n x, let W := localWord (f m) (f n) x w
              entry W = 0 ∨ sameRay (unit first) (unit W)) ∧
    (f 2).psi 0 ≠ Unequal.separateSum h k l ∧
    entry second = entry (Creation.raiseBits ((f 1).psi 0)
      (Creation.raiseBits (Unequal.separateSum h k l) w)) :=
  _root_.C19Bell.Origin.verdict

public theorem problem_bell_law :
    ∀ {W : CubicalCell8} (_nz : W 6 ≠ 0)
    {u v : UniformCell2} (_hu : u ≠ 0) (_hv : v ≠ 0),
    let T := unit W
    let a := weight T u v
    let b := weight T u (partner v)
    let c := weight T (partner u) v
    let d := weight T (partner u) (partner v)
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    a+b+c+d = 1 ∧ a+b = 1/2 ∧ c+d = 1/2 ∧ a+c = 1/2 ∧ b+d = 1/2 ∧
    corr T u v = -((axis u).dot (axis v)) :=
  _root_.C19Bell.FixedPair.law

public theorem problem_bell_ceiling :
    ∀ {W : CubicalCell8} (_nz : W 6 ≠ 0)
    {u v : Bool → UniformCell2} (_hu : ∀ i, u i ≠ 0) (_hv : ∀ j, v j ≠ 0),
    |score (table (unit W) u v)| ≤ 2 * Real.sqrt 2 :=
  _root_.C19Bell.FixedPair.ceiling

public theorem problem_bell_comparison :
    ∃ u v : Bool → UniformCell2,
      (∀ i, u i ≠ 0 ∧ axis (u i) = inputAxis i) ∧
      (∀ j, v j ≠ 0 ∧ axis (v j) = analyzerAxis j) ∧
      ∀ {h : ℝ}, 0 < h → ∀ {k l : LatticeMomentum}, shellEnergy k ≠ shellEnergy l →
      ∀ w : CubicalCell8, w 0 = 1 → result h k l w u v :=
  _root_.C19Bell.FixedPair.bell

public theorem problem_bell_example_family :
    ∃ u v : Bool → UniformCell2, ∀ h t : ℝ, 0 < h → 0 < t →
      result h ![t,0,0] ![-2*t,0,0] (fun _ => 1) u v :=
  _root_.C19Bell.FixedPair.example_family

/-- The native binary separated trace and common normalized weights obey independently formalized
CHSH. -/
public theorem problem_binary_ensemble_mathlib_bound :
    ∀ {n : ℕ} {A B : Set Site} {ι : Type} [Fintype ι],
      ∀ (h : ℝ) (t : ι → Trial n A B)
        (L : BinaryMeter n A) (R : BinaryMeter n B)
        (w : ι → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
        |score (correlations h t L.toMeter R.toMeter w)| ≤ 2 :=
  _root_.C19Bell.binary_ensemble_mathlib_bound

/-- Native analyzer spinor axes instantiate the independent joint matrix CHSH tuple. -/
public theorem problem_native_joint_CHSHTuple :
    ∀ (u v : Bool → UniformCell2), (∀ i, u i ≠ 0) → (∀ i, v i ≠ 0) →
      IsCHSHTuple (leftMatrix (axis (u false))) (leftMatrix (axis (u true)))
        (rightMatrix (axis (v false))) (rightMatrix (axis (v true))) :=
  _root_.C19Bell.FixedPair.native_joint_CHSHTuple

/-- The independent matrix expectation of the exact native normalized record equals its signed
correlation. -/
public theorem problem_native_expectation_corr :
    ∀ (W : CubicalCell8), W 6 ≠ 0 →
      ∀ {u v : UniformCell2}, u ≠ 0 → v ≠ 0 →
      expectation W (leftMatrix (axis u) * rightMatrix (axis v)) =
        corr (unit W) u v :=
  _root_.C19Bell.FixedPair.native_expectation_corr

/-- The independent Tsirelson operator bound transports to the actual native joint table score. -/
public theorem problem_native_joint_mathlib_score_bound :
    ∀ {W : CubicalCell8}, W 6 ≠ 0 →
      ∀ (u v : Bool → UniformCell2), (∀ i, u i ≠ 0) → (∀ i, v i ≠ 0) →
        score (table (unit W) u v) ≤ 2 * Real.sqrt 2 :=
  _root_.C19Bell.FixedPair.native_joint_mathlib_score_bound
