/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SandierSerfaty.Statements.Jellium.Theorems.DivTwoPiTriangularEnergyLeNeutralEnergy
public import LeanPool.SandierSerfaty.Statements.Sphere.Theorems.SphereLogEnergyAsymptotics
public import LeanPool.SandierSerfaty.Statements.Torus.Theorems.MulTriangularEnergyLeTorusEnergy
public import LeanPool.SandierSerfaty.Statements.Whole.Theorems.PaperTriangularFieldSpec
public import LeanPool.SandierSerfaty.Statements.Whole.Theorems.TriangularEnergyLeWholeEnergy
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_triangularEnergy_le_wholeEnergy :
    ∀ (χ : ℝ → ℂ → ℝ),
      SandierSerfaty.IsCutoffFamily χ →
        ∀ (Λ : Set ℂ) (E : ℂ → ℂ),
          SandierSerfaty.IsAdmissibleField Λ E →
            (↑SandierSerfaty.triangularEnergy : EReal) ≤ SandierSerfaty.wholeEnergy χ Λ E :=
  _root_.SandierSerfaty.triangularEnergy_le_wholeEnergy

public theorem problem_paperTriangularField_spec :
    SandierSerfaty.IsAdmissibleField (↑SandierSerfaty.triangularLattice : Set ℂ)
        SandierSerfaty.paperTriangularField ∧
      ∀ (χ : ℝ → ℂ → ℝ),
        SandierSerfaty.IsCutoffFamily χ →
          SandierSerfaty.wholeEnergy χ (↑SandierSerfaty.triangularLattice : Set ℂ)
              SandierSerfaty.paperTriangularField =
            (↑SandierSerfaty.triangularEnergy : EReal) :=
  _root_.SandierSerfaty.paperTriangularField_spec

public theorem problem_mul_triangularEnergy_le_torusEnergy :
    ∀ (n : ℕ),
      2 ≤ n →
        ∀ (a : Fin n → ℂ),
          (∀ (i j : Fin n), a i - a j ∈ SandierSerfaty.squareLattice n → i = j) →
            (↑n : ℝ) * SandierSerfaty.triangularEnergy ≤
              SandierSerfaty.torusEnergy (SandierSerfaty.squareLattice n) a :=
  _root_.SandierSerfaty.mul_triangularEnergy_le_torusEnergy

public theorem problem_div_two_pi_triangularEnergy_le_neutralEnergy :
    ∀ (C : Set ℂ),
      ∀ E ∈ SandierSerfaty.elec C,
        (↑(SandierSerfaty.triangularEnergy / (2 * Real.pi)) : EReal) ≤
          SandierSerfaty.neutralEnergy C E :=
  _root_.SandierSerfaty.div_two_pi_triangularEnergy_le_neutralEnergy

public theorem problem_sphereLogEnergy_asymptotics :
    ∃ (r : ℕ → ℝ),
      (Asymptotics.IsLittleO (F := ℝ) Filter.atTop r fun (n : ℕ) ↦ (↑n : ℝ)) ∧
        ∀ (n : ℕ),
          2 ≤ n →
            SandierSerfaty.sphereLogEnergy n =
              (↑(((1 / 2 : ℝ) - Real.log 2) * HPow.hPow (α := ℝ) (↑n : ℝ) 2 -
                        (↑n : ℝ) / 2 * Real.log (↑n : ℝ) +
                      SandierSerfaty.bhsConstant * (↑n : ℝ) +
                    r n) :
                EReal) :=
  _root_.SandierSerfaty.sphereLogEnergy_asymptotics
