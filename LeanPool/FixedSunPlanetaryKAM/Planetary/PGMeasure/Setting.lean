/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.PG.Setting
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.HasFastDiffeomorphism
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.FastFrequency

/-!
# P Parts 4-5: the measure setting (`bpP:p4:freq`, `bpP:p4:data`)

The actual frequency map `freq`, its secular ingredients `secularPolynomial` and
`slowFrequency`, the literal S4 standing hypotheses `MeasureData`, and the resonance union
helper `resonanceBad`. `joinedActions` (`bpP:p4:conv#shell`) is owned by `KAM.Planetary.PG.Setting`
and is reused, not redeclared.
-/

@[expose] public noncomputable section

open Set Metric MeasureTheory
open scoped BigOperators

namespace KAM.Planetary

variable {a b n : ℕ}

/-- Polynomial uses the frozen coefficients themselves on V. -/
def secularPolynomial (P0 : ℝ → (Fin a → ℝ) → ℝ)
    (Omega : ℝ → (Fin a → ℝ) → Fin b → ℝ)
    (beta : ℝ → (Fin a → ℝ) → Matrix (Fin b) (Fin b) ℝ)
    (mu : ℝ) (I : Fin a → ℝ) (xi : Fin b → ℝ) : ℝ :=
  P0 mu I + ∑ j, Omega mu I j * xi j + (1/2:ℝ)*∑ i, ∑ j, beta mu I i j*xi i*xi j

/-- Gradient of the secular polynomial in the slow actions. -/
def slowFrequency (Omega : ℝ → (Fin a → ℝ) → Fin b → ℝ)
    (beta : ℝ → (Fin a → ℝ) → Matrix (Fin b) (Fin b) ℝ)
    (mu : ℝ) (I : Fin a → ℝ) (xi : Fin b → ℝ) : Fin b → ℝ :=
  Omega mu I + (beta mu I).mulVec xi

/-- The concatenated fast and slow frequencies of the integrable normal form. -/
def freq (H0 : (Fin a → ℝ) → ℝ) (P0 : ℝ → (Fin a → ℝ) → ℝ)
    (Omega : ℝ → (Fin a → ℝ) → Fin b → ℝ)
    (beta : ℝ → (Fin a → ℝ) → Matrix (Fin b) (Fin b) ℝ)
    (mu : ℝ) (J : Fin (a + b) → ℝ) : Fin (a+b) → ℝ :=
  Fin.append (fastFrequency H0 (blockFast J) + mu •
    fun i => fderiv ℝ (fun I => secularPolynomial P0 Omega beta mu I (blockSlow J)) (blockFast J)
      (Pi.single i 1))
    (mu • slowFrequency Omega beta mu (blockFast J) (blockSlow J))

/-- S4 source premises. The two-scale set is owned by P1 and is not redeclared here. -/
structure MeasureData (a b : ℕ) where
  /-- Integrable Hamiltonian on the fast action space. -/
  H0 : (Fin a → ℝ) → ℝ
  /-- Open domain of the fast frequency diffeomorphism. -/
  W : Set (Fin a → ℝ)
  /-- Bounded fast action domain used for the measure estimate. -/
  V : Set (Fin a → ℝ)
  /-- Compact positive-measure subset of the fast action domain. -/
  core : Set (Fin a → ℝ)
  hW : IsOpen W
  hVb : Bornology.IsBounded V
  hVW : closure V ⊆ W
  hfreq : HasFastDiffeomorphism H0 W
  hcore : IsCompact core
  hcoreV : core ⊆ V
  hvol : 0 < volume core
  /-- Constant secular term as a function of the fast actions. -/
  P0 : ℝ → (Fin a → ℝ) → ℝ
  /-- Linear coefficients of the secular Hamiltonian in slow actions. -/
  Omega : ℝ → (Fin a → ℝ) → Fin b → ℝ
  /-- Quadratic coefficient matrix of the secular Hamiltonian in slow actions. -/
  beta : ℝ → (Fin a → ℝ) → Matrix (Fin b) (Fin b) ℝ
  /-- Exponent of the Diophantine small-divisor condition. -/
  tau : ℝ
  /-- Upper bound on the slow action coordinates in the estimate. -/
  lambda0 : ℝ
  /-- Upper endpoint of the perturbation range for the measure estimate. -/
  mu1 : ℝ
  /-- Coefficient bound entering the separation of the large and small resonant modes. -/
  LN : ℝ
  /-- Bound used to select a nonvanishing slow column in the large-resonance estimate. -/
  LB : ℝ
  /-- Lipschitz bound for the inverse fast frequency map. -/
  Lg : ℝ
  /-- Radius of a ball containing the fast frequency image of the closed action domain. -/
  Ry : ℝ
  hRy : 0 < Ry
  hRybound : ∀ y ∈ fastFrequency H0 '' closure V, ‖y‖ ≤ Ry
  ha : 0 < a
  hb : 0 < b
  htau : (a+b:ℕ) < tau
  hlambda0 : 0 < lambda0
  hmu1 : 0 < mu1
  hLN : 1 ≤ LN
  hLB : 1 ≤ LB
  hLg : 1 ≤ Lg
  /-- Inverse chart from the fast frequencies back to the fast actions. -/
  g : (Fin a → ℝ) → Fin a → ℝ
  hinv : ∀ I ∈ W, g (fastFrequency H0 I) = I
  hglip : ∀ y ∈ fastFrequency H0 '' closure V, ∀ y' ∈ fastFrequency H0 '' closure V,
    ‖g y-g y'‖ ≤ Lg*‖y-y'‖
  small : mu1 ≤ (2*(1+2*b*LN*LB)*a*LN*Lg)⁻¹
  N1 : ∀ mu ∈ Ioc 0 mu1, ∀ I ∈ core, ∀ I' ∈ core, ∀ xi : Fin b → ℝ, ‖xi‖ ≤ lambda0 →
    ‖blockFast (freq H0 P0 Omega beta mu (Fin.append I xi)) - fastFrequency H0 I -
      (blockFast (freq H0 P0 Omega beta mu (Fin.append I' xi)) - fastFrequency H0 I')‖
      ≤ mu*LN*‖I-I'‖ ∧
    ‖slowFrequency Omega beta mu I xi - slowFrequency Omega beta mu I' xi‖ ≤ LN*‖I-I'‖
  N2 : ∀ mu ∈ Ioc 0 mu1, ∀ I ∈ core, ∀ xi xi' : Fin b → ℝ,
    ‖xi‖ ≤ lambda0 → ‖xi'‖ ≤ lambda0 →
    ‖blockFast (freq H0 P0 Omega beta mu (Fin.append I xi)) -
      blockFast (freq H0 P0 Omega beta mu (Fin.append I xi'))‖ ≤ mu*LN*‖xi-xi'‖
  N3 : ∀ mu ∈ Ioc 0 mu1, ∀ I ∈ core, ∀ v : Fin b → ℝ, ‖v‖ ≤ LB*‖(beta mu I).transpose.mulVec v‖


/-- Resonance union helper; `resonanceBad_eq` identifies it with the exact P1 predicate. -/
def resonanceBad (F : (Fin (a + b) → ℝ) → Fin (a + b) → ℝ)
    (D : Set (Fin (a + b) → ℝ)) (alpha1 alpha2 tau : ℝ) : Set (Fin (a+b) → ℝ) :=
  {J ∈ D | ∃ k : Fin (a+b) → ℤ, k ≠ 0 ∧
    |∑ i, (k i : ℝ)*F J i| <
      (if (blockFast k : Fin a → ℤ) = 0 then alpha2 else alpha1)/(∑ i, |(k i : ℝ)|)^tau}

end KAM.Planetary

end
