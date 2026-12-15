/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target

/-!
# The explicit polynomial perturbation family

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 224–237.
DAG node: `G05D_PerturbationFamily`.

The definitions below construct the concentration polynomial `Z`, time factor `h_T`,
directions `Y_e` and field `X_(T,q)` from their polynomial inputs. They use the existing
`Hilbert16Target.PolynomialVectorField`, with coordinates `0 = x` and `1 = y`.
The unperturbed field is an argument, so a parameterized input is used as `field d (X0 τ) T q`.

The host and sampler nodes supply the actual source polynomials. In that application
`heightProductA` and `heightProductB` depend only on coordinate 1, and a `C` edge has `P e = 1`.
The algebraic definitions allow any index set and either sign of the parameters. The index
type may be empty, and the construction is defined for every real `T` and `q`.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.PerturbationFamily

open Hilbert16Target

/-- The three component labels in the source perturbation formulas, §2.3, lines 229–232. -/
inductive Component where
  | A
  | B
  | C
  deriving DecidableEq

/-- Explicit polynomial input data from source §2.3, lines 224–237.

The same edge type indexes the labels, samplers and eventual perturbation parameters.
No saddle, sampler interpolation, degree or existence assertion is built into this data.
-/
structure Data (E : Type*) where
  /-- The first host component polynomial from source §2.1. -/
  A : MvPolynomial (Fin 2) ℝ
  /-- The second host component polynomial from source §2.1. -/
  B : MvPolynomial (Fin 2) ℝ
  /-- The bottom component polynomial from source §2.1. -/
  C : MvPolynomial (Fin 2) ℝ
  /-- The `A` sampler-level polynomial from source §2.3. -/
  heightProductA : MvPolynomial (Fin 2) ℝ
  /-- The `B` sampler-level polynomial from source §2.3. -/
  heightProductB : MvPolynomial (Fin 2) ℝ
  /-- The component containing the indexed edge, as in source §2.3. -/
  component : E → Component
  /-- The actual sampler polynomial of each edge; the source uses `1` on the `C` edge. -/
  P : E → MvPolynomial (Fin 2) ℝ

/-- The source concentration polynomial `Z`, §2.3, lines 224–227.

This expression is available without edge data so the sampling construction can reuse it.
The last square is the first coordinate `x²`, not the second coordinate `y²`.
-/
def concentrationPolynomial (A B C heightProductA heightProductB : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  (A ^ 2 + heightProductA ^ 2) * (B ^ 2 + heightProductB ^ 2) * (C ^ 2 + MvPolynomial.X 0 ^ 2)

/-- The polynomial gradient used in source §2.3, lines 229–232.
Its two components are the formal partial derivatives in coordinates `x` and `y`.
-/
def gradient (F : MvPolynomial (Fin 2) ℝ) : PolynomialVectorField :=
  fun i ↦ MvPolynomial.pderiv i F

variable {E : Type*}

/-- Select the active factor `F_i` from source §2.3, lines 229–232. -/
def componentPolynomial (d : Data E) : Component → MvPolynomial (Fin 2) ℝ
  | .A => d.A
  | .B => d.B
  | .C => d.C

/-- The product of the other two factors in source §2.3, lines 229–232:
`K_A = BC`, `K_B = AC`, and `K_C = AB`.
-/
def complementProduct (d : Data E) : Component → MvPolynomial (Fin 2) ℝ
  | .A => d.B * d.C
  | .B => d.A * d.C
  | .C => d.A * d.B

/-- The time factor `h_T = 1 + T Z` from source §2.3, lines 234–237.
The scalar `T` is embedded as a constant polynomial. Positivity is a separate theorem
requiring `0 ≤ T`; it is not a restriction on this polynomial expression.
-/
def timeFactor (d : Data E) (T : ℝ) : MvPolynomial (Fin 2) ℝ :=
  1 + MvPolynomial.C T * concentrationPolynomial d.A d.B d.C d.heightProductA d.heightProductB

/-- The direction `Y_e = K_(c e)² P_e ∇F_(c e)` from source §2.3, lines 229–232.
Polynomial multiplication of a vector field is componentwise. For a source `C` edge,
the supplied sampler `P e = 1` gives exactly `(AB)² ∇C`.
-/
def direction (d : Data E) (e : E) : PolynomialVectorField :=
  fun i ↦ complementProduct d (d.component e) ^ 2 * d.P e *
    gradient (componentPolynomial d (d.component e)) i

/-- The explicit family `X_(T,q) = h_T X0 + ∑ e, q_e Y_e` from source §2.3, lines 234–237.

Every coefficient is computed from the supplied polynomial data. Use `X0 τ` as the
unperturbed input to obtain the source family with its saddle-ratio parameter `τ`.
The sum uses a generic finite edge type, including the empty type, and every real
parameter is embedded by `MvPolynomial.C`. No definition of the unperturbed host,
the sampler polynomials, or a separatrix gap is replaced by this construction.
-/
def field [Fintype E] (d : Data E) (X0 : PolynomialVectorField) (T : ℝ) (q : E → ℝ) :
    PolynomialVectorField :=
  fun i ↦ timeFactor d T * X0 i + ∑ e, MvPolynomial.C (q e) * direction d e i

end Hilbert16.PerturbationFamily
