/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.OrbitJet.Jet
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.PairJet.Terms

/-!
# Planar quartic torsion: the rotated jet of the pair integrand

Blueprint P, Part 11b (`stepP:p11b:pj-bin`). In the variables `η = ζ e^{-iλ}` and
`ηBar = ζBar e^{iλ}`, the unit-axis orbit jet has rational coefficients. The jet of `|α z₁ - z₂|²`
is polynomial in `η₁, ηBar₁, η₂, ηBar₂` and `r = e^{i(λ₁-λ₂)}`. Its coefficients `N_m` give
the pieces of the binomial expansion of `N^{-1/2}`.

## Regenerating the Fourier tables

Work over the rationals and expand the four homogeneous coefficients of `p11cPJN` using
`p11cPJj1` through `p11cPJj4` and the truncated convolution `Jet5.mul`. Substitute
`e1 = ζ1 * Em0`, `eb1 = ζb1 * Ep0`, `e2 = ζ2 * Em1`, and `eb2 = ζb2 * Ep1`.
Keep `Em0`, `Ep0`, `Em1`, `Ep1`, `r`, `rb`, and `S` as formal variables during expansion.
In particular, keep `r` and `rb` as separate factors until evaluating a `PJTerm`.

Expand the seven products `p11cPJq22a`, `p11cPJq22b`, `p11cPJq44a`, `p11cPJq413`,
`p11cPJq422`, `p11cPJq4112`, and `p11cPJq4114`. Collect terms with the same exponents
of the four eccentricity variables and the seven formal factors. The coefficient of each
row is the resulting polynomial in `α`, multiplied by the eccentricity monomial.
Discard zero coefficients, and emit `⟨coef, na, nb, nc, nd, nu, nv, ne⟩`, using the exponent
order above. As a check, `α * ζ1 ^ 2 * ζb1 ^ 2 * Em0 ^ 2 * Ep0 ^ 2 * r * S ^ 3 / 64`
in `q44a` gives `⟨(1 / 64 : ℂ) * α * ζ1 ^ 2 * ζb1 ^ 2, 2, 2, 0, 0, 1, 0, 3⟩`.

Place rows with `nb - na + nd - nc = 0` in the `p11cPJLN` lists and all other rows in the
`p11cPJLC` lists, using integer subtraction. `Piece22` holds `q22a` and `q22b`, `Piece4a`
holds `q44a`, `q413`, and `q422`, `Piece4b` holds `q4112`, and `Piece4c` holds `q4114`.
Split each list into blocks as needed to keep the proofs tractable. The `p11cPJ_q*_eq`
theorems check the combined sums against the jet formulas and the charge lemmas check the
partition used for torus averaging.
-/

@[expose] public noncomputable section
open Set MeasureTheory Real Function Filter
open scoped Topology
namespace KAM.Planetary
open KAM.Planetary.OrbitJet

/-- The rotated Taylor coefficient `j₁`. -/
def p11cPJj1 (e eb : ℂ) : ℂ := eb / 2 - 3 * e / 2

/-- The rotated Taylor coefficient `j₂`. -/
def p11cPJj2 (e eb : ℂ) : ℂ := 3 * eb ^ 2 / 8 - e * eb / 2 + e ^ 2 / 8

/-- The rotated Taylor coefficient `j₃`. -/
def p11cPJj3 (e eb : ℂ) : ℂ := eb ^ 3 / 3 - 3 * e * eb ^ 2 / 8 + e ^ 3 / 24

/-- The rotated Taylor coefficient `j₄`. -/
def p11cPJj4 (e eb : ℂ) : ℂ :=
  125 * eb ^ 4 / 384 - 3 * e * eb ^ 3 / 8 - e ^ 2 * eb ^ 2 / 64 + e ^ 3 * eb / 24 +
    3 * e ^ 4 / 128

/-- The jet of the unit-axis orbit divided by `e^{iλ}`, in the rotated variables
`η = ζ e^{-iλ}`, `ηBar = ζBar e^{iλ}`. -/
def p11cPJv (e eb : ℂ) : Jet5 := ⟨1, p11cPJj1 e eb, p11cPJj2 e eb, p11cPJj3 e eb, p11cPJj4 e eb⟩

/-- The jet of `|α z₁ - z₂|² / |e^{iλ₂}|²` in the rotated variables, with `r = e^{i(λ₁-λ₂)}`,
`rb = e^{-i(λ₁-λ₂)}`. -/
def p11cPJN (α e1 eb1 e2 eb2 r rb : ℂ) : Jet5 :=
  Jet5.add
    (Jet5.add (Jet5.smul (α ^ 2) (Jet5.mul (p11cPJv e1 eb1) (p11cPJv eb1 e1)))
      (Jet5.mul (p11cPJv e2 eb2) (p11cPJv eb2 e2)))
    (Jet5.neg (Jet5.smul α
      (Jet5.add (Jet5.smul r (Jet5.mul (p11cPJv e1 eb1) (p11cPJv eb2 e2)))
        (Jet5.smul rb (Jet5.mul (p11cPJv eb1 e1) (p11cPJv e2 eb2))))))

/-- A piece of the jet of the integrand. -/
def p11cPJq22a (α e1 eb1 e2 eb2 r rb S : ℂ) : ℂ :=
  S ^ 3 * (p11cPJN α e1 eb1 e2 eb2 r rb).a2

/-- A piece of the jet of the integrand. -/
def p11cPJq22b (α e1 eb1 e2 eb2 r rb S : ℂ) : ℂ :=
  S ^ 5 * (p11cPJN α e1 eb1 e2 eb2 r rb).a1 ^ 2

/-- A piece of the jet of the integrand. -/
def p11cPJq44a (α e1 eb1 e2 eb2 r rb S : ℂ) : ℂ :=
  S ^ 3 * (p11cPJN α e1 eb1 e2 eb2 r rb).a4

/-- A piece of the jet of the integrand. -/
def p11cPJq413 (α e1 eb1 e2 eb2 r rb S : ℂ) : ℂ :=
  S ^ 5 * ((p11cPJN α e1 eb1 e2 eb2 r rb).a1 * (p11cPJN α e1 eb1 e2 eb2 r rb).a3)

/-- A piece of the jet of the integrand. -/
def p11cPJq422 (α e1 eb1 e2 eb2 r rb S : ℂ) : ℂ :=
  S ^ 5 * (p11cPJN α e1 eb1 e2 eb2 r rb).a2 ^ 2

/-- A piece of the jet of the integrand. -/
def p11cPJq4112 (α e1 eb1 e2 eb2 r rb S : ℂ) : ℂ :=
  S ^ 7 * ((p11cPJN α e1 eb1 e2 eb2 r rb).a1 ^ 2 * (p11cPJN α e1 eb1 e2 eb2 r rb).a2)

/-- A piece of the jet of the integrand. -/
def p11cPJq4114 (α e1 eb1 e2 eb2 r rb S : ℂ) : ℂ :=
  S ^ 9 * (p11cPJN α e1 eb1 e2 eb2 r rb).a1 ^ 4


end KAM.Planetary

end
