/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.ErdosMatchingThree.Uniform.CertificateArithmetic

/-! # Polynomial coefficient checks for individual end-potential rectangles -/

@[expose] public section

namespace UniformEMC

open MatchingCertificate

noncomputable section

/-- The coefficient of `x¹⁰` in `3·10⁹ G_h`. -/
def eTop : ℤ := 12574912

/-- The coefficients of `x⁹, …, x⁰` in `3·10⁹ G_h`. -/
def es : List ℤ := [-193670278, 1220819090, -4021127419, 7344881598, -7400330333, 4049570330,
    -1041110761, 87378808, 19229857, 0]

/-- The polynomial `x`, with formal degree 10. -/
def xs10 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- `∑_k q_k L^k (s (l+m+n))^(10-k)` with `L = x₁ l + x₂ (m + n)`. -/
def sg (s : ℤ) (q : List ℤ) (top x₁ x₂ : ℤ) : List (List ℤ) := comp x₁ x₂ x₂ (qpows s s s q [[1]])
    [[top]]

/-- `∑_k e_k L^k σ^(10-k)` with `σ = 96·10⁹ (a+b)(c+d)³` and
  `L = ∑_j c^(3-j) d^j (α_j a + β_j b)`. -/
def gE (α₀ α₁ α₂ α₃ β₀ β₁ β₂ β₃ : ℤ) : List (List ℤ) :=
  compV β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ (qpowsV 96000000000 288000000000 288000000000 96000000000 es [[1]])
    [[eTop]]

/-- The coefficients of `c³, c²d, cd², d³` in `E₀ + E₁ r + E₂ r² + E₃ r³` for `r = r₀ c + r₁ d`,
  `c + d = 1`. -/
def c0 (r₀ _r₁ E₀ E₁ E₂ E₃ : ℤ) : ℤ := E₀ + r₀ * (E₁ + r₀ * (E₂ + r₀ * E₃))
/-- The coefficient of `c²d` in the homogenized cubic on the interval. -/
def c1 (r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) : ℤ := 3 * E₀ + E₁ * (2 * r₀ + r₁) + r₀ * (E₂ * (r₀ + 2 * r₁) + 3 *
    E₃ * r₀ * r₁)
/-- The coefficient of `cd²` in the homogenized cubic on the interval. -/
def c2 (r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) : ℤ := 3 * E₀ + E₁ * (r₀ + 2 * r₁) + r₁ * (E₂ * (r₁ + 2 * r₀) + 3 *
    E₃ * r₀ * r₁)
/-- The coefficient of `d³` in the homogenized cubic on the interval. -/
def c3 (_r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) : ℤ := E₀ + r₁ * (E₁ + r₁ * (E₂ + r₁ * E₃))

/-- `G_h` of a function that is linear in `z` and a cubic polynomial in `r = 20 ρ`; the arguments
  are its coefficients (times `96·10⁹`)
at the two ends of the `z`-interval. -/
def gF (r₀ r₁ E₀ E₁ E₂ E₃ F₀ F₁ F₂ F₃ : ℤ) : List (List ℤ) :=
  gE (c0 r₀ r₁ E₀ E₁ E₂ E₃) (c1 r₀ r₁ E₀ E₁ E₂ E₃) (c2 r₀ r₁ E₀ E₁ E₂ E₃) (c3 r₀ r₁ E₀ E₁ E₂ E₃)
    (c0 r₀ r₁ F₀ F₁ F₂ F₃) (c1 r₀ r₁ F₀ F₁ F₂ F₃) (c2 r₀ r₁ F₀ F₁ F₂ F₃) (c3 r₀ r₁ F₀ F₁ F₂ F₃)

/-- All four coefficients are `≥ 0`. -/
def pos4 (r₀ r₁ E₀ E₁ E₂ E₃ : ℤ) : Bool :=
  decide (0 ≤ c0 r₀ r₁ E₀ E₁ E₂ E₃) && decide (0 ≤ c1 r₀ r₁ E₀ E₁ E₂ E₃) && decide (0 ≤ c2 r₀ r₁ E₀
    E₁ E₂ E₃) &&
    decide (0 ≤ c3 r₀ r₁ E₀ E₁ E₂ E₃)

/-! The four coefficients of `96·10⁹ (ψ + 2)` at the point `p = 16(z+2)`, where `z = t - s ρ`,
  `s ∈ {0, 1}`, `k = K/1000`,
`ν = (N₀ + N₁ ρ + N₂ ρ²)/1000` and `ℓ = (l₀ + l₁ (t+2))/1000`.  The term `-240000` is the margin
`-ρ²/1000`. -/

/-- The constant coefficient of the scaled end-potential input at the rectangle edge. -/
def e0 (N₀ p l₀ l₁ : ℤ) : ℤ := 6000000000 * p + 6000 * N₀ * (16 * l₀ + l₁ * p)
/-- The linear coefficient of the scaled end-potential input at the rectangle edge. -/
def e1 (s N₀ N₁ p l₀ l₁ : ℤ) : ℤ := 1600000000 * (3 * s - 1) + 300 * N₁ * (16 * l₀ + l₁ * p) + 4800
    * N₀ * l₁ * s
/-- The quadratic coefficient of the scaled end-potential input, including the margin. -/
def e2 (s K N₁ N₂ p l₀ l₁ : ℤ) : ℤ := -(15000 * K * (p - 32)) + 15 * N₂ * (16 * l₀ + l₁ * p) + 240
    * N₁ * l₁ * s - 240000
/-- The cubic coefficient of the scaled end-potential input at the rectangle edge. -/
def e3 (s K N₂ l₁ : ℤ) : ℤ := -(4000 * K * (3 * s - 1)) + 12 * N₂ * l₁ * s

/-- `ℓ ≤ G_h - 2/3` on the interval `a ≤ 80(t+2) ≤ b`. -/
def okEll (l₀ l₁ a b : ℤ) : Bool :=
  chkT 1 (-(3000000 * l₁)) (-(2000000000 + 3000000 * l₀)) 0 (sg 80 es eTop a b) (sg 80 xs10 0 a b)
    (powT 80 80 80 10) (powT 80 80 80 10)

/-- **One rectangle**: `r₀ ≤ 20ρ ≤ r₁`, `p₀ ≤ 16(t - sρ + 2) ≤ p₁`. -/
def okB (s r₀ r₁ K N₀ N₁ N₂ p₀ p₁ l₀ l₁ : ℤ) : Bool :=
  decide (p₀ < p₁) && okEll l₀ l₁ (5 * p₀ + 4 * (s * r₀)) (5 * p₁ + 4 * (s * r₁)) &&
  pos4 r₀ r₁ (e0 N₀ p₀ l₀ l₁) (e1 s N₀ N₁ p₀ l₀ l₁) (e2 s K N₁ N₂ p₀ l₀ l₁) (e3 s K N₂ l₁) &&
  pos4 r₀ r₁ (e0 N₀ p₁ l₀ l₁) (e1 s N₀ N₁ p₁ l₀ l₁) (e2 s K N₁ N₂ p₁ l₀ l₁) (e3 s K N₂ l₁) &&
  chkE (gF r₀ r₁ (e0 N₀ p₀ l₀ l₁) (e1 s N₀ N₁ p₀ l₀ l₁) (e2 s K N₁ N₂ p₀ l₀ l₁) (e3 s K N₂ l₁)
      (e0 N₀ p₁ l₀ l₁) (e1 s N₀ N₁ p₁ l₀ l₁) (e2 s K N₁ N₂ p₁ l₀ l₁) (e3 s K N₂ l₁))
    (gF r₀ r₁ (6000000000 * p₀) (4800000000 * (s - 1)) 0 0 (6000000000 * p₁) (4800000000 * (s - 1))
      0 0)
    (gF r₀ r₁ (6000000000 * p₀) (4800000000 * s) 0 0 (6000000000 * p₁) (4800000000 * s) 0 0)

end
end UniformEMC
