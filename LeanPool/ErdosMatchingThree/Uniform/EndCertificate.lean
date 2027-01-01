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

public import LeanPool.ErdosMatchingThree.Uniform.Certificate
public import LeanPool.ErdosMatchingThree.Uniform.EndCertificate.Programs

/-!
EndCertificate.lean — the certificate for the END POTENTIAL, and the kernel computations that check
    it.

    * `eTop`, `es`   the polynomial 3·10⁹ G_h of degree 10 in x = t + 2;   G_h(-2) = 0, G_h(1) = 1,
      G_h(0) = 0.5523…
    * `tX`, `tZ`     two piecewise linear functions X, Z on [-2, 1] with mesh 1/8;  entries 2¹⁸ (X
      + 2) and 2¹⁸ Z
    * the numbers k, ν₀, ν₁, ν₂ of `runB0` … `runB5`

  WHAT IS CHECKED, by `decide +kernel`, in integer arithmetic
    (E3)  `runE3`: G_h(t) ≤ G(X(t)) on the 24 cells;   `runLat`: X(t₁) + X(t₂) + X(t₃) ≤ 0 at the
      lattice points with t₁ + t₂ + t₃ = 0
    (E0)  `runE0`: G_h(t) ≤ Z(t);                      `runLat`: Z(t₁) + Z(t₂) + Z(t₃) ≤ 2 at these
      points
    (E2)  `runB0` … `runB5`:  G_h(t-ρ) + 2 G_h(t) ≤ 3 G_h(ψ),  ψ = (1 - kρ²)(t - ρ/3) + ν(ρ) ℓ -
      ρ²/1000,  on 32 rectangles that cover 0 ≤ ρ ≤ 6/5,
          each with its own linear function ℓ(t) ≤ G_h(t) - 2/3.  Summed over three slots,
            ρ = t₁ + t₂ + t₃, ∑ G_h(t_j) ≤ 2:  ∑ ψ_j ≤ -3ρ²/1000
          `runR`: ρ > 6/5 does not occur
    `runGh`: G_h is increasing
-/

@[expose] public section

namespace UniformEMC

open MatchingCertificate

noncomputable section

/-! ### The data -/

/-- `2¹⁸ (X(i/8 - 2) + 2)` -/
def tX : List ℕ := [0, 9824, 14192, 21040, 32672, 48192, 67744, 94144, 130256, 175472, 225856,
    277792, 329216, 379680, 428960, 477696, 524144, 570560, 614048, 655840, 693888, 727488, 754528,
    776528, 786432]

/-- `2¹⁸ Z(i/8 - 2)` -/
def tZ : List ℕ := [0, 1072, 2048, 2240, 2640, 3248, 4160, 5712, 8512, 13408, 21328, 33072, 49088,
    69312, 93120, 119344, 146592, 173104, 197360, 218032, 234624, 246944, 255552, 260656, 262144]

/-! ### The programs -/

/-- `3·10⁶ G` as a polynomial of formal degree 10. -/
def qs10 : List ℤ := [0, -5300, 61360, -258681, 459124, -317583, 186735, 117679, 71188, 0]

/-- All coefficients of `α P₁ + β P₂` are `≥ 0`. -/
def chk2 (α β : ℤ) (P₁ P₂ : List (List ℤ)) : Bool := chkT α β 0 0 P₁ P₂ P₁ P₁

/-- (E3) on the cell number `i`. -/
def okE3 (i : ℕ) : Bool :=
  chk2 1000 (-1) (sg 262144 qs10 0 (Int.ofNat (nthN tX i)) (Int.ofNat (nthN tX (i + 1)))) (sg
    262144 es eTop (sc i) (sc (i + 1)))

/-- (E0) on the cell number `i`. -/
def okE0 (i : ℕ) : Bool :=
  chk2 3000000000 (-1) (sg 262144 xs10 0 (Int.ofNat (nthN tZ i)) (Int.ofNat (nthN tZ (i + 1)))) (sg
    262144 es eTop (sc i) (sc (i + 1)))

/-- A chain of rectangles that covers `p ≤ 16(t - sρ + 2) ≤ b`; the list contains the right ends
  and the functions `ℓ`. -/
def okC (s r₀ r₁ K N₀ N₁ N₂ : ℤ) : List (ℤ × ℤ × ℤ) → ℤ → ℤ → Bool
  | [], _, _ => false
  | x :: xs, p, b => okB s r₀ r₁ K N₀ N₁ N₂ p x.1 x.2.1 x.2.2 && (decide (b ≤ x.1) || okC s r₀ r₁ K
    N₀ N₁ N₂ xs x.1 b)

/-- **One interval** `r₀ ≤ 20ρ ≤ r₁`:  `k ≥ 0`, `ν ≥ 0`, a chain with `s = 1` from `t - ρ = -2` on,
  and a chain with `s = 0` up to `t = 1`. -/
def okI (r₀ r₁ K N₀ N₁ N₂ z q : ℤ) (L R : List (ℤ × ℤ × ℤ)) : Bool :=
  decide (r₀ < r₁) && decide (0 ≤ K) && decide (0 ≤ 400 * N₀ + 20 * N₁ * r₀ + N₂ * r₀ * r₀) &&
    decide (0 ≤ 400 * N₀ + 10 * N₁ * (r₀ + r₁) + N₂ * r₀ * r₁) &&
  decide (0 ≤ 400 * N₀ + 20 * N₁ * r₁ + N₂ * r₁ * r₁) && decide (5 * q ≤ 5 * z + 4 * r₀) && okC 1
    r₀ r₁ K N₀ N₁ N₂ L 0 z &&
  okC 0 r₀ r₁ K N₀ N₁ N₂ R q 48

end
end UniformEMC
