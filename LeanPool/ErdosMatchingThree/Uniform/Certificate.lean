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

public import LeanPool.ErdosMatchingThree.CertificateForms

/-!
Certificate.lean — THE CERTIFICATE, and the kernel computations that check it.

  It is a gapped certificate: G(0) ≈ 0.5531 < 5/9.  (The exact p-biased certificate in
    `lean_p_biased/` has G(0) = 5/9.)  It consists of
    * `qTop`, `qs`   the polynomial  3·10⁶ G = -5300 x⁸ + 61360 x⁷ - … + 71188 x,
      x = s + 2;   G(-2) = 0, G(1) = 1
    * three planes   Y₀ = (1/3 - w) a + (2/3 + w) b,  w = 0.0101;   Y₁ = 0.0349 + 0.247 a + 1.1436
      b;   Y₂ = 0.003 + 0.31 a + 0.951 b
    * `tab`          235 integers: a piecewise linear function φ on the lattice (1/8)ℤ²,
      entry = 2¹⁸ (φ + 2)
    * the constants 0.1961 and 0.1937 in λ(r) = 1 - k r²      (`SmallStep.lean`)
  The following numbers only help to check it.  They carry no trust: a wrong one makes an
    evaluation or a `linarith` fail.
    * `dl0` … `dl4`  18 linear bounds  y ≤ A y₁ + B y₀ + K  for the value y = Y(a,b) of a function
      in terms of those of its two halves
    * `hU`, `hL`, `hE`, `cutsU`, `cutsL`   which bound to use on which cell of the lattice

  WHAT IS CHECKED, by `decide +kernel`, in integer arithmetic
    (i)   `runU0` … `runL18`, `runE`:  A G(u₁) + B G(u₀) + K ≤ G(φ(u₀,u₁)) on each of the 400
      lattice triangles (and 24 edges), for each of the
          five kinds of children, by Bernstein coefficients of degree 8 (`Forms.lean`)
    (ii)  `run2a`, `run2b`:  φ₁ + φ₂ + φ₃ ≤ 0 at the vertices of a subdivision of the space of
      triples: 4,044 sums of table entries
    (iii) `runD`, `runS`:  steps r ≤ 1/2, where no table is needed
    (iv)  `runRoot`:  the gap 1/1250 away from the 2-star;   `runTip`,
      `runConc`:  the slope 1/5 at the 2-star      (`Stability.lean`)
    (v)   `runG`:  G is increasing
-/

@[expose] public section

namespace UniformEMC

open MatchingCertificate

noncomputable section

/-! ### The polynomial -/

/-- The coefficient of `x⁸` in `3·10⁶ G`. -/
def qTop : ℤ := -5300

/-- The coefficients of `x⁷, x⁶, …, x⁰` in `3·10⁶ G`. -/
def qs : List ℤ := [61360, -258681, 459124, -317583, 186735, 117679, 71188, 0]

/-! ### The table -/

/-- `tab[a][k] = 2¹⁸ (φ(a/8 - 2, k/8 - 2) + 2)`; entries with `k < a + 4` and `k < 24` are not
  used. -/
def tab : List (List ℕ) := [
  [0, 0, 0, 0, 76978, 90851, 125014, 153385, 178017, 202849, 224616, 252046, 263886, 280235,
    292613, 310378, 323846, 343360, 350720, 367397, 375373, 382523, 382953, 390863, 393212],
  [0, 0, 0, 0, 0, 100864, 125524, 143802, 177996, 202761, 225589, 244512, 268266, 285055, 301499,
    315385, 327452, 341775, 358487, 368641, 379859, 386360, 387338, 393212, 395561],
  [0, 0, 0, 0, 0, 0, 136965, 159468, 177212, 200126, 226999, 245908, 275427, 287428, 306863,
    323916, 334792, 352595, 363039, 375854, 381635, 390287, 393212, 399087, 403472],
  [0, 0, 0, 0, 0, 0, 0, 164254, 188901, 205901, 223572, 250812, 283007, 296243, 309235, 329056,
    345397, 356280, 368816, 373684, 384172, 393212, 396138, 400064, 403902],
  [0, 0, 0, 0, 0, 0, 0, 0, 191542, 209572, 240838, 254040, 286782, 306775, 317909, 332426, 352995,
    366697, 374436, 386548, 393212, 402252, 403420, 406565, 411052],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 222808, 240290, 260530, 290349, 312432, 317932, 336974, 350647,
    367573, 386748, 393212, 397643, 412741, 410570, 417784, 419028],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 253684, 271263, 290308, 311719, 339056, 342124, 357026, 372037,
    385129, 398872, 409775, 417609, 423386, 427938, 435705],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285105, 301560, 319095, 339221, 352268, 367698, 382807, 395648,
    406653, 416472, 430144, 433829, 444650, 443064],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 316806, 332849, 349248, 366809, 379560, 393820, 407257,
    419410, 426955, 434100, 451633, 455318, 462579],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 347503, 362915, 379314, 395117, 405425, 418937, 432309,
    442775, 448032, 458366, 468236, 474573],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 378335, 392893, 408662, 424464, 439688, 450897,
    462821, 468611, 472375, 479801, 487774],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 409425, 422427, 435915, 450729, 465953, 478179,
    490004, 498997, 501369, 506190],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 441100, 453424, 465953, 477205, 488567, 500208,
    510997, 518159, 522538],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 472097, 483462, 494377, 504641, 514055,
    522822, 530412, 534379],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 503267, 513287, 523243, 531894, 540320,
    547339, 549827],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 534511, 543302, 552591, 560201, 566584,
    571856],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 565394, 573999, 581939, 588192,
    592849],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 596659, 604649, 611603, 616499],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 628025, 635282, 640951],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 659392, 666009],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 690657],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 717946],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 741434],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 764625],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 786432]]

/-! ### The linear bounds

`dl p` lists the bounds `(-A, -B, -K)` for children of kind `p`:  `N·D·y ≤ D (A y₁ + B y₀) + K`
    with `N = 3·10⁵`, `D = 3·10⁶`.
Kinds: 0 = both children plain; 1, 2 = second half on the plane Y₁, Y₂; 3,
4 = first half on the plane Y₁, Y₂. -/

/-- The linear bounds for cells with both children plain. -/
def dl0 : List (ℤ × ℤ × ℤ) := [(-100000, -200000, 0), (-72994, -353800, -34728140000), (-95523,
    -209374, -4341346900), (-95906, -285224, -2700287200)]
/-- The linear bounds for the second half on plane `Y₁`. -/
def dl1 : List (ℤ × ℤ × ℤ) := [(-95523, -273994, 24345725800), (-135413, -118357, 12391977900),
    (-76416, -453621, 16084118700), (-100000, -261728, 27402921600)]
/-- The linear bounds for the second half on plane `Y₂`. -/
def dl2 : List (ℤ × ℤ × ℤ) := [(-100000, -208538, 1876842000), (-72994, -368903, -31408083000),
    (-120525, -142328, 1280952000), (-95523, -218312, -2376538900), (-108900, -179700, 1498300000)]
/-- The linear bounds for the first half on plane `Y₁`. -/
def dl3 : List (ℤ × ℤ × ℤ) := [(-59178, -200000, -46925283000), (-130864, -118021, 13701460800),
    (-57938, -281042, -46702143000)]
/-- The linear bounds for the first half on plane `Y₂`. -/
def dl4 : List (ℤ × ℤ × ℤ) := [(-71164, -200000, -30147004000), (-104269, -168517, 938421000)]

/-! ### Hints -/

/-- A way to cut a cell: use bound `d` on it, or cut the side `v₂v₃` (or `v₁v₂`) in the ratio `q :
  p`. -/
inductive Cut
  | leaf (d : ℕ)
  | e23 (p q : ℤ) (l r : Cut)
  | e12 (p q : ℤ) (l r : Cut)

/-- For the cell `(a,k), (a,k+1), (a+1,k+1)`: the five indices of the bounds,
  in base 8 (7 = see `cuts`). -/
def hU : List (List ℕ) := [
  [0, 0, 0, 0, 4608, 4608, 4608, 4608, 4608, 4608, 4608, 1024, 1024, 2, 67, 65, 65, 65, 65, 65, 65,
    81, 81, 81],
  [0, 0, 0, 0, 0, 4608, 4608, 4608, 4608, 4608, 4608, 4608, 0, 0, 0, 65, 65, 65, 65, 65, 65, 65,
    81, 81],
  [0, 0, 0, 0, 0, 0, 4608, 4608, 4608, 4608, 4608, 4608, 0, 0, 0, 1, 1, 65, 65, 65, 65, 65, 81, 81],
  [0, 0, 0, 0, 0, 0, 0, 4608, 4608, 4608, 4608, 4608, 0, 0, 0, 0, 0, 65, 65, 65, 65, 65, 81, 81],
  [0, 0, 0, 0, 0, 0, 0, 0, 4608, 4608, 4608, 4608, 0, 0, 0, 0, 0, 0, 65, 65, 65, 65, 65, 81],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 4608, 4608, 4608, 512, 0, 0, 0, 2, 194, 0, 65, 65, 65, 65, 65],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4608, 4608, 4608, 0, 0, 0, 2, 194, 194, 194, 65, 65, 65, 65],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4608, 4608, 512, 0, 0, 0, 0, 0, 194, 194, 65, 65, 65],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4872, 512, 0, 0, 0, 0, 0, 0, 194, 194, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 648, 136, 24, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 56, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 8, 8, 8, 8, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 136, 8, 8, 8, 8],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 136, 136, 136, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 136, 136, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 136, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- For the cell `(a,k), (a+1,k), (a+1,k+1)`. -/
def hL : List (List ℕ) := [
  [0, 0, 0, 0, 0, 4608, 4608, 4608, 4608, 4608, 4608, 4608, 1024, 0, 2, 65, 65, 65, 65, 65, 65, 65,
    81, 81],
  [0, 0, 0, 0, 0, 0, 4608, 4608, 4608, 4608, 4608, 4608, 0, 0, 0, 1, 65, 65, 65, 65, 65, 65, 65,
    81],
  [0, 0, 0, 0, 0, 0, 0, 4608, 4608, 4608, 4608, 4608, 0, 0, 0, 0, 1, 65, 65, 65, 65, 65, 81, 81],
  [0, 0, 0, 0, 0, 0, 0, 0, 4608, 4608, 4608, 4608, 0, 0, 0, 0, 0, 0, 65, 65, 65, 65, 65, 81],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 4608, 4608, 4608, 512, 0, 0, 0, 0, 0, 0, 65, 65, 65, 65, 65],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4608, 4608, 4608, 0, 0, 0, 2, 194, 194, 0, 65, 65, 65, 65],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4608, 4608, 512, 0, 0, 0, 2, 194, 194, 194, 65, 65, 65],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4608, 512, 0, 0, 0, 0, 0, 0, 194, 194, 65, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 776, 0, 0, 0, 0, 0, 0, 0, 194, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 24, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 56, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 8, 8, 8, 8, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 136, 8, 8, 8],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 136, 136, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 136, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- For the edge `(a,24), (a+1,24)`. -/
def hE : List ℕ := [81, 81, 81, 81, 81, 65, 65, 65, 0, 0, 0, 0, 8, 136, 136, 136, 136, 136, 136,
    136, 136, 136, 136, 136]

/-- The cells `(a,k), (a,k+1), (a+1,k+1)` that are cut, with the key `p + 8 (k + 32 a)`. -/
def cutsU : List (ℕ × Cut) := [(2146, .e23 31 1 (.e12 15 1 (.leaf 0) (.leaf 0)) (.leaf 2)), (2697,
    .e23 3 1 (.leaf 3) (.leaf 1))]

/-- The cells `(a,k), (a+1,k), (a+1,k+1)` that are cut, with the key `p + 8 (k + 32 a)`. -/
def cutsL : List (ℕ × Cut) := [(2154, .e12 31 1 (.leaf 0) (.leaf 2)), (2705,
    .e12 3 1 (.leaf 3) (.leaf 1))]

/-! ### The programs -/

/-- Look up a natural-number entry, using zero outside the list. -/
def nthN (l : List ℕ) : ℕ → ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun x _ ih k =>
    Nat.casesOn k x ih) l

/-- Look up a row of natural numbers, using the empty row outside the table. -/
def nthL (l : List (List ℕ)) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun x _ ih k => Nat.casesOn k x ih) l

/-- The `k`-th bound of the list; beyond the end of the list the trivial bound `y ≤ 1`. -/
def nthD (l : List (ℤ × ℤ × ℤ)) : ℕ → ℤ × ℤ × ℤ :=
  List.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ) (fun _ => (0, 0, -900000000000)) (fun x _ ih k =>
    Nat.casesOn k x ih) l

/-- The table entry at `(a, k)`. -/
def tb (a k : ℕ) : ℕ := nthN (nthL tab a) k

/-- The table entry at `(a, min k 24)`. -/
def tc (a k : ℕ) : ℕ := tb a (bif Nat.ble k 24 then k else 24)

/-- `f 0 && … && f (n-1)` -/
def allLT (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun i ih => Bool.casesOn (f i) false ih) n

/-- `∑_k q_k L^k (2¹⁸ (l+m+n))^(8-k)` for `L = x₁ l + x₂ m + x₃ n` -/
def gf (x₁ x₂ x₃ : ℤ) : List (List ℤ) := comp x₁ x₂ x₃ (qpows 262144 262144 262144 qs [[1]])
    [[qTop]]

/-- `(2¹⁸ (l+m+n))⁸` -/
def pw : List (List ℤ) := powT 262144 262144 262144 8

/-- Check the bound `d`:  `N G(φ) - A G(u₁) - B G(u₀) - K ≥ 0`. -/
def chkD (d : ℤ × ℤ × ℤ) (gp g₁ g₀ p : List (List ℤ)) : Bool := chkT 300000 d.1 d.2.1 d.2.2 gp g₁
    g₀ p

/-- The integer `2¹⁵ k`, that is `2¹⁸ · k/8`. -/
def sc (k : ℕ) : ℤ := Int.ofNat (32768 * k)

/-- A vertex of a (sub)cell: `2¹⁸ (u₀+2)`, `2¹⁸ (u₁+2)`, `2¹⁸ (φ+2)`, each times the weight,
  and the weight. -/
abbrev Vt := ℤ × ℤ × ℤ × ℤ

/-- Combine two cell vertices by taking their weighted sum in homogeneous coordinates. -/
def comb (p q : ℤ) (v w : Vt) : Vt :=
  (p * v.1 + q * w.1, p * v.2.1 + q * w.2.1, p * v.2.2.1 + q * w.2.2.1, p * v.2.2.2 + q * w.2.2.2)

/-- Check the bound `d` on the cone spanned by three vertices. -/
def chkLeaf (d : ℤ × ℤ × ℤ) (u v w : Vt) : Bool :=
  chkD d (comp u.2.2.1 v.2.2.1 w.2.2.1 (qpows (262144 * u.2.2.2) (262144 * v.2.2.2) (262144 *
    w.2.2.2) qs [[1]]) [[qTop]])
    (comp u.2.1 v.2.1 w.2.1 (qpows (262144 * u.2.2.2) (262144 * v.2.2.2) (262144 * w.2.2.2) qs
      [[1]]) [[qTop]])
    (comp u.1 v.1 w.1 (qpows (262144 * u.2.2.2) (262144 * v.2.2.2) (262144 * w.2.2.2) qs [[1]])
      [[qTop]])
    (powT (262144 * u.2.2.2) (262144 * v.2.2.2) (262144 * w.2.2.2) 8)

/-- Check the designated bound on each piece of the recursive triangular subdivision. -/
def chkCut (l : List (ℤ × ℤ × ℤ)) : Cut → Vt → Vt → Vt → Bool
  | .leaf d, u, v, w => chkLeaf (nthD l d) u v w
  | .e23 p q c₁ c₂, u, v, w =>
    decide (0 < p) && decide (0 < q) && chkCut l c₁ u v (comb p q v w) && chkCut l c₂ u (comb p q v
      w) w
  | .e12 p q c₁ c₂, u, v, w =>
    decide (0 < p) && decide (0 < q) && chkCut l c₁ u (comb p q u v) w && chkCut l c₂ (comb p q u
      v) v w

/-- Look up a subdivision by its table key, using a default leaf for missing keys. -/
def findC (key : ℕ) (l : List (ℕ × Cut)) : Cut := List.rec (.leaf 100) (fun x _ ih =>
    bif Nat.beq x.1 key then x.2 else ih) l

/-- One kind of children: the bound with index `i`, or a cut cell if `i = 7`. -/
def chk1 (l : List (ℤ × ℤ × ℤ)) (i : ℕ) (c : Cut) (u v w : Vt) (gp g₁ g₀ : List (List ℤ)) : Bool :=
  bif Nat.beq i 7 then chkCut l c u v w else chkD (nthD l i) gp g₁ g₀ pw

/-- The cell with vertices `u, v, w` (of weight 1): check the five bounds selected by `h`. -/
def chk5 (h key : ℕ) (cuts : List (ℕ × Cut)) (u v w : Vt) (gp g₁ g₀ : List (List ℤ)) : Bool :=
  chk1 dl0 (h % 8) (findC key cuts) u v w gp g₁ g₀ && chk1 dl1 (h / 8 % 8) (findC (key + 1) cuts) u
    v w gp g₁ g₀ &&
  chk1 dl2 (h / 64 % 8) (findC (key + 2) cuts) u v w gp g₁ g₀ && chk1 dl3 (h / 512 % 8) (findC (key
    + 3) cuts) u v w gp g₁ g₀ &&
  chk1 dl4 (h / 4096 % 8) (findC (key + 4) cuts) u v w gp g₁ g₀

/-- The lattice point `(a, k)` with its table entry, as a vertex of weight 1. -/
def vt (a k : ℕ) : Vt := (sc a, sc k, Int.ofNat (tb a k), 1)

/-- Check the five child inequalities for the given cell and its certificate hints. -/
def okCell (h key : ℕ) (cuts : List (ℕ × Cut)) (u v w : Vt) : Bool :=
  chk5 h key cuts u v w (gf u.2.2.1 v.2.2.1 w.2.2.1) (gf u.2.1 v.2.1 w.2.1) (gf u.1 v.1 w.1)

/-- Check the triangle with vertices `(a,k), (a,k+1), (a+1,k+1)`. -/
def okU (a k : ℕ) : Bool :=
  okCell (nthN (nthL hU a) k) (8 * (k + 32 * a)) cutsU (vt a k) (vt a (k + 1)) (vt (a + 1) (k + 1))

/-- Check the triangle with vertices `(a,k), (a+1,k), (a+1,k+1)`. -/
def okL (a k : ℕ) : Bool :=
  okCell (nthN (nthL hL a) k) (8 * (k + 32 * a)) cutsL (vt a k) (vt (a + 1) k) (vt (a + 1) (k + 1))

/-- Check the boundary edge at column 24 between rows `a` and `a+1`. -/
def okE (a : ℕ) : Bool := okCell (nthN hE a) 0 [] (vt a 24) (vt (a + 1) 24) (vt (a + 1) 24)

/-- The sum of the three table entries at the integer point `(a, b, c)`. -/
def F3 (a b c : ℕ) : ℕ := tc a (48 - b - c) + tc b (48 - a - c) + tc c (48 - a - b)

/-- Twice the sum at the centre of the cube with corner `(a, b, c)`. -/
def Fm (a b c : ℕ) : ℕ :=
  (tc a (47 - b - c) + tc (a + 1) (47 - b - c)) + (tc b (47 - a - c) + tc (b + 1) (47 - a - c)) +
    (tc c (47 - a - b) + tc (c + 1) (47 - a - b))

/-- A combination `α G(u₁) + β G(u₀) + γ ≥ 0` (times `D`) on a segment; the end points are given by
  `2¹⁸ (u + 2)`. -/
def chkL (α β γ x₁ y₁ x₀ y₀ : ℤ) : Bool := chkT 0 α β γ pw (gf x₁ y₁ y₁) (gf x₀ y₀ y₀) pw

/-- `(N/3 - A) G(u₁) + (2N/3 - B) G(u₀) - K ≥ 0` on a segment, for the bound `d`; end points in
  units of 1/8. -/
def chkSeg (d : ℤ × ℤ × ℤ) (i j i₁ j₁ : ℕ) : Bool := chkL (100000 + d.1) (200000 + d.2.1) d.2.2 (sc
    i₁) (sc j₁) (sc i) (sc j)

/-! ### (i) The cells -/

theorem runU0 : allLT (fun k => bif Nat.ble 4 k then okU 0 k else true) 24 = true
    := by decide +kernel
theorem runU1 : allLT (fun k => bif Nat.ble 5 k then okU 1 k else true) 24 = true
    := by decide +kernel
theorem runU2 : allLT (fun k => bif Nat.ble 6 k then okU 2 k else true) 24 = true
    := by decide +kernel
theorem runU3 : allLT (fun k => bif Nat.ble 7 k then okU 3 k else true) 24 = true
    := by decide +kernel
theorem runU4 : allLT (fun k => bif Nat.ble 8 k then okU 4 k else true) 24 = true
    := by decide +kernel
theorem runU5 : allLT (fun k => bif Nat.ble 9 k then okU 5 k else true) 24 = true
    := by decide +kernel
theorem runU6 : allLT (fun k => bif Nat.ble 10 k then okU 6 k else true) 24 = true
    := by decide +kernel
theorem runU7 : allLT (fun k => bif Nat.ble 11 k then okU 7 k else true) 24 = true
    := by decide +kernel
theorem runU8 : allLT (fun k => bif Nat.ble 12 k then okU 8 k else true) 24 = true
    := by decide +kernel
theorem runU9 : allLT (fun k => bif Nat.ble 13 k then okU 9 k else true) 24 = true
    := by decide +kernel
theorem runU10 : allLT (fun k => bif Nat.ble 14 k then okU 10 k else true) 24 = true
    := by decide +kernel
theorem runU11 : allLT (fun k => bif Nat.ble 15 k then okU 11 k else true) 24 = true
    := by decide +kernel
theorem runU12 : allLT (fun k => bif Nat.ble 16 k then okU 12 k else true) 24 = true
    := by decide +kernel
theorem runU13 : allLT (fun k => bif Nat.ble 17 k then okU 13 k else true) 24 = true
    := by decide +kernel
theorem runU14 : allLT (fun k => bif Nat.ble 18 k then okU 14 k else true) 24 = true
    := by decide +kernel
theorem runU15 : allLT (fun k => bif Nat.ble 19 k then okU 15 k else true) 24 = true
    := by decide +kernel
theorem runU16 : allLT (fun k => bif Nat.ble 20 k then okU 16 k else true) 24 = true
    := by decide +kernel
theorem runU17 : allLT (fun k => bif Nat.ble 21 k then okU 17 k else true) 24 = true
    := by decide +kernel
theorem runU18 : allLT (fun k => bif Nat.ble 22 k then okU 18 k else true) 24 = true
    := by decide +kernel
theorem runU19 : allLT (fun k => bif Nat.ble 23 k then okU 19 k else true) 24 = true
    := by decide +kernel

theorem runL0 : allLT (fun k => bif Nat.ble 5 k then okL 0 k else true) 24 = true
    := by decide +kernel
theorem runL1 : allLT (fun k => bif Nat.ble 6 k then okL 1 k else true) 24 = true
    := by decide +kernel
theorem runL2 : allLT (fun k => bif Nat.ble 7 k then okL 2 k else true) 24 = true
    := by decide +kernel
theorem runL3 : allLT (fun k => bif Nat.ble 8 k then okL 3 k else true) 24 = true
    := by decide +kernel
theorem runL4 : allLT (fun k => bif Nat.ble 9 k then okL 4 k else true) 24 = true
    := by decide +kernel
theorem runL5 : allLT (fun k => bif Nat.ble 10 k then okL 5 k else true) 24 = true
    := by decide +kernel
theorem runL6 : allLT (fun k => bif Nat.ble 11 k then okL 6 k else true) 24 = true
    := by decide +kernel
theorem runL7 : allLT (fun k => bif Nat.ble 12 k then okL 7 k else true) 24 = true
    := by decide +kernel
theorem runL8 : allLT (fun k => bif Nat.ble 13 k then okL 8 k else true) 24 = true
    := by decide +kernel
theorem runL9 : allLT (fun k => bif Nat.ble 14 k then okL 9 k else true) 24 = true
    := by decide +kernel
theorem runL10 : allLT (fun k => bif Nat.ble 15 k then okL 10 k else true) 24 = true
    := by decide +kernel
theorem runL11 : allLT (fun k => bif Nat.ble 16 k then okL 11 k else true) 24 = true
    := by decide +kernel
theorem runL12 : allLT (fun k => bif Nat.ble 17 k then okL 12 k else true) 24 = true
    := by decide +kernel
theorem runL13 : allLT (fun k => bif Nat.ble 18 k then okL 13 k else true) 24 = true
    := by decide +kernel
theorem runL14 : allLT (fun k => bif Nat.ble 19 k then okL 14 k else true) 24 = true
    := by decide +kernel
theorem runL15 : allLT (fun k => bif Nat.ble 20 k then okL 15 k else true) 24 = true
    := by decide +kernel
theorem runL16 : allLT (fun k => bif Nat.ble 21 k then okL 16 k else true) 24 = true
    := by decide +kernel
theorem runL17 : allLT (fun k => bif Nat.ble 22 k then okL 17 k else true) 24 = true
    := by decide +kernel
theorem runL18 : allLT (fun k => bif Nat.ble 23 k then okL 18 k else true) 24 = true
    := by decide +kernel

theorem runE : allLT okE 24 = true := by decide +kernel


/-! ### (ii) The sums of three table entries -/

theorem run2a : allLT (fun a => allLT (fun b => bif Nat.ble a b then allLT (fun c =>
    bif Nat.ble b c && Nat.ble (a + b + c) 44 then
    Nat.ble (F3 a b c) 1572864 else true) 25 else true) 25) 25 = true := by decide +kernel

theorem run2b : allLT (fun a => allLT (fun b => bif Nat.ble a b then allLT (fun c =>
    bif Nat.ble b c && Nat.ble (a + b + c) 42 then
    Nat.ble (Fm a b c) 3145728 else true) 24 else true) 24) 24 = true := by decide +kernel

/-- All entries of the table lie in `[0, 3·2¹⁸]`. -/
theorem runT : allLT (fun a => allLT (fun k => Nat.ble (tb a k) 786432) 25) 25 = true
    := by decide +kernel

/-! ### (iii) Steps `r ≤ 1/2`: children on the planes Y₁, Y₂ do not matter -/

theorem runD : (chkSeg (nthD dl1 1) 0 18 4 22 && chkSeg (nthD dl1 1) 18 20 22 24 && chkSeg (nthD
    dl1 1) 20 24 24 24 &&
    chkSeg (nthD dl2 4) 0 8 4 12 && chkSeg (nthD dl2 4) 8 20 12 24 && chkSeg (nthD dl2 4) 20 24 24
      24 &&
    chkSeg (nthD dl3 1) 0 20 4 24 && chkSeg (nthD dl3 1) 20 24 24 24 &&
    chkSeg (nthD dl4 1) 0 20 4 24 && chkSeg (nthD dl4 1) 20 24 24 24) = true := by decide +kernel

/-! ### (iii) Steps `r ≤ 1/2` without special children:  `G(s+r) + 2 G(s) ≤ 3 G((1 - k r²)(s +
  r/3))`

Polynomials on rectangles `p₀ ≤ 8(z+2) ≤ p₁`, where `z = s` or `z = s + r`, and `r ∈ [0,
    1/4]` (`k = 0.1961`) or `r ∈ [1/4, 1/2]` (`k = 0.1937`).
The coefficient of `c^(3-j) d^j` of each factor is `A_j · 8(z+2) + B_j`. -/

/-- `∑_k q_k L^k σ^(8-k)` with `σ = 30720000 (a+b)(c+d)³` and `L = ∑_j c^(3-j) d^j (A_j (p₀ a + p₁
  b) + B_j (a + b))`. -/
def gV (p₀ p₁ A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃ : ℤ) : List (List ℤ) :=
  compV (A₀ * p₁ + B₀) (A₀ * p₀ + B₀) (A₁ * p₁ + B₁) (A₁ * p₀ + B₁) (A₂ * p₁ + B₂) (A₂ * p₀ + B₂)
    (A₃ * p₁ + B₃) (A₃ * p₀ + B₃)
    (qpowsV 30720000 92160000 92160000 30720000 qs [[1]]) [[qTop]]

/-- `3 P₁ - P₂ - 2 P₃` has coefficients `≥ 0`. -/
def chkE (P₁ P₂ P₃ : List (List ℤ)) : Bool := chkT 3 (-1) (-2) 0 P₁ P₂ P₃ P₂

/-- `r ∈ [0, 1/4]`, `z = s`. -/
def boxaL (p₀ p₁ : ℤ) : Bool :=
  chkE (gV p₀ p₁ 3840000 0 11520000 2560000 11472936 5873024 3792936 3281648)
    (gV p₀ p₁ 3840000 0 11520000 7680000 11520000 15360000 3840000 7680000)
    (gV p₀ p₁ 3840000 0 11520000 0 11520000 0 3840000 0)

theorem runaL0 : boxaL 1 10 = true := by decide +kernel
theorem runaL1 : boxaL 10 16 = true := by decide +kernel

/-- `r ∈ [0, 1/4]`, `z = s + r`. -/
def boxaR (p₀ p₁ : ℤ) : Bool :=
  chkE (gV p₀ p₁ 3840000 0 11520000 (-5120000) 11472936 (-9486976) 3792936 (-4304224))
    (gV p₀ p₁ 3840000 0 11520000 0 11520000 0 3840000 0)
    (gV p₀ p₁ 3840000 0 11520000 (-7680000) 11520000 (-15360000) 3840000 (-7680000))

theorem runaR0 : boxaR 16 21 = true := by decide +kernel
theorem runaR1 : boxaR 21 23 = true := by decide +kernel
theorem runaR2 : boxaR 23 24 = true := by decide +kernel

/-- `r ∈ [0, 1/8]`, `z = s`. -/
def boxcL (p₀ p₁ : ℤ) : Bool :=
  chkE (gV p₀ p₁ 3840000 0 11520000 1280000 11508234 2748256 3828234 1464334)
    (gV p₀ p₁ 3840000 0 11520000 3840000 11520000 7680000 3840000 3840000)
    (gV p₀ p₁ 3840000 0 11520000 0 11520000 0 3840000 0)

theorem runcL0 : boxcL 0 1 = true := by decide +kernel

/-- `r ∈ [1/8, 1/4]`, `z = s`. -/
def boxdL (p₀ p₁ : ℤ) : Bool :=
  chkE (gV p₀ p₁ 3828234 1464334 11461170 6037748 11425872 7858984 3792936 3281648)
    (gV p₀ p₁ 3840000 3840000 11520000 15360000 11520000 19200000 3840000 7680000)
    (gV p₀ p₁ 3840000 0 11520000 0 11520000 0 3840000 0)

theorem rundL0 : boxdL 0 1 = true := by decide +kernel

/-- `r ∈ [1/4, 1/2]`, `z = s`. -/
def boxbL (p₀ p₁ : ℤ) : Bool :=
  chkE (gV p₀ p₁ 3793512 3272816 11287560 13773088 11148096 18378560 3654048 7847296)
    (gV p₀ p₁ 3840000 7680000 11520000 30720000 11520000 38400000 3840000 15360000)
    (gV p₀ p₁ 3840000 0 11520000 0 11520000 0 3840000 0)

theorem runbL0 : boxbL 0 8 = true := by decide +kernel
theorem runbL1 : boxbL 8 11 = true := by decide +kernel
theorem runbL2 : boxbL 11 16 = true := by decide +kernel

/-- `r ∈ [1/4, 1/2]`, `z = s + r`. -/
def boxbR (p₀ p₁ : ℤ) : Bool :=
  chkE (gV p₀ p₁ 3793512 (-4314208) 11287560 (-16389056) 11148096 (-18905728) 3654048 (-6768896))
    (gV p₀ p₁ 3840000 0 11520000 0 11520000 0 3840000 0)
    (gV p₀ p₁ 3840000 (-7680000) 11520000 (-30720000) 11520000 (-38400000) 3840000 (-15360000))

theorem runbR0 : boxbR 16 23 = true := by decide +kernel
theorem runbR1 : boxbR 23 24 = true := by decide +kernel

/-! ### (iv) The stability theorem -/

/-- `5/9 - 1/1250 - A G(2x) - B G(-x) - K ≥ 0` for `x` between `i/64` and `j/64`. -/
def chkRt (A B K : ℤ) (i j : ℤ) : Bool :=
  chkL (-A) (-B) (499280000000 - K) (524288 + 8192 * i) (524288 + 8192 * j) (524288 - 4096 * i)
    (524288 - 4096 * j)

theorem runRoot : (chkRt 102918 197015 201000000 0 11 && chkRt 102918 197015 201000000 11 32 &&
    chkRt 103124 116591 84209485415 0 32 && chkRt 123203 140204 (-1260556000) 0 32 &&
    chkRt 60906 197015 48491795800 0 32 && chkRt 107526 164409 (-965592000) 0 32) = true
      := by decide +kernel

/-- `38788 (1 - G(1-t)) - 101515 G(-2+2t) ≥ 0` for `0 ≤ t ≤ 17/64`. -/
theorem runTip : chkL (-38788) (-101515) 116364000000 786432 716800 0 139264 = true
    := by decide +kernel

/-- `-G'' ≥ 0` on `[0, 1]`. -/
theorem runConc : chkT (-1) 0 0 0 (comp 16 24 24 (qpows 8 8 8 [-296800, 2577120, -7760430, 9182480,
    -3810996, 1120410, 235358] [[1]]) [[0]])
    (powT 8 8 8 7) (powT 8 8 8 7) (powT 8 8 8 7) = true := by decide +kernel

/-! ### (v) `G` is increasing -/

/-- The density `3·10⁶ G'` is positive on `[-2, 1]`: all Bernstein coefficients are `≥ 1` times
  those of `10⁴`. -/
theorem runG : chkT 1 0 0 (-10000) (comp 0 24 24 (qpows 8 8 8 [-42400, 429520, -1552086, 2295620,
    -1270332, 560205, 235358, 71188]
    [[1]]) [[0]]) (powT 8 8 8 8) (powT 8 8 8 8) (powT 8 8 8 8) = true := by decide +kernel

end

end UniformEMC
