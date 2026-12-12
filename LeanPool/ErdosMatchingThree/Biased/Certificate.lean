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

  The certificate consists of
    * `qTop`, `qs`   the polynomial  9·10⁶ G = -13833 x⁸ + 157851 x⁷ - … + 269394 x,
      x = s + 2;  G(-2) = 0, G(0) = 5/9, G(1) = 1
    * the two planes  Y₁ = G(-1/2) - 0.2437 (1-a) + 1.1333 b   and   Y₂ = 0.00532 + 0.3135 a +
      0.9543 b      (`Potential.lean`)
    * `tab`          235 integers: a piecewise linear function φ on the lattice (1/8)ℤ²,
      entry = 2¹⁸ (φ + 2)
    * the constants 77/400 and 19/100 in λ(r) = 1 - k r²      (`SmallStep.lean`)
  The following numbers only help to check it.  They carry no trust: a wrong one makes an
    evaluation or a `linarith` fail.
    * `dl0` … `dl4`  20 linear bounds  y ≤ A y₁ + B y₀ + K  for the value y = Y(a,b) of a family in
      terms of those of its link and deletion
    * `hU`, `hL`, `hE`, `cutsU`, `cutsL`   which bound to use on which cell of the lattice

  WHAT IS CHECKED, by `decide +kernel`, in integer arithmetic
    (i)   `runU0` … `runL18`, `runE`:  A G(u₁) + B G(u₀) + K ≤ G(φ(u₀,u₁)) on each of the 400
      lattice triangles (and 24 edges), for each of the
          five kinds of children, by Bernstein coefficients of degree 8 (`Forms.lean`)
    (ii)  `run2a`, `run2b`:  φ₁ + φ₂ + φ₃ ≤ 0 at the vertices of a subdivision of the space of
      triples: 4,044 sums of table entries
    (iii) `runD`, `runaL0` … `runbR1`:  steps r ≤ 1/2, where no table is needed
    (iv)  `runEq`:  three equal families (only used for the characterisation of equality)
    (v)   `runG`:  G is increasing
-/

@[expose] public section

namespace FullEMC

open MatchingCertificate

noncomputable section

/-! ### The polynomial -/

/-- The coefficient of `x⁸` in `9·10⁶ G`. -/
def qTop : ℤ := -13833

/-- The coefficients of `x⁷, x⁶, …, x⁰` in `9·10⁶ G`. -/
def qs : List ℤ := [157851, -642420, 1029078, -457488, 179541, 466349, 269394, 0]

/-! ### The table -/

/-- `tab[a][k] = 2¹⁸ (φ(a/8 - 2, k/8 - 2) + 2)`; entries with `k < a + 4` and `k < 24` are not
  used. -/
def tab : List (List ℕ) := [
  [0, 0, 0, 0, 72922, 94415, 123726, 148864, 172681, 197513, 220029, 244059, 262144, 278680,
    296398, 310960, 328840, 340252, 356401, 360318, 368845, 376689, 382996, 389234, 393216],
  [0, 0, 0, 0, 0, 98508, 122215, 152290, 172747, 197425, 221378, 252949, 267983, 279682, 300470,
    315251, 330880, 345088, 359871, 368991, 378866, 385073, 390650, 393211, 397187],
  [0, 0, 0, 0, 0, 0, 136309, 156827, 170055, 199769, 225167, 246774, 275094, 286600, 301471,
    322260, 337041, 347084, 358274, 373853, 377497, 390866, 393211, 395771, 403425],
  [0, 0, 0, 0, 0, 0, 0, 164814, 189522, 203327, 231143, 248386, 283908, 296883, 308390, 325942,
    342845, 351290, 368874, 380056, 389180, 393211, 395556, 401348, 409732],
  [0, 0, 0, 0, 0, 0, 0, 0, 191144, 209306, 240561, 255372, 288221, 306348, 313133, 332861, 348929,
    364634, 373009, 382316, 393211, 397242, 408925, 407555, 417576],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 222399, 240030, 260318, 289876, 312930, 325289, 337605, 355847,
    369940, 382316, 393211, 404106, 406366, 412568, 417430, 426103],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 253653, 270589, 289978, 310652, 337823, 349202, 361578, 381264,
    393211, 404106, 413413, 417548, 428148, 426551, 430020],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 285072, 301241, 318884, 339190, 358168, 373202, 388518, 404106,
    415000, 421787, 435132, 439337, 441334, 446170],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 316479, 332648, 348348, 366321, 384598, 399559, 415340,
    426948, 436307, 443577, 449381, 455542, 457581],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 347130, 363001, 379220, 395408, 411090, 425146, 439112,
    450553, 457947, 464162, 471171, 475461],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 378321, 392215, 408135, 424323, 439504, 451715,
    463565, 474405, 480576, 485952, 490023],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 410094, 422448, 435916, 451426, 465800, 478011,
    489538, 499822, 506740, 507741],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 440999, 453354, 465800, 475626, 489538, 501065,
    511328, 518439, 524288],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 471905, 483237, 494770, 503918, 512471,
    522750, 530130, 535976],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 503160, 512954, 523464, 531698, 539573,
    547421, 550012],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 534429, 543408, 552380, 560112, 566675,
    570723],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 565520, 574060, 581969, 588418,
    593777],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 596775, 604783, 611665, 616832],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 628181, 635423, 641254],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 659600, 666146],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 690855],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 717185],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 740171],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 764642],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 786432]]

/-! ### The linear bounds

`dl p` lists the bounds `(-A, -B, -K)` for children of kind `p`:  `N·D·y ≤ D (A y₁ + B y₀) + K`
    with `N = 76,800,000`, `D = 9·10⁶`.
Kinds: 0 = both children plain; 1, 2 = deletion on the plane Y₁, Y₂; 3, 4 = link on the plane Y₁,
Y₂. -/

/-- The linear bounds for cells with both children plain. -/
def dl0 : List (ℤ × ℤ × ℤ) := [(-25600000, -51200000, 0), (-18716160, -87037440, -29913410700000),
    (-24076800, -73290240, -3677184000000)]
/-- The linear bounds for the second half on plane `Y₁`. -/
def dl1 : List (ℤ × ℤ × ℤ) := [(-25600000, -70030848, 27275501599302), (-35326464, -30118656,
    11728566479019), (-18716160, -119049984, 16456264628391), (-24076800, -100247040,
    35368790986710)]
/-- The linear bounds for the second half on plane `Y₂`. -/
def dl2 : List (ℤ × ℤ × ℤ) := [(-25600000, -54439680, 2606571878400), (-31453440, -35768064,
    1712574904320), (-18716160, -92544000, -25482403980000), (-24076800, -77927424, 53981061120)]
/-- The linear bounds for the first half on plane `Y₁`. -/
def dl3 : List (ℤ × ℤ × ℤ) := [(-35016192, -28582656, 13638291930558), (-15058944, -51200256,
    -37909085437944), (-11009280, -87037440, -57632756236155), (-14162688, -73290240,
    -39333859548813), (-32932608, -52018944, 9149985642267)]
/-- The linear bounds for the first half on plane `Y₂`. -/
def dl4 : List (ℤ × ℤ × ℤ) := [(-27219456, -42291456, 1302962657280), (-17883648, -51200256,
    -25487730524160), (-13074432, -87037440, -48550962889440), (-16819968, -73290240,
    -27644704220160)]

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
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2048, 1536, 512, 4608, 4608, 4737, 4737, 4737, 4737, 4737,
    4753, 4753, 4753],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 4608, 4608, 4737, 4737, 4737, 4737, 4737, 4737,
    4753, 4753],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 512, 4608, 4737, 4737, 4737, 4737, 4737, 4737,
    4753, 4753],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 512, 512, 4737, 4737, 4737, 4737, 4737, 4737,
    4737, 4737],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 512, 512, 4608, 4737, 4737, 4737, 4737, 4737,
    4737],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 512, 512, 4608, 4608, 4608, 4737, 4737, 4737,
    4737],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 512, 512, 512, 512, 4737, 4737, 4737, 4737],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 448, 0, 0, 512, 512, 512, 512, 512, 512, 512, 512, 4608, 4609],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 448, 0, 512, 512, 512, 512, 512, 512, 512, 512, 512, 4608],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 0, 512, 512, 512, 512, 512, 512, 512, 512],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 56, 0, 512, 512, 512, 512, 512],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 72, 8, 8, 8, 56, 512],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 72, 72, 8, 8, 8],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 72, 72, 72, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 72, 72, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 72, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- For the cell `(a,k), (a+1,k), (a+1,k+1)`. -/
def hL : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1536, 512, 4608, 4608, 4609, 4737, 4737, 4737, 4737, 4737,
    4753, 4753],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 512, 4608, 4737, 4737, 4737, 4737, 4737, 4737,
    4753, 4753],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 512, 512, 4737, 4737, 4737, 4737, 4737, 4737,
    4737, 4753],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 512, 512, 4737, 4737, 4737, 4737, 4737, 4737,
    4737],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 512, 512, 4608, 4608, 4737, 4737, 4737, 4737,
    4737],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 512, 512, 4608, 4608, 4737, 4737, 4737,
    4737],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 512, 512, 512, 512, 512, 512, 4737, 4608, 4737],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 448, 0, 512, 512, 512, 512, 512, 512, 512, 512, 512, 4608],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 448, 0, 512, 512, 512, 512, 512, 512, 512, 512, 512],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 0, 512, 512, 512, 512, 512, 512, 512],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 56, 0, 512, 512, 512, 512],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 72, 8, 8, 8, 56],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 72, 72, 8, 8],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 72, 72, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 72, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- For the edge `(a,24), (a+1,24)`. -/
def hE : List ℕ := [4753, 4753, 4737, 4737, 4737, 4737, 4737, 4609, 4608, 512, 512, 512, 8, 72, 72,
    72, 72, 72, 72, 72, 72, 72, 72, 72]

/-- The cells `(a,k), (a,k+1), (a+1,k+1)` that are cut, with the key `p + 8 (k + 32 a)`. -/
def cutsU : List (ℕ × Cut) := [(2697, .e23 3 1 (.leaf 0) (.leaf 1)), (2993,
    .e23 5 3 (.leaf 0) (.leaf 1)), (1882, .e23 1 1 (.leaf 0) (.leaf 1)), (2146,
    .e12 1 15 (.leaf 1) (.e23 31 1 (.leaf 0) (.leaf 1)))]

/-- The cells `(a,k), (a+1,k), (a+1,k+1)` that are cut, with the key `p + 8 (k + 32 a)`. -/
def cutsL : List (ℕ × Cut) := [(2705, .e12 3 1 (.leaf 0) (.leaf 1)), (3001,
    .e12 9 55 (.leaf 0) (.leaf 1)), (1890, .e12 1 7 (.leaf 0) (.e23 13 3 (.leaf 1) (.leaf 0))),
    (2154, .e12 31 1 (.leaf 0) (.leaf 1))]

/-! ### The programs -/

/-- Look up a natural-number entry, using zero outside the list. -/
def nthN (l : List ℕ) : ℕ → ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun x _ ih k =>
    Nat.casesOn k x ih) l

/-- Look up a row of natural numbers, using the empty row outside the table. -/
def nthL (l : List (List ℕ)) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun x _ ih k => Nat.casesOn k x ih) l

/-- The `k`-th bound of the list; beyond the end of the list the trivial bound `y ≤ 1`. -/
def nthD (l : List (ℤ × ℤ × ℤ)) : ℕ → ℤ × ℤ × ℤ :=
  List.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ) (fun _ => (0, 0, -691200000000000)) (fun x _ ih k =>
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
def chkD (d : ℤ × ℤ × ℤ) (gp g₁ g₀ p : List (List ℤ)) : Bool := chkT 76800000 d.1 d.2.1 d.2.2 gp g₁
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

/-- `(N/3 - A) G(u₁) + (2N/3 - B) G(u₀) - K ≥ 0` on a segment, for the bound `d`. -/
def chkSeg (d : ℤ × ℤ × ℤ) (i j i₁ j₁ : ℕ) : Bool :=
  chkT 0 (25600000 + d.1) (51200000 + d.2.1) d.2.2 pw (gf (sc i₁) (sc j₁) (sc j₁)) (gf (sc i) (sc
    j) (sc j)) pw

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

theorem runD : (chkSeg (nthD dl1 1) 0 19 4 23 && chkSeg (nthD dl1 1) 19 20 23 24 && chkSeg (nthD
    dl1 1) 20 24 24 24 &&
    chkSeg (nthD dl2 1) 0 8 4 12 && chkSeg (nthD dl2 1) 8 20 12 24 && chkSeg (nthD dl2 1) 20 24 24
      24 &&
    chkSeg (nthD dl3 0) 0 20 4 24 && chkSeg (nthD dl3 0) 20 24 24 24 &&
    chkSeg (nthD dl4 0) 0 20 4 24 && chkSeg (nthD dl4 0) 20 24 24 24) = true := by decide +kernel

/-! ### (iii) Steps `r ≤ 1/2` without special children:  `G(s+r) + 2 G(s) ≤ 3 G((1 - k r²)(s +
  r/3))`

Polynomials on rectangles `p₀ ≤ 8(z+2) ≤ p₁`, where `z = s` or `z = s + r`, and `r ∈ [0,
    1/4]` (`k = 77/400`) or `r ∈ [1/4, 1/2]` (`k = 19/100`).
The coefficient of `c^(3-j) d^j` of each factor is `A_j · 8(z+2) + B_j`. -/

/-- `∑_k q_k L^k σ^(8-k)` with `σ = 153600 (a+b)(c+d)³` and `L = ∑_j c^(3-j) d^j (A_j (p₀ a + p₁ b)
  + B_j (a + b))`. -/
def gV (p₀ p₁ A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃ : ℤ) : List (List ℤ) :=
  compV (A₀ * p₁ + B₀) (A₀ * p₀ + B₀) (A₁ * p₁ + B₁) (A₁ * p₀ + B₁) (A₂ * p₁ + B₂) (A₂ * p₀ + B₂)
    (A₃ * p₁ + B₃) (A₃ * p₀ + B₃)
    (qpowsV 153600 460800 460800 153600 qs [[1]]) [[qTop]]

/-- `3 P₁ - P₂ - 2 P₃` has coefficients `≥ 0`. -/
def chkE (P₁ P₂ P₃ : List (List ℤ)) : Bool := chkT 3 (-1) (-2) 0 P₁ P₂ P₃ P₂

/-- `r ∈ [0, 1/4]`, `z = s`. -/
def boxaL (p₀ p₁ : ℤ) : Bool :=
  chkE (gV p₀ p₁ 19200 0 57600 12800 57369 29296 18969 16342)
    (gV p₀ p₁ 19200 0 57600 38400 57600 76800 19200 38400)
    (gV p₀ p₁ 19200 0 57600 0 57600 0 19200 0)

theorem runaL0 : boxaL 0 8 = true := by decide +kernel
theorem runaL1 : boxaL 8 12 = true := by decide +kernel
theorem runaL2 : boxaL 12 16 = true := by decide +kernel

/-- `r ∈ [0, 1/4]`, `z = s + r`. -/
def boxaR (p₀ p₁ : ℤ) : Bool :=
  chkE (gV p₀ p₁ 19200 0 57600 (-25600) 57369 (-47504) 18969 (-21596))
    (gV p₀ p₁ 19200 0 57600 0 57600 0 19200 0)
    (gV p₀ p₁ 19200 0 57600 (-38400) 57600 (-76800) 19200 (-38400))

theorem runaR0 : boxaR 16 20 = true := by decide +kernel
theorem runaR1 : boxaR 20 22 = true := by decide +kernel
theorem runaR2 : boxaR 22 23 = true := by decide +kernel
theorem runaR3 : boxaR 23 24 = true := by decide +kernel

/-- `r ∈ [1/4, 1/2]`, `z = s`. -/
def boxbL (p₀ p₁ : ℤ) : Bool :=
  chkE (gV p₀ p₁ 18972 16296 56460 68528 55776 91360 18288 38976)
    (gV p₀ p₁ 19200 38400 57600 153600 57600 192000 19200 76800)
    (gV p₀ p₁ 19200 0 57600 0 57600 0 19200 0)

theorem runbL0 : boxbL 0 8 = true := by decide +kernel
theorem runbL1 : boxbL 8 10 = true := by decide +kernel
theorem runbL2 : boxbL 10 12 = true := by decide +kernel
theorem runbL3 : boxbL 12 16 = true := by decide +kernel

/-- `r ∈ [1/4, 1/2]`, `z = s + r`. -/
def boxbR (p₀ p₁ : ℤ) : Bool :=
  chkE (gV p₀ p₁ 18972 (-21648) 56460 (-82336) 55776 (-95168) 18288 (-34176))
    (gV p₀ p₁ 19200 0 57600 0 57600 0 19200 0)
    (gV p₀ p₁ 19200 (-38400) 57600 (-153600) 57600 (-192000) 19200 (-76800))

theorem runbR0 : boxbR 16 20 = true := by decide +kernel
theorem runbR1 : boxbR 20 24 = true := by decide +kernel

/-! ### (iv) The equality case: three equal families with `s = -t`, `u₁ = 2t`, `1/8 ≤ t ≤ 1/2` -/

/-- `5/9 - A G(2t) - B G(-t) - K ≥ l · (a positive constant)` on the segment from `t = 1/8` (`l =
  1`) to `t = 1/2` (`l = 0`). -/
def chkEq (d : ℤ × ℤ × ℤ) : Bool :=
  chkT (-1) d.1 d.2.1 (384000000000000 + d.2.2) (mulT 1 0 0 (powT 262144 262144 262144 7) []) (gf
    (sc 18) (sc 24) (sc 24))
    (gf (sc 15) (sc 12) (sc 12)) pw

theorem runEq : (chkEq (nthD dl1 1) && chkEq (nthD dl2 1) && chkEq (nthD dl3 0) && chkEq (nthD dl4
    0)) = true := by decide +kernel

/-! ### (v) `G` is increasing -/

/-- The density `9·10⁶ G'` is positive on `[-2, 1]`: all Bernstein coefficients are `≥ 1` times
  those of `10⁴`. -/
theorem runG : chkT 1 0 0 (-10000) (comp 0 24 24 (qpows 8 8 8 [-110664, 1104957, -3854520, 5145390,
    -1829952, 538623, 932698, 269394]
    [[1]]) [[0]]) (powT 8 8 8 8) (powT 8 8 8 8) (powT 8 8 8 8) = true := by decide +kernel

end

end FullEMC
