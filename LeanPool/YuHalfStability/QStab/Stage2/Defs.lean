/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Basic.Defs
public import LeanPool.YuHalfStability.QStab.Stage2.PairExpr

/-!
# Section 9 of (M): definitions (stage B, `13/25 ≤ |ρ| ≤ R_old`)

Definitions for the dimension induction of (M) Section 9 (`refs/M/qstability_below_one_v6.txt`, l.
2135-3263)
with the cells of (C) Proposition `induction` (`refs/check/corrections_and_improvements.tex`, l.
440-488: cell 0
starts at `r = 1.1139`). The cell data are those of `refs/check/programs/induction.py` (`ROWS`,
`COEFS`), which are
authoritative; `COEFS` agree with (M) Table 3 (l. 3231-3263) and `ROWS` with (M) Table 2 (l.
2351-2376) except
`r₀` of cell 0.

Notation local to Section 9 lives in the namespace `QStab.Sec9`.

* `psi = D - 1` ((M) l. 2162), the splitting `G` ((M) (9.3)-(9.4), l. 2224-2229), the functions `N,
M, R` of
  (M) Lemma 9.2(d) ((9.5)-(9.7), l. 2236-2244);
* correlations: `r = D(ρ)`, `s = √(1-ρ²) = r² - 1`, `δ = (1-ρ)/2`, `ρ = rhoOf r = √(1 - (r²-1)²)`
((M) (9.2));
* the cells (`Cell`, `cell : Fin 10 → Cell`), profiles `Phat`, `Bhat` ((M) (9.9)), the polynomial
divided
  differences `A`, `C` ((M) (9.10)-(9.11)), the cap `bcap = b` ((M) (9.8)) and the domain `Ω` ((M)
  l. 2347);
* the pair quantities `D, S, w` of (M) (9.12) (`pairD`, `pairS`, `pairW`);
* the closure data `V₀, V₁, J₁` of (M) Lemma 9.9 (l. 2950-2956);
* active coordinates, sections, and the seven base functions of (M) Lemma 9.11 (l. 3058-3059).
-/

@[expose] public section

namespace QStab.Sec9

open Finset

/-! ## The splitting `G` ((M) Sec. 9.2) -/

/-- `L_G = 0.654` ((M) (9.3), l. 2224). -/
def LG : ℚ := 327 / 500

/-- `U_G = -0.24` ((M) (9.3)). -/
def UG : ℚ := -6 / 25

/-- `V_G = 0.113` ((M) (9.3)). -/
def VG : ℚ := 113 / 1000

/-- `g₀ = 2 L_G = 1.308` ((M) (9.3)). -/
def g0 : ℚ := 327 / 250

/-- `ψ(x) = D(x) - 1` ((M) l. 2162). -/
noncomputable def psi (x : ℝ) : ℝ := Spec.D x - 1

/-- `λ(h) = L_G + U_G h + V_G h²` ((M) (9.3)). -/
noncomputable def lam (h : ℝ) : ℝ := (LG : ℝ) + (UG : ℝ) * h + (VG : ℝ) * h ^ 2

/-- `h(p) = 2√(p(1-p)) = H(2p - 1)` ((M) l. 2226). -/
noncomputable def hfun (p : ℝ) : ℝ := 2 * Real.sqrt (p * (1 - p))

/-- The asymmetric splitting `G(p) = ψ(2p-1) (2p + hλ(h))/(1 + hλ(h))`, `h = h(p)` ((M) (9.4), l.
2227-2229).
Used for `p ∈ [0, 1]`. -/
noncomputable def G (p : ℝ) : ℝ :=
  psi (2 * p - 1) * ((2 * p + hfun p * lam (hfun p)) / (1 + hfun p * lam (hfun p)))

/-- `c(y) = √(1 - y²)` ((M) Lemma 9.2(d), l. 2236). -/
noncomputable def cy (y : ℝ) : ℝ := Real.sqrt (1 - y ^ 2)

/-- `h = 2yc` ((M) Lemma 9.2(d)). -/
noncomputable def hy (y : ℝ) : ℝ := 2 * y * cy y

/-- `η = (1 + hλ(h))⁻¹` ((M) Lemma 9.2(d)). -/
noncomputable def etay (y : ℝ) : ℝ := 1 / (1 + hy y * lam (hy y))

/-- `a = 1 - y/(1 + c)` ((M) Lemma 9.2(d)). -/
noncomputable def ay (y : ℝ) : ℝ := 1 - y / (1 + cy y)

/-- `N(y) = 2a(y + cλ(h))η` ((M) (9.5), l. 2237). -/
noncomputable def Nfun (y : ℝ) : ℝ := 2 * ay y * (y + cy y * lam (hy y)) * etay y

/-- `M(y) = η[-2 + 2L_G y/(1+c) - 4c²(U_G + 2V_G yc) + 2(y + cλ(h))/(1+c) + 4L_G cλ(h)]`
((M) (9.6), l. 2238-2243). -/
noncomputable def Mfun (y : ℝ) : ℝ :=
  etay y * (-2 + 2 * (LG : ℝ) * y / (1 + cy y) - 4 * cy y ^ 2 * ((UG : ℝ) + 2 * (VG : ℝ) * y * cy
    y) +
    2 * (y + cy y * lam (hy y)) / (1 + cy y) + 4 * (LG : ℝ) * cy y * lam (hy y))

/-- `R(y) = 2ca(c + yλ(h))η` ((M) (9.7), l. 2244). -/
noncomputable def Rfun (y : ℝ) : ℝ := 2 * cy y * ay y * (cy y + y * lam (hy y)) * etay y

/-! ## Correlation parameters ((M) (9.2), l. 2184-2196) -/

/-- `ρ(r) = √(1 - (r² - 1)²)`, the inverse of `ρ ↦ r = D(ρ)` on `[0, 1]`. -/
noncomputable def rhoOf (r : ℝ) : ℝ := Real.sqrt (1 - (r ^ 2 - 1) ^ 2)

/-! ## The cells ((M) Table 2 with (C) Proposition `induction`) -/

/-- A correlation cell ((M) Sec. 9.4, l. 2313-2321): the `r`-range `[r₀, r₁]`, the parameters `(α,
Λ, μ)`, the
dyadic `δ`-range `[d₀, d₁]`, and the profile coefficients `10⁹ c_j` (`j = 1, …, 12`; `coef ⟨j-1, _⟩
= 10⁹ c_j`). -/
structure Cell where
  /-- left end of the `r`-range -/
  r0 : ℚ
  /-- right end of the `r`-range -/
  r1 : ℚ
  /-- `α` -/
  alpha : ℚ
  /-- `Λ` -/
  Lam : ℚ
  /-- `μ` -/
  mu : ℚ
  /-- left end of the `δ`-range -/
  d0 : ℚ
  /-- right end of the `δ`-range -/
  d1 : ℚ
  /-- `coef ⟨j - 1, _⟩ = 10⁹ c_j` for `j = 1, …, 12` -/
  coef : Fin 12 → ℤ

/-- Cell 0: `induction.py` `ROWS[0]` = ('1.1139', '1.1270', '.681', '1.091', '.20414', '15/1024',
'77/4096'),
`COEFS[0]` ((C) l. 444: `r₀ = 1.1139`). -/
def cell0 : Cell where
  r0 := 11139 / 10000
  r1 := 11270 / 10000
  alpha := 681 / 1000
  Lam := 1091 / 1000
  mu := 20414 / 100000
  d0 := 15 / 1024
  d1 := 77 / 4096
  coef := ![264670981, 228606882, -5719068, 89920525, 1152315223, -812498686, -3429772965,
    4540961293,
    4303981751, -6904162262, -1667199233, 3615317480]

/-- Cell 1: `ROWS[1]` = ('1.1270', '1.1550', '.667', '1.127', '.20498', '19/1024', '59/2048'),
`COEFS[1]`. -/
def cell1 : Cell where
  r0 := 11270 / 10000
  r1 := 11550 / 10000
  alpha := 667 / 1000
  Lam := 1127 / 1000
  mu := 20498 / 100000
  d0 := 19 / 1024
  d1 := 59 / 2048
  coef := ![285332075, 224439952, 48108221, 230688361, 757734549, -1066550367, -2141352413,
    4407304257,
    2720213240, -6302691559, -964876438, 3291007765]

/-- Cell 2: `ROWS[2]` = ('1.1550', '1.2000', '.634', '1.248', '.20755', '117/4096', '209/4096'),
`COEFS[2]`. -/
def cell2 : Cell where
  r0 := 11550 / 10000
  r1 := 12000 / 10000
  alpha := 634 / 1000
  Lam := 1248 / 1000
  mu := 20755 / 100000
  d0 := 117 / 4096
  d1 := 209 / 4096
  coef := ![328079478, 204663299, 145262260, 710739422, 57069301, -2495675384, 366988746,
    6137658204,
    -675712181, -6926286156, 670919798, 3251353580]

/-- Cell 3: `ROWS[3]` = ('1.2000', '1.2600', '.609', '1.227', '.20877', '13/256', '391/4096'),
`COEFS[3]`. -/
def cell3 : Cell where
  r0 := 12000 / 10000
  r1 := 12600 / 10000
  alpha := 609 / 1000
  Lam := 1227 / 1000
  mu := 20877 / 100000
  d0 := 13 / 256
  d1 := 391 / 4096
  coef := ![408490111, 258943480, 145052956, 552585619, 188894730, -1676807553, 484719146,
    4652531082,
    -1143338639, -5626654164, 1096119584, 2912417237]

/-- Cell 4: `ROWS[4]` = ('1.2600', '1.3050', '.577', '1.226', '.20991', '195/2048', '37/256'),
`COEFS[4]`. -/
def cell4 : Cell where
  r0 := 12600 / 10000
  r1 := 13050 / 10000
  alpha := 577 / 1000
  Lam := 1226 / 1000
  mu := 20991 / 100000
  d0 := 195 / 2048
  d1 := 37 / 256
  coef := ![480803907, 341086560, 248731597, 429456150, -138236335, -1066535258, 1865641547,
    3921619034,
    -3254130389, -5472990391, 2398894516, 3273669600]

/-- Cell 5: `ROWS[5]` = ('1.3050', '1.3330', '.559', '1.207', '.21050', '591/4096', '759/4096'),
`COEFS[5]`. -/
def cell5 : Cell where
  r0 := 13050 / 10000
  r1 := 13330 / 10000
  alpha := 559 / 1000
  Lam := 1207 / 1000
  mu := 21050 / 100000
  d0 := 591 / 4096
  d1 := 759 / 4096
  coef := ![527048118, 399019768, 352504423, 420696519, -438787892, -909118217, 2926976775,
    3903778879,
    -4732003696, -5733790294, 3317057392, 3658212902]

/-- Cell 6: `ROWS[6]` = ('1.3330', '1.3500', '.538', '1.218', '.21128', '379/2048', '221/1024'),
`COEFS[6]`. -/
def cell6 : Cell where
  r0 := 13330 / 10000
  r1 := 13500 / 10000
  alpha := 538 / 1000
  Lam := 1218 / 1000
  mu := 21128 / 100000
  d0 := 379 / 2048
  d1 := 221 / 1024
  coef := ![552295655, 432433998, 383845433, 370082405, -406372575, -479870138, 2968547181,
    2978238071,
    -4895357858, -4816778242, 3552162501, 3436627211]

/-- Cell 7: `ROWS[7]` = ('1.3500', '1.3560', '.524', '1.227', '.21161', '883/4096', '933/4096'),
`COEFS[7]`. -/
def cell7 : Cell where
  r0 := 13500 / 10000
  r1 := 13560 / 10000
  alpha := 524 / 1000
  Lam := 1227 / 1000
  mu := 21161 / 100000
  d0 := 883 / 4096
  d1 := 933 / 4096
  coef := ![564695852, 449919573, 392577756, 346962528, -300565912, -213264491, 2694153254,
    2290986335,
    -4537947575, -3981628016, 3438529936, 3113854368]

/-- Cell 8: `ROWS[8]` = ('1.3560', '1.3610', '.519', '1.229', '.21160', '233/1024', '977/4096'),
`COEFS[8]`. -/
def cell8 : Cell where
  r0 := 13560 / 10000
  r1 := 13610 / 10000
  alpha := 519 / 1000
  Lam := 1229 / 1000
  mu := 21160 / 100000
  d0 := 233 / 1024
  d1 := 977 / 4096
  coef := ![570057005, 456345581, 393192664, 336942586, -247489835, -106651842, 2548375382,
    2007949555,
    -4352099493, -3635024282, 3376964421, 2981241909]

/-- Cell 9: `ROWS[9]` = ('1.3610', '1.3635', '.515', '1.231', '.21156', '61/256', '125/512'),
`COEFS[9]`. -/
def cell9 : Cell where
  r0 := 13610 / 10000
  r1 := 13635 / 10000
  alpha := 515 / 1000
  Lam := 1231 / 1000
  mu := 21156 / 100000
  d0 := 61 / 256
  d1 := 125 / 512
  coef := ![573657000, 461015649, 394068223, 334003193, -201710554, -47723910, 2418076060,
    1842081436,
    -4184364350, -3417715265, 3319712332, 2897080115]

/-- The ten cells. -/
def cell : Fin 10 → Cell :=
  ![cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9]

/-- `ρ` belongs to the cell `c`: `0 < ρ < 1` and `r = D(ρ) ∈ [r₀, r₁]` ((M) Prop. 9.6, l. 2425). -/
def InCell (c : Cell) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ (c.r0 : ℝ) ≤ Spec.D ρ ∧ Spec.D ρ ≤ (c.r1 : ℝ)

/-! ## Profiles and their divided differences ((M) (9.9)-(9.11)) -/

/-- `P̂(m) = 1 + Σ_{j=1}^{12} c_j m^j` ((M) (9.9), l. 2318). -/
noncomputable def Phat (c : Cell) (m : ℝ) : ℝ :=
  1 + ∑ j : Fin 12, ((c.coef j : ℝ) / 10 ^ 9) * m ^ (j.val + 1)

/-- `B̂(m) = (1 - m²) P̂(m)` ((M) (9.9)). -/
noncomputable def Bhat (c : Cell) (m : ℝ) : ℝ := (1 - m ^ 2) * Phat c m

/-- The coefficients of `P̂`: `c₀ = 1`, `c_j = coef(j-1)/10⁹` for `1 ≤ j ≤ 12`, `0` otherwise. -/
def pcoef (c : Cell) (j : ℕ) : ℚ :=
  if j = 0 then 1 else if h : j ≤ 12 then (c.coef ⟨j - 1, by omega⟩ : ℚ) / 10 ^ 9 else 0

/-- The power coefficients `b_k = c_k - c_{k-2}` of `B̂(m) = Σ_{k=0}^{14} b_k m^k`. -/
def bcoef (c : Cell) (k : ℕ) : ℚ :=
  pcoef c k - if 2 ≤ k then pcoef c (k - 2) else 0

/-- `Σ_{k=0}^{n} b_k m^k`. -/
noncomputable def polyEval (b : ℕ → ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), b k * m ^ k

/-- The polynomial `C` of (M) (9.11), l. 2340-2342, for `B̂ = Σ_{k ≤ n} b_k m^k`:
`C = Σ_k b_k Σ_{1 ≤ j ≤ k, j odd} binom(k, j) m^{k-j} x^{j-1}`
(`= (B̂(m+x) - B̂(m-x))/(2x)` for `x ≠ 0`; used also at `x = 0`). -/
noncomputable def ddC (b : ℕ → ℝ) (n : ℕ) (m x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), b k * ∑ j ∈ range (k + 1),
    if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0

/-- The polynomial `A` of (M) (9.11): `A = -Σ_k b_k Σ_{2 ≤ j ≤ k, j even} binom(k, j) m^{k-j}
x^{j-2}`
(`= (2B̂(m) - B̂(m+x) - B̂(m-x))/(2x²)` for `x ≠ 0`; used also at `x = 0`). -/
noncomputable def ddA (b : ℕ → ℝ) (n : ℕ) (m x : ℝ) : ℝ :=
  -∑ k ∈ range (n + 1), b k * ∑ j ∈ range (k + 1),
    if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0

/-- `C` for the profile of the cell `c`. -/
noncomputable def Cc (c : Cell) (m x : ℝ) : ℝ := ddC (fun k => (bcoef c k : ℝ)) 14 m x

/-- `A` for the profile of the cell `c`. -/
noncomputable def Ac (c : Cell) (m x : ℝ) : ℝ := ddA (fun k => (bcoef c k : ℝ)) 14 m x

/-- The cap `b(m) = min{3/8, 9/16 - |m|/2, 1 - |m|}` ((M) (9.8), l. 2290-2292). -/
noncomputable def bcap (m : ℝ) : ℝ := min (min (3 / 8) (9 / 16 - |m| / 2)) (1 - |m|)

/-- The domain `Ω = {(m, x) : -1 ≤ m ≤ 1, 0 ≤ x ≤ b(m)}` ((M) l. 2347-2348). -/
def InOmega (m x : ℝ) : Prop := -1 ≤ m ∧ m ≤ 1 ∧ 0 ≤ x ∧ x ≤ bcap m

/-! ## Closure data ((M) (9.14) and Lemma 9.9) -/

/-- The left side of (M) (9.14): `A [B̂(m) + (2α - 1) x C + (Λ - 1) x² A]`. -/
noncomputable def closureLHS (c : Cell) (m x : ℝ) : ℝ :=
  Ac c m x * (Bhat c m + (2 * (c.alpha : ℝ) - 1) * x * Cc c m x + ((c.Lam : ℝ) - 1) * x ^ 2 * Ac c
    m x)

/-- The right side of (M) (9.14): `μ (1 + r)² (1 - ((r - 1)/L_G) C)²`. -/
noncomputable def closureRHS (c : Cell) (r m x : ℝ) : ℝ :=
  (c.mu : ℝ) * (1 + r) ^ 2 * (1 - (r - 1) / (LG : ℝ) * Cc c m x) ^ 2

/-- `V_i = μ(1 + r_i)²(1 - k_i C)² - A[B̂ + (2α - 1)xC + (Λ - 1)x²A]` at `r = r_i` ((M) Lemma 9.9,
l. 2953): `Vend c r m x = closureRHS c r m x - closureLHS c m x`. -/
noncomputable def Vend (c : Cell) (r m x : ℝ) : ℝ := closureRHS c r m x - closureLHS c m x

/-- `J₁ = 1 - k₁ C`, `k₁ = (r₁ - 1)/L_G` ((M) Lemma 9.9, l. 2955). -/
noncomputable def J1 (c : Cell) (m x : ℝ) : ℝ := 1 - ((c.r1 : ℝ) - 1) / (LG : ℝ) * Cc c m x

/-! ## The pair quantities ((M) (9.12), l. 2379-2383) -/

/-- `D = (G(p_δ) + G(p_{1-δ}) - G(p₀) - G(p₁))/2`, `p_t = p₀ + t(p₁ - p₀)`. -/
noncomputable def pairD (δ p0 p1 : ℝ) : ℝ :=
  (G (p0 + δ * (p1 - p0)) + G (p0 + (1 - δ) * (p1 - p0)) - G p0 - G p1) / 2

/-- `S = αG(p₁) + (1 - α)G(p₀)`. -/
noncomputable def pairS (α p0 p1 : ℝ) : ℝ := α * G p1 + (1 - α) * G p0

/-- `w = z - (G(p₁) - G(p₀))/g₀`, `z = p₁ - p₀`. -/
noncomputable def pairW (p0 p1 : ℝ) : ℝ := (p1 - p0) - (G p1 - G p0) / (g0 : ℝ)

/-! ## Active coordinates and sections ((M) Sec. 9.3) -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate `i` is active for `f` (`f` depends on `x_i`) ((M) l. 2286). -/
def IsActive (f : (ι → Bool) → ℝ) (i : ι) : Prop :=
  ∃ x, f (Function.update x i true) ≠ f (Function.update x i false)

open Classical in
/-- The set of active coordinates of `f`. -/
noncomputable def activeSet (f : (ι → Bool) → ℝ) : Finset ι :=
  Finset.univ.filter (IsActive f)

/-- `f` is constant. -/
def IsConst (f : (ι → Bool) → ℝ) : Prop := ∀ x y, f x = f y

/-- The section `f₊ = f|_{x_i = 1}` (as a function on the whole cube, independent of `x_i`). -/
def secPlus (i : ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ := fun x => f (Function.update x i true)

/-- The section `f₋ = f|_{x_i = -1}` (as a function on the whole cube, independent of `x_i`). -/
def secMinus (i : ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ := fun x => f (Function.update x i false)

end Cube

/-! ## The base functions of (M) Lemma 9.11 (l. 3058-3059) -/

/-- Binary code of a point of `{-1,1}³` (`-1 ↦ 0`, `1 ↦ 1`, coordinate `k` is bit `k`), as in
`induction.py`. -/
def code3 (x : Fin 3 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0)

/-- The positive sets of the seven base functions (`induction.py`, l. 354-356): `{7}`, `{7,6}`,
`{7,6,5}`, their
duals `{1,…,7}`, `{2,…,7}`, `{3,…,7}`, and majority `{3,5,6,7}`. -/
def baseSets : Fin 7 → Finset ℕ :=
  ![{7}, {7, 6}, {7, 6, 5}, {1, 2, 3, 4, 5, 6, 7}, {2, 3, 4, 5, 6, 7}, {3, 4, 5, 6, 7}, {3, 5, 6,
    7}]

/-- The Boolean function on `{-1,1}³` with positive set `S` (in binary coding). -/
def baseFun (S : Finset ℕ) : (Fin 3 → Bool) → ℝ := fun x => if code3 x ∈ S then 1 else -1

end QStab.Sec9
