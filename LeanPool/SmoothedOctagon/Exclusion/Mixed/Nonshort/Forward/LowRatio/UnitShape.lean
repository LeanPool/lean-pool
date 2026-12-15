/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.LowRatio.UnitShape.Coefficients
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.LowRatio.UnitShape.HigherPowers
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.LowRatio.UnitShape.LowerPowers

/-!
# Case M2, forward successor: the low-ratio unit-shape sign

The sign of the low-ratio combined residual at the unit shape `k = 1`, at the effective norm `v̂`
and with `log q ↦ L₊`, used in `nsf_lowRatio_core`.

The cleared residual `48(q + 1)WR · nsfComb 6 0 t x 1 q v̂ L₊ 0` is the polynomial circuit
`𝒫 = 48(q + 1)WR 𝒯 + 4𝒰𝒱 + 𝒦` (`nlr_link`). With `h = 1 - 2t`,
`j = 2t + x - 1`, `y = q - 1`, `𝒫 = ∑ᵢ CTildeᵢ(h, y) jⁱ` (`nlr_collect`), which is positive by
`nlr_sum_pos` (`Nonshort/Forward/LowRatio/UnitShape/Coefficients`).

The exact collection identity `𝒫 = ∑ CTildeᵢ jⁱ` is checked one power of `y`
at a time (`nlr_coef0`, …, `nlr_coef7`: identities in `(h, j)` with at most 86
monomials and degree at most 12), after expanding the circuit factors `𝒯`, `𝒰`, `𝒱` in `y`
(`nlr_T_y`, `nlr_U_y`, `nlr_V_y`: at most 195 monomials); no identity in three variables beyond
these factor expansions is expanded.

## Main API

* `nlrCU`, `nlrCV`, `nlrCK`, `nlrCP`: the circuit; `nlr_link`; `nlr_collect`.
* `nlr_unit_pos`: **the unit-shape residual at `v̂`, `L₊` is positive.**
-/

@[expose] public section

namespace SmoothedOctagon

/-- **The link**: the cleared unit-shape residual at
`v = v̂`, `log q = L₊` is the circuit `𝒫`. -/
theorem nlr_link (t x q : ℝ) (hq : 0 < q) (hx : 0 < x) :
    48 * (q + 1) * nlrWRx x * nsfComb 6 0 t x 1 q
        (nsfVG t x + 3 / 4 * (q + 2 * t + x - 1) * (nsfVG t x - nsrFl t x q)) (nsrLp q) 0 =
      nlrCP t x q := by
  have hW : (1 + x) ≠ 0 := by linarith
  have hR : x ^ (2 : ℕ) + 10 * x + 15 ≠ 0 := by positivity
  have hq1 : q + 1 ≠ 0 := by linarith
  have hCv : nsfCv 6 0 t x 1 q = 4 * (1 + x) * nlrCU t x q := by
    unfold nsfCv nsrNv nsfTPv nlrCU; ring
  have hv : nsfVG t x + 3 / 4 * (q + 2 * t + x - 1) * (nsfVG t x - nsrFl t x q) =
      nlrCV t x q / (48 * (q + 1) * (x ^ (2 : ℕ) + 10 * x + 15) * (1 + x) ^ (2 : ℕ)) := by
    unfold nsfVG nsrFl nlrCV; field_simp; ring
  have h1 : 48 * (q + 1) * nlrWRx x * (nlrCV t x q / (48 * (q + 1) * (x ^ (2 : ℕ) + 10 * x
    + 15) * (1 + x) ^ (2 : ℕ))
      * (4 * (1 + x) * nlrCU t x q)) = 4 * nlrCU t x q * nlrCV t x q := by
    unfold nlrWRx; field_simp
  have h2 : 48 * (q + 1) * nlrWRx x * (nsrLp q * nsfCL 6 t x 1 q) = nlrCK t x q := by
    unfold nlrWRx nsrLp nsfCL nsrNL nlrCK nlrGtx nlrSevx nlrJtx; field_simp; ring
  rw [nsf_comb_dec, hCv, hv]
  unfold nlrCP
  linear_combination h1 + h2

/-- **The collection identity** `Π = ∑ CTildeᵢ jⁱ` (checked one power of `y` at a time). -/
theorem nlr_collect (h j y : ℝ) :
    nlrCP ((1 - h) / 2) (h + j) (1 + y) =
      nlrC0 h y + nlrC1 h y * j + nlrC2 h y * j ^ (2 : ℕ) + nlrC3 h y * j ^ (3 : ℕ)
        + nlrC4 h y * j ^ (4 : ℕ)
        + nlrC5 h y * j ^ (5 : ℕ) + nlrC6 h y * j ^ (6 : ℕ) + nlrC7 h y * j ^ (7 : ℕ)
          + nlrC8 h y * j ^ (8 : ℕ)
        + nlrC9 h y * j ^ (9 : ℕ) + nlrC10 h y * j ^ (10 : ℕ) := by
  unfold nlrCP nlrCK
  rw [nlr_T_y, nlr_U_y, nlr_V_y]
  have e0 := nlr_coef0 h j
  have e1 := nlr_coef1 h j
  have e2 := nlr_coef2 h j
  have e3 := nlr_coef3 h j
  have e4 := nlr_coef4 h j
  have e5 := nlr_coef5 h j
  have e6 := nlr_coef6 h j
  have e7 := nlr_coef7 h j
  unfold nlrC0 nlrC1 nlrC2 nlrC3 nlrC4 nlrC5 nlrC6 nlrC7 nlrC8 nlrC9 nlrC10
  linear_combination e0 + y * e1 + y ^ (2 : ℕ) * e2 + y ^ (3 : ℕ) * e3 + y ^ (4 : ℕ) * e4
    + y ^ (5 : ℕ) * e5 + y ^ (6 : ℕ) * e6 + y ^ (7 : ℕ) * e7

/-- **The unit-shape residual is positive**, through the circuit `𝒫` and `nlr_sum_pos`: for
`1/4 ≤ t ≤ 1/3`, `2t + x ≥ 1`, `1 ≤ q ≤ 2 - 2t`. -/
theorem nlr_unit_pos {t x q : ℝ} (ht0 : 1 / 4 ≤ t) (ht1 : t ≤ 1 / 3) (hj : 1 ≤ 2 * t + x)
    (hq : 1 ≤ q) (hy : q - 1 ≤ 1 - 2 * t) :
    0 < nsfComb 6 0 t x 1 q (nsfVG t x + 3 / 4 * (q + 2 * t + x - 1) * (nsfVG t x - nsrFl t x q))
      (nsrLp q) 0 := by
  have hx : 0 < x := by linarith
  have hq0 : 0 < q := by linarith
  have hP : 0 < nlrCP t x q := by
    have e : nlrCP t x q = nlrCP ((1 - (1 - 2 * t)) / 2) ((1 - 2 * t) + (2 * t + x - 1))
        (1 + (q - 1)) := by congr 1 <;> ring
    rw [e, nlr_collect]
    exact nlr_sum_pos (by linarith) (by linarith) (by linarith) hy (by linarith)
  rw [← nlr_link t x q hq0 hx] at hP
  have hpos : 0 ≤ 48 * (q + 1) * nlrWRx x := by unfold nlrWRx; positivity
  exact pos_of_mul_pos_right hP hpos

end SmoothedOctagon
