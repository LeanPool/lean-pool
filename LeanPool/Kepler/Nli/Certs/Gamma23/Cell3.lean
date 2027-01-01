/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Gamma23.Atn2Kit
public import LeanPool.Kepler.Nli.Kernels.TextBridges.IneqClosureDefs

/-!
# Cell3

Kepler.Nli.Gamma23.Cell3 — the **3-cell reduction** of `gamma3X` to six
dihedral values on a single `Δ` (lane `gamma23-solidangle-w1`).

The point of this module is structural: on the 3-cell branch of `gamma3X`
(`x1 = x2 = x3 = 0`, i.e. the slots fed by `dummy6` are irrelevant) every
`deltaX` occurring in `volX`/`solX`/`dihXf` collapses to the **same** quartic
`D6 U V W`, so the whole `volX − vol3f456` expression is a *finite linear
combination of six* `dihXf` values:

  `gamma3X m 0 0 0 U V W = √(D6)/12 + 6·mm1`
  `  − (4·mm1/π)·(dihA + dihB + dihC) − (2·mm1/π)·(a1 + a2 + a3)`
  `  + (8·mm2/π)·(λ_U·m·dihA + λ_V·dihB + λ_W·dihC)`,

where `dihA/dihB/dihC` are the three "edge" dihedrals
`dihXf U 2 W 2 V 2`, `dihXf V 2 U 2 W 2`, `dihXf W 2 V 2 U 2` and
`a1/a2/a3` the three "spoke" dihedrals `dihXf 2 U V W 2 2`,
`dihXf 2 V W U 2 2`, `dihXf 2 W U V 2 2`, `λ_T = lfun (√T / 2)`.

Provenance of the multiplicity pattern: `solX a b c d e f` is the solid-angle
excess `dih(a,b,c,d,e,f) + dih(b,c,a,e,f,d) + dih(c,a,b,f,d,e) − π`
(`sol_x`, sphere.hl:181-184), and `vol3f456`'s first factor is the sum of the
three *vertex* solid angles of the 3-cell.  Each of the three base-triangle
edges belongs to exactly two of those vertex solid angles and each of the
three apex spokes to exactly one, so the nine `dih` occurrences of the sum
collapse to `2·{A,B,C} + {a1,a2,a3}` (this is the classical
`sol_v = (sum of the three dih at v) − π` identity).

Consequently a lower/upper bound on one `gamma3X` needs exactly six rational
`dihXf` enclosures, and each enclosure is supplied by `Atn2Kit`'s polynomial
criteria on the *shared* `D6`.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Gamma23

open Kepler.Text

/-! ## 1. The shared quartic `D6` and its slot identities -/

/-- The `delta_x` of a 3-cell: three edges `r² = 2` from one vertex, the other
three `U, V, W`.  Equals `2·ups_x − UVW` in triangle form. -/
def D6 (U V W : ℝ) : ℝ :=
  -2 * U ^ 2 - 2 * V ^ 2 - 2 * W ^ 2 - U * V * W
    + 4 * (U * V + U * W + V * W)

/-- `delta_x (2,2,2,U,V,W) = D6` (the `vol3r` argument of the 3-cell). -/
theorem deltaX_222 (U V W : ℝ) : deltaX 2 2 2 U V W = D6 U V W := by
  unfold deltaX D6; ring

/-- The `dihA` slot `(U,2,W,2,V,2)` has `Δ = D6`. -/
theorem deltaX_U2W2V2 (U V W : ℝ) : deltaX U 2 W 2 V 2 = D6 U V W := by
  unfold deltaX D6; ring

/-- The `dihB` slot `(V,2,U,2,W,2)` has `Δ = D6`. -/
theorem deltaX_V2U2W2 (U V W : ℝ) : deltaX V 2 U 2 W 2 = D6 U V W := by
  unfold deltaX D6; ring

/-- The `dihC` slot `(W,2,V,2,U,2)` has `Δ = D6`. -/
theorem deltaX_W2V2U2 (U V W : ℝ) : deltaX W 2 V 2 U 2 = D6 U V W := by
  unfold deltaX D6; ring

/-- The `a1` slot `(2,U,V,W,2,2)` has `Δ = D6`. -/
theorem deltaX_2UVW22 (U V W : ℝ) : deltaX 2 U V W 2 2 = D6 U V W := by
  unfold deltaX D6; ring

/-- The `a2` slot `(2,V,W,U,2,2)` has `Δ = D6`. -/
theorem deltaX_2VWU22 (U V W : ℝ) : deltaX 2 V W U 2 2 = D6 U V W := by
  unfold deltaX D6; ring

/-- The `a3` slot `(2,W,U,V,2,2)` has `Δ = D6`. -/
theorem deltaX_2WUV22 (U V W : ℝ) : deltaX 2 W U V 2 2 = D6 U V W := by
  unfold deltaX D6; ring

/-- The alternate `A` slot `(U,V,2,2,2,W)` has `Δ = D6`. -/
theorem deltaX_UV222W (U V W : ℝ) : deltaX U V 2 2 2 W = D6 U V W := by
  unfold deltaX D6; ring

/-- The alternate `B` slot `(V,W,2,2,2,U)` has `Δ = D6`. -/
theorem deltaX_VW222U (U V W : ℝ) : deltaX V W 2 2 2 U = D6 U V W := by
  unfold deltaX D6; ring

/-- The alternate `C` slot `(W,U,2,2,2,V)` has `Δ = D6`. -/
theorem deltaX_WU222V (U V W : ℝ) : deltaX W U 2 2 2 V = D6 U V W := by
  unfold deltaX D6; ring

/-! ## 2. The six `delta_x4` slots -/

/-- `A = ∂₄delta_x` of the `dihA` slot: `U(V+W−U)`. -/
theorem deltaX4_A (U V W : ℝ) : deltaX4 U 2 W 2 V 2 = U * (V + W - U) := by
  unfold deltaX4; ring

/-- `B = ∂₄delta_x` of the `dihB` slot: `V(W+U−V)`. -/
theorem deltaX4_B (U V W : ℝ) : deltaX4 V 2 U 2 W 2 = V * (W + U - V) := by
  unfold deltaX4; ring

/-- `C = ∂₄delta_x` of the `dihC` slot: `W(U+V−W)`. -/
theorem deltaX4_C (U V W : ℝ) : deltaX4 W 2 V 2 U 2 = W * (U + V - W) := by
  unfold deltaX4; ring

/-- `∂₄delta_x` of the `a1` slot: `−UV + 4U + 4V − 4W`. -/
theorem deltaX4_a1 (U V W : ℝ) :
    deltaX4 2 U V W 2 2 = -U * V + 4 * U + 4 * V - 4 * W := by
  unfold deltaX4; ring

/-- `∂₄delta_x` of the `a2` slot: `−4U − VW + 4V + 4W`. -/
theorem deltaX4_a2 (U V W : ℝ) :
    deltaX4 2 V W U 2 2 = -4 * U - V * W + 4 * V + 4 * W := by
  unfold deltaX4; ring

/-- `∂₄delta_x` of the `a3` slot: `−UW + 4U − 4V + 4W`. -/
theorem deltaX4_a3 (U V W : ℝ) :
    deltaX4 2 W U V 2 2 = -U * W + 4 * U - 4 * V + 4 * W := by
  unfold deltaX4; ring

/-! ## 3. The three `dihXf` slot congruences (alternate `sol_x` renderings) -/

/-- `dihXf (U,V,2,2,2,W) = dihXf (U,2,W,2,V,2)`: same `Δ = D6`, same
`Δ4 = A`. -/
theorem dihXf_UV222W (U V W : ℝ) :
    dihXf U V 2 2 2 W = dihXf U 2 W 2 V 2 := by
  have h1 : deltaX U V 2 2 2 W = deltaX U 2 W 2 V 2 := by
    rw [deltaX_UV222W, deltaX_U2W2V2]
  have h2 : deltaX4 U V 2 2 2 W = deltaX4 U 2 W 2 V 2 := by
    unfold deltaX4; ring
  unfold dihXf
  rw [h1, h2]

/-- `dihXf (V,W,2,2,2,U) = dihXf (V,2,U,2,W,2)`. -/
theorem dihXf_VW222U (U V W : ℝ) :
    dihXf V W 2 2 2 U = dihXf V 2 U 2 W 2 := by
  have h1 : deltaX V W 2 2 2 U = deltaX V 2 U 2 W 2 := by
    rw [deltaX_VW222U, deltaX_V2U2W2]
  have h2 : deltaX4 V W 2 2 2 U = deltaX4 V 2 U 2 W 2 := by
    unfold deltaX4; ring
  unfold dihXf
  rw [h1, h2]

/-- `dihXf (W,U,2,2,2,V) = dihXf (W,2,V,2,U,2)`. -/
theorem dihXf_WU222V (U V W : ℝ) :
    dihXf W U 2 2 2 V = dihXf W 2 V 2 U 2 := by
  have h1 : deltaX W U 2 2 2 V = deltaX W 2 V 2 U 2 := by
    rw [deltaX_WU222V, deltaX_W2V2U2]
  have h2 : deltaX4 W U 2 2 2 V = deltaX4 W 2 V 2 U 2 := by
    unfold deltaX4; ring
  unfold dihXf
  rw [h1, h2]

/-! ## 4. The 3-cell reduction -/

/-- `lfun (√t · 0.5) = lfun (√t / 2)` (the `projY` normal form). -/
theorem lfun_sqrt_half (t : ℝ) : lfun (Real.sqrt t * 0.5) = lfun (Real.sqrt t / 2) := by
  congr 1
  ring

/-- **The 3-cell reduction**: `gamma3X` on the zeroed-slots branch is
`√D6/12 + 6mm1` minus the weighted sum of the three edge dihedrals and the
three spoke dihedrals, plus the `lfun`-weighted edge dihedrals. -/
theorem gamma3X_000_eq (m U V W : ℝ) :
    gamma3X m 0 0 0 U V W
      = Real.sqrt (D6 U V W) / 12 + 6 * mm1
        - (4 * mm1 / Real.pi)
            * (dihXf U 2 W 2 V 2 + dihXf V 2 U 2 W 2 + dihXf W 2 V 2 U 2)
        - (2 * mm1 / Real.pi)
            * (dihXf 2 U V W 2 2 + dihXf 2 V W U 2 2 + dihXf 2 W U V 2 2)
        + (8 * mm2 / Real.pi)
            * (lfun (Real.sqrt U / 2) * m * dihXf U 2 W 2 V 2
              + lfun (Real.sqrt V / 2) * dihXf V 2 U 2 W 2
              + lfun (Real.sqrt W / 2) * dihXf W 2 V 2 U 2) := by
  simp only [gamma3X, vol3f456, volX, scalar6, mk456, rotate4, rotate5, rotate6,
    uni, projX4, projX5, projX6, projY4, projY5, projY6, constant6, compose6,
    two6, solX, lfun_sqrt_half, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  rw [deltaX_222, dihXf_UV222W, dihXf_VW222U, dihXf_WU222V]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **`gamma23_full8_x` decomposition** (pinning `IneqClosureDefs.lean:470-482`,
restated as a named theorem): two 3-cells (keeping `126` resp. `135`) plus the
`0.008`-weighted dihedral correction. -/
theorem gamma23X_eq (m x1 x2 x3 x4 x5 x6 : ℝ) :
    gamma23Full8X m x1 x2 x3 x4 x5 x6
      = gamma3X m 0 0 0 x1 x2 x6 + gamma3X m 0 0 0 x1 x3 x5
        + (dihXf x1 x2 x3 x4 x5 x6
            - (dihXf x1 x2 2 2 2 x6 + dihXf x1 2 x3 2 x5 2)) * 0.008 := rfl

/-! ## 5. The bound assembly -/

/-- **`gamma3X` lower bound from six `dihXf` enclosures.**  All hypotheses are
rational interval data; `hmm1`, `hmm2` are the positivity of the volume
constants (`mm1 > 0`, `mm2 > 0`, `PackingAuto2.lean:430/433`) and `hlu/hlv/hlw`
give lower bounds on the `lfun` weights. -/
theorem gamma3X_000_lb {m U V W dlo hiA loA hiB loB hiC loC
    hia1 loa1 hia2 loa2 hia3 loa3 lU lV lW : ℝ}
    (hm : 0 ≤ m) (hmm1 : 0 ≤ mm1) (hmm2 : 0 ≤ mm2)
    (hpi : 0 < Real.pi)
    (hDlo : 0 ≤ dlo) (hD : dlo ≤ D6 U V W)
    (hAlo : loA ≤ dihXf U 2 W 2 V 2) (hAhi : dihXf U 2 W 2 V 2 ≤ hiA)
    (hBlo : loB ≤ dihXf V 2 U 2 W 2) (hBhi : dihXf V 2 U 2 W 2 ≤ hiB)
    (hClo : loC ≤ dihXf W 2 V 2 U 2) (hChi : dihXf W 2 V 2 U 2 ≤ hiC)
    (ha1lo : loa1 ≤ dihXf 2 U V W 2 2) (ha1hi : dihXf 2 U V W 2 2 ≤ hia1)
    (ha2lo : loa2 ≤ dihXf 2 V W U 2 2) (ha2hi : dihXf 2 V W U 2 2 ≤ hia2)
    (ha3lo : loa3 ≤ dihXf 2 W U V 2 2) (ha3hi : dihXf 2 W U V 2 2 ≤ hia3)
    (hlU : lU ≤ lfun (Real.sqrt U / 2)) (hlV : lV ≤ lfun (Real.sqrt V / 2))
    (hlW : lW ≤ lfun (Real.sqrt W / 2))
    (hU0 : 0 ≤ lU) (hV0 : 0 ≤ lV) (hW0 : 0 ≤ lW)
    (hAlo0 : 0 ≤ loA) (hBlo0 : 0 ≤ loB) (hClo0 : 0 ≤ loC) :
    Real.sqrt dlo / 12 + 6 * mm1
        - (4 * mm1 / Real.pi) * (hiA + hiB + hiC)
        - (2 * mm1 / Real.pi) * (hia1 + hia2 + hia3)
        + (8 * mm2 / Real.pi) * (m * (lU * loA) + lV * loB + lW * loC)
      ≤ gamma3X m 0 0 0 U V W := by
  let _ := hDlo; let _ := ha1lo; let _ := ha2lo; let _ := ha3lo
  rw [gamma3X_000_eq]
  have hsq : Real.sqrt dlo ≤ Real.sqrt (D6 U V W) := Real.sqrt_le_sqrt hD
  have hc1 : 0 ≤ 4 * mm1 / Real.pi := div_nonneg (by linarith) hpi.le
  have hc2 : 0 ≤ 2 * mm1 / Real.pi := div_nonneg (by linarith) hpi.le
  have hc3 : 0 ≤ 8 * mm2 / Real.pi := div_nonneg (by linarith) hpi.le
  -- the `lfun`-weighted term is bounded below by `c3·(m·λ_U·loA + λ_V·loB + λ_W·loC)`
  have hlam : m * (lU * loA) + lV * loB + lW * loC
      ≤ lfun (Real.sqrt U / 2) * m * dihXf U 2 W 2 V 2
        + lfun (Real.sqrt V / 2) * dihXf V 2 U 2 W 2
        + lfun (Real.sqrt W / 2) * dihXf W 2 V 2 U 2 := by
    have h1 : m * (lU * loA) ≤ lfun (Real.sqrt U / 2) * m * dihXf U 2 W 2 V 2 := by
      have hstep : lU * loA ≤ lfun (Real.sqrt U / 2) * dihXf U 2 W 2 V 2 :=
        mul_le_mul hlU hAlo hAlo0 (le_trans hU0 hlU)
      nlinarith [hm, hstep, hU0, hlU, hAlo0]
    have h2 : lV * loB ≤ lfun (Real.sqrt V / 2) * dihXf V 2 U 2 W 2 :=
      mul_le_mul hlV hBlo hBlo0 (le_trans hV0 hlV)
    have h3 : lW * loC ≤ lfun (Real.sqrt W / 2) * dihXf W 2 V 2 U 2 :=
      mul_le_mul hlW hClo hClo0 (le_trans hW0 hlW)
    nlinarith [h1, h2, h3]
  have h4 : (4 * mm1 / Real.pi) * (dihXf U 2 W 2 V 2 + dihXf V 2 U 2 W 2
      + dihXf W 2 V 2 U 2) ≤ (4 * mm1 / Real.pi) * (hiA + hiB + hiC) := by
    apply mul_le_mul_of_nonneg_left _ hc1
    linarith
  have h5 : (2 * mm1 / Real.pi) * (dihXf 2 U V W 2 2 + dihXf 2 V W U 2 2
      + dihXf 2 W U V 2 2) ≤ (2 * mm1 / Real.pi) * (hia1 + hia2 + hia3) := by
    apply mul_le_mul_of_nonneg_left _ hc2
    linarith
  have h6 := mul_le_mul_of_nonneg_left hlam hc3
  nlinarith [hsq, h4, h5, h6]

/-- **`gamma23_full8_x` lower bound** from the two 3-cell lower bounds plus
the dih-window datum: on the window `1.946 ≤ dih`, the `0.008`-correction is at
least `0.008·(1.946 − hi126 − hi135)`. -/
theorem gamma23X_lb {m x1 x2 x3 x4 x5 x6 L1 L2 hi126 hi135 : ℝ}
    (h1 : L1 ≤ gamma3X m 0 0 0 x1 x2 x6)
    (h2 : L2 ≤ gamma3X m 0 0 0 x1 x3 x5)
    (hdih : 1.946 ≤ dihXf x1 x2 x3 x4 x5 x6)
    (h126 : dihXf x1 x2 2 2 2 x6 ≤ hi126)
    (h135 : dihXf x1 2 x3 2 x5 2 ≤ hi135) :
    L1 + L2 + 0.008 * (1.946 - hi126 - hi135)
      ≤ gamma23Full8X m x1 x2 x3 x4 x5 x6 := by
  rw [gamma23X_eq]
  nlinarith [hdih, h126, h135]

/-! ## 6. Axiom audit -/

end Kepler.Nli.Gamma23
