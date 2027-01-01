/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Trig.SphereKit
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks8

/-!
# Kit

Kepler.Nli.DihT2.Kit — the **universal T2 dihedral certificate kit** (lane
`nli-dih-t2-w1`, Phase 1).

`dihY y1 … y6 = dihXf (y1²) … (y6²)` and `dihXf x1 … x6 =
π/2 + atn2 (√(4·x1·Δ)) (−Δ4)` with `Δ = deltaX`, `Δ4 = deltaX4`
(`Kepler.Text.SphereKit`).  For every threshold `0 < c < π/2` the criterion

    c < dihXf x1 … x6   ←   0 < Δ  ∧  4·x1·Δ − T0²·Δ4² > 0        (tan c < T0)

holds (all three `atn2` branches), so the T2 obligation reduces to a
*polynomial* positivity statement.  The certificate function used here is the
**clipped** one

    dihP T2 x1 … x6  :=  4·x1·Δ − T2·(max Δ4 0)²

which (i) agrees with the unclipped `dihPd` wherever `Δ4 ≥ 0` — the only
region where the criterion is needed, because `Δ4 < 0 ⇒ dih > π/2 > c` — and
(ii) stays **concave in each of `x2, x3, x5, x6, x4`** (`t ↦ (max t 0)²` is
convex and nondecreasing, composed with a multi-affine `Δ4`), so a vertex
table closes it.  Clipping matters: on the RQWUDDU corner box the single
vertex with `Δ4 < 0` and `4x1Δ − T0²Δ4² < 0` (the obtuse corner, `dih = 2.47`)
is exactly the one the clip repairs, which removes the 6-cell split the
`6d-rqwuddu-w1` plan had costed.

Everything here is parameterised by `T2 = T0² ≥ 0`; a bank supplies only
`tan c < T0`, the box and the 32-entry vertex table.
-/

@[expose] public section

namespace Kepler.Nli.DihT2
open Kepler.Text

/-! ## The certificate function (plain and clipped) -/

/-- Unclipped T2 certificate: `4·x1·Δ − T2·Δ4²`.  `T2 = T0²` with
`tan c < T0`. -/
noncomputable def dihPd (T2 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  4 * x1 * deltaX x1 x2 x3 x4 x5 x6 - T2 * (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2

/-- Clipped T2 certificate: `4·x1·Δ − T2·(max Δ4 0)²`.  Agrees with `dihPd`
when `Δ4 ≥ 0` and is `4·x1·Δ` on the obtuse side. -/
noncomputable def dihP (T2 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  4 * x1 * deltaX x1 x2 x3 x4 x5 x6 - T2 * (max (deltaX4 x1 x2 x3 x4 x5 x6) 0) ^ 2

theorem dihP_ge_dihPd (T2 x1 x2 x3 x4 x5 x6 : ℝ) (hT2 : 0 ≤ T2) :
    dihPd T2 x1 x2 x3 x4 x5 x6 ≤ dihP T2 x1 x2 x3 x4 x5 x6 := by
  have hle : max (deltaX4 x1 x2 x3 x4 x5 x6) 0 ≤ |deltaX4 x1 x2 x3 x4 x5 x6| :=
    max_le (le_abs_self _) (abs_nonneg _)
  have h0 : (0:ℝ) ≤ max (deltaX4 x1 x2 x3 x4 x5 x6) 0 := le_max_right _ _
  have hsq : (max (deltaX4 x1 x2 x3 x4 x5 x6) 0) ^ 2
      ≤ (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 :=
    calc (max (deltaX4 x1 x2 x3 x4 x5 x6) 0) ^ 2
        ≤ |deltaX4 x1 x2 x3 x4 x5 x6| ^ 2 := pow_le_pow_left₀ h0 hle 2
      _ = (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 := by rw [sq_abs]
  unfold dihPd dihP
  nlinarith [hsq, hT2, mul_nonneg hT2 (sub_nonneg.mpr hsq)]

/-! ## Concavity in `x2, x3, x5, x6, x4` -/

private theorem dihP_concave_aux {T2 fa fb ft d4a d4b d4t defect a b t : ℝ}
    (hT2 : 0 ≤ T2) (hlt : a < b) (hat : a ≤ t) (htb : t ≤ b)
    (hlin : d4t = ((b - t) / (b - a)) * d4a + (1 - (b - t) / (b - a)) * d4b)
    (hkey : ft - (((b - t) / (b - a)) * fa + (1 - (b - t) / (b - a)) * fb) =
      defect + T2 * (((b - t) / (b - a)) * (max d4a 0) ^ 2 +
        (1 - (b - t) / (b - a)) * (max d4b 0) ^ 2 - (max d4t 0) ^ 2))
    (hdef : 0 ≤ defect) :
    min fa fb ≤ ft := by
  set lam := (b - t) / (b - a)
  have hba : (0 : ℝ) < b - a := by linarith
  have h0 : 0 ≤ lam := by positivity
  have h1 : lam ≤ 1 := (div_le_one hba).mpr (by linarith)
  set ya := max d4a 0
  set yb := max d4b 0
  set yt := max d4t 0
  have hytle : yt ≤ lam * ya + (1 - lam) * yb := by
    refine max_le ?_ (by positivity)
    rw [hlin]
    nlinarith [le_max_left d4a 0, le_max_left d4b 0]
  have hsq : yt * yt ≤ (lam * ya + (1 - lam) * yb) * (lam * ya + (1 - lam) * yb) :=
    mul_self_le_mul_self (le_max_right _ _) hytle
  have hvar : (lam * ya + (1 - lam) * yb) * (lam * ya + (1 - lam) * yb)
      ≤ lam * (ya * ya) + (1 - lam) * (yb * yb) := by
    nlinarith [sq_nonneg (ya - yb), h0, h1, mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - lam)]
  have hc : 0 ≤ lam * ya ^ 2 + (1 - lam) * yb ^ 2 - yt ^ 2 := by nlinarith [hsq, hvar]
  have hmin : min fa fb ≤ lam * fa + (1 - lam) * fb := by
    nlinarith [min_le_left fa fb, min_le_right fa fb]
  nlinarith [hkey, hc, hdef, hT2, mul_nonneg hT2 hc]

/-- `dihP` is concave in `x2` on any box with `x1, x5 ≥ 0`.  The convexity
defect is `4·x1·x5·(t−a)(b−t) + T2·[variance of (max Δ4 0)²]`, both terms
`≥ 0`. -/
theorem dihP_concave_2 (T2 x1 x3 x4 x5 x6 : ℝ) (hT2 : 0 ≤ T2)
    (hx1 : 0 ≤ x1) (hx5 : 0 ≤ x5)
    (a b t : ℝ) (hab : a ≤ b) (hlt : a < b) (hat : a ≤ t) (htb : t ≤ b) :
    min (dihP T2 x1 a x3 x4 x5 x6) (dihP T2 x1 b x3 x4 x5 x6)
      ≤ dihP T2 x1 t x3 x4 x5 x6 := by
  let _ := hab
  have hba : (b - a : ℝ) ≠ 0 := by linarith
  exact dihP_concave_aux (d4a := deltaX4 x1 a x3 x4 x5 x6) (d4b := deltaX4 x1 b x3 x4 x5 x6)
    (d4t := deltaX4 x1 t x3 x4 x5 x6) (defect := 4 * x1 * x5 * (t - a) * (b - t))
    hT2 hlt hat htb
    (by unfold deltaX4; field_simp [hba]; ring)
    (by unfold dihP deltaX; field_simp [hba]; ring)
    (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hat)) (sub_nonneg.mpr htb))

theorem dihP_concave_3 (T2 x1 x2 x4 x5 x6 : ℝ) (hT2 : 0 ≤ T2)
    (hx1 : 0 ≤ x1) (hx6 : 0 ≤ x6)
    (a b t : ℝ) (hab : a ≤ b) (hlt : a < b) (hat : a ≤ t) (htb : t ≤ b) :
    min (dihP T2 x1 x2 a x4 x5 x6) (dihP T2 x1 x2 b x4 x5 x6)
      ≤ dihP T2 x1 x2 t x4 x5 x6 := by
  let _ := hab
  have hba : (b - a : ℝ) ≠ 0 := by linarith
  exact dihP_concave_aux (d4a := deltaX4 x1 x2 a x4 x5 x6) (d4b := deltaX4 x1 x2 b x4 x5 x6)
    (d4t := deltaX4 x1 x2 t x4 x5 x6) (defect := 4 * x1 * x6 * (t - a) * (b - t))
    hT2 hlt hat htb
    (by unfold deltaX4; field_simp [hba]; ring)
    (by unfold dihP deltaX; field_simp [hba]; ring)
    (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hat)) (sub_nonneg.mpr htb))

/-- `dihP` is concave in `x4` (no side conditions: the defect is
`4·x1²·(t−a)(b−t)` plus the convexity term). -/
theorem dihP_concave_4 (T2 x1 x2 x3 x5 x6 : ℝ) (hT2 : 0 ≤ T2)
    (a b t : ℝ) (hab : a ≤ b) (hlt : a < b) (hat : a ≤ t) (htb : t ≤ b) :
    min (dihP T2 x1 x2 x3 a x5 x6) (dihP T2 x1 x2 x3 b x5 x6)
      ≤ dihP T2 x1 x2 x3 t x5 x6 := by
  let _ := hab
  have hba : (b - a : ℝ) ≠ 0 := by linarith
  exact dihP_concave_aux (d4a := deltaX4 x1 x2 x3 a x5 x6) (d4b := deltaX4 x1 x2 x3 b x5 x6)
    (d4t := deltaX4 x1 x2 x3 t x5 x6) (defect := 4 * x1 ^ 2 * (t - a) * (b - t))
    hT2 hlt hat htb
    (by unfold deltaX4; field_simp [hba]; ring)
    (by unfold dihP deltaX; field_simp [hba]; ring)
    (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hat)) (sub_nonneg.mpr htb))

/-- `dihP` is concave in `x5` on any box with `x1, x2 ≥ 0`. -/
theorem dihP_concave_5 (T2 x1 x2 x3 x4 x6 : ℝ) (hT2 : 0 ≤ T2)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (a b t : ℝ) (hab : a ≤ b) (hlt : a < b) (hat : a ≤ t) (htb : t ≤ b) :
    min (dihP T2 x1 x2 x3 x4 a x6) (dihP T2 x1 x2 x3 x4 b x6)
      ≤ dihP T2 x1 x2 x3 x4 t x6 := by
  let _ := hab
  have hba : (b - a : ℝ) ≠ 0 := by linarith
  exact dihP_concave_aux (d4a := deltaX4 x1 x2 x3 x4 a x6) (d4b := deltaX4 x1 x2 x3 x4 b x6)
    (d4t := deltaX4 x1 x2 x3 x4 t x6) (defect := 4 * x1 * x2 * (t - a) * (b - t))
    hT2 hlt hat htb
    (by unfold deltaX4; field_simp [hba]; ring)
    (by unfold dihP deltaX; field_simp [hba]; ring)
    (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hat)) (sub_nonneg.mpr htb))

/-- `dihP` is concave in `x6` on any box with `x1, x3 ≥ 0`. -/
theorem dihP_concave_6 (T2 x1 x2 x3 x4 x5 : ℝ) (hT2 : 0 ≤ T2)
    (hx1 : 0 ≤ x1) (hx3 : 0 ≤ x3)
    (a b t : ℝ) (hab : a ≤ b) (hlt : a < b) (hat : a ≤ t) (htb : t ≤ b) :
    min (dihP T2 x1 x2 x3 x4 x5 a) (dihP T2 x1 x2 x3 x4 x5 b)
      ≤ dihP T2 x1 x2 x3 x4 x5 t := by
  let _ := hab
  have hba : (b - a : ℝ) ≠ 0 := by linarith
  exact dihP_concave_aux (d4a := deltaX4 x1 x2 x3 x4 x5 a) (d4b := deltaX4 x1 x2 x3 x4 x5 b)
    (d4t := deltaX4 x1 x2 x3 x4 x5 t) (defect := 4 * x1 * x3 * (t - a) * (b - t))
    hT2 hlt hat htb
    (by unfold deltaX4; field_simp [hba]; ring)
    (by unfold dihP deltaX; field_simp [hba]; ring)
    (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hat)) (sub_nonneg.mpr htb))

/-! ## The mid case `0 ≤ Δ4 ≤ X`: `dih = π/2 − arctan(Δ4/X)` -/

/-- In the middle branch (`0 ≤ Δ4 ≤ X = √(4·x1·Δ)`) the `atn2` `if`-chain
collapses to `π/2 − arctan (Δ4/X)` (the boundary `Δ4 = X` included, where both
sides equal `π/4`).  This is the `c > π/4` replacement for the landed
`dihXf_ge_pi_div_four`. -/
theorem dihXf_eq_of_nonneg_le {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (h4l : 0 ≤ deltaX4 x1 x2 x3 x4 x5 x6)
    (hle : deltaX4 x1 x2 x3 x4 x5 x6 ≤ Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) :
    dihXf x1 x2 x3 x4 x5 x6
      = Real.pi / 2 - Real.arctan (deltaX4 x1 x2 x3 x4 x5 x6 /
          Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
  have hX : (0:ℝ) < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr (by positivity)
  have hneg : -(deltaX4 x1 x2 x3 x4 x5 x6) ≤ 0 := by linarith
  unfold dihXf
  rw [atn2]
  by_cases hc : |(-(deltaX4 x1 x2 x3 x4 x5 x6))| < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
  · simp only [hc, ↓reduceIte]
    rw [show (-(deltaX4 x1 x2 x3 x4 x5 x6)) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        = -(deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) by
      ring]
    rw [Real.arctan_neg]
    ring
  · push Not at hc
    have hA : |(-(deltaX4 x1 x2 x3 x4 x5 x6))| = deltaX4 x1 x2 x3 x4 x5 x6 := by
      rw [abs_neg, abs_of_nonneg h4l]
    rw [hA] at hc
    have hAX : deltaX4 x1 x2 x3 x4 x5 x6
        = Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := le_antisymm hle hc
    rw [ite_eq_right (fun h => by rw [abs_neg, abs_of_nonneg h4l] at h; linarith)]
    rw [ite_eq_right (fun h => by linarith)]
    rw [ite_eq_left (by linarith)]
    have hratio : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) /
        (-(deltaX4 x1 x2 x3 x4 x5 x6)) = -1 := by
      rw [hAX]; field_simp
    rw [hratio, Real.arctan_neg, Real.arctan_one]
    have hratio2 : deltaX4 x1 x2 x3 x4 x5 x6 /
        Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) = 1 := by
      rw [hAX]; field_simp
    rw [hratio2, Real.arctan_one]
    ring

/-! ## The T2 branch lemma: `P > 0` ⟹ `c < dih` -/

/-- **Universal T2 terminal.**  For `0 < c < π/2`, `tan c < T0`, `0 < x1`,
`0 < Δ`, and the clipped certificate `dihP T0² > 0`:

  `c < dihXf x1 … x6`.

All three `atn2` branches are covered: `Δ4 < 0 ⇒ dih > π/2`;
`0 ≤ Δ4 ≤ X ⇒ dih = π/2 − arctan(Δ4/X)` and `Δ4/X < 1/tan c` follows from
`X > T0·Δ4`; `X < Δ4 ⇒ dih = arctan(X/Δ4) > c` from `X/Δ4 > T0 > tan c`. -/
theorem dihXf_gt_of_dihP {c T0 : ℝ} {x1 x2 x3 x4 x5 x6 : ℝ}
    (hc0 : 0 < c) (hcp : c < Real.pi / 2) (hT0 : Real.tan c < T0)
    (h1 : 0 < x1) (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (hP : 0 < dihP (T0 ^ 2) x1 x2 x3 x4 x5 x6) :
    c < dihXf x1 x2 x3 x4 x5 x6 := by
  have hX : (0:ℝ) < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr (by positivity)
  have hXsq : (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
      = 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := Real.sq_sqrt (by positivity)
  have htanc : 0 < Real.tan c := Real.tan_pos_of_pos_of_lt_pi_div_two hc0 hcp
  have hT0pos : 0 < T0 := lt_trans htanc hT0
  by_cases hneg : deltaX4 x1 x2 x3 x4 x5 x6 < 0
  · exact lt_trans hcp (Kepler.NliBanks8.dihXf_gt_pi_div_two h1 hd hneg)
  · push Not at hneg
    have hmax : max (deltaX4 x1 x2 x3 x4 x5 x6) 0 = deltaX4 x1 x2 x3 x4 x5 x6 :=
      max_eq_left hneg
    have hPg : T0 ^ 2 * (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2
        < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
      have h := hP
      unfold dihP at h
      rw [hmax] at h
      linarith
    have hsq : (T0 * deltaX4 x1 x2 x3 x4 x5 x6) ^ 2
        < (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2 := by
      rw [hXsq, mul_pow]; linarith
    have hcrit : T0 * deltaX4 x1 x2 x3 x4 x5 x6
        < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
      have hnn : 0 ≤ T0 * deltaX4 x1 x2 x3 x4 x5 x6 := mul_nonneg hT0pos.le hneg
      nlinarith [hsq, hnn, hX]
    have htcrit : Real.tan c * deltaX4 x1 x2 x3 x4 x5 x6
        < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
      have hle2 : Real.tan c * deltaX4 x1 x2 x3 x4 x5 x6
          ≤ T0 * deltaX4 x1 x2 x3 x4 x5 x6 := by nlinarith [hT0, hneg]
      linarith
    by_cases hle : deltaX4 x1 x2 x3 x4 x5 x6
        ≤ Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
    · rw [dihXf_eq_of_nonneg_le h1 hd hneg hle]
      have hyinv : deltaX4 x1 x2 x3 x4 x5 x6 /
          Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) < (Real.tan c)⁻¹ := by
        rw [div_lt_iff₀ hX]
        rw [show (Real.tan c)⁻¹ * Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
            = Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) / Real.tan c from by
          rw [div_eq_inv_mul]]
        exact (lt_div_iff₀ htanc).mpr (by linarith [htcrit])
      have hmem1 : Real.arctan (deltaX4 x1 x2 x3 x4 x5 x6 /
          Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
          ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := Real.arctan_mem_Ioo _
      have hmem2 : Real.pi / 2 - c ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith, by linarith⟩
      have hmono := Real.strictMonoOn_tan.lt_iff_lt hmem1 hmem2
      rw [Real.tan_arctan, Real.tan_pi_div_two_sub] at hmono
      linarith [hmono.mp hyinv]
    · push Not at hle
      rw [Kepler.NliBanks8.dihXf_eq_arctan h1 hd hle]
      have hratio : Real.tan c < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) /
          deltaX4 x1 x2 x3 x4 x5 x6 := by
        rw [lt_div_iff₀ (by linarith : (0:ℝ) < deltaX4 x1 x2 x3 x4 x5 x6)]
        linarith [htcrit]
      have hmem : c ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith, hcp⟩
      have hmono := Real.strictMonoOn_tan.lt_iff_lt hmem
        (Real.arctan_mem_Ioo (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) /
          deltaX4 x1 x2 x3 x4 x5 x6))
      rw [Real.tan_arctan] at hmono
      exact hmono.mp hratio

/-! ## `tan 0.76 < 0.953` -/

/-- `tan 0.76 < 0.953`, by the quadruple-angle formula at `0.19`
(clone of the landed `Kepler.NliBanks7.tan0606_lt` shape: `Real.sin_bound` /
`Real.cos_bound` at `0.19`, then `tan (4x) = 4t(1−t²)/(1−6t²+t⁴)`). -/
theorem tan076_lt : Real.tan (0.76:ℝ) < 0.953 := by
  have hx : |(0.19:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by norm_num)]; norm_num
  have hs := Real.sin_bound (x := (0.19:ℝ)) hx
  have hc := Real.cos_bound (x := (0.19:ℝ)) hx
  have hsinle : Real.sin (0.19:ℝ) ≤ (0.19:ℝ) - 0.19^3/6 + 0.19^5/100 := by
    have h := (abs_le.mp hs).2
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.19)] at h
    linarith
  have hcosge : (1:ℝ) - 0.19^2/2 - 0.19^4*(5/96) ≤ Real.cos (0.19:ℝ) := by
    have h := (abs_le.mp hc).1
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.19)] at h
    linarith
  have hcospos : (0:ℝ) < Real.cos (0.19:ℝ) := Real.cos_pos_of_le_one hx
  have hsinpos : (0:ℝ) < Real.sin (0.19:ℝ) :=
    Real.sin_pos_of_pos_of_le_one (by norm_num) (by norm_num)
  have ht0 : (0:ℝ) ≤ Real.tan (0.19:ℝ) := by
    rw [Real.tan_eq_sin_div_cos]
    exact le_of_lt (div_pos hsinpos hcospos)
  have htle : Real.tan (0.19:ℝ) ≤ 0.19236 := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcospos]
    have hSC : (0.19:ℝ) - 0.19^3/6 + 0.19^5/100
        ≤ 0.19236 * (1 - 0.19^2/2 - 0.19^4*(5/96)) := by norm_num
    nlinarith [hsinle, hcosge, hSC]
  have h4 : Real.tan (4*(0.19:ℝ)) =
      4 * Real.tan (0.19:ℝ) * (1 - (Real.tan (0.19:ℝ))^2) /
        (1 - 6*(Real.tan (0.19:ℝ))^2 + (Real.tan (0.19:ℝ))^4) := by
    have h2 := Real.tan_two_mul (x := (0.19:ℝ))
    have h4b := Real.tan_two_mul (x := (2*(0.19:ℝ)))
    rw [show (2:ℝ)*(2*0.19) = 4*0.19 by ring] at h4b
    rw [h2] at h4b
    have htne : (1:ℝ) - (Real.tan (0.19:ℝ))^2 ≠ 0 := by nlinarith [ht0, htle]
    convert h4b using 1
    field_simp
    ring
  have hden : (0:ℝ) < 1 - 6*(Real.tan (0.19:ℝ))^2 + (Real.tan (0.19:ℝ))^4 := by
    nlinarith [ht0, htle]
  have hg : (0:ℝ) < 0.953*(1 - 6*(Real.tan (0.19:ℝ))^2 + (Real.tan (0.19:ℝ))^4)
      - 4*Real.tan (0.19:ℝ)*(1 - (Real.tan (0.19:ℝ))^2) := by
    set t := Real.tan (0.19:ℝ) with ht
    have key : 0.953*(1 - 6*t^2 + t^4) - 4*t*(1 - t^2)
        = (0.953*(1 - 6*0.19236^2 + 0.19236^4) - 4*0.19236*(1 - 0.19236^2))
          + (0.19236 - t)*(4 + 5.718*(t + 0.19236) - 4*(t^2 + t*0.19236 + 0.19236^2)
              - 0.953*(t + 0.19236)*(t^2 + 0.19236^2)) := by ring
    have hA : (0:ℝ) < 0.953*(1 - 6*0.19236^2 + 0.19236^4) - 4*0.19236*(1 - 0.19236^2) := by
      norm_num
    have hB : (0:ℝ) ≤ 4 + 5.718*(t + 0.19236) - 4*(t^2 + t*0.19236 + 0.19236^2)
        - 0.953*(t + 0.19236)*(t^2 + 0.19236^2) := by
      nlinarith [ht0, htle]
    have hC : (0:ℝ) ≤ 0.19236 - t := by linarith
    nlinarith [key, hA, mul_nonneg hC hB]
  have hfin : 4 * Real.tan (0.19:ℝ) * (1 - (Real.tan (0.19:ℝ))^2) /
      (1 - 6*(Real.tan (0.19:ℝ))^2 + (Real.tan (0.19:ℝ))^4) < 0.953 := by
    rw [div_lt_iff₀ hden]
    nlinarith [hg]
  rw [show (0.76:ℝ) = 4*0.19 by norm_num, h4]
  exact hfin

end Kepler.Nli.DihT2
