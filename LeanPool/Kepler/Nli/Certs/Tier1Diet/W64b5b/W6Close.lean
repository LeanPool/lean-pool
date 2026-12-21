/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.W6Flat56Sound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W6Wt1
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W6Wt0
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W6Qitnpea
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Bridge
public import LeanPool.Kepler.Nli.Engines.OxCompact.ShapeBank
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks17

/-!
# W6Close

Kepler.Nli.Tier1Diet.W64b5b.W6Close — Wave W6 Drop-In Replacements (1.25 GiB / 434k LOC / 582 files
→ ~1.8 MiB!).

Exports exact-type drop-in replacements (True Standard Three, zero `sorryAx`, zero `native_decide`):
1. `nliCell3QZECFICwt1 : bank_QZECFICwt1` (replaces 239f / 224,705 LOC / 792.37 MiB `W1DC`)
2. `nliCell3QZECFICwt0 : bank_QZECFICwt0` (replaces 53f / 122,900 LOC / 262.79 MiB `Wt0W`)
3. `nliRestQITNPEA1_1_2 : bank_QITNPEA1_1_2` (replaces 283f / 83,482 LOC / 182.26 MiB
`QitnpeaRad2+TermFleet`)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def oxGenFCfg)
open Kepler.NliBanks5 (HW_1 HW_2 HW_3 HW_4 HW_5 HW_6 dX_box_ge_wide)
open Kepler.NliBanks3 (sq_ge_4 sq_ge_hminus sq_le_hplus sq_ge_hplus sq_le_8 le_sqrt8)
open Kepler.NliBanks17 (nb17_two_hminus_bounds)


/-! ## 1. Exact Algebraic Bridge for `wt1` & `wt0` (`gamma3fXDivSqrtdelta` ↔
`mkWtDivSqrtDeltaNodes`) -/

private noncomputable def wtDelta (x4 x5 x6 : ℝ) : ℝ :=
  4 * (x4 * x5 + x4 * x6 + x5 * x6) - 2 * (x4 * x4 + x5 * x5 + x6 * x6) - x4 * x5 * x6

private noncomputable def wtSolTerm (ya yb xa xb xc d : ℝ) : ℝ :=
  let A := ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) + (Real.sqrt 2 * (1 / 2)) * (xa + xb - xc)
  matan (d * ((1 / 4) * (A⁻¹ * A⁻¹))) * A⁻¹

private noncomputable def wtDihTerm (ya xa xb xc d : ℝ) : ℝ :=
  let f := ya * (xb + xc - xa)
  (2 * f⁻¹) * matan ((4 * d) * (f⁻¹ * f⁻¹))

private theorem wtDelta_eq_deltaX (x4 x5 x6 : ℝ) :
    wtDelta x4 x5 x6 = deltaX 2 2 2 x4 x5 x6 := by
  unfold wtDelta deltaX; ring

private theorem deltaX_222_rot4 (x4 x5 x6 : ℝ) : deltaX x4 2 x6 2 x5 2 = wtDelta x4 x5 x6 := by
  unfold wtDelta deltaX; ring
private theorem deltaX_222_rot5 (x4 x5 x6 : ℝ) : deltaX x5 2 x4 2 x6 2 = wtDelta x4 x5 x6 := by
  unfold wtDelta deltaX; ring
private theorem deltaX_222_rot6 (x4 x5 x6 : ℝ) : deltaX x6 2 x5 2 x4 2 = wtDelta x4 x5 x6 := by
  unfold wtDelta deltaX; ring

private theorem solEuler_222_eq {ya yb yc : ℝ} (hya : 0 < ya) (hyb : 0 < yb) :
    solEulerXDivSqrtdelta (ya * ya) 2 (yb * yb) 2 (yc * yc) 2 =
      wtSolTerm ya yb (ya * ya) (yb * yb) (yc * yc) (wtDelta (ya * ya) (yb * yb) (yc * yc)) := by
  unfold solEulerXDivSqrtdelta wtSolTerm
  have hs_a : Real.sqrt (ya * ya) = ya := by rw [← sq]; exact Real.sqrt_sq hya.le
  have hs_b : Real.sqrt (yb * yb) = yb := by rw [← sq]; exact Real.sqrt_sq hyb.le
  have hs_prod : Real.sqrt (ya * ya * 2 * (yb * yb)) = ya * yb * Real.sqrt 2 := by
    rw [show ya * ya * 2 * (yb * yb) = (ya * yb) ^ 2 * 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hA : Real.sqrt (ya * ya * 2 * (yb * yb)) +
      Real.sqrt (ya * ya) * (2 + yb * yb - 2) / 2 +
      Real.sqrt 2 * (ya * ya + yb * yb - yc * yc) / 2 +
      Real.sqrt (yb * yb) * (ya * ya + 2 - 2) / 2 =
      ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (ya * ya + yb * yb - yc * yc) := by
    rw [hs_prod, hs_a, hs_b]; ring
  have hd : deltaX (ya * ya) 2 (yb * yb) 2 (yc * yc) 2 = wtDelta (ya * ya) (yb * yb) (yc * yc) := by
    unfold wtDelta deltaX; ring
  rw [hA, hd]
  set A := ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) + Real.sqrt 2 * (1 / 2) * (ya * ya + yb *
    yb - yc * yc)
  rw [div_eq_mul_inv, div_eq_mul_inv, show (4 * A ^ 2)⁻¹ = (1 / 4) * (A⁻¹ * A⁻¹) by
    rw [mul_inv, sq, mul_inv]
    ring]

private theorem dihPos_222_eq {ya yb yc : ℝ} (hya : 0 < ya) :
    dihXDivSqrtdeltaPosbranch (ya * ya) 2 (yc * yc) 2 (yb * yb) 2 =
      wtDihTerm ya (ya * ya) (yb * yb) (yc * yc) (wtDelta (ya * ya) (yb * yb) (yc * yc)) := by
  unfold dihXDivSqrtdeltaPosbranch wtDihTerm
  have hd4 : deltaX4 (ya * ya) 2 (yc * yc) 2 (yb * yb) 2 = (ya * ya) * (yb * yb + yc * yc - ya * ya)
    := by
    unfold deltaX4; ring
  have hd : deltaX (ya * ya) 2 (yc * yc) 2 (yb * yb) 2 = wtDelta (ya * ya) (yb * yb) (yc * yc) := by
    unfold wtDelta deltaX; ring
  have hs : Real.sqrt (4 * (ya * ya)) = 2 * ya := by
    rw [show 4 * (ya * ya) = (2 * ya) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hd4, hd, hs]
  have hya0 : ya ≠ 0 := ne_of_gt hya
  have h1 : 2 * ya / (ya * ya * (yb * yb + yc * yc - ya * ya)) = 2 * (ya * (yb * yb + yc * yc - ya *
    ya))⁻¹ := by
    by_cases h0 : yb * yb + yc * yc - ya * ya = 0
    · simp [h0]
    · field_simp [hya0, h0]
  have h2 : 4 * (ya * ya) * wtDelta (ya * ya) (yb * yb) (yc * yc) /
      (ya * ya * (yb * yb + yc * yc - ya * ya)) ^ 2 =
      4 * wtDelta (ya * ya) (yb * yb) (yc * yc) *
        ((ya * (yb * yb + yc * yc - ya * ya))⁻¹ * (ya * (yb * yb + yc * yc - ya * ya))⁻¹) := by
    by_cases h0 : yb * yb + yc * yc - ya * ya = 0
    · simp [h0]
    · field_simp [hya0, h0]
  dsimp only
  rw [h1, h2]

private theorem gchi1_mul_lfun (y : ℝ) :
    (8 * mm2 / Real.pi) * lfun (y / 2) = Kepler.Nli.Engines.OxCompact.gchi1R * ((63 / 25 : ℝ) - y)
      := by
  unfold lfun h0 Kepler.Nli.Engines.OxCompact.gchi1R
  ring

private noncomputable def wtTargetFun (m4 sub008 : Bool) (y : Fin 6 → ℝ) : ℝ :=
  yOfX (gamma3fXDivSqrtdelta (if m4 then 1 else 0) 1 1)
    (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (y 3) (y 4) (y 5) -
  (if sub008 then
    (0.008 : ℝ) * yOfX dih4XDivSqrtdeltaPosbranch
      (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (y 3) (y 4) (y 5)
   else 0)

private theorem wtTargetFun_closed {m4 sub008 : Bool} {y : Fin 6 → ℝ}
    (hy4 : 0 < y 3) (hy5 : 0 < y 4) (hy6 : 0 < y 5) :
    let x4 := y 3 * y 3; let x5 := y 4 * y 4; let x6 := y 5 * y 5
    let d := wtDelta x4 x5 x6
    let s1 := wtSolTerm (y 4) (y 3) x5 x4 x6 d
    let s2 := wtSolTerm (y 5) (y 4) x6 x5 x4 d
    let s3 := wtSolTerm (y 3) (y 5) x4 x6 x5 d
    let d4 := wtDihTerm (y 3) x4 x5 x6 d
    let d5 := wtDihTerm (y 4) x5 x6 x4 d
    let d6 := wtDihTerm (y 5) x6 x4 x5 d
    wtTargetFun m4 sub008 y =
      (1 / 12 : ℝ) - ((4 * mm1 / Real.pi) * (1 / 2)) * (s1 + s2 + s3) +
        Kepler.Nli.Engines.OxCompact.gchi1R *
          (((63 / 25 : ℝ) - y 4) * d5 + ((63 / 25 : ℝ) - y 5) * d6 +
            if m4 then ((63 / 25 : ℝ) - y 3) * d4 else 0) -
        (if sub008 then (1 / 125 : ℝ) * d4 else 0) := by
  intro x4 x5 x6 d s1 s2 s3 d4 d5 d6
  unfold wtTargetFun yOfX gamma3fXDivSqrtdelta dih4XDivSqrtdeltaPosbranch
    constant6 scalar6 mk456 compose6 two6 projY4 projY5 projY6 projX4 projX5 projX6 uni
    rotate4 rotate5 rotate6
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsy4 : Real.sqrt (y 3 * y 3) = y 3 := by rw [← sq]; exact Real.sqrt_sq hy4.le
  have hsy5 : Real.sqrt (y 4 * y 4) = y 4 := by rw [← sq]; exact Real.sqrt_sq hy5.le
  have hsy6 : Real.sqrt (y 5 * y 5) = y 5 := by rw [← sq]; exact Real.sqrt_sq hy6.le
  rw [hs2, hsy4, hsy5, hsy6]
  simp only [constant6]
  have hsol1 : solEulerXDivSqrtdelta (y 4 * y 4) 2 (y 3 * y 3) 2 (y 5 * y 5) 2 = s1 := by
    have h := solEuler_222_eq (yc := y 5) hy5 hy4
    have hd : wtDelta (y 4 * y 4) (y 3 * y 3) (y 5 * y 5) = d := by
      simp only [d, x4, x5, x6, wtDelta]; ring
    simpa [s1, x4, x5, x6, hd] using h
  have hsol2 : solEulerXDivSqrtdelta (y 5 * y 5) 2 (y 4 * y 4) 2 (y 3 * y 3) 2 = s2 := by
    have h := solEuler_222_eq (yc := y 3) hy6 hy5
    have hd : wtDelta (y 5 * y 5) (y 4 * y 4) (y 3 * y 3) = d := by
      simp only [d, x4, x5, x6, wtDelta]; ring
    simpa [s2, x4, x5, x6, hd] using h
  have hsol3 : solEulerXDivSqrtdelta (y 3 * y 3) 2 (y 5 * y 5) 2 (y 4 * y 4) 2 = s3 := by
    have h := solEuler_222_eq (yc := y 4) hy4 hy6
    have hd : wtDelta (y 3 * y 3) (y 5 * y 5) (y 4 * y 4) = d := by
      simp only [d, x4, x5, x6, wtDelta]; ring
    simpa [s3, x4, x5, x6, hd] using h
  have hdih4 : dihXDivSqrtdeltaPosbranch (y 3 * y 3) 2 (y 5 * y 5) 2 (y 4 * y 4) 2 = d4 := by
    have h := dihPos_222_eq (yb := y 4) (yc := y 5) hy4
    simpa [d4, d, x4, x5, x6] using h
  have hdih5 : dihXDivSqrtdeltaPosbranch (y 4 * y 4) 2 (y 3 * y 3) 2 (y 5 * y 5) 2 = d5 := by
    have h := dihPos_222_eq (yb := y 5) (yc := y 3) hy5
    have hd : wtDelta (y 4 * y 4) (y 5 * y 5) (y 3 * y 3) = d := by
      simp only [d, x4, x5, x6, wtDelta]; ring
    simpa [d5, x4, x5, x6, hd] using h
  have hdih6 : dihXDivSqrtdeltaPosbranch (y 5 * y 5) 2 (y 4 * y 4) 2 (y 3 * y 3) 2 = d6 := by
    have h := dihPos_222_eq (yb := y 3) (yc := y 4) hy6
    have hd : wtDelta (y 5 * y 5) (y 3 * y 3) (y 4 * y 4) = d := by
      simp only [d, x4, x5, x6, wtDelta]; ring
    simpa [d6, x4, x5, x6, hd] using h
  rw [hsol1, hsol2, hsol3, hdih4, hdih5, hdih6]
  have hl4 : lfun (y 3 * 0.5) * (8 * mm2 / Real.pi) = Kepler.Nli.Engines.OxCompact.gchi1R * ((63 /
    25 : ℝ) - y 3) := by
    rw [show y 3 * (0.5 : ℝ) = y 3 / 2 by ring, mul_comm, gchi1_mul_lfun]
  have hl5 : lfun (y 4 * 0.5) * (8 * mm2 / Real.pi) = Kepler.Nli.Engines.OxCompact.gchi1R * ((63 /
    25 : ℝ) - y 4) := by
    rw [show y 4 * (0.5 : ℝ) = y 4 / 2 by ring, mul_comm, gchi1_mul_lfun]
  have hl6 : lfun (y 5 * 0.5) * (8 * mm2 / Real.pi) = Kepler.Nli.Engines.OxCompact.gchi1R * ((63 /
    25 : ℝ) - y 5) := by
    rw [show y 5 * (0.5 : ℝ) = y 5 / 2 by ring, mul_comm, gchi1_mul_lfun]
  have h008 : (0.008 : ℝ) = 1 / 125 := by norm_num
  cases m4 <;> cases sub008 <;> simp only [↓reduceIte, Bool.false_eq_true, h008]
  · linear_combination d5 * hl5 + d6 * hl6
  · linear_combination d5 * hl5 + d6 * hl6
  · linear_combination d4 * hl4 + d5 * hl5 + d6 * hl6
  · linear_combination d4 * hl4 + d5 * hl5 + d6 * hl6

private theorem wtTargetFun_swap45 (m4 sub008 : Bool) (y : Fin 6 → ℝ)
    (hy4 : 0 < y 3) (hy5 : 0 < y 4) (hy6 : 0 < y 5) :
    wtTargetFun m4 sub008 (Kepler.Nli.Engines.OxCompact.vec6 (y 0) (y 1) (y 2) (y 3) (y 5) (y 4)) =
      wtTargetFun m4 sub008 y := by
  let y' : Fin 6 → ℝ := Kepler.Nli.Engines.OxCompact.vec6 (y 0) (y 1) (y 2) (y 3) (y 5) (y 4)
  have h1 := wtTargetFun_closed (m4 := m4) (sub008 := sub008) (y := y') hy4 hy6 hy5
  have h2 := wtTargetFun_closed (m4 := m4) (sub008 := sub008) (y := y) hy4 hy5 hy6
  change wtTargetFun m4 sub008 y' = wtTargetFun m4 sub008 y
  rw [h1, h2]
  simp only [y', Kepler.Nli.Engines.OxCompact.vec6]
  unfold wtSolTerm wtDihTerm wtDelta
  have hd : 4 * (y 3 * y 3 * (y 5 * y 5) + y 3 * y 3 * (y 4 * y 4) + y 5 * y 5 * (y 4 * y 4)) -
      2 * (y 3 * y 3 * (y 3 * y 3) + y 5 * y 5 * (y 5 * y 5) + y 4 * y 4 * (y 4 * y 4)) -
      y 3 * y 3 * (y 5 * y 5) * (y 4 * y 4) =
      4 * (y 3 * y 3 * (y 4 * y 4) + y 3 * y 3 * (y 5 * y 5) + y 4 * y 4 * (y 5 * y 5)) -
      2 * (y 3 * y 3 * (y 3 * y 3) + y 4 * y 4 * (y 4 * y 4) + y 5 * y 5 * (y 5 * y 5)) -
      y 3 * y 3 * (y 4 * y 4) * (y 5 * y 5) := by ring
  have hs13 : y 5 * y 3 * (Real.sqrt 2 + (y 5 + y 3) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 5 * y 5 + y 3 * y 3 - y 4 * y 4) =
      y 3 * y 5 * (Real.sqrt 2 + (y 3 + y 5) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 3 * y 3 + y 5 * y 5 - y 4 * y 4) := by ring
  have hs2 : y 4 * y 5 * (Real.sqrt 2 + (y 4 + y 5) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 4 * y 4 + y 5 * y 5 - y 3 * y 3) =
      y 5 * y 4 * (Real.sqrt 2 + (y 5 + y 4) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 5 * y 5 + y 4 * y 4 - y 3 * y 3) := by ring
  have hs31 : y 3 * y 4 * (Real.sqrt 2 + (y 3 + y 4) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 3 * y 3 + y 4 * y 4 - y 5 * y 5) =
      y 4 * y 3 * (Real.sqrt 2 + (y 4 + y 3) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 4 * y 4 + y 3 * y 3 - y 5 * y 5) := by ring
  have hd4 : y 3 * (y 5 * y 5 + y 4 * y 4 - y 3 * y 3) = y 3 * (y 4 * y 4 + y 5 * y 5 - y 3 * y 3)
    := by ring
  have hd56 : y 5 * (y 4 * y 4 + y 3 * y 3 - y 5 * y 5) = y 5 * (y 3 * y 3 + y 4 * y 4 - y 5 * y 5)
    := by ring
  have hd65 : y 4 * (y 3 * y 3 + y 5 * y 5 - y 4 * y 4) = y 4 * (y 5 * y 5 + y 3 * y 3 - y 4 * y 4)
    := by ring
  rw [hd, hs13, hs2, hs31, hd4, hd56, hd65]
  cases m4 <;> cases sub008 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

private theorem wtTargetFun_eq_wtTargetFun3d {m4 sub008 : Bool} {y : Fin 6 → ℝ}
    (hy4 : 0 < y 3) (hy5 : 0 < y 4) (hy6 : 0 < y 5) :
    wtTargetFun m4 sub008 y =
      wtTargetFun3d m4 sub008 (Kepler.Nli.Engines.OxCompact.vec6 (y 3) (y 4) (y 5) 0 0 0) := by
  rw [wtTargetFun_closed hy4 hy5 hy6]
  unfold wtTargetFun3d wtSolTerm wtSolTerm3d wtDihTerm wtDihTerm3d wtDelta wtDelta3d
  simp only [Kepler.Nli.Engines.OxCompact.vec6]
  have hsol : ∀ ya yb xa xb xc d : ℝ,
      let A1 := ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) + Real.sqrt 2 * (1 / 2) * (xa + xb -
        xc)
      let A2 := ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) + (xa + xb - xc) * (Real.sqrt 2 * (1 /
        2))
      matan (d * ((1 / 4) * (A1⁻¹ * A1⁻¹))) * A1⁻¹ = matan (d * ((A2⁻¹ * A2⁻¹) * (1 / 4))) * A2⁻¹ :=
        by
    intro ya yb xa xb xc d
    have hA : ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) + Real.sqrt 2 * (1 / 2) * (xa + xb - xc)
      =
        ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) + (xa + xb - xc) * (Real.sqrt 2 * (1 / 2)) :=
          by ring
    dsimp only; rw [hA]; congr 2; ring
  have hdih : ∀ ya xa xb xc d : ℝ,
      let f := ya * (xb + xc - xa)
      (2 * f⁻¹) * matan ((4 * d) * (f⁻¹ * f⁻¹)) = (f⁻¹ * 2) * matan ((d * 4) * (f⁻¹ * f⁻¹)) := by
    intro ya xa xb xc d; dsimp only
    rw [show (2 : ℝ) * (ya * (xb + xc - xa))⁻¹ = (ya * (xb + xc - xa))⁻¹ * 2 by ring,
      show (4 : ℝ) * d = d * 4 by ring]
  rw [hsol, hsol, hsol, hdih, hdih, hdih]
  cases m4 <;> cases sub008 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

/-! ## 2. Wave W6 Theorem 1/3: `nliCell3QZECFICwt1` (`792.37 MiB → ~0.75 MiB`, `> 1,000×`!) -/

theorem nliCell3QZECFICwt1 : bank_QZECFICwt1 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy1 : y1 = Real.sqrt 2 := le_antisymm h1h h1l
  have hy2 : y2 = Real.sqrt 2 := le_antisymm h2h h2l
  have hy3 : y3 = Real.sqrt 2 := le_antisymm h3h h3l
  subst hy1; subst hy2; subst hy3
  have hm := nb17_two_hminus_bounds
  have hp : hplus = 1.3254 := rfl
  have hh0 : (2 * h0 : ℝ) = 63 / 25 := by norm_num [h0]
  left
  -- WLOG reduce y5 <= y6 by exact symmetry
  have hmain : ∀ a b : ℝ, 2 ≤ a → a ≤ 2 * hminus → 2 ≤ b → b ≤ 2 * hminus → a ≤ b →
      0 < wtTargetFun (decide (y4 ≤ 2 * h0)) true (Kepler.Nli.Engines.OxCompact.vec6 1 1 1 y4 a b)
        := by
    intro a b ha1 ha2 hb1 hb2 hab
    by_cases hcut : y4 ≤ 2 * h0
    · simp only [decide_eq_true hcut]
      rw [wtTargetFun_eq_wtTargetFun3d (by simp [Kepler.Nli.Engines.OxCompact.vec6]; linarith
        [hm.1])
        (by simp [Kepler.Nli.Engines.OxCompact.vec6]; linarith)
      (by simp [Kepler.Nli.Engines.OxCompact.vec6]; linarith)]
      have htree := checkWtTreeFlat56_sound true true Shards.tree_wt1_b1 [(4, 5)] Shards.box_wt1_b1
        Shards.cert_wt1_b1
      refine htree (Kepler.Nli.Engines.OxCompact.vec6 1 1 1 y4 a b) ?_ ?_
      · intro i; fin_cases i <;> simp only [tBox, Shards.box_wt1_b1,
        Kepler.Nli.Engines.OxCompact.vec6, qrToQ_def] <;>
          norm_num <;> constructor <;> linarith [hm.1, hm.2, hh0]
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hab
    · simp only [decide_eq_false hcut]
      push Not at hcut
      rw [wtTargetFun_eq_wtTargetFun3d (by simp [Kepler.Nli.Engines.OxCompact.vec6]; linarith
        [hm.1])
        (by simp [Kepler.Nli.Engines.OxCompact.vec6]; linarith)
      (by simp [Kepler.Nli.Engines.OxCompact.vec6]; linarith)]
      have htree := checkWtTreeFlat56_sound false true Shards.tree_wt1_b2 [(4, 5)] Shards.box_wt1_b2
        Shards.cert_wt1_b2
      refine htree (Kepler.Nli.Engines.OxCompact.vec6 1 1 1 y4 a b) ?_ ?_
      · intro i; fin_cases i <;> simp only [tBox, Shards.box_wt1_b2,
        Kepler.Nli.Engines.OxCompact.vec6, qrToQ_def] <;>
          norm_num <;> constructor <;> linarith [hm.1, hm.2, hh0, hp]
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hab
  have hwt_pos : 0 < wtTargetFun (decide (y4 ≤ 2 * h0)) true (Kepler.Nli.Engines.OxCompact.vec6 1 1
    1 y4 y5 y6) := by
    rcases le_total y5 y6 with h56 | h65
    · exact hmain y5 y6 h5l h5h h6l h6h h56
    · have h := hmain y6 y5 h6l h6h h5l h5h h65
      have hswap := wtTargetFun_swap45 (decide (y4 ≤ 2 * h0)) true
        (Kepler.Nli.Engines.OxCompact.vec6 1 1 1 y4 y5 y6)
        (show 0 < y4 by linarith [hm.1]) (show 0 < y5 by linarith) (show 0 < y6 by linarith)
      simpa [Kepler.Nli.Engines.OxCompact.vec6] using hswap ▸ h
  unfold wtTargetFun at hwt_pos
  unfold h0cut
  by_cases hcut : y4 ≤ 2 * h0
  · rw [decide_eq_true hcut] at hwt_pos
    simp only [hcut, ↓reduceIte, Kepler.Nli.Engines.OxCompact.vec6] at hwt_pos ⊢; linarith
  · rw [decide_eq_false hcut] at hwt_pos
    simp only [hcut, Bool.false_eq_true, ↓reduceIte,
      Kepler.Nli.Engines.OxCompact.vec6] at hwt_pos ⊢
    linarith

/-! ## 3. Wave W6 Theorem 2/3: `nliCell3QZECFICwt0` (`262.79 MiB → ~0.78 MiB`, `337×`!) -/

theorem nliCell3QZECFICwt0 : bank_QZECFICwt0 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hm := nb17_two_hminus_bounds
  have htree := checkWtTreeFlat56_sound true false Shards.tree_wt0_main [(4, 5)] Shards.box_wt0_main
    Shards.cert_wt0_main
  have hmain : ∀ a b : ℝ, 2 ≤ a → a ≤ 2 * hminus → 2 ≤ b → b ≤ 2 * hminus → a ≤ b →
      0 < wtTargetFun true false (Kepler.Nli.Engines.OxCompact.vec6 1 1 1 y4 a b) := by
    intro a b ha1 ha2 hb1 hb2 hab
    rw [wtTargetFun_eq_wtTargetFun3d (by simp [Kepler.Nli.Engines.OxCompact.vec6]; linarith)
      (by simp [Kepler.Nli.Engines.OxCompact.vec6]; linarith)
      (by simp [Kepler.Nli.Engines.OxCompact.vec6]; linarith)]
    refine htree (Kepler.Nli.Engines.OxCompact.vec6 1 1 1 y4 a b) ?_ ?_
    · intro i; fin_cases i <;> simp only [tBox, Shards.box_wt0_main,
      Kepler.Nli.Engines.OxCompact.vec6, qrToQ_def] <;>
        norm_num <;> constructor <;> linarith [hm.1, hm.2]
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hab
  have hwt_pos : 0 < wtTargetFun true false (Kepler.Nli.Engines.OxCompact.vec6 1 1 1 y4 y5 y6) := by
    rcases le_total y5 y6 with h56 | h65
    · exact hmain y5 y6 h5l h5h h6l h6h h56
    · have h := hmain y6 y5 h6l h6h h5l h5h h65
      have hswap := wtTargetFun_swap45 true false
        (Kepler.Nli.Engines.OxCompact.vec6 1 1 1 y4 y5 y6)
        (show 0 < y4 by linarith) (show 0 < y5 by linarith) (show 0 < y6 by linarith)
      simpa [Kepler.Nli.Engines.OxCompact.vec6] using hswap ▸ h
  -- Note: gamma3fXDivSqrtdelta ignores y1,y2,y3 (uses mk456 = (2,2,2,x4,x5,x6))
  have hign : yOfX (gamma3fXDivSqrtdelta 1 1 1) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 =
      yOfX (gamma3fXDivSqrtdelta 1 1 1) y1 y2 y3 y4 y5 y6 := by
    rfl
  unfold wtTargetFun at hwt_pos
  simp only [↓reduceIte, Bool.false_eq_true, sub_zero, Kepler.Nli.Engines.OxCompact.vec6] at hwt_pos
  rwa [hign] at hwt_pos

/-! ## 4. Wave W6 Theorem 3/3: `nliRestQITNPEA1_1_2` (`182.26 MiB → ~0.20 MiB`, `900×`!) -/

private theorem rad2_gt2_of_HW {y1 y2 y3 y4 y5 y6 c1 c2 c3 c4 c5 c6 : ℝ}
    (h1l : 6.0650528 ≤ c1) (hc1 : c1 ≤ y1 * y1) (h1h : y1 * y1 ≤ 7.02674064)
    (h2l : 4 ≤ c2) (hc2 : c2 ≤ y2 * y2) (h2h : y2 * y2 ≤ 8)
    (h3l : 4 ≤ c3) (hc3 : c3 ≤ y3 * y3) (h3h : y3 * y3 ≤ 8)
    (h4l : 4 ≤ c4) (hc4 : c4 ≤ y4 * y4) (h4h : y4 * y4 ≤ 8)
    (h5l : 4 ≤ c5) (hc5 : c5 ≤ y5 * y5) (h5h : y5 * y5 ≤ 8)
    (h6l : 4 ≤ c6) (hc6 : c6 ≤ y6 * y6) (h6h : y6 * y6 ≤ 8)
    (hcorner : 0 < rhoX c1 c2 c3 c4 c5 c6 - 8 * deltaX c1 c2 c3 c4 c5 c6) :
    yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  have hx1l : 6.0650528 ≤ y1 * y1 := le_trans h1l hc1
  have hx2l : 4 ≤ y2 * y2 := le_trans h2l hc2
  have hx3l : 4 ≤ y3 * y3 := le_trans h3l hc3
  have hx4l : 4 ≤ y4 * y4 := le_trans h4l hc4
  have hx5l : 4 ≤ y5 * y5 := le_trans h5l hc5
  have hx6l : 4 ≤ y6 * y6 := le_trans h6l hc6
  have hc2h : c2 ≤ 8 := le_trans hc2 h2h
  have hc3h : c3 ≤ 8 := le_trans hc3 h3h
  have hc4h : c4 ≤ 8 := le_trans hc4 h4h
  have hc5h : c5 ≤ 8 := le_trans hc5 h5h
  have hc6h : c6 ≤ 8 := le_trans hc6 h6h
  have s6 := HW_6 c6 (y6*y6) (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) h6l hc6 h6h hx1l h1h hx2l h2h
    hx3l h3h hx4l h4h hx5l h5h
  have s5 := HW_5 c5 (y5*y5) (y1*y1) (y2*y2) (y3*y3) (y4*y4) c6 h5l hc5 h5h hx1l h1h hx2l h2h hx3l
    h3h hx4l h4h h6l hc6h
  have s4 := HW_4 c4 (y4*y4) (y1*y1) (y2*y2) (y3*y3) c5 c6 h4l hc4 h4h hx1l h1h hx2l h2h hx3l h3h
    h5l hc5h h6l hc6h
  have s3 := HW_3 c3 (y3*y3) (y1*y1) (y2*y2) c4 c5 c6 h3l hc3 h3h hx1l h1h hx2l h2h h4l hc4h h5l
    hc5h h6l hc6h
  have s2 := HW_2 c2 (y2*y2) (y1*y1) c3 c4 c5 c6 h2l hc2 h2h hx1l h1h h3l hc3h h4l hc4h h5l hc5h h6l
    hc6h
  have s1 := HW_1 c1 (y1*y1) c2 c3 c4 c5 c6 h1l hc1 (by linarith) h2l hc2h h3l hc3h h4l hc4h h5l
    hc5h h6l hc6h
  have hHpos : 0 < rhoX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) -
      8 * deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by linarith
  have hd50 : (50 : ℝ) ≤ deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) :=
    dX_box_ge_wide _ _ _ _ _ _ hx1l h1h hx2l h2h hx3l h3h hx4l h4h hx5l h5h hx6l h6h
  unfold yOfX rad2X
  have hdpos : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) * 4 := by linarith
  rw [gt_iff_lt, lt_div_iff₀ hdpos]; linarith

private theorem sq_le_mul_self {a y : ℝ} (ha : 0 ≤ a) (h : a ≤ y) : a ^ 2 ≤ y * y := by
  rw [sq]; exact mul_le_mul h h ha (le_trans ha h)

theorem nliRestQITNPEA1_1_2 : bank_QITNPEA1_1_2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  norm_num [bank_QITNPEA1lo, bank_QITNPEA1hi, bankGenMid] at h3l h3h h4l h4h ⊢
  have hm := nb17_two_hminus_bounds
  have hp : hplus = 1.3254 := rfl
  have hh0 : (2 * h0 : ℝ) = 63 / 25 := by norm_num [h0]
  have hx1l : (4927 / 2000 : ℝ) ^ 2 ≤ y1 * y1 := sq_le_mul_self (by norm_num) (by linarith [hm.1])
  have hx1h : y1 * y1 ≤ 7.02674064 := sq_le_hplus y1 (by linarith [hm.1]) h1h
  have hx2l : (4 : ℝ) ≤ y2 * y2 := sq_ge_4 y2 h2l
  have hx2h : y2 * y2 ≤ 8 := sq_le_8 y2 (by linarith) (le_sqrt8 y2 h2h)
  have hx3l : (4927 / 2000 : ℝ) ^ 2 ≤ y3 * y3 := sq_le_mul_self (by norm_num) (by linarith [hm.1])
  have h2hp_le_s8 : (2 * hplus : ℝ) ≤ Real.sqrt 8 := by
    rw [hp, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hx3h : y3 * y3 ≤ 8 := sq_le_8 y3 (by linarith [hm.1]) (le_trans h3h h2hp_le_s8)
  have hx4l : (6627 / 2500 : ℝ) ^ 2 ≤ y4 * y4 := by
    rw [hp] at h4l; exact sq_le_mul_self (by norm_num) (by linarith)
  have hx4h : y4 * y4 ≤ 8 := sq_le_8 y4 (by rw [hp] at h4l; linarith) h4h
  have hx5l : (4 : ℝ) ≤ y5 * y5 := sq_ge_4 y5 h5l
  have hx5h : y5 * y5 ≤ 8 := sq_le_8 y5 (by linarith) (le_sqrt8 y5 h5h)
  have hx6l : (4 : ℝ) ≤ y6 * y6 := sq_ge_4 y6 h6l
  have hx6h : y6 * y6 ≤ 8 := sq_le_8 y6 (by linarith) (le_sqrt8 y6 h6h)
  -- Corner 1: y3 >= 63/25 (kills ALL of b10 and b00 in 1 shot!)
  by_cases h3c : (63 / 25 : ℝ) ≤ y3
  · right
    exact rad2_gt2_of_HW (c1 := (4927 / 2000) ^ 2) (c2 := 4) (c3 := (63 / 25) ^ 2)
      (c4 := (6627 / 2500) ^ 2) (c5 := 4) (c6 := 4)
      (by norm_num) hx1l hx1h (by norm_num) hx2l hx2h (by norm_num) (sq_le_mul_self (by norm_num)
        h3c) hx3h
      (by norm_num) hx4l hx4h (by norm_num) hx5l hx5h (by norm_num) hx6l hx6h
      (by norm_num [rhoX, deltaX])
  push Not at h3c
  -- Corner 2: y2 >= 52897/25000
  by_cases h2c : (52897 / 25000 : ℝ) ≤ y2
  · right
    exact rad2_gt2_of_HW (c1 := (4927 / 2000) ^ 2) (c2 := (52897 / 25000) ^ 2) (c3 := (4927 / 2000)
      ^ 2)
      (c4 := (6627 / 2500) ^ 2) (c5 := 4) (c6 := 4)
      (by norm_num) hx1l hx1h (by norm_num) (sq_le_mul_self (by norm_num) h2c) hx2h (by norm_num)
        hx3l hx3h
      (by norm_num) hx4l hx4h (by norm_num) hx5l hx5h (by norm_num) hx6l hx6h
      (by norm_num [rhoX, deltaX])
  push Not at h2c
  -- Corner 3: y5 >= 52897/25000
  by_cases h5c : (52897 / 25000 : ℝ) ≤ y5
  · right
    exact rad2_gt2_of_HW (c1 := (4927 / 2000) ^ 2) (c2 := 4) (c3 := (4927 / 2000) ^ 2)
      (c4 := (6627 / 2500) ^ 2) (c5 := (52897 / 25000) ^ 2) (c6 := 4)
      (by norm_num) hx1l hx1h (by norm_num) hx2l hx2h (by norm_num) hx3l hx3h
      (by norm_num) hx4l hx4h (by norm_num) (sq_le_mul_self (by norm_num) h5c) hx5h (by norm_num)
        hx6l hx6h
      (by norm_num [rhoX, deltaX])
  push Not at h5c
  -- Corner 4: y6 >= 52897/25000
  by_cases h6c : (52897 / 25000 : ℝ) ≤ y6
  · right
    exact rad2_gt2_of_HW (c1 := (4927 / 2000) ^ 2) (c2 := 4) (c3 := (4927 / 2000) ^ 2)
      (c4 := (6627 / 2500) ^ 2) (c5 := 4) (c6 := (52897 / 25000) ^ 2)
      (by norm_num) hx1l hx1h (by norm_num) hx2l hx2h (by norm_num) hx3l hx3h
      (by norm_num) hx4l hx4h (by norm_num) hx5l hx5h (by norm_num) (sq_le_mul_self (by norm_num)
        h6c) hx6h
      (by norm_num [rhoX, deltaX])
  push Not at h6c
  -- Corner 5: y4 >= 43833817/16000000
  by_cases h4c : (43833817 / 16000000 : ℝ) ≤ y4
  · right
    exact rad2_gt2_of_HW (c1 := (4927 / 2000) ^ 2) (c2 := 4) (c3 := (4927 / 2000) ^ 2)
      (c4 := (43833817 / 16000000) ^ 2) (c5 := 4) (c6 := 4)
      (by norm_num) hx1l hx1h (by norm_num) hx2l hx2h (by norm_num) hx3l hx3h
      (by norm_num) (sq_le_mul_self (by norm_num) h4c) hx4h (by norm_num) hx5l hx5h (by norm_num)
        hx6l hx6h
      (by norm_num [rhoX, deltaX])
  push Not at h4c
  -- Shrunk active box: close directly via landed RestCompact Analytic56 (.gamma4)!
  left
  let yv : Fin 6 → ℝ := Kepler.Nli.Engines.OxCompact.vec6 y1 y2 y3 y4 y5 y6
  have hsq_b : ∀ {z a b c d : ℝ}, a ≤ z → z ≤ b → 0 ≤ a → c ≤ a * a → b * b ≤ d → c ≤ z * z ∧ z * z
    ≤ d :=
    fun h1 h2 ha hc hd => ⟨le_trans hc (mul_le_mul h1 h1 ha (le_trans ha h1)), le_trans (mul_le_mul
      h2 h2 (le_trans ha h1) (le_trans ha (le_trans h1 h2))) hd⟩
  have hqit_del : ∀ x : Fin 6 → ℝ,
      (4927 / 2000 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500 →
      (2 : ℝ) ≤ x 1 ∧ x 1 ≤ 52897 / 25000 →
      (4927 / 2000 : ℝ) ≤ x 2 ∧ x 2 ≤ 63 / 25 →
      (6627 / 2500 : ℝ) ≤ x 3 ∧ x 3 ≤ 43833817 / 16000000 →
      (2 : ℝ) ≤ x 4 ∧ x 4 ≤ 52897 / 25000 →
      (2 : ℝ) ≤ x 5 ∧ x 5 ≤ 52897 / 25000 →
      0 < Kepler.Nli.Engines.OxCompact.deltaXY x := fun x h0' h1' h2' h3' h4' h5' => by
    have s0 := hsq_b (c := 6.0650528) (d := 7.02674064) h0'.1 h0'.2 (by norm_num) (by norm_num) (by
      norm_num)
    have s1 := hsq_b (c := 4) (d := 8) h1'.1 h1'.2 (by norm_num) (by norm_num) (by norm_num)
    have s2 := hsq_b (c := 4) (d := 8) h2'.1 h2'.2 (by norm_num) (by norm_num) (by norm_num)
    have s3 := hsq_b (c := 4) (d := 8) h3'.1 h3'.2 (by norm_num) (by norm_num) (by norm_num)
    have s4 := hsq_b (c := 4) (d := 8) h4'.1 h4'.2 (by norm_num) (by norm_num) (by norm_num)
    have s5 := hsq_b (c := 4) (d := 8) h5'.1 h5'.2 (by norm_num) (by norm_num) (by norm_num)
    have hd50 := dX_box_ge_wide (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x
      5)
      s0.1 s0.2 s1.1 s1.2 s2.1 s2.2 s3.1 s3.2 s4.1 s4.2 s5.1 s5.2
    unfold Kepler.Nli.Engines.OxCompact.deltaXY; linarith
  have hmem_b11 : (tBox Shards.root_qit_b11).mem yv →
      ∀ x, (tBox Shards.root_qit_b11).mem x →
      (4927 / 2000 : ℝ) ≤ x 0 ∧ x 0 ≤ 63 / 25 ∧
      (2 : ℝ) ≤ x 1 ∧ x 1 ≤ 52897 / 25000 ∧
      (4927 / 2000 : ℝ) ≤ x 2 ∧ x 2 ≤ 63 / 25 ∧
      (6627 / 2500 : ℝ) ≤ x 3 ∧ x 3 ≤ 43833817 / 16000000 ∧
      (2 : ℝ) ≤ x 4 ∧ x 4 ≤ 52897 / 25000 ∧
      (2 : ℝ) ≤ x 5 ∧ x 5 ≤ 52897 / 25000 := fun _ x hx => by
    have b0 := hx 0
    have b1 := hx 1
    have b2 := hx 2
    have b3 := hx 3
    have b4 := hx 4
    have b5 := hx 5
    simp only [tBox, Shards.root_qit_b11, Kepler.Nli.Engines.OxCompact.vec6, qrToQ_def]
      at b0 b1 b2 b3 b4 b5
    norm_num at b0 b1 b2 b3 b4 b5
    exact ⟨b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2⟩
  have hmem_b01 : (tBox Shards.root_qit_b01).mem yv →
      ∀ x, (tBox Shards.root_qit_b01).mem x →
      (63 / 25 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500 ∧
      (2 : ℝ) ≤ x 1 ∧ x 1 ≤ 52897 / 25000 ∧
      (4927 / 2000 : ℝ) ≤ x 2 ∧ x 2 ≤ 63 / 25 ∧
      (6627 / 2500 : ℝ) ≤ x 3 ∧ x 3 ≤ 43833817 / 16000000 ∧
      (2 : ℝ) ≤ x 4 ∧ x 4 ≤ 52897 / 25000 ∧
      (2 : ℝ) ≤ x 5 ∧ x 5 ≤ 52897 / 25000 := fun _ x hx => by
    have b0 := hx 0
    have b1 := hx 1
    have b2 := hx 2
    have b3 := hx 3
    have b4 := hx 4
    have b5 := hx 5
    simp only [tBox, Shards.root_qit_b01, Kepler.Nli.Engines.OxCompact.vec6, qrToQ_def]
      at b0 b1 b2 b3 b4 b5
    norm_num at b0 b1 b2 b3 b4 b5
    exact ⟨b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2⟩
  by_cases h1c : y1 ≤ (63 / 25 : ℝ)
  · have hmem : (tBox Shards.root_qit_b11).mem yv := by
      intro i; fin_cases i <;>
        simp only [tBox, Shards.root_qit_b11, yv, Kepler.Nli.Engines.OxCompact.vec6, qrToQ_def] <;>
        norm_num <;> constructor <;> linarith [hm.1, hp]
    have hb := hmem_b11 hmem
    have hgoal := Kepler.Nli.Engines.RestCompact.restGamma4_tree_sound_analytic
      Shards.cfg_qit_b11 [] [] .id Shards.root_qit_b11 Shards.tree_qit_b11
      Shards.tree_qit_b11_ok
      (fun h => absurd rfl h)
      (fun x hx i => by
        obtain ⟨b0l, _, b1l, _, b2l, _, b3l, _, b4l, _, b5l, _⟩ := hb x hx
        fin_cases i <;> dsimp <;> linarith)
      (fun x hx => by
        obtain ⟨b0l, b0h, b1l, b1h, b2l, b2h, b3l, b3h, b4l, b4h, b5l, b5h⟩ := hb x hx
        exact hqit_del x ⟨b0l, by linarith⟩ ⟨b1l, b1h⟩ ⟨b2l, b2h⟩ ⟨b3l, b3h⟩ ⟨b4l, b4h⟩ ⟨b5l, b5h⟩)
      (fun x hx i => by
        obtain ⟨b0l, b0h, b1l, b1h, b2l, b2h, b3l, b3h, b4l, b4h, b5l, b5h⟩ := hb x hx
        have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
        fin_cases i <;> dsimp [Shards.cfg_qit_b11, Kepler.Nli.Engines.OxCompact.vec6] <;> linarith)
      trivial yv hmem (fun h => absurd rfl h)
    rcases hgoal with ⟨F, hF, hpos⟩ | ⟨c, hc, _⟩ | ⟨o, ho, _⟩
    · simp only [List.mem_singleton] at hF; subst hF
      unfold Kepler.Nli.Engines.RestCompact.restGamma4F Shards.cfg_qit_b11 at hpos
      simp only [yv, Kepler.Nli.Engines.OxCompact.vec6, qrToQ_def, Bool.false_eq_true, ↓reduceIte]
        at hpos
      norm_num at hpos ⊢; linarith
    · simp at hc
    · simp at ho
  · push Not at h1c
    have hmem : (tBox Shards.root_qit_b01).mem yv := by
      intro i; fin_cases i <;>
        simp only [tBox, Shards.root_qit_b01, yv, Kepler.Nli.Engines.OxCompact.vec6, qrToQ_def] <;>
        norm_num <;> constructor <;> linarith [hm.1, hp]
    have hb := hmem_b01 hmem
    have hgoal := Kepler.Nli.Engines.RestCompact.restGamma4_tree_sound_analytic
      Shards.cfg_qit_b01 [] [] .id Shards.root_qit_b01 Shards.tree_qit_b01
      Shards.tree_qit_b01_ok
      (fun h => absurd rfl h)
      (fun x hx i => by
        obtain ⟨b0l, _, b1l, _, b2l, _, b3l, _, b4l, _, b5l, _⟩ := hb x hx
        fin_cases i <;> dsimp <;> linarith)
      (fun x hx => by
        obtain ⟨b0l, b0h, b1l, b1h, b2l, b2h, b3l, b3h, b4l, b4h, b5l, b5h⟩ := hb x hx
        exact hqit_del x ⟨by linarith, b0h⟩ ⟨b1l, b1h⟩ ⟨b2l, b2h⟩ ⟨b3l, b3h⟩ ⟨b4l, b4h⟩ ⟨b5l, b5h⟩)
      (fun x hx i => by
        obtain ⟨b0l, b0h, b1l, b1h, b2l, b2h, b3l, b3h, b4l, b4h, b5l, b5h⟩ := hb x hx
        have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
        fin_cases i <;> dsimp [Shards.cfg_qit_b01, Kepler.Nli.Engines.OxCompact.vec6] <;> linarith)
      trivial yv hmem (fun h => absurd rfl h)
    rcases hgoal with ⟨F, hF, hpos⟩ | ⟨c, hc, _⟩ | ⟨o, ho, _⟩
    · simp only [List.mem_singleton] at hF; subst hF
      unfold Kepler.Nli.Engines.RestCompact.restGamma4F Shards.cfg_qit_b01 at hpos
      simp only [yv, Kepler.Nli.Engines.OxCompact.vec6, qrToQ_def, Bool.false_eq_true, ↓reduceIte]
        at hpos
      norm_num at hpos ⊢; linarith
    · simp at hc
    · simp at ho

end Kepler.Nli.Tier1Diet.W64b5b
