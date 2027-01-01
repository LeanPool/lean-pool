/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.RestCompact.FhbM0Core — Standalone Zero-Mathlib Core for `y1`-Pinned
`m0` (`y1 ≥ 2.52`) RestCompact Certificates (`FHBVYXZv2a` & `QITNPEA5400790175a`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.RestCompact.Flat56Core`
(ZERO edits to `CornerGuardCore.lean`, ZERO rebuilds of untouched `RestCompact` shards!).

Provides:
1. `checkEta126LtAt (y1Hi : QR) (b : CBox6) : Bool` — exact `QNorm` check of
   `eta_y(y1Hi, b.hi 1, b.hi 5)^2 < 1.34^2` for a fixed upper bound `y1Hi`
   after pinning `y1` down to `y1c` via 0-`atan` 0-`sqrt` `∂γ4/∂y1 > 0`.
2. `checkInnerSkip (cut : QR) (b : CBox6) : Bool` — exact check `b.hi 1 ≤ cut ∧ b.hi 5 ≤ cut`
   so the `Z2`-symmetric outer branch (`¬ (y2 ≤ cut ∧ y6 ≤ cut)`) keeps full `Z2_15_24`
   symmetry while delegating `[2, cut]^2` to the tiny inner branch (`y1 ≥ 2.605`).
3. `FhbM0Tree` + `checkFhbM0Tree` + pure-`Init` micro-batching gluing lemmas
   (`checkFhbM0Tree_bisect_eq`, `checkFhbM0Tree_z2Split_eq`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Core

@[expose] public section

namespace Kepler.Nli.RestCompact.FhbM0

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.RestCompact


/-! ## 1. Parameterized `eta126 < 1.34` at Fixed `y1Hi` & Inner-Square Skip Guard -/

/-- Pure-`Init` exact `QNorm` check of `eta_y(y1Hi, b.hi 1, b.hi 5)^2 < 1.34^2`
(clamped to `x_i ≤ 8`, matching `CornerGuardCore.checkCornerGuardB .eta126Lt`). -/
noncomputable def checkEta126LtAt (y1Hi : QR) (b : CBox6) : Bool :=
  let xa := (QNorm.ofQR y1Hi).sqMin8
  let xb := (QNorm.ofQR (b.hi 1)).sqMin8
  let xc := (QNorm.ofQR (b.hi 5)).sqMin8
  (evalEta2DiffQ xa xb xc qEta134Sq).isNeg

/-- Pure-`Init` exact check `b.hi 1 ≤ cut ∧ b.hi 5 ≤ cut` for skipping `[2, cut]^2`
inside a `Z2_15_24`-symmetric outer box. -/
noncomputable def checkInnerSkip (cut : QR) (b : CBox6) : Bool :=
  (b.hi 1).le cut && (b.hi 5).le cut

/-! ## 2. `FhbM0Tree` & Pure-Kernel `Flat56` Verifier -/

/-- Certificate tree for `y1`-pinned `m0` faces and 0-`atan` `∂γ4/∂y1` bulk slabs. -/
inductive FhbM0Tree where
  | leaf (dagIdx : Nat) (cert : RestTree)
  | rad2Gt2
  | eta126LtAt
  | innerSkip
  | bisect (dim : Fin 6) (cut : QR) (l r : FhbM0Tree)
  | z2Split (mode : Z2SplitMode) (t00 t01 t11 : FhbM0Tree)

/-! ## 2b. Pure-Kernel `Analytic56` Verifier & Gluing Lemmas -/

/-- Top-down pure-kernel verifier for `FhbM0Tree` reusing `checkRestLeafAnalytic56` and
`checkCornerGuardB .rad2Gt2` directly from `Analytic56Core`. -/
noncomputable def checkFhbM0TreeAnalytic56
    (specs : List RestAnalyticSpec)
    (useRad2 : Bool)
    (etaY1Hi : Option QR)
    (innerCut : Option QR)
    (symGrp : SymGroupKind) : CBox6 → FhbM0Tree → Bool
  | cur, .leaf dagIdx cert =>
      match specs[dagIdx]? with
      | some sp => checkRestLeafAnalytic56 sp cur cert
      | none => false
  | cur, .rad2Gt2 =>
      useRad2 && boxValidB cur.lo cur.hi && checkCornerGuardB .rad2Gt2 cur
  | cur, .eta126LtAt =>
      match etaY1Hi with
      | some y1Hi => boxValidB cur.lo cur.hi && checkEta126LtAt y1Hi cur
      | none => false
  | cur, .innerSkip =>
      match innerCut with
      | some cut => boxValidB cur.lo cur.hi && checkInnerSkip cut cur
      | none => false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp (boxSplitLeft cur dim cut) l &&
      checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp (boxSplitRight cur dim cut) r
  | cur, .z2Split mode t00 t01 t11 =>
      let (ia, ib) := mode.pair
      mode.allowedIn symGrp && boxValidB cur.lo cur.hi && boxPermSymB mode.perm cur &&
      checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp (boxSplitPair cur ia ib false false) t00 &&
      checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp (boxSplitPair cur ia ib false true)  t01 &&
      checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp (boxSplitPair cur ia ib true  true)  t11

theorem checkFhbM0TreeAnalytic56_bisect_eq
    {specs : List RestAnalyticSpec}
    {useRad2 : Bool} {etaY1Hi innerCut : Option QR} {symGrp : SymGroupKind}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : FhbM0Tree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp bL l = true)
    (hr : checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkFhbM0TreeAnalytic56, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkFhbM0TreeAnalytic56_z2Split_eq
    {specs : List RestAnalyticSpec}
    {useRad2 : Bool} {etaY1Hi innerCut : Option QR} {symGrp : SymGroupKind}
    {cur : CBox6} {mode : Z2SplitMode} {t00 t01 t11 : FhbM0Tree}
    (b00 b01 b11 : CBox6)
    (hpre : (mode.allowedIn symGrp && boxValidB cur.lo cur.hi && boxPermSymB mode.perm cur) = true)
    (h00 : checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp b00 t00 = true)
    (h01 : checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp b01 t01 = true)
    (h11 : checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp b11 t11 = true)
    (hb00 : b00 = boxSplitPair cur mode.pair.1 mode.pair.2 false false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb01 : b01 = boxSplitPair cur mode.pair.1 mode.pair.2 false true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb11 : b11 = boxSplitPair cur mode.pair.1 mode.pair.2 true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkFhbM0TreeAnalytic56 specs useRad2 etaY1Hi innerCut symGrp cur (.z2Split mode t00 t01 t11) = true := by
  subst hb00; subst hb01; subst hb11
  simp only [checkFhbM0TreeAnalytic56, Bool.and_eq_true] at hpre ⊢
  exact ⟨⟨⟨hpre, h00⟩, h01⟩, h11⟩

/-! ## 4. Kernel Negative & Positive Self-Tests -/

/-- Six-coordinate rational domain for upstream entry `testBoxInner`. -/
noncomputable def testBoxInner : CBox6 :=
  ⟨vec6 ⟨521, 199⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨521, 199⟩ ⟨421, 199⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨421, 199⟩⟩

/-- Six-coordinate rational domain for upstream entry `testBoxOuter`. -/
noncomputable def testBoxOuter : CBox6 :=
  ⟨vec6 ⟨63, 24⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨63, 24⟩ ⟨12, 4⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨12, 4⟩⟩

-- Positive control: `eta(2.605, 2.105, 2.105)^2 < 1.34^2` holds!
theorem fhbM0_pos_eta_inner : checkEta126LtAt ⟨521, 199⟩ testBoxInner = true := by decide +kernel
-- Negative control: `eta(2.6508, 2.4, 2.4)^2 < 1.34^2` is FALSE!
theorem fhbM0_neg_eta_outer : checkEta126LtAt ⟨6627, 2499⟩ testBoxOuter = false := by decide +kernel
-- Positive / Negative controls for `checkInnerSkip (cut = 2.105 = 421/200)`:
theorem fhbM0_pos_innerSkip : checkInnerSkip ⟨421, 199⟩ testBoxInner = true := by decide +kernel
theorem fhbM0_neg_innerSkip : checkInnerSkip ⟨421, 199⟩ testBoxOuter = false := by decide +kernel

end Kepler.Nli.RestCompact.FhbM0
