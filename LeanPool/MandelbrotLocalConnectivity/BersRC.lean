/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BersRB
public import LeanPool.MandelbrotLocalConnectivity.Transport

/-! # Bers–Royden for `Transport.Motion` and geometric quasiconformality

`IsQCGeometric f K` (`ported/NoWanderingDomains`) is the definition of quasiconformality by moduli
of quadrilaterals. `AnalyticToGeometric` is the statement of the theorem
`NoWanderingDomains.isQCGeometric_of_isQCAnalytic` (`QC/Equivalence.lean`) of Li and Luo; it is a
hypothesis here only as long as that file is not ported. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open NoWanderingDomains (BeltramiCoeff IsQCAnalytic)

namespace MLC.BersR
open MLC.Near (Schottky)
open MLC.Slod

lemma isMot_of (M : Transport.Motion) : IsMot univ fun s z => M.H s z :=
  ⟨fun z _ => M.start z, fun z _ => M.hol z, fun s _ => (M.H s).injective.injOn⟩

/--
**Bers-Royden** for `Transport.Motion`: `M.H s` is quasiconformal in the analytic sense, with a
Beltrami coefficient of norm at most `|s|`
-/
theorem motion_analytic (hS : Schottky) (M : Transport.Motion) {s : ℂ} (hs : ‖s‖ < 1) :
    ∃ b : BeltramiCoeff, b.normInf ≤ ‖s‖ ∧ IsQCAnalytic (M.H s) b :=
  isQCAnalytic hS (isMot_of M) (fun s _ => (M.H s).surjective) (mem_ball_zero_iff.2 hs)

end MLC.BersR
