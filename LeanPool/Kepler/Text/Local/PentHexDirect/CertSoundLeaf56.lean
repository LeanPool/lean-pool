/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreNatLeaf
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound

import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreSound

/-! # Soundness of exact nonlinear certificate leaves

These results expose the shared flat-core soundness theorems through the
PentHexDirect interface, whose box membership predicate is definitionally equal
to membership in the flat-core box.
-/

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Nli.Engines
open Kepler.Nli.Engines.OxCompact (CBox6)
open Kepler.Nli.Engines.LpCompact

public section

/-- Soundness of a certified monotonicity step. -/
theorem sCheckMonoDir56_sound {b : CBox6} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : OxCompact.boxValidB b.lo b.hi = true)
    (hAE : V2Sound.SActiveEncl (mkSBox56 b) b ff root)
    (dim : Fin 6) (toHi : Bool)
    (hchk : sCheckMonoDir56 (mkSBox56 b) root dim toHi = true) :
    ∀ x, V2Sound.boxMemV2 b x →
      ff (Function.update x dim (if toHi then (V2Sound.qrToQ (b.hi dim) : ℝ) else (V2Sound.qrToQ
        (b.lo dim) : ℝ))) ≤ ff x :=
  LpCompact.sCheckMonoDir56_sound hv hAE dim toHi hchk

/-- Positivity from a Gershgorin quadratic certificate. -/
theorem sCheckQuadCert56_pos {b : CBox6} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : OxCompact.boxValidB b.lo b.hi = true)
    (hAE : V2Sound.SActiveEncl (mkSBox56 b) b ff root)
    (hchk : sCheckQuadCert56 (mkSBox56 b) root = true) :
    ∀ x, V2Sound.boxMemV2 b x → 0 < ff x :=
  LpCompact.sCheckQuadCert56_pos hv hAE hchk

/-- Positivity from a dual Cholesky certificate. -/
theorem sCheckDualChol56_pos {b : CBox6} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : OxCompact.boxValidB b.lo b.hi = true)
    (hAE : V2Sound.SActiveEncl (mkSBox56 b) b ff root)
    (lam1024 : Fin 6 → Nat)
    (hchk : sCheckDualChol56 (mkSBox56 b) root lam1024 = true) :
    ∀ x, V2Sound.boxMemV2 b x → 0 < ff x :=
  LpCompact.sCheckDualChol56_pos hv hAE lam1024 hchk

end

end Kepler.Text.Local.PentHexDirect
