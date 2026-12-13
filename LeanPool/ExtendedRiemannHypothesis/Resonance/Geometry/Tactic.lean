/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Resonance.Params
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Scl

/-!
# Estimates with pulse parameters

Shorthand to invoke `scl` on expressions involving the parameters of
t:params. See the `OAI.NumberTheory.Transcendence.Arith.Scl` module doc for documentation,
usage requirements and limitations.
-/

public meta section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-- `pulse_bound p` where `p : Params q` expands to `scl -generic ... only ...`
with the parameter bounds and unfolding derived parameters.
Extra definitions and facts optional, as in
`pulse_bound p unfold [foo, bar] [h, hp]`.
-/
scoped syntax &"pulse_bound " term:max (colGt &" unfold " "[" ident,* "]")?
  (colGt " [" term,* "]")? : tactic

macro_rules
  | `(tactic| pulse_bound $p $[unfold [$ids,*]]? $[[$ts,*]]?) => do
    let ids := (ids.map (·.getElems)).getD #[]
    let ts := (ts.map (·.getElems)).getD #[]
    `(tactic| scl -generic
        unfold [Params.chi, Params.T, Params.U, Params.g, Params.wf, Params.W,
          Params.eta, Params.c, Params.sigma, Params.zeta, Params.w0, Params.kappa, $ids,*]
        only [Params.B_ge $p, Params.q_ge $p, Params.k_ge $p, Params.k_le $p,
          Params.q_bound $p, $ts,*])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
