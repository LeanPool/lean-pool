/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import LeanPool.Hilbert16.Proof.Certificate.WitnessData

/-!
# Template evaluation and the closed certificate test

Source: `literature/source/verify_template.py`, lines 92–132; DAG node
`D_R02_TemplateProgram`. The literal inputs come from the independent 960-bit witness
in `literature/source/hilbert16_367_roots.json`, via `WitnessData`.

The generic evaluators preserve the checker's multiplication association, increasing-index
summation order, and derivative branches. Every integer primitive, including the 48 guarded
Taylor updates, is reused from `IntervalProgram`. The closed test rejects any unsuccessful
strict-sign test. The finite tuple types enforce the source's lengths 49 and 183.

These definitions assert neither analytic enclosure nor successful acceptance. Those are
the separate obligations `R02_TemplateEnclosure` and `R02_FiniteAcceptance`. No real-number
comparison, external computation, or proof placeholder enters this integer program.
-/

@[expose] public section

namespace Hilbert16.Certificate.TemplateProgram

open IntervalProgram

/-- A term in the interval sum with the common exponential already evaluated. -/
def summand (A E C B : ScaledInterval) (derivative : Bool) : ScaledInterval :=
  let t := mul B E
  let v := mul C (expInterval (neg t))
  if derivative then mul v (sub A t) else v

/-- The checker's `evaluate_f`, in value mode (`false`) or derivative mode (`true`).
Source: `verify_template.py`, lines 99–108. The empty coefficient tuple leaves the
accumulator at `G` or `mul G A`; the final multiplication is performed in either case.
`List.ofFn` followed by `foldl` retains the source order of all rounded operations. -/
def evalF (N : ℕ) (A G : ScaledInterval) (C B : Fin N → ScaledInterval)
    (Z : ScaledInterval) (derivative : Bool) : ScaledInterval :=
  let E := expInterval Z
  let initial := if derivative then mul G A else G
  let total := (List.ofFn (fun i : Fin N ↦ (C i, B i))).foldl (fun total pair ↦
    let t := mul pair.2 E
    let term := mul pair.1 (expInterval (neg t))
    let term := if derivative then mul term (sub A t) else term
    add total term) initial
  mul total (expInterval (mul A Z))

/-- The checker's `evaluate_h`: subtract reflected values, but add reflected derivatives.
Source: `verify_template.py`, lines 110–112. Reflection uses `neg`, which swaps and
negates the endpoints of the entire input interval. -/
def evalH (N : ℕ) (A G : ScaledInterval) (C B : Fin N → ScaledInterval)
    (Z : ScaledInterval) (derivative : Bool) : ScaledInterval :=
  let plus := evalF N A G C B Z derivative
  let reflected := evalF N A G C B (neg Z) derivative
  if derivative then add plus reflected else sub plus reflected

/-- Outward decoding of the fixed parameter `a`.
Source: `verify_template.py`, line 94, and witness field `a`. -/
def aInterval : ScaledInterval := dyadic WitnessData.aRaw

/-- Outward decoding of the fixed parameter `gamma`.
Source: `verify_template.py`, line 94, and witness field `gamma`. -/
def gammaInterval : ScaledInterval := dyadic WitnessData.gammaRaw

/-- The 49 decoded coefficients, with their original indices.
Source: `verify_template.py`, line 95, and witness field `pairs`. -/
def coefficientInterval (i : Fin 49) : ScaledInterval := dyadic (WitnessData.pairRaw i).1

/-- The 49 decoded exponential parameters, with their original indices.
Source: `verify_template.py`, line 95, and witness field `pairs`. -/
def exponentInterval (i : Fin 49) : ScaledInterval := dyadic (WitnessData.pairRaw i).2

/-- Decode a bracket's left endpoint as an interval; it need not be a singleton.
Source: `verify_template.py`, line 119, and witness field `roots`. -/
def leftInterval (k : Fin 183) : ScaledInterval := dyadic (WitnessData.bracketRaw k).1

/-- Decode a bracket's right endpoint as an interval; it need not be a singleton.
Source: `verify_template.py`, line 119, and witness field `roots`. -/
def rightInterval (k : Fin 183) : ScaledInterval := dyadic (WitnessData.bracketRaw k).2

/-- Specialize the generic evaluator to exactly the 49 fixed witness pairs.
Source: `verify_template.py`, lines 94–112. -/
def witnessH (Z : ScaledInterval) (derivative : Bool) : ScaledInterval :=
  evalH 49 aInterval gammaInterval coefficientInterval exponentInterval Z derivative

/-- Strict positivity of all decoded parameter lower endpoints.
Source: `verify_template.py`, lines 96–97. The tuple type already enforces length 49. -/
def parameterOK : Bool :=
  decide (0 < aInterval.1 ∧ 0 < gammaInterval.1) &&
    (List.ofFn (fun i : Fin 49 ↦
      decide (0 < (coefficientInterval i).1 ∧ 0 < (exponentInterval i).1))).all id

/-- The derivative interval at the singleton origin must have strict sign `-1`.
Source: `verify_template.py`, lines 114–116. The bracket tuple enforces length 183. -/
def originOK : Bool :=
  decide (strictSign (witnessH (0, 0) true) = some (-1))

/-- Match all three successful signs before checking the source's two sign equalities.
Source: `verify_template.py`, lines 122–126, totalizing a failed `strict_sign` as rejection.
In particular three `none` results are rejected rather than treated as equal signs. -/
def signsOK (left right derivative : Option ℤ) : Bool :=
  match left, right, derivative with
  | some sL, some sR, some sD => decide (sL = -sR ∧ sD = sR)
  | _, _, _ => false

/-- One bracket test with the preceding decoded right endpoint supplied explicitly.
Source: `verify_template.py`, lines 119–126. The derivative is evaluated on the whole
outward hull `(L.1, U.2)`, and the endpoint-order test retains every weak and strict bound. -/
def bracketOK (previousRight : ℤ) (k : Fin 183) : Bool :=
  let L := leftInterval k
  let U := rightInterval k
  decide (previousRight < L.1 ∧ L.1 ≤ L.2 ∧ L.2 < U.1 ∧ U.1 ≤ U.2 ∧ U.2 < 22 * scale) &&
    signsOK (strictSign (witnessH L false)) (strictSign (witnessH U false))
      (strictSign (witnessH (L.1, U.2) true))

/-- Conjoin all 183 bracket tests in source order, initially using previous right endpoint zero.
Source: `verify_template.py`, lines 117–127. The state carries the last right upper endpoint
and the conjunction so far; a failed test cannot be undone by a later successful one. -/
def bracketsOK : Bool :=
  ((List.ofFn (fun k : Fin 183 ↦ k)).foldl (fun state k ↦
    ((rightInterval k).2, state.2 && bracketOK state.1 k)) ((0 : ℤ), true)).2

/-- The closed integer acceptance test on the complete fixed independent witness.
Source: `verify_template.py`, lines 92–132. All parameter, origin, bracket-order, endpoint-sign,
and whole-bracket derivative-sign tests must succeed. Acceptance is not asserted here. -/
def certificateAccepted : Bool :=
  parameterOK && originOK && bracketsOK

end Hilbert16.Certificate.TemplateProgram
