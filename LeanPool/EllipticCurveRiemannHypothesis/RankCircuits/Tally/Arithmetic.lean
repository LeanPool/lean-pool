/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.Pre
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.NSA
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Cash.NSA

/-! # Tally arithmetic tactics -/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tally

open Lean Meta Elab Tactic
open Parser.Tactic (optConfig)

/-- `cash` with tally-preprocessing of inputs and target.
Options also `-products` (don't distribute summands), `-sort`, `-square`,
`+side` (return side conditions), `+prob` (assume unit mass). -/
scoped syntax (name := tallyCash) &"tally_cash" optConfig (ppSpace &"only")?
  (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")? (colGt &" over " term:max)? : tactic

/-- `trop` with tally-preprocessing of inputs and target.
Additional options as in `tally_cash`. -/
scoped syntax (name := tallyTrop) &"tally_trop" optConfig
  (ppSpace &"over" ppSpace term:max)? (ppSpace &"only")? (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")? : tactic

/-- `rtrop` with tally-preprocessing of inputs and target.
Additional options as in `tally_cash`. -/
scoped syntax (name := tallyRTrop) &"tally_rtrop" optConfig
  (ppSpace &"only")? (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")? : tactic

namespace Engine.Pre

/-- The configuration for `tally_cash`, extending the cash configuration with tally options. -/
structure CashConfig extends Cash.Config, Options where

/-- The configuration for `tally_trop`, extending the tropic configuration with tally options. -/
structure TropConfig extends toTropic : Tropic.Config, Options where

/-- Elaborates the configuration options of the `tally_cash` tactic into a `CashConfig`. -/
declare_config_elab elabCash CashConfig
/-- Elaborates the configuration options of the `tally_trop` tactic into a `TropConfig`. -/
declare_config_elab elabTrop TropConfig

/-- The elaborator of the `tally_cash` tactic. -/
@[tactic tallyCash]
def evalCash : Tactic
  | `(tactic| tally_cash $cfg:optConfig $[only%$o]? $[[$args,*]]?
              $[unfold [$us,*]]? $[over $k]?) =>
    withMainContext do
      let g ← getMainGoal
      let cfg ← elabCash cfg
      let k ← k.mapM elabField
      let us ← Cash.resolveUnfold (us.map (·.getElems) |>.getD #[])
      let solver : Solver := fun goal input =>
        Cash.proveMeta goal cfg.toConfig input false (us.insert ``moderateRes) k
      finish g solver cfg.toOptions { zetaDelta := cfg.zeta, «unfold» := us }
        (args.map (·.getElems) |>.getD #[]) o.isNone
  | _ => throwUnsupportedSyntax

/-- The tactic driver that elaborates the configuration and runs the tropical solver on the main
goal. -/
def runTrop (cfg : Syntax) (hook : Tropic.Parse.Hook) (k : Option Term) (auto : Bool)
    (args : Array Term) (unfoldIds : Array Ident) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    let cfg ← elabTrop cfg
    let k ← k.mapM elabField
    let us ← Cash.resolveUnfold unfoldIds
    let solver : Solver := fun goal input =>
      withNewMCtxDepth <| Tropic.proveMeta hook cfg.toTropic false goal k input
    finish g solver cfg.toOptions { zetaDelta := cfg.zetaDelta, «unfold» := us } args auto

/-- The elaborator for the `tally_trop` tactic syntax. -/
@[tactic tallyTrop]
def evalTrop : Tactic
  | `(tactic| tally_trop $cfg:optConfig $[over $k]? $[only%$o]? $[[$args,*]]? $[unfold [$us,*]]?) =>
    runTrop cfg {} k o.isNone
      (args.map (·.getElems) |>.getD #[]) (us.map (·.getElems) |>.getD #[])
  | _ => throwUnsupportedSyntax

/-- The elaborator for `tally_rtrop`, running the tropical solver with the `NSA.RTrop` hook over
hyperreals. -/
@[tactic tallyRTrop]
def evalRTrop : Tactic
  | `(tactic| tally_rtrop $cfg:optConfig $[only%$o]? $[[$args,*]]? $[unfold [$us,*]]?) => do
    runTrop cfg NSA.RTrop.hook (some (← `(NSA.Hy Real))) o.isNone
      (args.map (·.getElems) |>.getD #[]) (us.map (·.getElems) |>.getD #[])
  | _ => throwUnsupportedSyntax

end Engine.Pre
end OAI.NumberTheory.RankCircuits.Tally
