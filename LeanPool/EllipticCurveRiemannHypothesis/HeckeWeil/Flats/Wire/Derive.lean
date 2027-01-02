/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Wire.Bus

/-! # The `derive_bus` command -/

namespace OAI.NumberTheory.HeckeWeil.Flats

open Lean Elab

public meta section

/-- `bus_range% f` elaborates to the codomain of the non-dependent function `f`. -/
scoped elab "bus_range% " f:term : term => do
  let e ← Term.elabTerm f none
  let ty ← Meta.whnf (← Meta.inferType e)
  unless ty.isForall && !ty.bindingBody!.hasLooseBVars do throwError "expected function type"
  instantiateMVars ty.bindingBody!

/-- The `derive_bus` command, deriving `Bus` and finiteness instances for a type; `only` selects
which kind. -/
scoped syntax (name := deriveBus) "derive_bus " term (" only " ident)? : command

open Command

/-- Bounded recursion implementing `bundleSyntax`; the first argument limits the depth. -/
def bundleSyntaxAux (recursionLimit : Nat) (p t h : Term) (fields : Array Ident) : CommandElabM
    (Term × Array Term × Array Term) :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    if hsize : fields.size = 1 then
      let f := fields[0]
      return (← `(($p).$f:ident), #[t], #[h])
    if fields.isEmpty then throwError "derive_bus: no fields"
    let m := fields.size / 2
    let (a, x, r) ← bundleSyntaxAux bound p (← `(($t).1)) (← `(Cost.fst $h)) (fields.extract 0 m)
    let (b, y, s) ← bundleSyntaxAux bound p (← `(($t).2)) (← `(Cost.snd $h)) (fields.extract m)
    return (← `(($a, $b)), x ++ y, r ++ s)

/-- Builds the syntax describing a bundle of the given fields, within a fixed recursion bound. -/
def bundleSyntax (p t h : Term) (fields : Array Ident) : CommandElabM
    (Term × Array Term × Array Term) :=
  bundleSyntaxAux 1000000000 p t h fields
/-- Elaborator of `derive_bus`, deriving bus and finiteness instances for a type according to the
chosen mode. -/
@[command_elab deriveBus]
def elabDeriveBus : CommandElab := fun stx => do
  let `(derive_bus $ty $[only $mode]?) := stx | throwUnsupportedSyntax
  let mode := (mode.map (·.getId.eraseMacroScopes)).getD `all
  unless [`all, `bus, `finite].contains mode do throwError "expected bus/finite/all"
  let name ← runTermElabM fun _ => do
    let e ← instantiateMVars (← Term.elabType ty)
    let some name := e.getAppFn.constName? | throwError "expected structure type"
    return name
  let some info := getStructureInfo? (← getEnv) name | throwError "not structure"
  let fields := info.fieldNames.map mkIdent
  let p := mkIdent (← MonadQuotation.addMacroScope `p)
  let t := mkIdent (← MonadQuotation.addMacroScope `t)
  let h := mkIdent (← MonadQuotation.addMacroScope `h)
  let (pair, args, proofs) ← bundleSyntax p t h fields
  let enc ← `(fun $p:ident : $ty => $pair)
  let prod ← `((bus_range% $enc))
  let dec ← `(fun $t:ident : $prod => (⟨$args,*⟩ : $ty))
  let eqv ← `(Equiv.mk $enc $dec (fun _ => rfl) (fun _ => rfl))
  let named (suffix : String) :=
    mkIdent <| (`_root_ ++ name) ++ Name.mkSimple suffix
  elabCommand (← `(
    instance $(named "bus"):ident : Bus $ty := Bus.equiv $eqv))
  let omitVars ← runTermElabM fun _ => do
    let t ← Term.elabType ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let t ← instantiateMVars t
    let bus ← Meta.synthInstance (mkApp (mkConst ``Bus) t)
    let used ← (collectFVars (collectFVars {} t) bus).addDependencies
    let mut binders : Array (TSyntax [`ident, ``Parser.Term.instBinder]) := #[]
    for (_, var) in (← read).sectionFVars do
      unless used.fvarSet.contains var.fvarId! do
        let decl ← var.fvarId!.getDecl
        let binder ← if decl.binderInfo.isInstImplicit then do
          let type ← PrettyPrinter.delab decl.type
          pure (← `(Parser.Term.instBinder| [$type])).raw
        else
          pure (mkIdent decl.userName).raw
        binders := binders.push ⟨binder⟩
    return binders
  let elabLemma (declaration : TSyntax `command) := do
    if omitVars.isEmpty then
      elabCommand declaration
    else
      elabCommand (← `(command| omit $omitVars* in
        $declaration:command))
  elabLemma (← `(
    @[oom_hint] lemma $(named "bus_width"):ident :
      width $ty = width $prod := rfl))
  elabLemma (← `(
    @[wire_rule] lemma $(named "bus_mk"):ident :
      Gates $dec 0 := Cost.own $prod))
  for f in fields, pf in proofs do
    elabLemma (← `(
      @[wire_rule] lemma $(named ("bus_proj_" ++ toString f.getId)):ident :
        Gates (fun $p:ident : $ty => ($p).$f:ident) 0 :=
        let $h:ident : Cost (.own $ty) $enc 0 := Cost.own $ty
        $pf))
  if mode != `bus then
    elabCommand (← `(
      instance $(named "bus_pin"):ident : Finite (Pin $ty) :=
        inferInstanceAs (Finite (Pin $prod))))
    elabCommand (← `(
      instance $(named "bus_finite"):ident : Finite $ty := Bus.finite $ty))
  if mode == `all then
    elabCommand (← `(
      instance $(named "bus_ready"):ident : Ready $ty :=
        Ready.equiv $eqv))

end
end OAI.NumberTheory.HeckeWeil.Flats
