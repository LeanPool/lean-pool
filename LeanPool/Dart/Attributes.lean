/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public meta import Lean.Util.CollectAxioms
public meta import Lean.Meta.Coe
public meta import Lean.Meta.FunInfo
public import Lean.Exception

/-!
# `dart_*` export attributes

The `@[dart_property]`, `@[dart_ring_theorem]` and `@[dart_metaproperty]` attributes
check the names and axiom dependencies of DaRT declarations. Persistent environment extensions
record each kind of entry for use by export tools.

Based on equational_theories's `EquationalResult.lean` / `export_equations.lean`.
-/

public meta section



namespace DartLean

open Lean Meta

/-- Check that a tagged declaration uses only the standard Lean axioms. -/
def ensureDartAttrSorryFree {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m]
    (attrTag : String) (declName : Name) : m Unit := do
  let axioms ← collectAxioms declName
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{attrTag} declaration `{declName}` uses a disallowed axiom: `{ax}`"

/-- The nonempty decimal suffix after a database declaration's prefix. -/
private def numberedSuffix (stem name : String) : Option String :=
  let suffix := (name.drop stem.length).toString
  if stem.isPrefixOf name && !suffix.isEmpty && suffix.all Char.isDigit then some suffix else none

/-- Whether the last component of `declName` is a database prefix followed by a numeral. -/
def isDartNumberedName (stem : String) (declName : Name) : Bool :=
  match declName with
  | .str _ name => (numberedSuffix stem name).isSome
  | _ => false

/-- Whether the last component of `declName` is a DaRT rule `T<n>` or a further row `T<n>_<k>`. -/
def isDartTheoremName (declName : Name) : Bool :=
  match declName with
  | .str _ name =>
    match name.splitOn "_" with
    | [rule] => (numberedSuffix "T" rule).isSome
    | [rule, row] => (numberedSuffix "T" rule).isSome && row.toNat?.any (· ≥ 2)
    | _ => false
  | _ => false

/-- Throws unless `attrKind` is `global`; `dart_*` attributes are always meant to apply globally,
since they're recorded into an environment extension for later export. -/
def ensureDartAttrGlobal {m : Type → Type} [Monad m] [MonadError m]
    (attrName : Name) (attrKind : AttributeKind) : m Unit :=
  unless attrKind == AttributeKind.global do
    throwError "invalid attribute '{attrName}', must be global"

/-! ## `@[dart_property]` -/

/-- An entry recording a `@[dart_property]`-tagged ring property, for later export. -/
structure DartPropertyEntry where
  /-- The `P<n>` declaration's fully-qualified name. -/
  name : Name
  /-- Name of the file where this declaration was found. -/
  filename : String
  /-- Line number of the declaration, if available. -/
  line : Option Nat
  /-- Whether the declaration is a `SymmetricRingProperty` (rather than a plain `RingProperty`). -/
  symmetric : Bool
  deriving Inhabited

/-- Persistent environment entries for tagged ring properties. -/
initialize dartPropertyExtension :
    SimplePersistentEnvExtension DartPropertyEntry (Array DartPropertyEntry) ←
  registerSimplePersistentEnvExtension {
    name := `dart_property
    addImportedFn := Array.flatMap id
    addEntryFn := Array.push
    -- `dart_property` is applied via an `afterCompilation` attribute on `public` decls, which
    -- may run on an async elaboration branch; `sync` guarantees the entry reliably makes it into
    -- the `.olean`'s exported state regardless of how elaboration was scheduled.
    asyncMode := .sync
  }

/-- Returns the contents of the `dart_property` environment extension. -/
def extractDartProperties {m : Type → Type} [Monad m] [MonadEnv m] :
    m (Array DartPropertyEntry) := do
  return dartPropertyExtension.getState (← getEnv)

/-- Register the attribute that validates and records ring properties. -/
initialize dartPropertyAttr : Unit ←
  registerBuiltinAttribute {
    name := `dart_property
    descr := "mark a ring property for export"
    applicationTime := .afterCompilation
    add := fun declName stx attrKind => do
      ensureDartAttrGlobal `dart_property attrKind
      unless isDartNumberedName "P" declName do
        throwError "@[dart_property] declaration must be named `P<n>` for a numeral `n`, \
          got `{declName}`"
      let info ← getConstInfo declName
      let .defnInfo defVal := info
        | throwError "@[dart_property] may only be applied to a `def`, `{declName}` is not one"
      let symmetric ← MetaM.run' do
        let ty ← whnf defVal.type
        match ty.getAppFn.constName? with
        | some n =>
          if n == .mkStr2 "DartLean" "SymmetricRingProperty" then pure true
          else if n == .mkStr2 "DartLean" "RingProperty" then pure false
          else throwError "@[dart_property] may only be applied to a `RingProperty` or \
              `SymmetricRingProperty`, but `{declName}` has type `{ty}`"
        | none => throwError "@[dart_property] may only be applied to a `RingProperty` or \
            `SymmetricRingProperty`, but `{declName}` has type `{ty}`"
      ensureDartAttrSorryFree "@[dart_property]" declName
      let ctx ← read
      let filename := ctx.fileName
      let line := stx.getPos?.map fun pos => ctx.fileMap.toPosition pos |>.line
      modifyEnv fun env =>
        dartPropertyExtension.addEntry env ⟨declName, filename, line, symmetric⟩
    erase := fun _declName =>
      throwError "can't remove the `dart_property` attribute"
  }

/-! ## `@[dart_ring_theorem]`

Covers DART `logic` rules of the following shape: an implication or equivalence
between two `AND`-conjunctions of `ring_deduced(mode, side, property_number)` facts. A conjunct
(an "atom") is recognized in one of the forms actually used across `DartLean/RingTheorems/*`:

* `P R` — a bare `SymmetricRingProperty` application, DART side `0` (unspecified/non-chiral).
* `P.left R` / `P.right R` — DART side `2` / `3`.
* `P.left R ∨ P.right R` (same `P`) — DART side `4` ("on the left or right", genuinely
  disjunctive, see `project_disjunctive_hypothesis_convention` in memory).
* `head R = v` / `head Rᵐᵒᵖ = v` for a `dartFactSpecs` head (`Ring.jacobson R = ⊥`,
  `globalDimension R = 1`) — DART's `ring_subset_deduced(v, k)` / `ring_dim_deduced(v, side, k)`.
  A dimension is on side `2` for `R`, `3` for `Rᵐᵒᵖ`; a subset's side is part of its id `k`.
* `head R = head' R` for two dimension heads — DART's `ring_dim_deduced(X, side, k)` and
  `ring_dim_deduced(X, side, k')` for one variable `X` (`LOG_000545`).
* `(head R : Set R) = (head' R : Set R)` for two subset heads — DART's `ring_subset_deduced(X, k)`
  and `ring_subset_deduced(X, k')`. A right-side subset (`SUBSET_5`/`7`, `head Rᵐᵒᵖ`) enters as
  `MulOpposite.op ⁻¹' (head Rᵐᵒᵖ : Set Rᵐᵒᵖ)`, the same set seen in `R`.

DART side `1` ("left and right") in `has` mode isn't its own *written* atom shape: it's written as
`P.left R` and `P.right R` appearing as two separate conjuncts of the same clause, e.g. `P94.left R
∧ P94.right R`. Since DART itself never records a `.left`/`.right` pair for the same property as
anything other than one fact (there's no "left and right, but as two separate facts" concept),
`mergeLeftRightPairs` below folds any such pair back into a single atom right after parsing, so the
recorded `hyps`/`concl` always matches DART's own `ring_deduced` encoding one-for-one — a lone
`.left`/`.right` conjunct with no matching partner stays side `2`/`3`. A `has` pair is side `1`; a
`lacks` pair `¬ P.left R ∧ ¬ P.right R` is `lacks` on side `4`, since DART's engine reads `lacks` on
side `1` as `¬ (P.left R ∧ P.right R)` and `lacks` on side `4` as `¬ P.left R ∧ ¬ P.right R`
(`RingApp/datalog/templates/rings/standardfacts.tmpl`). `¬ (P.left R ∧ P.right R)` is written as
that, and recorded as `lacks` on side `1`.

DART's `lacks` mode (`ring_deduced("lacks", side, prop)`) is a `¬` wrapped around any of the
shapes above, e.g. `¬ P R`, `¬ P.left R`, `¬ (P.left R ∨ P.right R)` — `T572` is the reference
example (`P3 R ∧ ¬ P5 R → ¬ P100.left R`). A `¬` is peeled off *before* dispatching on the
shape underneath, so double negation (were DART ever to produce it, which it doesn't) flips twice
rather than being rejected. `mergeLeftRightPairs` only folds a `.left`/`.right` pair when both
conjuncts share the *same* mode — `P.left R ∧ ¬ P.right R` ("has on the left, lacks on the right")
is two separate atoms, not a side-`1` fact, since DART has no single `ring_deduced` call mixing
`has`/`lacks` for one property/side pair.

The declaration is named `T<n>` for DART's `LOG_<n>` (or our own rule `T<n>/LOG.yaml`), or
`T<n>_<k>` (`k ≥ 2`) for a further row `T<n>/LOG_<k>.yaml` of the same entry; the attribute
only checks the name's shape, consumers match it to its row.

Since `RingProperty.left`/`.right` aren't imported into this file (to avoid a cycle with
`RingProperty.lean`, which imports this one), they're matched by manually-built `Name`s rather
than `` `Foo.bar `` literals resolved against an import. -/

/-- Builds a `Name` from its dot-separated string components, e.g. `qualName ["A", "B"] = `A.B`.
Avoids needing an actual import of the referenced declaration (unlike a resolved `` `A.B ``
literal), since `DartLean.RingProperty`'s names aren't available to import here. -/
private def qualName (parts : List String) : Name :=
  parts.foldl Name.mkStr Name.anonymous

private def ringPropertyLeftName : Name := qualName ["DartLean", "RingProperty", "left"]
private def ringPropertyRightName : Name := qualName ["DartLean", "RingProperty", "right"]
private def symmetricRingPropertyToRingPropertyName : Name :=
  qualName ["DartLean", "SymmetricRingProperty", "toRingProperty"]
private def dfunlikeCoeName : Name := qualName ["DFunLike", "coe"]

/-- DART's `side` code for a `ring_deduced` fact, as it shows up in one atom of a
`@[dart_ring_theorem]` statement. `parseAtom` produces `.leftAndRight` only for `¬ (P.left R ∧
P.right R)`; otherwise it is introduced by `mergeLeftRightPairs` folding a `has` `.left`/`.right`
pair for the same property back together, see the module docstring above. -/
inductive DartRuleSide where
  /-- A bare `P R` application (only well-typed for a `SymmetricRingProperty`), DART side `0`. -/
  | unspecified
  /-- `P.left R`, DART side `2`. -/
  | left
  /-- `P.right R`, DART side `3`. -/
  | right
  /-- `P.left R ∧ P.right R` for the same `P` (merged), or `¬ (P.left R ∧ P.right R)`, DART side
  `1`. -/
  | leftAndRight
  /-- `P.left R ∨ P.right R`, or `¬ P.left R ∧ ¬ P.right R` (merged), DART side `4`. -/
  | leftOrRight
  deriving Inhabited, BEq, Repr

/-- Left/right-swapped `side`, used to test whether a `@[dart_ring_theorem]` statement is
symmetric (holds identically with left and right swapped throughout). -/
def DartRuleSide.swap : DartRuleSide → DartRuleSide
  | .left => .right
  | .right => .left
  | s => s

/-- One canonical `R<n>_<suffix>` name and the DART cell it records. -/
structure DartFactSpec where
  /-- The name's suffix, e.g. `jacobson_eq`. -/
  suffix : String
  /-- `true` for a DART dimension (`DIM_<k>`), `false` for a subset (`SUBSET_<k>`). -/
  isDimension : Bool
  /-- The DART id `k`. -/
  dartId : Nat
  /-- The constants the statement may apply to the ring. -/
  heads : List Name
  /-- Whether the statement is about `R<n>ᵐᵒᵖ`. -/
  op : Bool
  /-- For a dimension, its left-hand side as a closed term `fun (R : Type) [Ring R] => …`, used by
  the closure to build value statements no theorem states. -/
  lhsTemplate : Option String := none

/-- The canonical `R<n>_<suffix>` names. DART splits the one-sided subsets into separate types
(`SUBSET_5`/`6` for the singular ideal, `7`/`8` for the socle). -/
def dartFactSpecs : List DartFactSpec :=
  let subset (suffix k heads op) : DartFactSpec := ⟨suffix, false, k, heads, op, none⟩
  let dim (stem k heads) (lhs : String) : List DartFactSpec :=
    let t := s!"fun (R : Type) [Ring R] => {lhs}"
    [⟨s!"{stem}_eq", true, k, heads, false, some t⟩,
     ⟨s!"{stem}_op_eq", true, k, heads, true, some t⟩]
  [subset "jacobson_eq" 1 [qualName ["Ring", "jacobson"]] false,
   subset "units_eq" 2 [qualName ["DartLean", "units"]] false,
   subset "nilpotents_eq" 3 [qualName ["DartLean", "nilpotents"]] false,
   subset "idempotents_eq" 4 [qualName ["DartLean", "idempotents"]] false,
   subset "singularIdeal_op_eq" 5 [qualName ["DartLean", "singularIdeal"]] true,
   subset "singularIdeal_eq" 6 [qualName ["DartLean", "singularIdeal"]] false,
   subset "socle_op_eq" 7 [qualName ["Ring", "socle"]] true,
   subset "socle_eq" 8 [qualName ["Ring", "socle"]] false,
   -- Subset 9 uses the two-sided extension described by `DartLean.zeroDivisors`.
   subset "zeroDivisors_eq" 9 [qualName ["DartLean", "zeroDivisors"]] false,
   -- `IsLocalRing.maximalIdeal` needs a `CommRing`; a noncommutative local ring's unique maximal
   -- ideal is `IsLocalRing.nonunitsIdeal`.
   subset "maximalIdeal_eq" 10
     [qualName ["IsLocalRing", "maximalIdeal"], qualName ["IsLocalRing", "nonunitsIdeal"]] false,
   subset "primeRadical_eq" 11 [qualName ["DartLean", "primeRadical"]] false] ++
  dim "krullDim" 1 [qualName ["DartLean", "ringClassicalKrullDim"]]
    "DartLean.ringClassicalKrullDim R" ++
  dim "length" 2 [qualName ["Module", "length"]] "Module.length R R" ++
  dim "card" 3 [qualName ["Cardinal", "mk"]] "Cardinal.mk R" ++
  dim "globalDimension" 4 [qualName ["globalDimension"]] "globalDimension R" ++
  dim "weakGlobalDim" 5 [qualName ["DartLean", "weakGlobalDim"]] "DartLean.weakGlobalDim R" ++
  dim "udim" 6 [qualName ["DartLean", "udim"]] "DartLean.udim R R" ++
  dim "loewyLength" 7 [qualName ["DartLean", "loewyLengthLeft"]] "DartLean.loewyLengthLeft R"

/-- What one conjunct of a `@[dart_ring_theorem]` clause is about. -/
inductive DartAtomKind where
  /-- DART's `ring_deduced`: the property `propName`. -/
  | property
  /-- DART's `ring_subset_deduced(value, dartId)` / `ring_dim_deduced(value, side, dartId)`:
  `head R = value` for a `dartFactSpecs` head, with `value` the pretty-printed right-hand side. -/
  | fact (isDimension : Bool) (dartId : Nat) (value : String)
  /-- `head R = head' R` for two `dartFactSpecs` heads: DART's `ring_dim_deduced(X, side, dartId)`
  and `ring_dim_deduced(X, side, otherId)` for a variable `X`, one in each clause (`LOG_000545`),
  or the `ring_subset_deduced(X, ·)` pair for two subsets. -/
  | factEq (isDimension : Bool) (dartId otherId : Nat)
  deriving Inhabited, BEq, Repr

/-- One conjunct of a `@[dart_ring_theorem]` clause: what it's about (`kind`, and for a property
which `P<n>`), on which side, and whether it's negated (DART's `lacks` mode, vs. `has`). A
subset's side is part of its `dartId` (`SUBSET_5`/`6` are the right/left singular ideal), so a
subset atom has side `.unspecified`; a dimension atom is `.left` for `head R`, `.right` for
`head Rᵐᵒᵖ`. -/
structure DartTheoremAtom where
  /-- The referenced `P<n>` declaration's fully-qualified name, or `.anonymous` for a subset or
  dimension atom. -/
  propName : Name
  /-- The left or right reading, if any, of this atom. -/
  side : DartRuleSide
  /-- `true` for `¬ P R` etc. (DART's `lacks` mode), `false` for `P R` etc. (`has`). -/
  negated : Bool
  /-- The property or numerical fact expressed by this atom. -/
  kind : DartAtomKind := .property
  deriving Inhabited, BEq, Repr

/-- Opposite-ring IDs for the one-sided subsets in `dartFactSpecs`. -/
private def oppositeSubsetId : Nat → Nat
  | 5 => 6
  | 6 => 5
  | 7 => 8
  | 8 => 7
  | id => id

/-- Swap handedness. One-sided subset atoms encode their side in their IDs. -/
def DartTheoremAtom.swap (a : DartTheoremAtom) : DartTheoremAtom :=
  let kind := match a.kind with
    | .fact false id value => .fact false (oppositeSubsetId id) value
    | .factEq false id otherId => .factEq false (oppositeSubsetId id) (oppositeSubsetId otherId)
    | kind => kind
  { a with side := a.side.swap, kind }

/-- An entry recording a `@[dart_ring_theorem]`-tagged ring theorem, for later export. -/
structure DartRingTheoremEntry where
  /-- The `T<n>`/`T<n>_<k>` declaration's fully-qualified name. -/
  name : Name
  /-- Name of the file where this declaration was found. -/
  filename : String
  /-- Line number of the declaration, if available. -/
  line : Option Nat
  /-- The clause on the left of `→` or `↔`. Check `requiresNontrivial` separately. -/
  hyps : Array DartTheoremAtom
  /-- The conclusion clause: the `AND`-conjunction on the right of `→`, or the right of `↔`. -/
  concl : Array DartTheoremAtom
  /-- `true` for a `↔` (DART `variety = 1`), `false` for a `→` (DART `variety = 0`). -/
  isIff : Bool
  /-- A consumer must establish `Nontrivial R` before using this rule in either direction. -/
  requiresNontrivial : Bool
  /-- Whether left/right swapping preserves the statement's two multisets of atoms.
  DaRT can also register a separate mirror for a rule with a different atom multiset. -/
  symmetric : Bool
  deriving Inhabited

/-- Persistent environment entries for tagged implication and equivalence rules. -/
initialize dartRingTheoremExtension :
    SimplePersistentEnvExtension DartRingTheoremEntry (Array DartRingTheoremEntry) ←
  registerSimplePersistentEnvExtension {
    name := `dart_ring_theorem
    addImportedFn := Array.flatMap id
    addEntryFn := Array.push
    asyncMode := .sync
  }

/-- Returns the contents of the `dart_ring_theorem` environment extension. -/
def extractDartRingTheorems {m : Type → Type} [Monad m] [MonadEnv m] :
    m (Array DartRingTheoremEntry) := do
  return dartRingTheoremExtension.getState (← getEnv)

/-- Whether `inst` is the `Ring` instance synthesis finds for its ring: in a theorem, the binder
`[Ring R]`; for a concrete ring, its own instance. -/
private def isCanonicalRingInst (inst : Expr) : MetaM Bool := do
  let some i ← synthInstance? (← inferType inst) | return false
  isDefEq inst i

/-- If `e` is `P.left R'`/`P.right R'` for our ring variable `Rfv` with its own `Ring` instance,
returns `(P, isLeft)`. -/
private def matchSideAccessor (Rfv : Expr) (e : Expr) : MetaM (Option (Expr × Bool)) := do
  let (fn, args) := e.getAppFnArgs
  unless (fn == ringPropertyLeftName || fn == ringPropertyRightName) && args.size == 3 do
    return none
  unless ← isDefEq args[1]! Rfv do return none
  unless ← isCanonicalRingInst args[2]! do return none
  return some (args[0]!, fn == ringPropertyLeftName)

/-- Extracts the `P<n>` name a property-valued `Expr` refers to, unwrapping a
`SymmetricRingProperty → RingProperty` coercion if present. -/
private def asDartPropName {m : Type → Type} [Monad m] [MonadError m]
    (declName : Name) (e : Expr) : m Name := do
  let e := if e.isAppOfArity symmetricRingPropertyToRingPropertyName 1 then e.appArg! else e
  let .const n _ := e
    | throwError "@[dart_ring_theorem] declaration `{declName}` has an atom whose property isn't \
        a plain `P<n>` constant: `{e}`"
  unless isDartNumberedName "P" n do
    throwError "@[dart_ring_theorem] declaration `{declName}` has an atom about `{n}`, which \
      isn't named `P<n>`"
  return n

/-- `e` with set coercions (`SetLike.coe`) and `MulOpposite.op ⁻¹'` peeled off: what a subset or
dimension statement's side is, up to the coercions its statement may need. -/
def peelFactCoercions : Expr → Expr
  | expression@(.app _ argument) =>
    if expression.getAppFn.isConstOf (qualName ["SetLike", "coe"]) then
      peelFactCoercions argument
    else if expression.isAppOfArity (qualName ["Set", "preimage"]) 4 &&
        (expression.getArg! 2).isAppOfArity (qualName ["MulOpposite", "op"]) 1 then
      peelFactCoercions argument
    else expression
  | expression => expression

/-- Whether every data-valued instance argument of the application `app` is the one instance
synthesis finds (a `Prop`-valued class may be given any proof): a fact must be about the ring's
own structure, not one passed in through an instance argument. -/
def instancesCanonical (app : Expr) : MetaM Bool := do
  let fi ← getFunInfo app.getAppFn
  let args := app.getAppArgs
  for h : i in [0:args.size] do
    if h' : i < fi.paramInfo.size then
      if fi.paramInfo[i].isInstImplicit then
        let ty ← inferType args[i]
        if ← isProp ty then continue
        let some inst ← synthInstance? ty | return false
        unless ← isDefEq args[i] inst do return false
  return true

/-- The universe `u` of a type `R : Type u`. -/
def typeUniverse (R : Expr) : MetaM (Option Level) := do
  let .sort (.succ l) ← whnf (← inferType R) | return none
  return some l

/-- Whether `e`, up to `peelFactCoercions`, is exactly an application of one of `heads` whose
explicit arguments all satisfy `isRing` (the ring the statement is about), with every universe
level that of `ring`'s type and canonical instances (`instancesCanonical`). `Module.length R M`
for `M ≠ R`, `Cardinal.mk R * 0`, or `globalDimension.{v} R` at another universe are not
statements about `R`'s subset or dimension. -/
def isExactFactApp (heads : List Name) (ring : Expr) (isRing : Expr → MetaM Bool) (e : Expr) :
    MetaM Bool := do
  let app := peelFactCoercions e
  let .const n lvls := app.getAppFn | return false
  unless heads.contains n do return false
  let some u ← typeUniverse ring | return false
  for l in lvls do
    unless ← isLevelDefEq l u do return false
  let fi ← getFunInfo app.getAppFn
  let args := app.getAppArgs
  for h : i in [0:args.size] do
    let explicit := if h' : i < fi.paramInfo.size then fi.paramInfo[i].isExplicit else true
    if explicit then
      unless ← isRing args[i] do return false
  instancesCanonical app

/-- The `dartFactSpecs` entry `e` states for the theorem's ring variable `Rfv`: its head applied
to `R` (or, for an `op` entry, to `Rᵐᵒᵖ`) and nothing else, up to coercions (`isExactFactApp`). -/
private def matchFactHead (Rfv : Expr) (e : Expr) : MetaM (Option DartFactSpec) := do
  for spec in dartFactSpecs do
    let isRing : Expr → MetaM Bool := fun a => do
      if spec.op then
        if a.isAppOfArity (qualName ["MulOpposite"]) 1 then isDefEq a.appArg! Rfv else return false
      else isDefEq a Rfv
    if ← isExactFactApp spec.heads Rfv isRing e then return some spec
  return none

/-- Whether `e` is `MulOpposite.op ⁻¹' s`. -/
private def isOpPreimage (e : Expr) : Bool :=
  e.isAppOfArity (qualName ["Set", "preimage"]) 4 && (e.getArg! 2).isAppOfArity (qualName ["MulOpposite", "op"]) 1

/-- Parses `lhs = rhs` (an equation in `ty`) as a subset or dimension atom, if `lhs` is a
`dartFactSpecs` head applied to the theorem's ring: a `fact` atom for a value `rhs`, a `factEq` atom
if `rhs` is another head. Two subsets are equated in `Set R`, a right-side one (about `Rᵐᵒᵖ`) as
`MulOpposite.op ⁻¹' (head Rᵐᵒᵖ : Set Rᵐᵒᵖ)`; two dimensions on the same side. -/
private def parseFactAtom (declName : Name) (Rfv ty lhs rhs : Expr) :
    MetaM (Option DartTheoremAtom) := do
  let some spec ← matchFactHead Rfv lhs | return none
  let side : DartRuleSide :=
    if !spec.isDimension then .unspecified else if spec.op then .right else .left
  let kind ← match ← matchFactHead Rfv rhs with
    | some spec' =>
      unless spec'.isDimension == spec.isDimension do
        throwError "@[dart_ring_theorem] declaration `{declName}` equates `{lhs}` and `{rhs}`, \
          which aren't both dimensions or both subsets"
      if spec.isDimension then
        unless spec'.op == spec.op do
          throwError "@[dart_ring_theorem] declaration `{declName}` equates the dimensions \
            `{lhs}` and `{rhs}`, which aren't on the same side"
      else
        unless ← isDefEq ty (mkApp (mkConst (qualName ["Set"]) [← mkFreshLevelMVar]) Rfv) do
          throwError "@[dart_ring_theorem] declaration `{declName}` equates the subsets `{lhs}` \
            and `{rhs}` in `{ty}`, not in `Set R` (coerce them)"
        for (s, t) in [(spec, lhs), (spec', rhs)] do
          unless s.op == isOpPreimage t do
            throwError "@[dart_ring_theorem] declaration `{declName}` equates the subsets `{lhs}` \
              and `{rhs}`: a subset about `Rᵐᵒᵖ` must enter as `MulOpposite.op ⁻¹' _`, and only it"
      pure (DartAtomKind.factEq spec.isDimension spec.dartId spec'.dartId)
    | none => pure (.fact spec.isDimension spec.dartId (toString (← ppExpr rhs)))
  return some { propName := .anonymous, side, negated := false, kind }

/-- Parses one conjunct of a `@[dart_ring_theorem]` clause into a `DartTheoremAtom`, see the
module docstring above for the recognized shapes. A leading `Not` is peeled off first and flips
`negated` on whatever atom the rest of `e` parses as. -/
private def parseUnnegatedAtom (declName : Name) (Rfv e : Expr) : MetaM DartTheoremAtom := do
  match e.getAppFnArgs with
  | (``Eq, #[ty, lhs, rhs]) =>
    let some atom ← parseFactAtom declName Rfv ty lhs rhs
      | throwError "@[dart_ring_theorem] declaration `{declName}` has an equation `{e}` that isn't \
          a subset or dimension of the theorem's ring (a `dartFactSpecs` head applied to `R` or \
          `Rᵐᵒᵖ`)"
    return atom
  | (``Ne, #[_, lhs, rhs]) =>
    let ty ← inferType lhs
    let some atom ← parseFactAtom declName Rfv ty lhs rhs
      | throwError "@[dart_ring_theorem] declaration `{declName}` has an unsupported inequality `{e}`"
    return { atom with negated := !atom.negated }
  | (``Or, #[a, b]) =>
    let some (pa, la) ← matchSideAccessor Rfv a
      | throwError "@[dart_ring_theorem] declaration `{declName}` has a disjunctive atom `{e}` \
          that isn't `P.left R ∨ P.right R`"
    let some (pb, lb) ← matchSideAccessor Rfv b
      | throwError "@[dart_ring_theorem] declaration `{declName}` has a disjunctive atom `{e}` \
          that isn't `P.left R ∨ P.right R`"
    let na ← asDartPropName declName pa
    let nb ← asDartPropName declName pb
    unless na == nb && la != lb do
      throwError "@[dart_ring_theorem] declaration `{declName}` has a disjunctive atom `{e}` \
        that isn't `P.left R ∨ P.right R` for a single `P`"
    return { propName := na, side := .leftOrRight, negated := false }
  | _ =>
    if let some (p, isLeft) ← matchSideAccessor Rfv e then
      let side : DartRuleSide := if isLeft then .left else .right
      return { propName := ← asDartPropName declName p, side, negated := false }
    else
      -- `DFunLike.coe {F α} {β} [DFunLike F α β] (f : F) (a : α) : β a` has fixed arity 6
      -- (`F, α, β, inst, f, a`), so `f`/`a` sit at indices 4/5 regardless of how many further args
      -- get appended after `a` (as happens here: `β a = [Ring R] → Prop` still needs the ambient
      -- `[Ring R]` instance applied to reach `Prop`, appending a 7th argument).
      let args := e.getAppArgs
      -- The `args.size ≥ 7` check must gate the `args[5]!`/`args[4]!` accesses in a *separate*
      -- nested `if`, not the same `&&` chain: a `do`-block hoists a `←`-bind out of a boolean
      -- expression unconditionally (losing `&&`'s short-circuiting), so combining them would
      -- evaluate `args[6]!` even when `args` is too short to index. Index 6 is the `[Ring R]`
      -- instance, which must be the theorem's own.
      if e.getAppFn.isConstOf dfunlikeCoeName && args.size ≥ 7 then
        if ← isDefEq args[5]! Rfv <&&> isCanonicalRingInst args[6]! then
          let propName ← asDartPropName declName args[4]!
          return { propName, side := .unspecified, negated := false }
        else
          throwError "@[dart_ring_theorem] declaration `{declName}` has an atom `{e}` that isn't \
            a recognized `ring_deduced`-shaped fact (expected `P R`, `P.left R`, `P.right R`, or \
            `P.left R ∨ P.right R`, for the theorem's ring variable)"
      else
        throwError "@[dart_ring_theorem] declaration `{declName}` has an atom `{e}` that isn't a \
          recognized `ring_deduced`-shaped fact (expected `P R`, `P.left R`, `P.right R`, or \
          `P.left R ∨ P.right R`, for the theorem's ring variable)"

private def parseAtom (declName : Name) (Rfv : Expr) : Expr → MetaM DartTheoremAtom
  | .app (.const ``Not _) e' => do
    -- `¬ (P.left R ∧ P.right R)`: DART's `lacks` on side `1`
    if e'.isAppOfArity ``And 2 then
      if let some (pa, la) ← matchSideAccessor Rfv e'.appFn!.appArg! then
        if let some (pb, lb) ← matchSideAccessor Rfv e'.appArg! then
          let na ← asDartPropName declName pa
          if na == (← asDartPropName declName pb) && la != lb then
            return { propName := na, side := .leftAndRight, negated := true }
    let atom ← parseAtom declName Rfv e'
    return { atom with negated := !atom.negated }
  | e => parseUnnegatedAtom declName Rfv e

/-- Splits a clause on its top-level conjunctions and parses each conjunct. -/
private def parseClause (declName : Name) (Rfv : Expr) : Expr → MetaM (Array DartTheoremAtom)
  | .app (.app (.const ``And _) left) right => do
    return (← parseClause declName Rfv left) ++ (← parseClause declName Rfv right)
  | e => do return #[← parseAtom declName Rfv e]

/-- Groups `atoms` by `(propName, kind, negated)` (the atom up to its side), preserving the order
each key first appears in, with the first atom of each group as its representative. Keyed on
`negated` too, not just `propName`: `P.left R ∧ ¬ P.right R` ("has on the left, lacks on the
right") is two separate atoms, not a side-`1` pair — DART has no single `ring_deduced` call mixing
`has`/`lacks` for one property/side, see the module docstring above. -/
private def groupByProp (atoms : Array DartTheoremAtom) :
    Array (DartTheoremAtom × Array DartRuleSide) :=
  atoms.foldl (init := #[]) fun acc atom =>
    let key (a : DartTheoremAtom) := (a.propName, a.kind, a.negated)
    match acc.findIdx? (key ·.1 == key atom) with
    | some i => acc.set! i (acc[i]!.1, acc[i]!.2.push atom.side)
    | none => acc.push (atom, #[atom.side])

/-- Folds a `.left`/`.right` pair for the same property and mode (however far apart they were
written in the clause) back into a single atom — side `1` for `has`, side `4` for `lacks`; see the
module docstring above for why.
Any other repeat of the same `(property, mode)` in one clause (a duplicate side, or three-or-more
atoms) isn't a shape DART ever produces, so it's rejected as ill-formed rather than guessed at. -/
private def mergeLeftRightPairs (declName : Name) (atoms : Array DartTheoremAtom) :
    MetaM (Array DartTheoremAtom) :=
  (groupByProp atoms).mapM fun (atom, sides) =>
    match sides with
    | #[_] => return atom
    | #[.left, .right] | #[.right, .left] =>
      return { atom with side := if atom.negated then .leftOrRight else .leftAndRight }
    | _ => throwError "@[dart_ring_theorem] declaration `{declName}` has {sides.size} atoms \
        about `{atom.propName}` in one clause that aren't a single `.left`/`.right` pair"

/-- Parses the `hyps → concl` or `hyps ↔ concl` body left after peeling `{R} [Ring R]` (and an
optional `[Nontrivial R]`) off a `@[dart_ring_theorem]` declaration's type. -/
private def parseImpliesOrIff (declName : Name) (Rfv : Expr) (body : Expr) :
    MetaM (Array DartTheoremAtom × Array DartTheoremAtom × Bool) := do
  match body.getAppFnArgs with
  | (``Iff, #[lhs, rhs]) =>
    let hyps ← mergeLeftRightPairs declName (← parseClause declName Rfv lhs)
    let concl ← mergeLeftRightPairs declName (← parseClause declName Rfv rhs)
    return (hyps, concl, true)
  | _ =>
    forallBoundedTelescope body (some 1) fun ys concl => do
      unless ys.size == 1 do
        throwError "@[dart_ring_theorem] declaration `{declName}` must state an implication \
          (`→`) or equivalence (`↔`) between ring-property clauses, got `{body}`"
      let hyps ← mergeLeftRightPairs declName (← parseClause declName Rfv (← inferType ys[0]!))
      let concl ← mergeLeftRightPairs declName (← parseClause declName Rfv concl)
      return (hyps, concl, false)

private def nontrivialName : Name := qualName ["Nontrivial"]

/-- Whether `dom` (assumed to be a `forallE`'s binder domain) is `Nontrivial Rfv`. -/
private def isNontrivialDomain (Rfv : Expr) (dom : Expr) : MetaM Bool := do
  let (fn, args) := dom.getAppFnArgs
  if fn == nontrivialName && args.size == 1 then
    isDefEq args[0]! Rfv
  else
    return false

/-- Parses a `@[dart_ring_theorem]` declaration's type into its hypothesis/conclusion clauses and
records whether it's an equivalence and whether it requires `Nontrivial R`. The optional
nontriviality binder must follow `[Ring R]`. -/
private def parseTheoremStatement (declName : Name) (ty : Expr) :
    MetaM (Array DartTheoremAtom × Array DartTheoremAtom × Bool × Bool) :=
  forallBoundedTelescope ty (some 2) fun xs body0 => do
    unless xs.size == 2 do
      throwError "@[dart_ring_theorem] declaration `{declName}` must generalize over a ring \
        variable and a `Ring` instance (as `variable \{R : Type*} [Ring R]` does), got type \
        `{ty}`"
    let Rfv := xs[0]!
    let ity ← inferType xs[1]!
    unless ity.isAppOfArity (qualName ["Ring"]) 1 && ity.appArg! == Rfv do
      throwError "@[dart_ring_theorem] declaration `{declName}` must generalize over `[Ring R]` for \
        its ring variable, got `{ity}`: a rule about every ring, not a narrower class"
    let rty ← whnf (← inferType Rfv)
    unless rty matches .sort (.succ (.param _)) do
      throwError "@[dart_ring_theorem] declaration `{declName}` must state its rule for rings in \
        every universe (`R : Type u` for a universe variable `u`), got `R : {rty}`"
    let requiresNontrivial ← match body0 with
      | .forallE _ domain _ _ => isNontrivialDomain Rfv domain
      | _ => pure false
    let body ← if requiresNontrivial then
      forallBoundedTelescope body0 (some 1) fun _ body => pure body
    else
      pure body0
    let (hyps, concl, isIff) ← parseImpliesOrIff declName Rfv body
    return (hyps, concl, isIff, requiresNontrivial)

private def sortedAtomKeys (a : Array DartTheoremAtom) : Array String :=
  (a.map fun atom =>
    let sideCode : String := match atom.side with
      | .unspecified => "0" | .left => "2" | .right => "3" | .leftAndRight => "1"
      | .leftOrRight => "4"
    let kind : DartAtomKind := match atom.kind with
      | .factEq isDimension left right => .factEq isDimension (min left right) (max left right)
      | kind => kind
    s!"{atom.propName}#{repr kind}#{sideCode}#{atom.negated}").qsort (· < ·)

/-- Whether swapping every atom (see `DartTheoremAtom.swap`) throughout `hyps` and `concl`
reproduces the same clauses (as multisets — order doesn't matter). -/
private def computeSymmetric (hyps concl : Array DartTheoremAtom) : Bool :=
  sortedAtomKeys (hyps.map (·.swap)) == sortedAtomKeys hyps &&
    sortedAtomKeys (concl.map (·.swap)) == sortedAtomKeys concl

/-- Register the attribute that validates and records implication and equivalence rules. -/
initialize dartRingTheoremAttr : Unit ←
  registerBuiltinAttribute {
    name := `dart_ring_theorem
    descr := "mark a ring theorem for export"
    applicationTime := .afterCompilation
    add := fun declName stx attrKind => do
      ensureDartAttrGlobal `dart_ring_theorem attrKind
      unless isDartTheoremName declName do
        throwError "@[dart_ring_theorem] declaration must be named `T<n>` or `T<n>_<k>` for \
          numerals `n` and `k ≥ 2`, got `{declName}`"
      let info ← getConstInfo declName
      -- Accepts `.axiomInfo` as well as `.thmInfo`: in a `module`-header file, a `public`
      -- theorem is exported as an `axiomInfo` placeholder carrying just its type. That doesn't
      -- hinder `ensureDartAttrSorryFree`: `collectAxioms` reads the kernel environment, which keeps
      -- the real proof, and uses precomputed axiom lists for imported declarations.
      unless info matches .thmInfo _ | .axiomInfo _ do
        throwError "@[dart_ring_theorem] may only be applied to a `theorem`, `{declName}` is not \
          one"
      ensureDartAttrSorryFree "@[dart_ring_theorem]" declName
      let (hyps, concl, isIff, requiresNontrivial) ←
        MetaM.run' (parseTheoremStatement declName info.type)
      let propertyNames := (← extractDartProperties).map (·.name)
      for atom in hyps ++ concl do
        unless atom.kind != .property || propertyNames.contains atom.propName do
          throwError "@[dart_ring_theorem] declaration `{declName}` references `{atom.propName}`, \
            which isn't (yet) a `@[dart_property]`-tagged declaration in scope"
      let ctx ← read
      let filename := ctx.fileName
      let line := stx.getPos?.map fun pos => ctx.fileMap.toPosition pos |>.line
      let symmetric := computeSymmetric hyps concl
      modifyEnv fun env =>
        dartRingTheoremExtension.addEntry env
          { name := declName, filename, line, hyps, concl, isIff, requiresNontrivial, symmetric }
    erase := fun _declName =>
      throwError "can't remove the `dart_ring_theorem` attribute"
  }

/-! ## `@[dart_metaproperty]`

Covers DART's `has_metaproperty` facts: a proof `MP<k>_P<n> : MP<k> P<n>` that ring property
`P<n>` satisfies meta-property `MP<k>`, or a refutation `not_MP<k>_P<n> : ¬ MP<k> P<n>`. The
`k`, `n`, and polarity in the statement must match the declaration's name. A proof must hold at
every universe (`MP<k>.{u}` for a universe parameter `u`), since `MP<k>.{0} P<n>` only covers
rings in `Type`; a refutation at any single universe already refutes DART's claim.

Since `RingMetaProperty` isn't imported into this file (it imports most of Mathlib's ring theory),
its name is built manually, like `RingProperty.left`/`.right` above. -/

private def ringMetaPropertyName : Name := qualName ["DartLean", "RingMetaProperty"]

/-- An entry recording a `@[dart_metaproperty]`-tagged meta-property result, for later
export. -/
structure DartMetaPropertyEntry where
  /-- The `MP<k>_P<n>`/`not_MP<k>_P<n>` declaration's fully-qualified name. -/
  name : Name
  /-- Name of the file where this declaration was found. -/
  filename : String
  /-- Line number of the declaration, if available. -/
  line : Option Nat
  /-- The `MP<k>` declaration's fully-qualified name. -/
  metaPropName : Name
  /-- The `P<n>` declaration's fully-qualified name. -/
  propName : Name
  /-- `true` for `MP<k> P<n>` (DART `has_metaproperty: true`), `false` for `¬ MP<k> P<n>`. -/
  holds : Bool
  deriving Inhabited

/-- Persistent environment entries for tagged metaproperty results. -/
initialize dartMetaPropertyExtension :
    SimplePersistentEnvExtension DartMetaPropertyEntry (Array DartMetaPropertyEntry) ←
  registerSimplePersistentEnvExtension {
    name := `dart_metaproperty
    addImportedFn := Array.flatMap id
    addEntryFn := Array.push
    asyncMode := .sync
  }

/-- Returns the contents of the `dart_metaproperty` environment extension. -/
def extractDartMetaProperties {m : Type → Type} [Monad m] [MonadEnv m] :
    m (Array DartMetaPropertyEntry) := do
  return dartMetaPropertyExtension.getState (← getEnv)

/-- Splits a `@[dart_metaproperty]` declaration name `MP<k>_P<n>` (resp. `not_MP<k>_P<n>`)
into `(k, n, holds)` with `holds = true` (resp. `false`). -/
def parseDartMetaPropertyName (declName : Name) : Option (String × String × Bool) := do
  let .str _ name := declName | none
  let (holds, parts) := match name.splitOn "_" with
    | "not" :: rest => (false, rest)
    | parts => (true, parts)
  let [metaproperty, property] := parts | none
  return (← numberedSuffix "MP" metaproperty, ← numberedSuffix "P" property, holds)

/-- The last component of `n`, or `""` if it doesn't have one. -/
private def lastComponent (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => ""

/-- Register the attribute that validates and records metaproperty results. -/
initialize dartMetaPropertyAttr : Unit ←
  registerBuiltinAttribute {
    name := `dart_metaproperty
    descr := "mark a ring meta-property result for export"
    applicationTime := .afterCompilation
    add := fun declName stx attrKind => do
      ensureDartAttrGlobal `dart_metaproperty attrKind
      let some (k, n, holds) := parseDartMetaPropertyName declName
        | throwError "@[dart_metaproperty] declaration must be named `MP<k>_P<n>` or \
            `not_MP<k>_P<n>` for numerals `k`, `n`, got `{declName}`"
      let info ← getConstInfo declName
      -- `.axiomInfo` for the same reason as `@[dart_ring_theorem]`, see there.
      unless info matches .thmInfo _ | .axiomInfo _ do
        throwError "@[dart_metaproperty] may only be applied to a `theorem`, `{declName}` is \
          not one"
      ensureDartAttrSorryFree "@[dart_metaproperty]" declName
      let expected := if holds then s!"MP{k} P{n}" else s!"¬ MP{k} P{n}"
      let shapeError : MessageData := m!"@[dart_metaproperty] declaration `{declName}` must \
        state `{expected}`, got{indentExpr info.type}"
      let (body, negated) := match info.type.getAppFnArgs with
        | (``Not, #[e]) => (e, true)
        | _ => (info.type, false)
      unless negated != holds do
        throwError shapeError
      -- `MP P` is `DFunLike.coe MP P`, of fixed arity 6 (see `parseAtom` above).
      unless body.isAppOfArity dfunlikeCoeName 6 do
        throwError shapeError
      let args := body.getAppArgs
      let .const mpName [mpLevel] := args[4]!
        | throwError shapeError
      let mpInfo ← getConstInfo mpName
      unless mpInfo.type.isConstOf ringMetaPropertyName do
        throwError "@[dart_metaproperty] declaration `{declName}` is about `{mpName}`, which \
          isn't a `RingMetaProperty`"
      unless lastComponent mpName == s!"MP{k}" do
        throwError shapeError
      let propName ← asDartPropName declName args[5]!
      unless lastComponent propName == s!"P{n}" do
        throwError shapeError
      unless (← extractDartProperties).any (·.name == propName) do
        throwError "@[dart_metaproperty] declaration `{declName}` references `{propName}`, \
          which isn't (yet) a `@[dart_property]`-tagged declaration in scope"
      if holds && !mpLevel.isParam then
        throwError "@[dart_metaproperty] declaration `{declName}` proves `{mpName}` only at \
          universe `{mpLevel}`; it must hold at every universe (`{mpName}.\{u}` for a universe \
          parameter `u`)"
      let ctx ← read
      let filename := ctx.fileName
      let line := stx.getPos?.map fun pos => ctx.fileMap.toPosition pos |>.line
      modifyEnv fun env =>
        dartMetaPropertyExtension.addEntry env
          ⟨declName, filename, line, mpName, propName, holds⟩
    erase := fun _declName =>
      throwError "can't remove the `dart_metaproperty` attribute"
  }

end DartLean
