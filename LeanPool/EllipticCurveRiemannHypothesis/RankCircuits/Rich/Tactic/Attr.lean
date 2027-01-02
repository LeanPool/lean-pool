/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.LegalTactic

/-! # Attributes and rule database of the rich tactic -/

public meta section

namespace OAI.NumberTheory.RankCircuits.NSA.RichMeta
open Lean Meta Elab

initialize registerTraceClass `NSA.rich
initialize registerTraceClass `NSA.rich.match
initialize registerTraceClass `NSA.rich.search

/-- Predicate roles; by default "ordinary" (side condition). -/
inductive Kind where
  /-- P f where f : (i : I) → … -/
  | family
  /-- Always δ-reduce, e.g. RewardOn. -/
  | reduce
  deriving BEq, Inhabited

/-- Rigid or wildcard head. -/
inductive Head where
| symbol (fn : Name)
| var (id : FVarId)
| idx  -- identity
| forallE
| lambda
| any
deriving BEq, Hashable, Inhabited

export LegalMeta (betaHead)

/-- The head symbol key of an expression used to index rules, optionally recognising the bound index
variable. -/
def key (e : Expr) (index := false) : Head :=
match e.getAppFn with
| .const n _ => .symbol n
| .fvar id => .var id
| .bvar 0 => if index then .idx else .any
| .lam .. => .lambda
| .forallE .. => .forallE
| _ => .any

/-- Cheap lookup key for family and side rules. For family rules, also
record a flag for a point expression syntactically free of the index;
skip it for patterns showing index dependence. -/
structure Pattern where
  /-- The name of the predicate that the pattern matches. -/
  pred : Name
  /-- The head of the point expression in the pattern. -/
  point : Head
  /-- For `familyPattern`, spelling has no bvar occurrence of index. -/
  constantValue : Bool := false
  deriving Inhabited

/-- Candidate index. -/
abbrev Rules (α : Type) := PersistentHashMap (Name × Head) (List (Pattern × Nat × α))

variable {α : Type}

/-- Inserts a rule with its priority into the rule map, keyed by the pattern's predicate and point
head. -/
def Rules.add (s : Rules α) (p : Pattern) (priority : Nat) (a : α) : Rules α :=
  let k := (p.pred,p.point)
  s.insert k ((p,priority,a) :: (s.find? k).getD [])

/-- The rules matching a pattern's predicate and point head, together with those whose point is a
wildcard. -/
def Rules.find (s : Rules α) (p : Pattern) : List (Pattern × Nat × α) :=
  let exact := (s.find? (p.pred,p.point)).getD []
  let all := if p.point == .any then exact
    else exact ++ (s.find? (p.pred,.any)).getD []
  if p.constantValue then all else all.filter (!·.1.constantValue)

/-- Attribute tables, shared through a scoped environment extension. -/
structure Database where
  /-- The kind recorded for each predicate name. -/
  predKind : NameMap Kind := {}
  /-- User-tagged for δ at family heads. -/
  unfold : NameSet := {}
  /-- The table of family rules, mapping to rule names. -/
  family : Rules Name := {}
  /-- The map recording for a name its pullback rule name and a natural number. -/
  pull : NameMap (Name × Nat) := {}
  /-- The map from a name to the name of its legality rule. -/
  legal : NameMap Name := {}
  /-- Side condition rules. Index by last argument (if any). -/
  side : Rules Name := {}
  deriving Inhabited

/-- A database entry of the tactic: a predicate, unfolding, rule, side rule, pull or legality
declaration. -/
inductive Entry where
| pred (p : Name) (k : Kind)
| unfold (f : Name)
| rule (p : Pattern) (n : Name) (prio : Nat)
| side (p : Pattern) (n : Name) (prio : Nat)
| pull (p n : Name) (premise : Nat)
| legal (p n : Name)
deriving Inhabited

/-- The environment extension storing the `Database` of rules used by the `rich` tactic. -/
initialize ext : SimpleScopedEnvExtension Entry Database ← registerSimpleScopedEnvExtension {
initial := {}
addEntry := fun s e => match e with
   | .pred p k => { s with predKind := s.predKind.insert p k }
   | .unfold f => { s with unfold := s.unfold.insert f }
   | .rule p n r => { s with family := s.family.add p r n }
   | .side p n r => { s with side := s.side.add p r n }
   | .pull p n i => { s with pull := s.pull.insert p (n,i) }
   | .legal p n => { s with legal := s.legal.insert p n }
}

/-- The pattern of a family goal: predicate, key of the point, and whether the point is constant in
the index. -/
def familyPattern (pred : Name) (point : Expr) : Pattern :=
  ⟨pred,key point true,!(point.hasLooseBVar 0)⟩

/-- The pattern of a side condition, keyed by the head of the argument of its type. -/
def sidePattern (pred : Name) (type : Expr) : MetaM Pattern := do
  let k ← if let .app _ x := type then do pure <| key (← betaHead x)
    else pure .any
  return { pred, point := k }

/-- Bounded recursion implementing `predHead`; the first argument limits the depth. -/
def predHeadAux (recursionLimit : Nat) (db : Database) (e : Expr) : MetaM Expr :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 => withIncRecDepth do
    let t ← betaHead e
    if t.isAppOfArity ``autoParam 2 || t.isAppOfArity ``optParam 2
        || t.isAppOfArity ``outParam 1 || t.isAppOfArity ``semiOutParam 1 then
      return ← predHeadAux bound db (t.getArg! 0)
    if let some n := t.getAppFn.constName? then
      if db.predKind.find? n == some .reduce then
        let some f ← delta? t | throwError "failed to reduce rich predicate {n}"
        return ← predHeadAux bound db f
    return t

/-- δ-reduce on predicate head wrappers. Also works on open terms. -/
def predHead (db : Database) (e : Expr) : MetaM Expr :=
  predHeadAux 1000000000 db e
/-- The parsed conclusion of a rule: a number, its type, whether it concerns a family, and its
pattern. -/
structure Conclusion where
  /-- The natural number recorded for the parsed conclusion. -/
  num : Nat
  /-- The type expression of the parsed conclusion. -/
  type : Expr
  /-- The Boolean flag telling whether the conclusion concerns a family. -/
  family : Bool
  /-- The pattern extracted from the conclusion. -/
  pat : Pattern
  deriving Inhabited

/-- Bounded recursion implementing `body`; the first argument limits the depth. -/
def bodyAux (recursionLimit : Nat) (db : Database) (e : Expr) (n : Nat) : MetaM (Nat × Expr) :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 =>
   withIncRecDepth do
    let t ← predHead db e
    if t.isForall then bodyAux bound db t.bindingBody! (n+1) else return (n,t)

/-- Runs `bodyAux` with a large fuel bound on the expression `e`. -/
def body (db : Database) (e : Expr) (n := 0) : MetaM (Nat × Expr) :=
  bodyAux 1000000000 db e n
/-- Analyze a rule: strip binders; index by conclusion. For family
rules (predicate classified via `rich_pred`), apply the family argument
to a fresh index; βζ at head. Note: the goal-directed search normalizes
some projections too (`family?`), but here we rely on syntax. -/
def parse? (db : Database) (type : Expr) : MetaM (Option Conclusion) := do
  let (num,t) ← body db type
  let some p := t.getAppFn.constName? | return none
  if db.predKind.find? p == some .family then
    let .app _ x := t | return none
    let b ← betaHead (mkApp (x.liftLooseBVars 0 1) (.bvar 0))
    return some ⟨num,t,true,familyPattern p b⟩
  return some ⟨num,t,false,← sidePattern p t⟩

/-- Registers an attribute that adds the computed database entry to the environment extension. -/
def registerAttr (attrName : Name) (descr : String)
    (k : Name → Syntax → Database → MetaM Entry) : IO Unit :=
  registerBuiltinAttribute {
    name := attrName
    descr
    add := fun n stx kind => do
      ensureAttrDeclIsPublic attrName n kind
      ext.add (← (k n stx (ext.getState (← getEnv))).run') kind
  }

initialize
  registerAttr `rich_pred
    "rich tactic: predicate on families (family argument last)"
    fun n _ _ => return .pred n .family
initialize
  registerAttr `rich_reduce
    "rich tactic: always δ-reduce predicate"
    fun n _ _ => return .pred n .reduce
initialize
  registerAttr `rich_unfold
    "rich tactic: also try unfolding at body of family"
    fun n _ _ => return .unfold n

initialize
  registerAttr `rich
    "rich tactic: rule concluding a family predicate"
    fun n stx db => do
      let some c ← parse? db (← getConstInfo n).type
        | throwError "not a rich rule"
      unless c.family do throwError "not a rich family predicate: {c.pat.pred}"
      return .rule c.pat n (← Attribute.Builtin.getPrio stx)

initialize
  registerAttr `rich_side
    "rich tactic: rule solving side conditions"
    fun n stx db => do
      let some c ← parse? db (← getConstInfo n).type
        | throwError "not a side rule"
      if c.family then throwError "rich family predicate: {c.pat.pred}"
      return .side c.pat n (← Attribute.Builtin.getPrio stx)

initialize
  registerAttr `rich_pull
    "rich tactic: lemma for reindexing a local fact, first premise of that family predicate"
    fun n _ db => do
      let type := (← getConstInfo n).type
      let some c ← parse? db type
        | throwError "not a pull rule"
      unless c.family do throwError "not a rich family predicate: {c.pat.pred}"
      let mut t := type
      for i in [:c.num] do
        t ← predHead db t
        if (← predHead db t.bindingDomain!).getAppFn.constName? == some c.pat.pred then
          return .pull c.pat.pred n i
        t := t.bindingBody!
      throwError "missing source premise for {c.pat.pred}"

initialize
  registerAttr `rich_legal
    "rich tactic: last binder proves family predicate; yields Legal"
    fun n _ db => do
      let type := (← getConstInfo n).type
      let mut t := type
      let mut p := none
      for _ in [:(← body db type).1] do
        t ← predHead db t
        p := some t.bindingDomain!
        t := t.bindingBody!
      let some p₀ := p | throwError "missing premise"
      if let some pred := (← predHead db p₀).getAppFn.constName? then
        if db.predKind.find? pred == some .family then
          return .legal pred n
      throwError "missing family predicate premise"

end OAI.NumberTheory.RankCircuits.NSA.RichMeta
