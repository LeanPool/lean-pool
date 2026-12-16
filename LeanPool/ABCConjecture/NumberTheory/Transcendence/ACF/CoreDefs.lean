/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.ACF.Defs
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Finite

/-! # Proof search for algebraically closed fields -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.ACF
open Effective

noncomputable section

/-- Symbolic map of represented types, from a base scene onward.
Input conventions for this argument are different from Pi representation:
here the input must be *symbolically* given itself. -/
def sym {w : World} {X Y : Type} [SRep w X] [SRep w Y]
    (Γ : Scene w) (f : X → Y) : ETask :=
  ALL (δ : Scene w) (x : X), arity (Γ.push δ) ⟶ₑ sd (Γ.push δ) x ⟶ₑ sd (Γ.push δ) (f x)

/-- Effectivity of the logical operations on symbolic tasks over an algebraically closed field.
-/
class Logic : Prop where
  static : Can (ALL (w : World) (Γ : Scene w), INPUT p : Prop, sd Γ p)
  sd_not : Can (ALL (w : World) (Γ : Scene w) (p : Prop), sd Γ p ⟶ₑ sd Γ (¬p))
  sd_and : Can (ALL (w : World) (Γ : Scene w) (p q : Prop),
    sd Γ p ⟶ₑ sd Γ q ⟶ₑ sd Γ (p ∧ q))
  sd_exists_tuple : Can (ALL (w : World) (Γ : Scene w), INPUT n : ℕ,
    ALL P : (Fin n → w.K) → Prop, arity Γ ⟶ₑ sym Γ P ⟶ₑ sd Γ (∃ x, P x))
  sd_var : Can (ALL (w : World) (Γ : Scene w), INPUT i, sd Γ (Γ.vars i))
  sd_zero : Can (ALL (w : World) (Γ : Scene w), sd Γ (0 : w.K))
  sd_one : Can (ALL (w : World) (Γ : Scene w), sd Γ (1 : w.K))
  sd_const : Can (ALL (w : World) (Γ : Scene w), INPUT a, sd Γ (w.ι a))
  eq_elem : Can (ALL w : World, equality w w.K)
  sd_add : Can (ALL (w : World) (Γ : Scene w) (x y : w.K),
    sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (x + y))
  sd_mul : Can (ALL (w : World) (Γ : Scene w) (x y : w.K),
    sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (x * y))
  identify : Can (ALL (w : World) (Γ : Scene w) (x : w.K),
    arity Γ ⟶ₑ sym Γ (fun y => x = y) ⟶ₑ sd Γ x)

attribute [effect 0] Logic.static
attribute [effect] Logic.sd_not Logic.sd_and Logic.sd_var Logic.sd_zero Logic.sd_one
  Logic.sd_const Logic.eq_elem Logic.sd_add Logic.sd_mul

end

/-! ## Tactic -/

namespace Solver
open Lean Meta
open OAI.NumberTheory.Transcendence.Effective.Tactic
open OAI.NumberTheory.Transcendence.Effective.Tactic.Search

lemma via (s : EEnv) (e : EProg) (w : World) (X : Type) [SRep w X] (Γ : Scene w)
    (x y : X) (h : Runs s e (sd Γ y)) (he : y = x) :
    Runs s e (sd Γ x) := he ▸ h

meta section

/-- The elaborated arguments of a symbolic derivation task. -/
structure Shape where
  /-- The expression for the algebraically closed field together with its coefficient embedding.
  -/
  w : Expr
  /-- The expression for the type of the value to be represented. -/
  X : Expr
  /-- The expression for the symbolic representation instance on the target type. -/
  inst : Expr
  /-- The expression for the scene of currently available field elements. -/
  scene : Expr
  /-- The expression for the value to be represented in the scene. -/
  val : Expr

/-- Reconstruct the symbolic derivation task from its elaborated arguments. -/
def Shape.task (t : Shape) :=
  mkApp5 (mkConst ``sd) t.w t.X t.inst t.scene t.val

/-- Read the five arguments of a task already known to have head `sd`. -/
def shape (A : Expr) : Shape :=
  ⟨A.getArg! 0, A.getArg! 1, A.getArg! 2, A.getArg! 3, A.getArg! 4⟩

/-- Reduce a task until its symbolic derivation head is visible, then read the arguments. -/
def getShape (A : Expr) : MetaM Shape := withDefault do
  let some t ← whnfUntil A ``sd | throwError "expected sd"
  return shape t

/-- Try to unfold the symbolic representation instance into its underlying task. -/
def Shape.raw? (t : Shape) : MetaM (Option Expr) := withDefault do
  let i ← whnf t.inst
  unless i.isAppOfArity ``SRep.mk 4 do return none
  return some <| (mkApp2 (i.getArg! 2) t.scene t.val).headBeta

/-- The discrimination tree key for symbolic derivation tasks. -/
def root : DiscrTree.Key := .const ``sd 5

/-- Partition the effective rules into symbolic derivation rules and the remaining rules. -/
def separate (rules : RuleTree) : RuleTree × RuleTree :=
  if let some trie := rules.root.find? root then
    let s : RuleTree := {}
    ({ root := rules.root.erase root }, { root := s.root.insert root trie })
  else (rules, {})

/-- Look up rules whose encoded discrimination tree key matches the target task. -/
def candidates (rules : RuleTree) (A : Expr) : MetaM (Array Rule) := do
  let path ← Index.encode { locals := ← getLCtx, pattern := false } A
  return (Index.lookup rules path).mergeSort Rule.before

/-- Search compatible representations in smaller scenes and transport the resulting evidence. -/
def weakened (solve : Solve) (t : Shape) : SearchM Result := visit 1024 t
where
  /-- Run the weakening search with a bound on how many times it can recurse. -/
  visit (fuel : Nat) (t : Shape) : SearchM Result :=
    match fuel with
    | 0 => pure none
    | remaining + 1 => withIncRecDepth do
      let scene := t.scene.headBeta
      unless scene.isAppOfArity ``Scene.push 3 do return none
      let parent := { t with scene := scene.getArg! 1 }
      let mut parentEvidence := none
      -- Leaving the loop still allows the evidence to be transported to the larger scene.
      for rule in ← candidates (← read).localRules parent.task do
        if let some evidence ← viaRule solve rule parent.task then
          parentEvidence := some evidence
          break
      let result ← match parentEvidence with
        | some evidence => pure (some evidence)
        | none => visit remaining parent
      let some evidence := result | return none
      let proof := mkApp8 (mkConst ``SRep.weaken) t.w t.X t.inst parent.scene scene.appArg! t.val
        (mkApp2 (mkConst ``EProg.run) evidence.prog (← here)) evidence.proof
      return some ⟨evidence.prog, proof⟩

/-- Function-like types with the symbolic representation via
ordinary-input functions. Also peels projections through such types. -/
def viaApp (solve : Solve) (t : Shape) : SearchM Result := do
  let .app f x := t.val | return none
  let T ← inferType f
  let u ← getLevel T
  unless ← isLevelDefEq u 1 do return none
  let .some i ← trySynthInstance (mkApp2 (mkConst ``SRep) t.w T) | return none
  let ft := {t with X := T, inst := i, val := f}
  let some r ← ft.raw? | return none
  let .all scope true ← form r | return none
  let mode := (← read).config.transparency
  unless ← withTransparency mode (do isDefEq scope.α (← inferType x)) do return none
  let .arrow A B ← form (scope.atArg x) | return none
  let ok ← withTransparency mode do
    if B.isAppOf ``sd then isDefEq B t.task
    else
      let some tRaw ← t.raw? | return false
      isDefEq B tRaw
  unless ok do return none
  let some fe ← solve ft.task | return none
  let some xe ← solve A | return none
  return some ((fe.spec x).apply (← here) A B xe)

/-- Reduce the value in a symbolic task, allowing selected definitions to unfold explicitly. -/
def unfoldVal (v : Expr) (names : Array Name) : MetaM Expr := withReducible do
  let z ← whnfCore v
  if v != z then return z
  let user := v.getAppFn.constName?.any (names.contains ·)
  let z? ← if user then withDefault (unfoldDefinition? v) else unfoldDefinition? v
  if let some z := z? then whnfCore z else return v

/-- Extend the effective task search with rules and structural reductions for symbolic
derivations. -/
def hook (globalSd : RuleTree) : Hook := fun solve A => do
  unless A.isAppOfArity ``sd 5 do return none
  let t := shape A
  let val ← strip t.val
  if val != t.val then return ← solve {t with val}.task
  if let some ev ← weakened solve t then return some ev
  let (normal, late) := (← candidates globalSd A).partition (·.priority > 0)
  for rule in normal do
    if let some ev ← viaRule solve rule A then return some ev
  if t.val.isLambda && t.inst.headBeta.isAppOf ``SRep.pi then
    if let some r ← t.raw? then
      if let some ev ← solve r then return some ev
  if let some ev ← viaApp solve t then return some ev
  let v ← unfoldVal t.val (← read).config.unfoldValues
  if t.val != v then
    if let some ev ← solve {t with val := v}.task then return some ev
  for rule in late do
    if let some ev ← viaRule solve rule A then return some ev
  return none

open Elab Lean.Elab.Tactic

/-- Like `eff` (same conventions/limitations), adding sd-specific steps:
weakening of local hypotheses, Pi application, lambda introduction,
abbreviation unfolding (`unfoldVal` options like `eff`). -/
elab &"acf_eff" opts:effOpts : tactic =>
  holeTactic fun hole => do
    let (cfg, rules) ← parseEffOpts opts
    let (other, symRules) := separate rules
    solveHole hole cfg other (hook symRules)
    return []

/-- Unfold a symbolic derivation task to its representation at the given location. -/
elab &"acf_rep" h:(effLoc)? : tactic =>
  holeTactic fun hole =>
    changeTask hole (fun e => do
      let some r ← (← getShape e).raw? | throwError "cannot unfold sd"
      return r) (readLoc h)

/-- Replace the symbolic target by a specified equal value and leave the equality as a goal. -/
elab &"acf_via " val:term : tactic => holeTactic fun hole => do
  let t ← getShape hole.task
  let (y, gs) ← elabWithHoles val t.X
  let g ← mkHole hole.env hole.slot {t with val := y}.task (← hole.goal.getTag)
  let h ← hole.newProof (← mkEq y t.val)
  setProof hole.goal <| mkAppN (mkConst ``via)
    #[hole.env, mkMVar hole.slot, t.w, t.X, t.inst, t.scene, t.val, y, mkMVar g.goal, h]
  return gs ++ [g.goal, h.mvarId!]

end
end Solver

noncomputable section

namespace Scene
variable {w : World}

@[simp] lemma push_empty (Γ : Scene w) : Γ.push (empty w) = Γ := by
  cases Γ
  unfold push empty
  congr 1
  funext i
  exact Fin.append_left _ _ i

lemma ext_cast {Γ δ : Scene w} (h : Γ.n = δ.n)
    (he : Γ.vars = δ.vars ∘ Fin.cast h) : Γ = δ := by
  cases Γ
  cases δ
  cases h
  exact congrArg _ he

@[simp] lemma empty_push (Γ : Scene w) : (empty w).push Γ = Γ := by
  symm
  refine ext_cast (Nat.zero_add _).symm (funext fun i => ?_)
  rw [Function.comp_apply]
  simp [push, empty]

lemma push_assoc (Γ δ ε : Scene w) : (Γ.push δ).push ε = Γ.push (δ.push ε) :=
  ext_cast (Nat.add_assoc ..) (Fin.append_assoc ..)

/-- The second scene extends the first by appending a finite tuple of new values. -/
class IsPrefix (Γ δ : Scene w) : Prop where
  out : ∃ ε, δ = Γ.push ε

instance (Γ : Scene w) : IsPrefix Γ Γ := ⟨empty w, (push_empty Γ).symm⟩

instance (Γ : Scene w) : IsPrefix (empty w) Γ := ⟨Γ, (empty_push Γ).symm⟩

instance (Γ δ ε : Scene w) [h : IsPrefix Γ δ] : IsPrefix Γ (δ.push ε) := by
  obtain ⟨η, rfl⟩ := h.out
  exact ⟨η.push ε, push_assoc ..⟩

end Scene

instance SRep.set {w : World} {X : Type} [SRep w X] : SRep w (Set X) where
  task Γ s := sym Γ (fun x => x ∈ s)
  weaken := by
    intro Γ δ s r h ε
    dsimp only
    rw [Scene.push_assoc]
    exact h _

lemma sym_prefix : Can (ALL (w : World) (X Y : Type) [SRep w X] [SRep w Y]
    (Γ : Scene w) (f : X → Y), sym Γ f ⟶ₑ
    ALL (δ : Scene w) [Γ.IsPrefix δ] (x : X), arity δ ⟶ₑ sd δ x ⟶ₑ sd δ (f x)) := by
  eff_intro w X Y _ _ Γ f h δ p
  obtain ⟨ε, he⟩ := p.out
  rw [he]
  eff_apply h ε

private lemma runs_sd_push {w : World} {X : Type} [SRep w X]
    {Γ : Scene w} (δ : Scene w) {x : X} {env : EEnv} {program : EProg}
    (h : Runs env program (sd Γ x)) : Runs env program (sd (Γ.push δ) x) :=
  Runs.wrap (SRep.weaken Γ δ x _ h.unwrap)

lemma sd_push : Can (ALL (w : World) (X : Type) [SRep w X]
    (Γ δ : Scene w) (x : X), sd Γ x ⟶ₑ sd (Γ.push δ) x) := by
  eff_intro w X _ Γ δ x h
  exact runs_sd_push (program := EProg.here) δ h

lemma weaken : Can (ALL (w : World) (X : Type) [SRep w X] (Γ : Scene w) (x : X),
    sd Γ x ⟶ₑ ALL (δ : Scene w) [Γ.IsPrefix δ], sd δ x) := by
  eff_intro w X _ Γ x h δ p
  obtain ⟨ε, he⟩ := p.out
  rw [he]
  eff_apply sd_push w X Γ ε x
  eff_apply h

@[effect] lemma sd_setOf : Can (ALL (w : World) (X : Type) [SRep w X] (Γ : Scene w)
    (p : X → Prop), sym Γ p ⟶ₑ sd Γ {x | p x}) := by
  eff_intro w X _ Γ p h
  eff_change sym Γ p
  eff_apply h

@[effect] lemma sd_mem : Can (ALL (w : World) (X : Type) [SRep w X] (Γ : Scene w)
    (x : X) (s : Set X), arity Γ ⟶ₑ sd Γ s ⟶ₑ sd Γ x ⟶ₑ sd Γ (x ∈ s)) := by
  eff_intro w X _ Γ x s _ h _
  eff_apply sym_prefix w X Prop Γ (fun x => x ∈ s) Γ x
  · acf_rep at h
    eff_apply h
  all_goals eff

@[effect] lemma arity_empty : Can (ALL w, arity (Scene.empty w)) := by
  eff_intro w
  eff_change getE (0 : ℕ)
  eff

@[effect] lemma arity_push : Can (ALL (w : World) (Γ δ : Scene w),
    arity Γ ⟶ₑ arity δ ⟶ₑ arity (Γ.push δ)) := by
  eff_intro w Γ δ _ _
  eff_change getE (Γ.n + δ.n)
  eff

end
end OAI.NumberTheory.Transcendence.ACF
