/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Search

/-!
# More `eff` tools

* `eff_intro'`: like `eff_intro`, automatically introducing arrows
  and instance binders.
* `eff_enum`, `eff_enum_rel` for constructing enumerations from
  surjections and relations.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

namespace Tactic.IntroPrime

open Lean Meta
meta section

/-- One instruction for introducing the next binder in an effective proof. -/
inductive Step where
  | explicitArg (arg : IntroArg)
  | nextArg (arg : IntroArg)
  | arr (binder : Binder)
  | stop

/-- The syntax of a binder-introduction instruction, including stop and explicit introduction.
-/
syntax introStep := &"eff_stop" <|> ("@" introName) <|> ("+" binderIdent) <|> introName

/-- Interpret a parsed introduction instruction as data for the tactic. -/
def readStep (x : TSyntax ``introStep) : Step :=
  match x with
  | `(introStep|eff_stop) => .stop
  | `(introStep|@$x:introName) => .nextArg (readIntro x)
  | `(introStep|+$x:binderIdent) => .arr (readBinder x)
  | _ => .explicitArg (readIntro ⟨x.raw[0]⟩)

/-- For trailing automatic intros, do not unfold representations at getE. -/
def trailingView (A : Expr) : MetaM Form :=
  recurse 1024 A
where
  recurse (fuel : Nat) (A : Expr) : MetaM Form :=
    match fuel with
    | 0 => throwError "eff: trailing task view depth exhausted"
    | remaining + 1 => do
      let A ← normalize A
      let f ← form A
      if let .atom := f then
        if let some B ← expand? A then withIncRecDepth <| recurse remaining B
        else return .atom
      else return f

/-- Read a sequence of binder instructions against the successive heads of the task. -/
def introArgs (A : Expr) (steps : List Step) : MetaM (List IntroArg) :=
  recurse 1024 A steps
where
  recurse (fuel : Nat) (A : Expr) (steps : List Step) : MetaM (List IntroArg) :=
    match fuel with
    | 0 => throwError "eff: introduction plan depth exhausted"
    | remaining + 1 => withIncRecDepth do
        if let .stop :: more := steps then
          unless more.isEmpty do throwError "eff_stop must be last"
          return []
        let skip : IntroArg := { binder := {} }
        match ← (if steps.isEmpty then trailingView A else view A) with
        | .arrow _ B =>
          match steps with
          | .arr binder :: more => return { binder } :: (← recurse remaining B more)
          | .nextArg a :: more => return a :: (← recurse remaining B more)
          | _ => return skip :: (← recurse remaining B steps)
        | .all s input =>
          if steps.isEmpty && !s.bi.isInstImplicit then return []
          let (arg, more) := match steps with
            | .explicitArg a :: more => if s.bi.isInstImplicit then (skip, steps) else (a, more)
            | .nextArg a :: more => (a, more)
            | _ => (skip, steps)
          withLocalDecl s.name s.bi s.α fun x => do
            let B := s.atArg x
            let B ← if input then do
                let .arrow _ B ← view B | throwError "expected arrow"
                pure B
              else pure B
            return arg :: (← recurse remaining B more)
        | _ =>
          if steps.isEmpty then return []
          throwError "expected ALL, INPUT or arrow; got{indentExpr A}"

/-- Introduce binders, automatically introducing arrow and instance binders.

* One name for each non-instance ALL/INPUT.
* `(x,h)` for INPUT as in eff_intro.
* Use `+h` to introduce through the next standalone arrow and name its
  algorithm hypothesis h.
* Use `@x` to introduce just the next binder (of any kind).
* Also introduces trailing instances and arrows (without unfolding
  representations). End with `eff_stop` to disable this.
-/
elab &"eff_intro'" xs:(ppSpace colGt introStep)* : tactic =>
  holeTactic fun hole => do
    let args ← introArgs hole.task (xs.toList.map readStep)
    if args.isEmpty then throwError "eff_intro': no binders to introduce"
    return [(← intros hole args).goal]

end
end Tactic.IntroPrime

universe u v

/-- Enumerate via a relation surjective on both sides. For each left input
one must compute the right element uniformly in that element. -/
theorem can_enum_rel :
    Can (ALL (α : Sort u) (β : Sort v) [ERep α] [ERep β] (r : α → β → Prop)
        (_ : ∀ a, ∃ b, r a b) (_ : ∀ b, ∃ a, r a b),
      enumerate α ⟶ₑ
      (INPUT a, ALL (b : β) (_ : r a b), getE b) ⟶ₑ
      enumerate β) := by
  eff_intro' α β r l q +en +alg
  eff_obtain s hs (gen) := en
  eff_use fun n b => ∃ a, s n a ∧ r a b
  eff_split
  · eff_split
    · eff_intro n
      eff_via ∃ a, s n a
      · eff_apply gen eff_fst n
        eff
      · apply propext
        exact ⟨fun ⟨a,h⟩ => by
          obtain ⟨b,k⟩ := l a
          exact ⟨b,a,h,k⟩, fun ⟨_,a,h,_⟩ => ⟨a,h⟩⟩
    · eff_intro n b hb
      obtain ⟨a,h,k⟩ := hb
      eff_apply alg a b k
      eff_apply gen eff_snd n a h
      eff
  · intro b
    obtain ⟨a,k⟩ := q b
    obtain ⟨n,h⟩ := hs a
    exact ⟨n,a,h,k⟩

/-- Enumerate by giving a surjection. Goals: surjectivity, enumerate domain,
compute the function. -/
macro &"eff_enum " f:term : tactic =>
  `(tactic| eff_apply can_enum_surj _ _ ($f) _ eff_arrow eff_arrow eff_stop)

/-- Enumerate by giving a relation surjective on both sides. Goals:
surjectivity on left, surjectivity on right, enumerate left, compute right. -/
macro &"eff_enum_rel " r:term : tactic =>
  `(tactic| eff_apply can_enum_rel _ _ ($r) _ _ eff_arrow eff_arrow eff_stop)

/-! ## Examples -/



end OAI.NumberTheory.Transcendence.Effective
