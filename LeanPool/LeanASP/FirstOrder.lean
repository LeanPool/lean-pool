/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Theorems

/-!
# First-order rules and a grounder

ASP is written with variables and *defined* by grounding: the answer sets of
a first-order program are the answer sets of its ground instantiation. This
file supplies that missing front end.

* `Term`, `FOAtom`, `FORule`, `FOProgram` — syntax with variables.
* `GroundAtom` — a predicate applied to constants; `Program GroundAtom` then
  reuses the whole propositional development unchanged.
* `allSubsts` — every assignment of variables to domain elements, with the
  domain given *per variable* so that a program can be many-sorted.
* `FOProgram.ground` — the instantiation, characterised by `mem_ground_iff`
  and `ground_complete` (every intended instance is produced).
* `FORule.safe` and `safe_head_args` — safety earns its keep: in a firing
  instance of a safe rule every head argument is either a constant of the
  rule or occurs in an atom the body already established.
-/

@[expose] public section

namespace LeanASP

/-! ## Syntax. -/

/-- A function-free term, either a named variable or a constant. -/
inductive Term where
  | const : String → Term
  | var   : String → Term
deriving DecidableEq, Repr

/-- A predicate applied to constants: the atoms the propositional layer sees. -/
structure GroundAtom where
  /-- The predicate symbol. -/
  pred : String
  /-- The tuple of constant arguments. -/
  args : List String := []
deriving DecidableEq, Repr, Inhabited

/-- An atom that may contain variables. -/
structure FOAtom where
  /-- The predicate symbol. -/
  pred : String
  /-- The tuple of variable or constant arguments. -/
  args : List Term := []
deriving DecidableEq, Repr

/-- A rule with variables. -/
structure FORule where
  /-- The atom derived by the rule. -/
  head : FOAtom
  /-- The positive body atoms. -/
  pos  : List FOAtom := []
  /-- The negative body atoms. -/
  neg  : List FOAtom := []
deriving DecidableEq, Repr

/-- A finite list of function-free first-order rules. -/
abbrev FOProgram := List FORule

/-- A variable assignment. Unbound variables map to themselves, which keeps
    everything total; `ground` only ever applies fully bound substitutions. -/
abbrev Subst := List (String × String)

/-! ## Substitution. -/

/-- Evaluate a term under a substitution for its variables. -/
def Term.apply (t : Term) (σ : Subst) : String :=
  match t with
  | .const c => c
  | .var v => (σ.lookup v).getD v

/-- Ground an atom by substituting constants for its variables. -/
def FOAtom.apply (a : FOAtom) (σ : Subst) : GroundAtom :=
  { pred := a.pred, args := a.args.map (Term.apply · σ) }

/-- Ground the head and bodies of a rule under one substitution. -/
def FORule.apply (r : FORule) (σ : Subst) : Rule GroundAtom :=
  { head := r.head.apply σ
    pos  := r.pos.map (FOAtom.apply · σ)
    neg  := r.neg.map (FOAtom.apply · σ) }

/-- The variables occurring in a term. -/
def Term.vars : Term → List String
  | .const _ => []
  | .var v => [v]

/-- The constants occurring in a term. -/
def Term.consts : Term → List String
  | .const c => [c]
  | .var _ => []

/-- The variables occurring in the arguments of an atom. -/
def FOAtom.vars (a : FOAtom) : List String := a.args.flatMap Term.vars

/-- The constants occurring in the arguments of an atom. -/
def FOAtom.consts (a : FOAtom) : List String := a.args.flatMap Term.consts

/-- The distinct variables appearing anywhere in the rule. -/
def FORule.vars (r : FORule) : List String :=
  (r.head.vars ++ r.pos.flatMap FOAtom.vars ++ r.neg.flatMap FOAtom.vars).eraseDups

/-! ## Grounding. -/

/-- Every assignment of `vs` inside the per-variable domain `dom`. -/
def allSubsts (dom : String → List String) : List String → List Subst
  | [] => [[]]
  | v :: vs => (allSubsts dom vs).flatMap fun σ => (dom v).map fun c => (v, c) :: σ

/-- The ground instantiation of `P` over `dom`. -/
def FOProgram.ground (P : FOProgram) (dom : String → List String) : Program GroundAtom :=
  P.flatMap fun r => (allSubsts dom r.vars).map r.apply

theorem mem_ground_iff {P : FOProgram} {dom : String → List String} {r' : Rule GroundAtom} :
    r' ∈ P.ground dom ↔ ∃ r ∈ P, ∃ σ ∈ allSubsts dom r.vars, r' = r.apply σ := by
  unfold FOProgram.ground
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hmem⟩
    rcases List.mem_map.mp hmem with ⟨σ, hσ, rfl⟩
    exact ⟨r, hr, σ, hσ, rfl⟩
  · rintro ⟨r, hr, σ, hσ, rfl⟩
    exact ⟨r, hr, List.mem_map.mpr ⟨σ, hσ, rfl⟩⟩

/-- Every variable of a generated substitution is bound inside the domain. -/
theorem mem_allSubsts_lookup {dom : String → List String} :
    ∀ (vs : List String) (σ : Subst), σ ∈ allSubsts dom vs →
      ∀ v ∈ vs, ∃ c ∈ dom v, σ.lookup v = some c := by
  intro vs
  induction vs with
  | nil => intro σ _ v hv; cases hv
  | cons w vs ih =>
      intro σ hσ v hv
      rcases List.mem_flatMap.mp hσ with ⟨σ', hσ', hmem⟩
      rcases List.mem_map.mp hmem with ⟨c, hc, rfl⟩
      by_cases hvw : v = w
      · subst hvw
        exact ⟨c, hc, by simp [List.lookup]⟩
      · rcases List.mem_cons.mp hv with rfl | hvs
        · exact absurd rfl hvw
        · obtain ⟨c', hc', hlk⟩ := ih σ' hσ' v hvs
          refine ⟨c', hc', ?_⟩
          have hbeq : (v == w) = false := by
            cases h : v == w with
            | false => rfl
            | true => exact absurd (eq_of_beq h) hvw
          simpa [List.lookup, hbeq] using hlk

/-- …and every intended assignment is generated. -/
theorem allSubsts_complete {dom : String → List String} (f : String → String) :
    ∀ (vs : List String), (∀ v ∈ vs, f v ∈ dom v) →
      ∃ σ ∈ allSubsts dom vs, ∀ v ∈ vs, σ.lookup v = some (f v) := by
  intro vs
  induction vs with
  | nil => intro _; exact ⟨[], List.mem_cons_self, fun v hv => by cases hv⟩
  | cons w vs ih =>
      intro hdom
      obtain ⟨σ, hσ, hlk⟩ := ih fun v hv => hdom v (List.mem_cons.mpr (.inr hv))
      refine ⟨(w, f w) :: σ, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨σ, hσ, List.mem_map.mpr
          ⟨f w, hdom w (List.mem_cons_self), rfl⟩⟩
      · intro v hv
        by_cases hvw : v = w
        · subst hvw; simp [List.lookup]
        · rcases List.mem_cons.mp hv with rfl | hvs
          · exact absurd rfl hvw
          · have hbeq : (v == w) = false := by
              cases h : v == w with
              | false => rfl
              | true => exact absurd (eq_of_beq h) hvw
            simpa [List.lookup, hbeq] using hlk v hvs

/-- Substitutions agreeing on the variables of a term agree on the term. -/
theorem Term.apply_congr {σ σ' : Subst} {t : Term}
    (h : ∀ v ∈ t.vars, σ.lookup v = σ'.lookup v) : t.apply σ = t.apply σ' := by
  cases t with
  | const c => rfl
  | var v => show (σ.lookup v).getD v = (σ'.lookup v).getD v
             rw [h v (List.mem_cons_self)]

theorem FOAtom.apply_congr {σ σ' : Subst} {a : FOAtom}
    (h : ∀ v ∈ a.vars, σ.lookup v = σ'.lookup v) : a.apply σ = a.apply σ' := by
  unfold FOAtom.apply
  congr 1
  apply List.map_congr_left
  intro t ht
  exact Term.apply_congr fun v hv =>
    h v (List.mem_flatMap.mpr ⟨t, ht, hv⟩)

/-- Every ground instance over the domain is produced by the grounder. -/
theorem ground_complete {P : FOProgram} {dom : String → List String} {r : FORule}
    (hr : r ∈ P) (f : String → String) (hf : ∀ v ∈ r.vars, f v ∈ dom v) :
    ∃ σ ∈ allSubsts dom r.vars, r.apply σ ∈ P.ground dom ∧
      ∀ v ∈ r.vars, σ.lookup v = some (f v) := by
  obtain ⟨σ, hσ, hlk⟩ := allSubsts_complete f r.vars hf
  exact ⟨σ, hσ, mem_ground_iff.mpr ⟨r, hr, σ, hσ, rfl⟩, hlk⟩

/-! ## Safety.

A rule is safe when every variable of the head and of the negative body also
occurs in the positive body. Safety is what makes grounding finite in
practice; here it buys the statement that a firing instance never invents an
argument out of thin air. -/

/-- Every variable in the head or a negative literal also occurs positively. -/
def FORule.safe (r : FORule) : Prop :=
  ∀ v ∈ r.head.vars ++ r.neg.flatMap FOAtom.vars, v ∈ r.pos.flatMap FOAtom.vars

instance (r : FORule) : Decidable r.safe := by unfold FORule.safe; exact inferInstance

/-- In a firing instance of a safe rule, every head argument is a constant of
    the head or occurs in an atom of `I`. -/
theorem safe_head_args {r : FORule} (hsafe : r.safe) (σ : Subst) (I : Interp GroundAtom)
    (hf : (r.apply σ).fires I) :
    ∀ s ∈ (r.apply σ).head.args, (∃ b ∈ I, s ∈ b.args) ∨ s ∈ r.head.consts := by
  intro s hs
  rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
  cases t with
  | const c =>
      exact .inr (List.mem_flatMap.mpr ⟨Term.const c, ht, List.mem_cons_self⟩)
  | var v =>
      have hv : v ∈ r.head.vars :=
        List.mem_flatMap.mpr ⟨Term.var v, ht, List.mem_cons_self⟩
      have hpos := hsafe v (List.mem_append.mpr (.inl hv))
      rcases List.mem_flatMap.mp hpos with ⟨a, ha, hva⟩
      rcases List.mem_flatMap.mp hva with ⟨t', ht', hvt'⟩
      have hteq : t' = Term.var v := by
        cases t' with
        | const c => cases hvt'
        | var w => rcases List.mem_cons.mp hvt' with rfl | h; · rfl
                   · cases h
      refine .inl ⟨a.apply σ, hf.1 _ (List.mem_map.mpr ⟨a, ha, rfl⟩), ?_⟩
      exact List.mem_map.mpr ⟨t', ht', by rw [hteq]⟩

/-! ## Examples.

Written the way an ASP programmer writes them, then ground and solve. -/

/-- Build a first-order atom with constant arguments. -/
def con (c : String) : Term := .const c
/-- Build a variable term for the grounding examples. -/
def v (x : String) : Term := .var x

/-- `p(t₁, …)`. -/
def at1 (p : String) (args : List Term) : FOAtom := { pred := p, args := args }

instance : ToString GroundAtom where
  toString a := if a.args.isEmpty then a.pred else s!"{a.pred}({String.intercalate "," a.args})"

/-- Reachability:
    `edge(a,b). edge(b,c). edge(c,d). reach(a). reach(Y) ← reach(X), edge(X,Y).` -/
def reachExample : FOProgram :=
  [ { head := at1 "edge" [con "a", con "b"] }
  , { head := at1 "edge" [con "b", con "c"] }
  , { head := at1 "edge" [con "c", con "d"] }
  , { head := at1 "reach" [con "a"] }
  , { head := at1 "reach" [v "Y"]
    , pos := [at1 "reach" [v "X"], at1 "edge" [v "X", v "Y"]] } ]

/-- The finite vertex domain for the reachability example. -/
def nodes : List String := ["a", "b", "c", "d"]

/-- The reachability example grounded over the vertex domain. -/
def reachGround : Program GroundAtom := reachExample.ground (fun _ => nodes)

/-- The last rule is safe; the facts trivially are. -/
example : ∀ r ∈ reachExample, r.safe := by decide

/-- 3-colouring a 4-cycle. `X`, `Y` range over nodes and `C` over colours, so
    the grounder is many-sorted: 4·4·3 instances of the constraint instead of
    7³. -/
def colourProgram : FOProgram :=
  [ { head := at1 "edge" [con "1", con "2"] }
  , { head := at1 "edge" [con "2", con "3"] }
  , { head := at1 "edge" [con "3", con "4"] }
  , { head := at1 "edge" [con "4", con "1"] }
  , { head := at1 "node" [con "1"] }, { head := at1 "node" [con "2"] }
  , { head := at1 "node" [con "3"] }, { head := at1 "node" [con "4"] }
    -- choose exactly one colour per node
  , { head := at1 "col" [v "X", con "r"], pos := [at1 "node" [v "X"]]
    , neg := [at1 "col" [v "X", con "g"], at1 "col" [v "X", con "b"]] }
  , { head := at1 "col" [v "X", con "g"], pos := [at1 "node" [v "X"]]
    , neg := [at1 "col" [v "X", con "r"], at1 "col" [v "X", con "b"]] }
  , { head := at1 "col" [v "X", con "b"], pos := [at1 "node" [v "X"]]
    , neg := [at1 "col" [v "X", con "r"], at1 "col" [v "X", con "g"]] }
    -- no edge may join two nodes of the same colour
  , { head := at1 "bot" []
    , pos := [at1 "edge" [v "X", v "Y"], at1 "col" [v "X", v "C"], at1 "col" [v "Y", v "C"]]
    , neg := [at1 "bot" []] } ]

/-- The finite grounding domain for variables in the colouring example. -/
def colourDomain (x : String) : List String :=
  if x = "C" then ["r", "g", "b"] else ["1", "2", "3", "4"]

/-- The colouring example grounded over its finite domains. -/
def colourGround : Program GroundAtom := colourProgram.ground colourDomain

-- A 4-cycle has 18 proper 3-colourings.

example : ∀ r ∈ colourProgram, r.safe := by decide

end LeanASP
