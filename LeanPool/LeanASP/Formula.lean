/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Completion

/-!
# Propositional syntax for the Clark completion

`LeanASP/Completion.lean` states the completion semantically, as
`SupportedModel`. This file supplies the missing syntax: a propositional
formula type, an evaluation function, the completion `comp(P)` as an actual
list of formulas, and the bridge between the two presentations.

* `Formula`, `Formula.eval`      — syntax and Boolean semantics.
* `Rule.bodyFormula`             — `⋀ pos ∧ ⋀ ¬neg`.
* `Program.completion`           — one `a ↔ ⋁_{head(r)=a} body(r)` per atom.
* `Sat I Γ`                      — `I` satisfies every formula of `Γ`.
* `supportedModel_sat_completion`, `sat_completion_supportedModel`,
  `sat_completion_iff` — `Sat I comp(P) ↔ SupportedModel P I`.

The reverse direction needs `I ⊆ atoms(P)`: `comp(P)` is a finite set of
formulas over the atoms of `P` and says nothing about an atom `P` never
mentions, whereas `Supported` quantifies over all of `I`. Stable models
satisfy that side condition (`stable_supported`), so the corollaries below
are unconditional.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-! ## Formulas. -/

/-- Propositional formulas over atoms `α`. `⊤` is `neg fls`.
    `imp` is a primitive: in here-and-there logic `φ → ψ` is *not* `¬φ ∨ ψ`,
    so `LeanASP/HT.lean` needs it as a connective of its own. -/
inductive Formula (α : Type) where
  | atom : α → Formula α
  | fls  : Formula α
  | neg  : Formula α → Formula α
  | conj : Formula α → Formula α → Formula α
  | disj : Formula α → Formula α → Formula α
  | imp  : Formula α → Formula α → Formula α
  | iff  : Formula α → Formula α → Formula α
deriving Repr, DecidableEq

namespace Formula

/-- Truth value of a formula under an interpretation (atoms in `I` are true). -/
def eval (I : Interp α) : Formula α → Bool
  | atom a   => decide (a ∈ I)
  | fls      => false
  | neg φ    => !eval I φ
  | conj φ ψ => eval I φ && eval I ψ
  | disj φ ψ => eval I φ || eval I ψ
  | imp φ ψ  => !eval I φ || eval I ψ
  | iff φ ψ  => eval I φ == eval I ψ

/-- `⊤`. -/
def tru : Formula α := neg fls

/-- Finite conjunction; the empty conjunction is `⊤`. -/
def conjAll (l : List (Formula α)) : Formula α := l.foldr conj tru

/-- Finite disjunction; the empty disjunction is `⊥`. -/
def disjAll (l : List (Formula α)) : Formula α := l.foldr disj fls

private theorem beq_true_iff (x y : Bool) : (x == y) = true ↔ (x = true ↔ y = true) := by
  cases x <;> cases y <;> simp

theorem eval_iff (I : Interp α) (φ ψ : Formula α) :
    (Formula.iff φ ψ).eval I = true ↔ (φ.eval I = true ↔ ψ.eval I = true) :=
  beq_true_iff _ _

theorem eval_imp (I : Interp α) (φ ψ : Formula α) :
    (Formula.imp φ ψ).eval I = true ↔ (φ.eval I = true → ψ.eval I = true) := by
  show (!φ.eval I || ψ.eval I) = true ↔ _
  cases φ.eval I <;> cases ψ.eval I <;> simp

theorem eval_conjAll (I : Interp α) (l : List (Formula α)) :
    (conjAll l).eval I = true ↔ ∀ φ ∈ l, φ.eval I = true := by
  induction l with
  | nil => simp [conjAll, tru, eval]
  | cons φ l ih =>
      show (eval I φ && eval I (conjAll l)) = true ↔ _
      simp [Bool.and_eq_true, ih]

theorem eval_disjAll (I : Interp α) (l : List (Formula α)) :
    (disjAll l).eval I = true ↔ ∃ φ ∈ l, φ.eval I = true := by
  induction l with
  | nil => simp [disjAll, eval]
  | cons φ l ih =>
      show (eval I φ || eval I (disjAll l)) = true ↔ _
      simp [Bool.or_eq_true, ih]

end Formula

/-! ## The completion of a program. -/

/-- A body `⋀ pos ∧ ⋀ ¬neg`, taken apart from any particular rule so that the
    disjunctive layer can reuse it. -/
def bodyFormulaOf (pos neg : List α) : Formula α :=
  Formula.conjAll (pos.map Formula.atom ++ neg.map (Formula.neg <| Formula.atom ·))

/-- The body of `r` as a formula. -/
def Rule.bodyFormula (r : Rule α) : Formula α := bodyFormulaOf r.pos r.neg

theorem eval_bodyFormulaOf (pos neg : List α) (I : Interp α) :
    (bodyFormulaOf pos neg).eval I = true
      ↔ ((∀ p ∈ pos, p ∈ I) ∧ (∀ n ∈ neg, n ∉ I)) := by
  rw [bodyFormulaOf, Formula.eval_conjAll]
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun n hn => ?_⟩
    · have := h (Formula.atom p)
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      simpa [Formula.eval] using this
    · have := h (Formula.neg (Formula.atom n))
        (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨n, hn, rfl⟩)))
      simpa [Formula.eval] using this
  · rintro ⟨hp, hn⟩ φ hφ
    rcases List.mem_append.mp hφ with h | h
    · rcases List.mem_map.mp h with ⟨p, hpm, rfl⟩
      simpa [Formula.eval] using hp p hpm
    · rcases List.mem_map.mp h with ⟨n, hnm, rfl⟩
      simpa [Formula.eval] using hn n hnm

theorem eval_bodyFormula (r : Rule α) (I : Interp α) :
    r.bodyFormula.eval I = true ↔ r.fires I :=
  eval_bodyFormulaOf r.pos r.neg I

/-- The rules of `P` whose head is `a`. -/
def Program.rulesFor (P : Program α) (a : α) : Program α :=
  P.filter (fun r => decide (r.head = a))

theorem mem_rulesFor {P : Program α} {a : α} {r : Rule α} :
    r ∈ P.rulesFor a ↔ r ∈ P ∧ r.head = a := by
  simp [Program.rulesFor, List.mem_filter]

theorem eval_disjAll_bodies (P : Program α) (I : Interp α) (a : α) :
    (Formula.disjAll ((P.rulesFor a).map Rule.bodyFormula)).eval I = true
      ↔ ∃ r ∈ P, r.head = a ∧ r.fires I := by
  rw [Formula.eval_disjAll]
  constructor
  · rintro ⟨φ, hφ, hev⟩
    rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
    rcases mem_rulesFor.mp hr with ⟨hrP, hh⟩
    exact ⟨r, hrP, hh, (eval_bodyFormula r I).mp hev⟩
  · rintro ⟨r, hrP, hh, hf⟩
    exact ⟨r.bodyFormula, List.mem_map.mpr ⟨r, mem_rulesFor.mpr ⟨hrP, hh⟩, rfl⟩,
           (eval_bodyFormula r I).mpr hf⟩

/-- **Clark completion**: for every atom of `P`, `a ↔ ⋁_{head(r)=a} body(r)`.
    An atom with no rules gets `a ↔ ⊥`. -/
def Program.completion (P : Program α) : List (Formula α) :=
  P.atoms.eraseDups.map fun a =>
    Formula.iff (Formula.atom a) (Formula.disjAll ((P.rulesFor a).map Rule.bodyFormula))

/-- `I` satisfies a set of formulas. -/
def Sat (I : Interp α) (Γ : List (Formula α)) : Prop := ∀ φ ∈ Γ, φ.eval I = true

instance (I : Interp α) (Γ : List (Formula α)) : Decidable (Sat I Γ) := by
  unfold Sat; exact inferInstance

/-! ## `Sat I comp(P)` is supportedness, atom by atom. -/

theorem sat_completion_iff_atoms (P : Program α) (I : Interp α) :
    Sat I P.completion ↔ ∀ a ∈ P.atoms, (a ∈ I ↔ ∃ r ∈ P, r.head = a ∧ r.fires I) := by
  constructor
  · intro h a ha
    have hmem := h _ (List.mem_map.mpr ⟨a, mem_eraseDups.mpr ha, rfl⟩)
    rw [Formula.eval_iff, eval_disjAll_bodies] at hmem
    simpa [Formula.eval] using hmem
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨a, ha, rfl⟩
    rw [Formula.eval_iff, eval_disjAll_bodies]
    simpa [Formula.eval] using h a (mem_eraseDups.mp ha)

/-- Every supported model satisfies the completion. No side condition. -/
theorem supportedModel_sat_completion {P : Program α} {I : Interp α}
    (h : SupportedModel P I) : Sat I P.completion := by
  rw [sat_completion_iff_atoms]
  exact fun a _ => ⟨fun ha => h.2 a ha, fun ⟨_, hr, hh, hf⟩ => hh ▸ h.1 _ hr hf⟩

/-- Conversely, over the atoms of `P` the models of the completion are exactly
    the supported models. -/
theorem sat_completion_supportedModel {P : Program α} {I : Interp α}
    (hI : ∀ x ∈ I, x ∈ P.atoms) (h : Sat I P.completion) : SupportedModel P I := by
  rw [sat_completion_iff_atoms] at h
  exact ⟨fun r hr hf => (h r.head (mem_atoms_of_head P hr)).mpr ⟨r, hr, rfl, hf⟩,
         fun x hx => (h x (hI x hx)).mp hx⟩

theorem sat_completion_iff {P : Program α} {I : Interp α}
    (hI : ∀ x ∈ I, x ∈ P.atoms) : Sat I P.completion ↔ SupportedModel P I :=
  ⟨sat_completion_supportedModel hI, supportedModel_sat_completion⟩

/-! ## Corollaries: stability and the completion. -/

/-- Every stable model satisfies `comp(P)` — the syntactic form of
    `stable_implies_supportedModel`. -/
theorem stable_sat_completion {P : Program α} {I : Interp α}
    (hS : IsStableModel P I) : Sat I P.completion :=
  supportedModel_sat_completion (stable_implies_supportedModel hS)

/-- **Fages' theorem, syntactic form.** On a tight program the models of the
    completion over `atoms(P)` are exactly the stable models. -/
theorem stable_iff_sat_completion_of_tight {P : Program α} {I : Interp α}
    {lvl : α → Nat} (hT : Tight P lvl) (hI : ∀ x ∈ I, x ∈ P.atoms) :
    IsStableModel P I ↔ Sat I P.completion :=
  ⟨stable_sat_completion,
   fun h => stable_of_supportedModel_tight hT (sat_completion_supportedModel hI h)⟩

/-! ## The gap, in formulas.

`comp(p ← p.)` is `p ↔ p`, satisfied by `{p}`; the stable models are `{∅}`.
This is exactly what loop formulas repair. -/

theorem loop_sat_completion_not_stable :
    Sat ["p"] loopProgram.completion ∧ ¬ IsStableModel loopProgram ["p"] := by
  decide

example : Sat ["a", "b"] chainProgram.completion :=
  stable_sat_completion (by decide)

theorem eval_disjAll_atoms (I L : Interp α) :
    (Formula.disjAll (L.map Formula.atom)).eval I = true ↔ ∃ x ∈ L, x ∈ I := by
  rw [Formula.eval_disjAll]
  constructor
  · rintro ⟨φ, hφ, hev⟩
    rcases List.mem_map.mp hφ with ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simpa [Formula.eval] using hev⟩
  · rintro ⟨x, hx, hxI⟩
    exact ⟨Formula.atom x, List.mem_map.mpr ⟨x, hx, rfl⟩, by simpa [Formula.eval] using hxI⟩

end LeanASP
