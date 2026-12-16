/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Theorems

/-!
# Clark completion, supported models, and Fages' theorem

For a normal program the Clark completion `comp(P)` is satisfied exactly by
the *supported models* of `P`: classical models in which every true atom has
a rule that both has it as head and whose body fires. We take that as the
definition, which keeps the development formula-free and stdlib-only.

* `Supported`, `SupportedModel` — the completion semantics.
* `stable_implies_supportedModel` — every stable model is supported.
* `Tight` — a level mapping decreasing along positive bodies.
* `stable_of_supportedModel_tight` — **Fages' theorem**: on tight programs
  supported models are stable.
* `stable_iff_supportedModel_of_tight` — the two semantics coincide there.

The inclusion is strict without tightness: `p ← p.` has `{p}` as a supported
model, and it is not stable. `loop_supported_not_stable` records this.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-! ## Supported models. -/

/-- Every atom of `I` is the head of a rule of `P` whose body fires under `I`. -/
def Supported (P : Program α) (I : Interp α) : Prop :=
  ∀ x ∈ I, ∃ r ∈ P, r.head = x ∧ r.fires I

/-- A model of `P` in which every true atom is supported. For a normal program
    these are exactly the models of the Clark completion. -/
def SupportedModel (P : Program α) (I : Interp α) : Prop :=
  Models P I ∧ Supported P I

instance (P : Program α) (I : Interp α) : Decidable (Supported P I) := by
  unfold Supported; exact inferInstance

instance (P : Program α) (I : Interp α) : Decidable (SupportedModel P I) := by
  unfold SupportedModel; exact inferInstance

/-- One direction of Fages' theorem, and it needs no hypothesis on `P`:
    stability implies supportedness. -/
theorem stable_implies_supportedModel {P : Program α} {I : Interp α}
    (hS : IsStableModel P I) : SupportedModel P I :=
  ⟨stable_implies_models hS, stable_supported_strong hS⟩

/-! ## Tight programs.

A program is tight when some level mapping strictly decreases along every
positive body atom. Equivalently, its positive dependency graph is acyclic.
-/

/-- `lvl` is a level mapping for `P`: every positive body atom sits strictly
    below the head of its rule. -/
def Tight (P : Program α) (lvl : α → Nat) : Prop :=
  ∀ r ∈ P, ∀ p ∈ r.pos, lvl p < lvl r.head

instance (P : Program α) (lvl : α → Nat) : Decidable (Tight P lvl) := by
  unfold Tight; exact inferInstance

/-- **Fages' theorem.** On a tight program every supported model is stable.

    `⊇` is immediate: `I` models the reduct, which is positive, so the reduct's
    least model is contained in `I`. `⊆` is an induction on the level of the
    atom: supportedness hands us a firing rule, tightness puts its positive
    body strictly lower, and `leastModel_is_model` closes the derivation. -/
theorem stable_of_supportedModel_tight {P : Program α} {I : Interp α}
    {lvl : α → Nat} (hT : Tight P lvl) (hSM : SupportedModel P I) :
    IsStableModel P I := by
  obtain ⟨hM, hSupp⟩ := hSM
  have hMR : Models (reduct P I) I := (models_iff_models_reduct P I).mp hM
  have hback : ∀ x ∈ leastModel (reduct P I), x ∈ I :=
    leastModel_subset_model_positive hMR (reduct_isPositive P I)
  -- Strong induction on `lvl x`, phrased as an ordinary induction on a bound.
  have key : ∀ n x, x ∈ I → lvl x < n → x ∈ leastModel (reduct P I) := by
    intro n
    induction n with
    | zero => intro x _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
        intro x hxI hlt
        obtain ⟨r, hr, hhead, hf⟩ := hSupp x hxI
        -- `r` survives the reduct: its negative body is false in `I`.
        have hr' : ({ r with neg := [] } : Rule α) ∈ reduct P I :=
          (mem_reduct_iff P I _).mpr ⟨r, hr, hf.2, rfl⟩
        have hposL : ∀ p ∈ r.pos, p ∈ leastModel (reduct P I) := by
          intro p hp
          have hlp : lvl p < lvl x := hhead ▸ hT r hr p hp
          exact ih p (hf.1 p hp) (Nat.lt_of_lt_of_le hlp (Nat.le_of_lt_succ hlt))
        have hfL : ({ r with neg := [] } : Rule α).fires (leastModel (reduct P I)) :=
          ⟨hposL, fun n hn => by cases hn⟩
        have hmem :=
          leastModel_is_model (reduct P I) ({ r with neg := [] } : Rule α) hr' hfL
        exact hhead ▸ hmem
  show Interp.equiv I (leastModel (reduct P I)) = true
  exact (equiv_iff I (leastModel (reduct P I))).mpr
    ⟨fun x hx => key (lvl x + 1) x hx (Nat.lt_succ_self _), hback⟩

/-- On tight programs the stable-model and completion semantics agree. -/
theorem stable_iff_supportedModel_of_tight {P : Program α} {I : Interp α}
    {lvl : α → Nat} (hT : Tight P lvl) :
    IsStableModel P I ↔ SupportedModel P I :=
  ⟨stable_implies_supportedModel, stable_of_supportedModel_tight hT⟩

/-! ## Tightness is necessary.

`p ← p.` is the smallest untight program. `{p}` satisfies the completion
`p ↔ p` but is unfounded, so it is not stable. This is the gap that loop
formulas (Lin–Zhao) are designed to close. -/

/-- The positive self-loop `p ← p.` -/
def loopProgram : Program String := [{ head := "p", pos := ["p"] }]

theorem loop_supported_not_stable :
    SupportedModel loopProgram ["p"] ∧ ¬ IsStableModel loopProgram ["p"] := by
  decide

/-! ## A tight example used through the theorem.

`a.` and `b ← a.` with levels `a ↦ 0`, `b ↦ 1`. Stability of `{a, b}` is
derived from supportedness via Fages, not by `decide` on `IsStableModel`. -/

/-- A fact followed by a rule deriving a second atom from that fact. -/
def chainProgram : Program String :=
  [{ head := "a" }, { head := "b", pos := ["a"] }]

/-- A ranking that gives the fact a lower level than its consequence. -/
def chainLevel : String → Nat := fun s => if s = "b" then 1 else 0

theorem chainProgram_tight : Tight chainProgram chainLevel := by decide

example : IsStableModel chainProgram ["a", "b"] :=
  stable_of_supportedModel_tight chainProgram_tight (by decide)

end LeanASP
