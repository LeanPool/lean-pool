/-
Copyright (c) 2023 PDL formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDL formalization contributors (see project card)
-/


module

public import LeanPool.PDL.Sequent
public import LeanPool.PDL.Local.UnfoldBox
public import LeanPool.PDL.Local.UnfoldDia
public import Mathlib.Data.Finset.Sort

/-! # One-sided and loaded local rules -/

@[expose] public section

namespace PDL

open HasLength

/-! ## One-sided local rules -/

/-- Local rules replace a given set of formulas by other sets, one for each branch.
The set of resulting branches can be empty, representing that the given set is closed.
In the Haskell prover this is done in "ruleFor" in the Logic.PDL.Prove.Tree module. -/
inductive OneSidedLocalRule : Finset Formula → Finset (Finset Formula) → Type
  -- PROP LOGIC
  -- closing rules:
  | bot                 : OneSidedLocalRule {⊥}      ∅
  | not (φ   : Formula) : OneSidedLocalRule {φ, ~φ}  ∅
  | neg (φ   : Formula) : OneSidedLocalRule {~~φ}    {{φ}}
  | con (φ ψ : Formula) : OneSidedLocalRule {φ ⋀ ψ}  {{φ,ψ}}
  | nCo (φ ψ : Formula) : OneSidedLocalRule {~(φ⋀ψ)} {{~φ}, {~ψ}}
  -- PROGRAMS
  -- the two general local rules:
  | box (α φ) : (notAtom : ¬ α.isAtomic) → OneSidedLocalRule { ⌈α⌉φ} (unfoldBox     α φ).pdlToFinFin
  | dia (α φ) : (notAtom : ¬ α.isAtomic) → OneSidedLocalRule {~⌈α⌉φ} (unfoldDiamond α φ).pdlToFinFin
  deriving Repr

/-- The precondition of a `OneSidedLocalRule` determines the rule. -/
theorem OneSidedLocalRule.heq_of_precond_eq : ∀ {X B X' B' : _}
    (a : OneSidedLocalRule X B) (b : OneSidedLocalRule X' B'), X = X' → HEq a b := by
  intro X B X' B' a b h
  cases a <;> cases b <;>
    first
      | rfl
      | exact absurd h (pair_neg_ne_singleton _ _)
      | exact absurd h.symm (pair_neg_ne_singleton _ _)
      | (cases pair_neg_inj h; rfl)
      | (exfalso; simp_all; done)
      | (rw [Finset.singleton_inj] at h; injections; subst_eqs; rfl)

instance oneSidedLocalRuleSubsingleton (X B) : Subsingleton (OneSidedLocalRule X B) :=
  ⟨fun a b => eq_of_heq (OneSidedLocalRule.heq_of_precond_eq a b rfl)⟩

instance : DecidableEq (OneSidedLocalRule X B) := fun a b => isTrue (Subsingleton.elim a b)

theorem oneSidedLocalRuleTruth (lr : OneSidedLocalRule X B) :
      con X.sort ≡ B.pdlDiscon :=
  by
  intro W M w
  cases lr
  all_goals
    try
      simp only [Finset.sort_singleton, con.eq_2, evaluate, Finset.disconEval,
        Finset.notMem_empty, false_and, exists_const, evaluate_con_sort, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq, and_not_self, evaluate.eq_3, not_not,
        exists_eq_left, evaluate.eq_4, not_and, exists_eq_or_imp, ↓existsAndEq, true_and]
      try tauto
      done
    -- takes care of all propositional rules
  case box α φ notAtom =>
    rw [conEval]
    simp only [Finset.sort_singleton, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      evaluate, List.pdlToFinFin]
    have := localBoxTruth α φ W M w
    simp only [evaluate, disEval, List.mem_map, exists_exists_and_eq_and, unfoldBox, List.map_map,
      Finset.disconEval, List.mem_toFinset, Function.comp_apply] at *
    convert this
    rw [conEval]
  case dia α φ notAtom =>
    rw [conEval, Finset.disconEval]
    simp only [Finset.sort_singleton, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.pdlToFinFin, List.mem_toFinset, List.mem_map, exists_exists_and_eq_and]
    have := localDiamondTruth α φ W M w
    rw [disEval] at this
    simp only [List.mem_map, Prod.exists, ↓existsAndEq, and_true] at this
    unfold unfoldDiamond
    simp only [List.mem_map, Prod.exists, ↓existsAndEq, and_true]
    convert this
    rw [conEval]

/-- All one-sided local rules have a non-empty precondition. -/
lemma OneSidedLocalRule.precond_ne_nil {precond ress} (orule : OneSidedLocalRule precond ress) :
    precond ≠ {} := by
  cases orule <;> simp

/-! ## Loaded Rules -/

/-- Convert list-valued formula components to finsets while preserving optional loadings. -/
@[simp]
def _root_.List.pdlToFinFinOpt [DecidableEq α] [DecidableEq β] :
    List (List α × Option β) → Finset (Finset α × Option β)
  | LS => (LS.map (fun ⟨L,O⟩ => ⟨L.toFinset, O⟩)).toFinset

/-- The loaded diamond rule, given by `unfoldDiamondLoaded`.
In MB page 19 these were multiple rules ¬u, ¬; ¬* and ¬?.
It replaces the loaded formula by up to one loaded formula and a list of normal formulas.
It's a bit annoying to need the rule twice here due to the definition of LoadFormula
and the extra definition of `unfoldDiamondLoaded'`. -/
inductive LoadRule : NegLoadFormula → Finset (Finset Formula × Option NegLoadFormula) → Type
  | dia  {α χ} : (notAtom : ¬ α.isAtomic)
                → LoadRule (~'⌊α⌋(χ : LoadFormula)) (unfoldDiamondLoaded  α χ).pdlToFinFinOpt
  | dia' {α φ} : (notAtom : ¬ α.isAtomic)
                → LoadRule (~'⌊α⌋(φ : Formula    )) (unfoldDiamondLoaded' α φ).pdlToFinFinOpt
  deriving DecidableEq, Repr

/-- Unloading a pair and then going to `Finset`s is the same as `pairUnloadSet`. -/
lemma toFinset_pairUnload (p : List Formula × Option NegLoadFormula) :
    (pairUnload p).toFinset = pairUnloadSet (p.1.toFinset, p.2) := by
  rcases p with ⟨L, _ | nlf⟩ <;> simp [pairUnload, pairUnloadSet]

lemma unfoldDiamondLoaded_eqFin α χ :
    (unfoldDiamond α χ.unload).pdlToFinFin
    = (Finset.image pairUnloadSet (unfoldDiamondLoaded α χ).pdlToFinFinOpt) := by
  rw [← unfoldDiamondLoaded_eq α χ]
  simp only [List.pdlToFinFin, List.pdlToFinFinOpt, List.toFinset_map_eq_image, List.map_map,
    Finset.image_image]
  congr 1
  funext p
  exact toFinset_pairUnload p

lemma unfoldDiamondLoaded'_eqFin α φ :
    (unfoldDiamond α φ).pdlToFinFin
    = (Finset.image pairUnloadSet (unfoldDiamondLoaded' α φ).pdlToFinFinOpt) := by
  rw [← unfoldDiamondLoaded'_eq α φ]
  simp only [List.pdlToFinFin, List.pdlToFinFinOpt, List.toFinset_map_eq_image, List.map_map,
    Finset.image_image]
  congr 1
  funext p
  exact toFinset_pairUnload p

/-- Given a LoadRule application, define the equivalent unloaded rule application.
This allows re-using `oneSidedLocalRuleTruth` to prove `loadRuleTruth`. -/
def LoadRule.unload : LoadRule (~'χ) B → OneSidedLocalRule {~χ.unload} (B.image pairUnloadSet)
| @dia α χ notAtom => unfoldDiamondLoaded_eqFin α χ ▸ OneSidedLocalRule.dia α χ.unload notAtom
| @dia' α φ notAtom => unfoldDiamondLoaded'_eqFin α φ ▸ OneSidedLocalRule.dia α φ notAtom

/-- The loaded unfold rule is sound and invertible.
In the notes this is part of localRuleTruth. -/
theorem loadRuleTruth (lr : LoadRule (~'χ) B) :
    (~χ.unload) ≡ dis (B.image (con ∘ Finset.sort ∘ pairUnloadSet)).sort :=
  by
  intro W M w
  have := oneSidedLocalRuleTruth (lr.unload) W M w
  simp only [Finset.sort_singleton, con.eq_2, evaluate, Finset.disconEval, Finset.mem_image,
    Prod.exists, ↓existsAndEq, and_true] at this
  simp only [evaluate, disEval]
  rw [this]
  clear this
  simp only [Finset.mem_sort, Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨a, b, hab, h⟩
    exact ⟨_, ⟨(a, b), hab, rfl⟩, (evaluate_con_sort _).2 h⟩
  · rintro ⟨f, ⟨p, hp, rfl⟩, hf⟩
    exact ⟨p.1, p.2, hp, (evaluate_con_sort _).1 hf⟩
  /- Old proof, before the refactoring to `Finset`:
  simp only [Prod.exists]
  constructor
  · rintro ⟨Y, ⟨a, ⟨b, ab_in_B, def_Y⟩⟩, w_Y⟩
    use con Y
    simp_all only [conEval, implies_true, and_true]
    use a, b, ab_in_B
    rw [← def_Y]
    simp
  · rintro ⟨f, ⟨a, b, ab_in_B, def_f⟩, w_f⟩
    subst def_f
    simp at w_f
    rw [conEval] at w_f
    use pairUnload (a,b)
    constructor
    · use a, b
    · exact w_f
  -/

end PDL
