/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Formula

/-!
# Loop formulas

Fages' theorem needs tightness. The gap it leaves is exactly the atoms that
support each other in a positive cycle: `p ← p.` satisfies its completion at
`{p}` and is not stable. Lin and Zhao close the gap by adding, for a set `L`
of atoms, the *loop formula*

    ⋁_{a ∈ L} a  →  ⋁_{r ∈ ES(L)} body(r),

where the external support `ES(L)` collects the rules whose head is in `L`
and whose positive body avoids `L`. Nothing may be believed on the strength
of a cycle it is itself inside.

* `Program.externalSupport`, `Program.loopFormula` — the syntax.
* `stable_sat_loopFormula` — every stable model satisfies the loop formula of
  *every* set `L`, no restriction.
* `stable_of_models_of_loopFormula` — one loop formula suffices for the
  converse: the one for the unfounded set `I \ leastModel(Pᴵ)`.
* `stable_iff_models_and_loops`, `stable_iff_sat_completion_loopFormulas` —
  `I` is stable iff it satisfies `comp(P)` together with the loop formulas.

`Program.loopFormulas` ranges over *all* subsets of `atoms(P)`, so it has
`2^{|atoms|}` elements. That is the unfounded-set formulation, and it is what
the proofs below need. Genuine Lin–Zhao restricts `L` to the loops of the
positive dependency graph, which is what makes the translation useful in
practice; that restriction needs an SCC argument and is still open here.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-! ## Disjunctions of atoms and of rule bodies. -/

theorem eval_disjAll_bodies_of (Q : Program α) (I : Interp α) :
    (Formula.disjAll (Q.map Rule.bodyFormula)).eval I = true ↔ ∃ r ∈ Q, r.fires I := by
  rw [Formula.eval_disjAll]
  constructor
  · rintro ⟨φ, hφ, hev⟩
    rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
    exact ⟨r, hr, (eval_bodyFormula r I).mp hev⟩
  · rintro ⟨r, hr, hf⟩
    exact ⟨r.bodyFormula, List.mem_map.mpr ⟨r, hr, rfl⟩, (eval_bodyFormula r I).mpr hf⟩

/-! ## External support and the loop formula. -/

/-- Rules that can support `L` from outside: head in `L`, positive body
    disjoint from `L`. -/
def Program.externalSupport (P : Program α) (L : List α) : Program α :=
  P.filter (fun r => decide (r.head ∈ L ∧ ∀ p ∈ r.pos, p ∉ L))

theorem mem_externalSupport {P : Program α} {L : List α} {r : Rule α} :
    r ∈ P.externalSupport L ↔ r ∈ P ∧ r.head ∈ L ∧ ∀ p ∈ r.pos, p ∉ L := by
  simp [Program.externalSupport, List.mem_filter]

/-- The loop formula of `L`: believing any atom of `L` requires a rule that
    supports `L` from outside `L`. -/
def Program.loopFormula (P : Program α) (L : List α) : Formula α :=
  Formula.imp (Formula.disjAll (L.map Formula.atom))
              (Formula.disjAll ((P.externalSupport L).map Rule.bodyFormula))

theorem eval_loopFormula (P : Program α) (I L : Interp α) :
    (P.loopFormula L).eval I = true ↔
      ((∃ x ∈ L, x ∈ I) → ∃ r ∈ P, r.head ∈ L ∧ (∀ p ∈ r.pos, p ∉ L) ∧ r.fires I) := by
  rw [Program.loopFormula, Formula.eval_imp, eval_disjAll_atoms, eval_disjAll_bodies_of]
  constructor
  · intro h hex
    obtain ⟨r, hr, hf⟩ := h hex
    obtain ⟨hrP, hhead, hpos⟩ := mem_externalSupport.mp hr
    exact ⟨r, hrP, hhead, hpos, hf⟩
  · intro h hex
    obtain ⟨r, hrP, hhead, hpos, hf⟩ := h hex
    exact ⟨r, mem_externalSupport.mpr ⟨hrP, hhead, hpos⟩, hf⟩

/-- `L`-membership is all a loop formula sees, so set-equal `L` agree. -/
theorem loopFormula_congr {P : Program α} {I : Interp α} {L L' : List α}
    (h : ∀ x, x ∈ L ↔ x ∈ L') (hEval : (P.loopFormula L).eval I = true) :
    (P.loopFormula L').eval I = true := by
  rw [eval_loopFormula] at hEval ⊢
  rintro ⟨x, hxL', hxI⟩
  obtain ⟨r, hrP, hhead, hpos, hf⟩ := hEval ⟨x, (h x).mpr hxL', hxI⟩
  exact ⟨r, hrP, (h r.head).mp hhead, fun p hp hpL' => hpos p hp ((h p).mpr hpL'), hf⟩

/-! ## Stable models satisfy every loop formula.

The derivation of `leastModel (Pᴵ)` reaches `L` at some round; the rule that
first put an atom of `L` there cannot have had a positive body atom inside
`L`, or `L` would have been reached earlier. That rule is the external
support. -/

omit [DecidableEq α] in
private theorem exists_mem_of_not_forall {l : List α} {p : α → Prop} [DecidablePred p]
    (h : ¬ ∀ x ∈ l, ¬ p x) : ∃ x ∈ l, p x := by
  induction l with
  | nil => exact absurd (fun x hx => by cases hx) h
  | cons a as ih =>
      by_cases ha : p a
      · exact ⟨a, List.mem_cons_self, ha⟩
      · refine (ih fun hall => h fun x hx => ?_).imp
          fun x hx => ⟨List.mem_cons.mpr (.inr hx.1), hx.2⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hall x hx'

private theorem exists_extSupport_of_stepIter (Q : Program α) (L : List α) :
    ∀ n, (∃ x ∈ stepIter Q n, x ∈ L) →
      ∃ r ∈ Q, r.head ∈ L ∧ (∀ p ∈ r.pos, p ∉ L) ∧ (∀ p ∈ r.pos, p ∈ stepIter Q n) := by
  intro n
  induction n with
  | zero => rintro ⟨x, hx, _⟩; cases hx
  | succ n ih =>
      rintro ⟨x, hx, hxL⟩
      rw [stepIter_succ, mem_step_iff] at hx
      rcases hx with h | ⟨r, hr, hf, heq⟩
      · obtain ⟨r, hrQ, hh, hne, hsub⟩ := ih ⟨x, h, hxL⟩
        exact ⟨r, hrQ, hh, hne, fun p hp => stepIter_mono Q n (hsub p hp)⟩
      · by_cases hcase : ∀ p ∈ r.pos, p ∉ L
        · exact ⟨r, hr, heq ▸ hxL, hcase, fun p hp => stepIter_mono Q n (hf.1 p hp)⟩
        · obtain ⟨p, hpr, hpL⟩ := exists_mem_of_not_forall hcase
          obtain ⟨r', hrQ, hh, hne, hsub⟩ := ih ⟨p, hf.1 p hpr, hpL⟩
          exact ⟨r', hrQ, hh, hne, fun q hq => stepIter_mono Q n (hsub q hq)⟩

/-- Every stable model satisfies the loop formula of every set of atoms. -/
theorem stable_sat_loopFormula {P : Program α} {I : Interp α}
    (hS : IsStableModel P I) (L : List α) : (P.loopFormula L).eval I = true := by
  rw [eval_loopFormula]
  rintro ⟨x, hxL, hxI⟩
  obtain ⟨hFwd, hBwd⟩ := (equiv_iff I (leastModel (reduct P I))).mp hS
  have hx : x ∈ stepIter (reduct P I) ((reduct P I).atoms.length + 1) := hFwd x hxI
  obtain ⟨r', hr', hh, hne, hsub⟩ :=
    exists_extSupport_of_stepIter (reduct P I) L _ ⟨x, hx, hxL⟩
  obtain ⟨r, hrP, hneg, heq⟩ := (mem_reduct_iff P I r').mp hr'
  subst heq
  exact ⟨r, hrP, hh, hne, fun p hp => hBwd p (hsub p hp), hneg⟩

/-! ## One loop formula suffices for the converse.

If `I` models `P` but is not stable, the atoms it believes without derivation,
`U = I \ leastModel(Pᴵ)`, have no external support that fires: such a rule
would have its positive body inside `leastModel(Pᴵ)`, which is closed under
the reduct, so its head would be derived after all. -/

theorem stable_of_models_of_loopFormula {P : Program α} {I : Interp α}
    (hM : Models P I)
    (hL : (P.loopFormula (I.filter fun x =>
            decide (x ∉ leastModel (reduct P I)))).eval I = true) :
    IsStableModel P I := by
  have hMR : Models (reduct P I) I := (models_iff_models_reduct P I).mp hM
  have hback : ∀ x ∈ leastModel (reduct P I), x ∈ I :=
    leastModel_subset_model_positive hMR (reduct_isPositive P I)
  rw [eval_loopFormula] at hL
  have hforward : ∀ x ∈ I, x ∈ leastModel (reduct P I) := by
    intro x hxI
    by_cases hx : x ∈ leastModel (reduct P I)
    · exact hx
    · exfalso
      obtain ⟨r, hrP, hhead, hposU, hf⟩ :=
        hL ⟨x, List.mem_filter.mpr ⟨hxI, decide_eq_true hx⟩, hxI⟩
      have hr' : ({ r with neg := [] } : Rule α) ∈ reduct P I :=
        (mem_reduct_iff P I _).mpr ⟨r, hrP, hf.2, rfl⟩
      have hposM : ∀ p ∈ r.pos, p ∈ leastModel (reduct P I) := by
        intro p hp
        by_cases hpM : p ∈ leastModel (reduct P I)
        · exact hpM
        · exact absurd (List.mem_filter.mpr ⟨hf.1 p hp, decide_eq_true hpM⟩) (hposU p hp)
      have hderived := leastModel_is_model (reduct P I) _ hr' ⟨hposM, fun n hn => by cases hn⟩
      exact absurd hderived (of_decide_eq_true (List.mem_filter.mp hhead).2)
  exact (equiv_iff I (leastModel (reduct P I))).mpr ⟨hforward, hback⟩

/-- **Lin–Zhao, unfounded-set form.** Stability is classical modelhood plus
    the loop formulas. -/
theorem stable_iff_models_and_loops {P : Program α} {I : Interp α} :
    IsStableModel P I ↔ Models P I ∧ ∀ L : List α, (P.loopFormula L).eval I = true :=
  ⟨fun hS => ⟨stable_implies_models hS, stable_sat_loopFormula hS⟩,
   fun ⟨hM, hL⟩ => stable_of_models_of_loopFormula hM (hL _)⟩

/-! ## The finite formula set. -/

/-- Loop formulas for every subset of `atoms(P)`: `2^{|atoms|}` formulas. -/
def Program.loopFormulas (P : Program α) : List (Formula α) :=
  (List.allSubsets P.atoms.eraseDups).map P.loopFormula

theorem stable_sat_loopFormulas {P : Program α} {I : Interp α}
    (hS : IsStableModel P I) : Sat I P.loopFormulas := by
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨L, _, rfl⟩
  exact stable_sat_loopFormula hS L

theorem stable_of_sat_loopFormulas {P : Program α} {I : Interp α}
    (hM : Models P I) (hI : ∀ x ∈ I, x ∈ P.atoms) (h : Sat I P.loopFormulas) :
    IsStableModel P I := by
  refine stable_of_models_of_loopFormula hM ?_
  obtain ⟨L', hL'mem, hequiv⟩ :=
    exists_mem_allSubsets P.atoms.eraseDups _
      (fun x hx => mem_eraseDups.mpr (hI x (List.mem_filter.mp hx).1))
  obtain ⟨h1, h2⟩ := (equiv_iff _ L').mp hequiv
  exact loopFormula_congr (fun x => ⟨h2 x, h1 x⟩)
    (h _ (List.mem_map.mpr ⟨L', hL'mem, rfl⟩))

/-- **Lin–Zhao, syntactic form.** Over the atoms of `P`, the models of
    `comp(P) ∪ LF(P)` are exactly the stable models — no tightness needed. -/
theorem stable_iff_sat_completion_loopFormulas {P : Program α} {I : Interp α}
    (hI : ∀ x ∈ I, x ∈ P.atoms) :
    IsStableModel P I ↔ Sat I (P.completion ++ P.loopFormulas) := by
  constructor
  · intro hS φ hφ
    rcases List.mem_append.mp hφ with h | h
    · exact stable_sat_completion hS φ h
    · exact stable_sat_loopFormulas hS φ h
  · intro h
    exact stable_of_sat_loopFormulas
      (sat_completion_supportedModel hI fun φ hφ => h φ (List.mem_append.mpr (.inl hφ))).1
      hI (fun φ hφ => h φ (List.mem_append.mpr (.inr hφ)))

/-! ## The gap, closed.

`{p}` satisfies `comp(p ← p.)` and fails the loop formula of `{p}`: the only
rule for `p` has `p` in its positive body, so `ES({p})` is empty and the
consequent is the empty disjunction `⊥`. -/

theorem loop_fails_loopFormula : ¬ Sat ["p"] loopProgram.loopFormulas := by decide

/-! ## A non-tight program handled through the theorem.

`p ← q. q ← p. p ← not r.` has the positive cycle `p ↔ q`, so Fages does not
apply; `{p, q}` is stable and the loop formulas certify it. -/

/-- A positive dependency cycle with a rule from outside the cycle that can support it. -/
def cycleProgram : Program String :=
  [{ head := "p", pos := ["q"] }, { head := "q", pos := ["p"] },
   { head := "p", neg := ["r"] }]

example : IsStableModel cycleProgram ["p", "q"] :=
  (stable_iff_sat_completion_loopFormulas (by decide)).mpr (by decide)

end LeanASP
