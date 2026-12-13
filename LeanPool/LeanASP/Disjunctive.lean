/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.HT

/-!
# Disjunctive logic programs

A disjunctive rule has several head atoms,

    h₁; …; hₘ ← p₁, …, pₙ, not q₁, …, not q_k

and is satisfied when its body fires and *at least one* head is true. The
least-model definition of `LeanASP/Core.lean` no longer applies: a positive
disjunctive program has several minimal models, so stability is defined the
textbook way, as ⊆-minimality with respect to the reduct.

* `DRule`, `DProgram`, `DModels`, `dreduct`.
* `IsMinimalModel`, `IsStableModelD` — the Gelfond–Lifschitz definition.
* `IsMinimalModelDec` — deciding minimality by enumerating subsets.
* `DProgram.stableModels` with `dStableModels_sound` / `_complete` / `_correct`.
* `dstable_supported_strong` — the disjunctive support witness: a rule with
  `x` in the head, firing under `I`, whose *other* heads are all false and
  whose positive body avoids `x`.
* `dstable_antichain` — stable models are pairwise incomparable.
* `dmodels_dreduct_toDProgram` — reduct and embedding commute.
* `dstable_iff_stable` — on normal programs this agrees with `IsStableModel`,
  so the disjunctive layer is a conservative extension.
* `equilibrium_iff_dstable` — and it is exactly equilibrium logic for the
  formulas `body → h₁ ∨ … ∨ hₘ`.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-! ## Syntax and classical semantics. -/

/-- A disjunctive rule `heads ← pos, not neg`. -/
structure DRule (α : Type) where
  /-- The disjunction of possible conclusion atoms, empty for a constraint. -/
  heads : List α
  /-- Atoms required to be present. -/
  pos   : List α := []
  /-- Atoms required to be absent. -/
  neg   : List α := []
deriving DecidableEq, Repr

/-- A finite list of disjunctive rules. -/
abbrev DProgram α := List (DRule α)

/-- Same firing condition as in the normal case. -/
def DRule.fires (r : DRule α) (I : Interp α) : Prop :=
  (∀ p ∈ r.pos, p ∈ I) ∧ (∀ n ∈ r.neg, n ∉ I)

instance (r : DRule α) (I : Interp α) : Decidable (r.fires I) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `I` models a disjunctive program: every fired rule has a true head. -/
def DModels (P : DProgram α) (I : Interp α) : Prop :=
  ∀ r ∈ P, r.fires I → ∃ h ∈ r.heads, h ∈ I

instance (P : DProgram α) (I : Interp α) : Decidable (DModels P I) := by
  unfold DModels; exact inferInstance

/-- Gelfond–Lifschitz reduct, unchanged by the extra heads. -/
def dreduct (P : DProgram α) (I : Interp α) : DProgram α :=
  (P.filter (fun r => decide (∀ n ∈ r.neg, n ∉ I))).map (fun r => { r with neg := [] })

/-- Atoms mentioned in `P`. -/
def DProgram.atoms (P : DProgram α) : List α :=
  P.flatMap fun r => r.heads ++ r.pos ++ r.neg

theorem mem_dreduct_iff (P : DProgram α) (I : Interp α) (r' : DRule α) :
    r' ∈ dreduct P I ↔ ∃ r ∈ P, (∀ n ∈ r.neg, n ∉ I) ∧ r' = { r with neg := [] } := by
  unfold dreduct
  rw [List.mem_map]
  constructor
  · rintro ⟨r, hrF, heq⟩
    rcases List.mem_filter.mp hrF with ⟨hr, hd⟩
    exact ⟨r, hr, of_decide_eq_true hd, heq.symm⟩
  · rintro ⟨r, hr, hd, heq⟩
    exact ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hd⟩, heq.symm⟩

theorem dreduct_isPositive (P : DProgram α) (I : Interp α) :
    ∀ r ∈ dreduct P I, r.neg = [] := by
  intro r' hr'
  obtain ⟨_, _, _, heq⟩ := (mem_dreduct_iff P I r').mp hr'
  rw [heq]

theorem dmodels_iff_dmodels_dreduct (P : DProgram α) (I : Interp α) :
    DModels P I ↔ DModels (dreduct P I) I := by
  constructor
  · intro hM r' hr' hf'
    obtain ⟨r, hr, hneg, heq⟩ := (mem_dreduct_iff P I r').mp hr'
    have hf : r.fires I := ⟨fun p hp => hf'.1 p (by rw [heq]; exact hp), hneg⟩
    obtain ⟨h, hh, hhI⟩ := hM r hr hf
    exact ⟨h, by rw [heq]; exact hh, hhI⟩
  · intro hM r hr hf
    have hr' : ({ r with neg := [] } : DRule α) ∈ dreduct P I :=
      (mem_dreduct_iff P I _).mpr ⟨r, hr, hf.2, rfl⟩
    exact hM { r with neg := [] } hr' ⟨hf.1, fun n hn => by cases hn⟩

omit [DecidableEq α] in
/-- `DModels` inspects `I` only through membership. -/
theorem dmodels_congr {P : DProgram α} {I J : Interp α}
    (h : ∀ x, x ∈ I ↔ x ∈ J) (hM : DModels P I) : DModels P J := by
  intro r hr hf
  obtain ⟨x, hx, hxI⟩ := hM r hr ⟨fun p hp => (h p).mpr (hf.1 p hp),
    fun n hn hnI => hf.2 n hn ((h n).mp hnI)⟩
  exact ⟨x, hx, (h x).mp hxI⟩

theorem dreduct_congr (P : DProgram α) {I J : Interp α}
    (h : Interp.equiv I J = true) : dreduct P I = dreduct P J := by
  obtain ⟨hIJ, hJI⟩ := (equiv_iff I J).mp h
  unfold dreduct
  congr 1
  apply List.filter_congr
  intro r _
  apply decide_eq_decide.mpr
  exact ⟨fun hI n hn hnJ => hI n hn (hJI n hnJ), fun hJ n hn hnI => hJ n hn (hIJ n hnI)⟩

/-! ## Minimal models and stability. -/

/-- `I` is a ⊆-minimal model of `P`. -/
def IsMinimalModel (P : DProgram α) (I : Interp α) : Prop :=
  DModels P I ∧ ∀ J : Interp α, (∀ x ∈ J, x ∈ I) → DModels P J → ∀ x ∈ I, x ∈ J

/-- **Gelfond–Lifschitz for disjunctive programs**: `I` is stable iff it is a
    minimal model of its own reduct. -/
def IsStableModelD (P : DProgram α) (I : Interp α) : Prop :=
  IsMinimalModel (dreduct P I) I

/-- Minimality is decided by the subsets of `I`: nothing outside `I` can be a
    counterexample, and `DModels` sees `J` only through membership. -/
def IsMinimalModelDec (P : DProgram α) (I : Interp α) : Bool :=
  decide (DModels P I) &&
    (List.allSubsets I).all fun J => !decide (DModels P J) || decide (∀ x ∈ I, x ∈ J)

theorem minimalModelDec_iff (P : DProgram α) (I : Interp α) :
    IsMinimalModelDec P I = true ↔ IsMinimalModel P I := by
  rw [IsMinimalModelDec, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hM, hAll⟩
    refine ⟨of_decide_eq_true hM, fun J hsub hMJ => ?_⟩
    obtain ⟨K, hKmem, hKeq⟩ := exists_mem_allSubsets I J hsub
    obtain ⟨h₁, h₂⟩ := (equiv_iff J K).mp hKeq
    have hK : DModels P K := dmodels_congr (fun x => ⟨h₁ x, h₂ x⟩) hMJ
    rcases Bool.or_eq_true _ _ |>.mp (hAll K hKmem) with h' | h'
    · exact absurd (decide_eq_true hK) (by simpa using h')
    · exact fun x hx => h₂ x (of_decide_eq_true h' x hx)
  · rintro ⟨hM, hMin⟩
    refine ⟨decide_eq_true hM, fun K hK => ?_⟩
    by_cases hMK : DModels P K
    · exact Bool.or_eq_true _ _ |>.mpr
        (.inr (decide_eq_true (hMin K (mem_allSubsets_subset hK) hMK)))
    · exact Bool.or_eq_true _ _ |>.mpr (.inl (by simp [hMK]))

instance (P : DProgram α) (I : Interp α) : Decidable (IsMinimalModel P I) :=
  decidable_of_iff _ (minimalModelDec_iff P I)

instance (P : DProgram α) (I : Interp α) : Decidable (IsStableModelD P I) :=
  inferInstanceAs (Decidable (IsMinimalModel _ _))

/-! ## Support, and the atoms a stable model may contain. -/

/-- Removing `x` from `I` and asking what breaks is the standard way to read
    minimality; this is the rule it hands back. -/
theorem dstable_supported_strong {P : DProgram α} {I : Interp α}
    (hS : IsStableModelD P I) :
    ∀ x ∈ I, ∃ r ∈ P, x ∈ r.heads ∧ r.fires I ∧ x ∉ r.pos ∧
      ∀ h ∈ r.heads, h ≠ x → h ∉ I := by
  intro x hx
  obtain ⟨hM, hMin⟩ := hS
  have hJmem : ∀ y, y ∈ delAtom I x ↔ (y ∈ I ∧ y ≠ x) := fun _ => mem_delAtom
  have hJsub : ∀ y ∈ delAtom I x, y ∈ I := fun y hy => ((hJmem y).mp hy).1
  have hnot : ¬ ∀ r ∈ dreduct P I,
      r.fires (delAtom I x) → ∃ h ∈ r.heads, h ∈ delAtom I x := by
    intro hMJ
    exact ((hJmem x).mp (hMin (delAtom I x) hJsub hMJ x hx)).2 rfl
  obtain ⟨r', hr', hfail⟩ :=
    exists_not_of_not_forall_mem
      (P := fun r : DRule α => r.fires (delAtom I x) → ∃ h ∈ r.heads, h ∈ delAtom I x) hnot
  have hfJ : r'.fires (delAtom I x) := by
    by_cases hf : r'.fires (delAtom I x)
    · exact hf
    · exact absurd (fun h => absurd h hf) hfail
  have hnoHead : ¬ ∃ h ∈ r'.heads, h ∈ delAtom I x := fun h => hfail (fun _ => h)
  obtain ⟨r, hrP, hneg, heq⟩ := (mem_dreduct_iff P I r').mp hr'
  have hposI : ∀ p ∈ r.pos, p ∈ I := by
    intro p hp
    exact hJsub p (hfJ.1 p (by rw [heq]; exact hp))
  have hfI : r.fires I := ⟨hposI, hneg⟩
  obtain ⟨h, hh, hhI⟩ := hM r' hr' ⟨fun p hp => hJsub p (hfJ.1 p hp), fun n hn => by
    rw [heq] at hn; cases hn⟩
  have hhx : h = x := by
    by_cases hne : h = x
    · exact hne
    · exact absurd ⟨h, hh, (hJmem h).mpr ⟨hhI, hne⟩⟩ hnoHead
  refine ⟨r, hrP, ?_, hfI, ?_, ?_⟩
  · rw [heq] at hh; exact hhx ▸ hh
  · intro hxpos
    exact ((hJmem x).mp (hfJ.1 x (by rw [heq]; exact hxpos))).2 rfl
  · intro h' hh' hne hh'I
    exact hnoHead ⟨h', by rw [heq]; exact hh', (hJmem h').mpr ⟨hh'I, hne⟩⟩

/-- Every atom of a stable model is mentioned by the program. -/
theorem dstable_supported {P : DProgram α} {I : Interp α}
    (hS : IsStableModelD P I) : ∀ x ∈ I, x ∈ P.atoms := by
  intro x hx
  obtain ⟨r, hr, hhead, _, _, _⟩ := dstable_supported_strong hS x hx
  rw [DProgram.atoms, List.mem_flatMap]
  exact ⟨r, hr, List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hhead)))⟩

/-! ## Stability is invariant under set-equality. -/

theorem isStableModelD_congr {P : DProgram α} {I J : Interp α}
    (h : Interp.equiv I J = true) (hS : IsStableModelD P I) : IsStableModelD P J := by
  obtain ⟨hIJ, hJI⟩ := (equiv_iff I J).mp h
  obtain ⟨hM, hMin⟩ := hS
  rw [IsStableModelD, ← dreduct_congr P h]
  exact ⟨dmodels_congr (fun x => ⟨hIJ x, hJI x⟩) hM,
    fun K hK hMK x hx => hMin K (fun y hy => hJI y (hK y hy)) hMK x (hJI x hx)⟩

/-! ## Enumerating the stable models. -/

/-- All stable models of `P`, over the atoms it mentions. -/
def DProgram.stableModels (P : DProgram α) : List (Interp α) :=
  (List.allSubsets P.atoms.eraseDups).filter (IsStableModelD P ·)

theorem mem_dStableModels_iff (P : DProgram α) (I : Interp α) :
    I ∈ P.stableModels ↔
      I ∈ List.allSubsets P.atoms.eraseDups ∧ IsStableModelD P I := by
  unfold DProgram.stableModels
  rw [List.mem_filter]
  exact ⟨fun ⟨h, hS⟩ => ⟨h, of_decide_eq_true hS⟩, fun ⟨h, hS⟩ => ⟨h, decide_eq_true hS⟩⟩

theorem dStableModels_sound (P : DProgram α) :
    ∀ I ∈ P.stableModels, IsStableModelD P I :=
  fun _ h => ((mem_dStableModels_iff P _).mp h).2

theorem dStableModels_complete (P : DProgram α) {I : Interp α}
    (hS : IsStableModelD P I) : ∃ J ∈ P.stableModels, Interp.equiv I J = true := by
  obtain ⟨J, hJmem, hJeq⟩ :=
    exists_mem_allSubsets P.atoms.eraseDups I
      fun x hx => mem_eraseDups.mpr (dstable_supported hS x hx)
  exact ⟨J, (mem_dStableModels_iff P J).mpr ⟨hJmem, isStableModelD_congr hJeq hS⟩, hJeq⟩

theorem dStableModels_correct (P : DProgram α) (I : Interp α) :
    (∃ J ∈ P.stableModels, Interp.equiv I J = true) ↔ IsStableModelD P I := by
  refine ⟨?_, dStableModels_complete P⟩
  rintro ⟨J, hJ, hIJ⟩
  exact isStableModelD_congr (equiv_symm hIJ) (dStableModels_sound P J hJ)

/-! ## Stable models are an antichain. -/

theorem dreduct_mono {P : DProgram α} {I J : Interp α} (h : ∀ x ∈ I, x ∈ J) :
    ∀ r ∈ dreduct P J, r ∈ dreduct P I := by
  intro r' hr'
  obtain ⟨r, hr, hneg, heq⟩ := (mem_dreduct_iff P J r').mp hr'
  exact (mem_dreduct_iff P I r').mpr ⟨r, hr, fun n hn hnI => hneg n hn (h n hnI), heq⟩

theorem dstable_antichain {P : DProgram α} {I J : Interp α}
    (hI : IsStableModelD P I) (hJ : IsStableModelD P J) (hSub : ∀ x ∈ I, x ∈ J) :
    Interp.equiv I J = true :=
  (equiv_iff I J).mpr
    ⟨hSub, hJ.2 I hSub fun r hr =>
      (dmodels_iff_dmodels_dreduct P I).mp
        ((dmodels_iff_dmodels_dreduct P I).mpr hI.1) r (dreduct_mono hSub r hr)⟩

/-! ## Conservativity: normal programs, read disjunctively.

A normal rule is a disjunctive rule with a one-atom head. Reduct and models
commute with that embedding, so the disjunctive definition (minimal model of
the reduct) collapses to `IsStableModel` — which is `stable_iff_minimal_reduct`
on the other side. -/

/-- View a normal rule as a disjunctive rule with a singleton head. -/
def Rule.toDRule (r : Rule α) : DRule α := { heads := [r.head], pos := r.pos, neg := r.neg }

/-- Embed a normal program into the disjunctive language rule by rule. -/
def Program.toDProgram (P : Program α) : DProgram α := P.map Rule.toDRule

omit [DecidableEq α] in
theorem dmodels_toDProgram (P : Program α) (I : Interp α) :
    DModels P.toDProgram I ↔ Models P I := by
  constructor
  · intro hM r hr hf
    obtain ⟨h, hh, hhI⟩ := hM r.toDRule (List.mem_map.mpr ⟨r, hr, rfl⟩) hf
    rcases List.mem_singleton.mp hh with rfl
    exact hhI
  · intro hM r' hr' hf'
    rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
    exact ⟨r.head, List.mem_singleton.mpr rfl, hM r hr hf'⟩

/-- Reduct and embedding commute, at the level that matters: the disjunctive
    reduct of an embedded program has exactly the models of the normal reduct. -/
theorem dmodels_dreduct_toDProgram (P : Program α) (I J : Interp α) :
    DModels (dreduct P.toDProgram I) J ↔ Models (reduct P I) J := by
  constructor
  · intro hM r' hr' hf'
    obtain ⟨r, hr, hneg, heq⟩ := (mem_reduct_iff P I r').mp hr'
    have hr'' : ({ r.toDRule with neg := [] } : DRule α) ∈ dreduct P.toDProgram I :=
      (mem_dreduct_iff _ I _).mpr ⟨r.toDRule, List.mem_map.mpr ⟨r, hr, rfl⟩, hneg, rfl⟩
    obtain ⟨h, hh, hhJ⟩ :=
      hM _ hr'' ⟨fun p hp => hf'.1 p (by rw [heq]; exact hp), fun n hn => by cases hn⟩
    rcases List.mem_singleton.mp hh with rfl
    rw [heq]; exact hhJ
  · intro hM r'' hr'' hf''
    obtain ⟨rd, hrd, hneg, heq⟩ := (mem_dreduct_iff _ I r'').mp hr''
    rcases List.mem_map.mp hrd with ⟨r, hr, rfl⟩
    have hr' : ({ r with neg := [] } : Rule α) ∈ reduct P I :=
      (mem_reduct_iff P I _).mpr ⟨r, hr, hneg, rfl⟩
    have hhead := hM _ hr' ⟨fun p hp => hf''.1 p (by rw [heq]; exact hp),
      fun n hn => by cases hn⟩
    exact ⟨r.head, by rw [heq]; exact List.mem_singleton.mpr rfl, hhead⟩

/-- **Conservative extension.** Read as a disjunctive program with singleton
    heads, a normal program has exactly the stable models it always had. -/
theorem dstable_iff_stable (P : Program α) (I : Interp α) :
    IsStableModelD P.toDProgram I ↔ IsStableModel P I := by
  rw [IsStableModelD, stable_iff_minimal_reduct]
  constructor
  · rintro ⟨hM, hMin⟩
    exact ⟨(dmodels_dreduct_toDProgram P I I).mp hM,
      fun J hJ hMJ => hMin J hJ ((dmodels_dreduct_toDProgram P I J).mpr hMJ)⟩
  · rintro ⟨hM, hMin⟩
    exact ⟨(dmodels_dreduct_toDProgram P I I).mpr hM,
      fun J hJ hMJ => hMin J hJ ((dmodels_dreduct_toDProgram P I J).mp hMJ)⟩

/-! ## Equilibrium logic for disjunctive programs.

`body → h₁ ∨ … ∨ hₘ` is the formula of a disjunctive rule; its equilibrium
models are the stable models. Pearce's theorem again, now with the
disjunction in the consequent. -/

/-- Translate a disjunctive rule's positive and negative body into a formula. -/
def DRule.bodyFormula (r : DRule α) : Formula α := bodyFormulaOf r.pos r.neg

/-- Translate a disjunctive rule into an implication with a disjunctive head. -/
def DRule.toFormula (r : DRule α) : Formula α :=
  Formula.imp r.bodyFormula (Formula.disjAll (r.heads.map Formula.atom))

/-- Translate a disjunctive program into a list of formulas. -/
def DProgram.toFormulas (P : DProgram α) : List (Formula α) := P.map DRule.toFormula

theorem eval_dbodyFormula (r : DRule α) (I : Interp α) :
    r.bodyFormula.eval I = true ↔ r.fires I :=
  eval_bodyFormulaOf r.pos r.neg I

theorem htEval_dbodyFormula (r : DRule α) (H T : Interp α) :
    htEval H T r.bodyFormula = true ↔ ((∀ p ∈ r.pos, p ∈ H) ∧ (∀ n ∈ r.neg, n ∉ T)) :=
  htEval_bodyFormulaOf r.pos r.neg H T

theorem htModels_toFormulasD (P : DProgram α) (H T : Interp α) :
    HTModels H T P.toFormulas ↔ DModels (dreduct P T) H ∧ DModels P T := by
  constructor
  · intro h
    have key : ∀ r ∈ P,
        ((htEval H T r.bodyFormula = true → ∃ x ∈ r.heads, x ∈ H)
          ∧ (r.bodyFormula.eval T = true → ∃ x ∈ r.heads, x ∈ T)) := by
      intro r hr
      have hf := h r.toFormula (List.mem_map.mpr ⟨r, hr, rfl⟩)
      rw [DRule.toFormula] at hf
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ |>.mp hf
      refine ⟨fun hb => ?_, fun hb => ?_⟩
      · rcases Bool.or_eq_true _ _ |>.mp h₁ with h' | h'
        · simp [hb] at h'
        · obtain ⟨φ, hφ, hev⟩ := (htEval_disjAll H T _).mp h'
          rcases List.mem_map.mp hφ with ⟨x, hx, rfl⟩
          exact ⟨x, hx, of_decide_eq_true hev⟩
      · rcases Bool.or_eq_true _ _ |>.mp h₂ with h' | h'
        · simp [hb] at h'
        · obtain ⟨x, hx, hxT⟩ := (eval_disjAll_atoms T r.heads).mp h'
          exact ⟨x, hx, hxT⟩
    refine ⟨?_, ?_⟩
    · intro r' hr' hf'
      obtain ⟨r, hr, hneg, heq⟩ := (mem_dreduct_iff P T r').mp hr'
      have hb : htEval H T r.bodyFormula = true :=
        (htEval_dbodyFormula r H T).mpr ⟨fun p hp => hf'.1 p (by rw [heq]; exact hp), hneg⟩
      obtain ⟨x, hx, hxH⟩ := (key r hr).1 hb
      exact ⟨x, by rw [heq]; exact hx, hxH⟩
    · intro r hr hf
      exact (key r hr).2 ((eval_dbodyFormula r T).mpr hf)
  · rintro ⟨hR, hP⟩ φ hφ
    rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
    rw [DRule.toFormula]
    refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
    · cases hb : htEval H T r.bodyFormula with
      | false => simp
      | true =>
          obtain ⟨hpos, hneg⟩ := (htEval_dbodyFormula r H T).mp hb
          have hr' : ({ r with neg := [] } : DRule α) ∈ dreduct P T :=
            (mem_dreduct_iff P T _).mpr ⟨r, hr, hneg, rfl⟩
          obtain ⟨x, hx, hxH⟩ := hR _ hr' ⟨hpos, fun n hn => by cases hn⟩
          refine Bool.or_eq_true _ _ |>.mpr (.inr ((htEval_disjAll H T _).mpr ?_))
          exact ⟨Formula.atom x, List.mem_map.mpr ⟨x, hx, rfl⟩, decide_eq_true hxH⟩
    · cases hb : r.bodyFormula.eval T with
      | false => simp
      | true =>
          obtain ⟨x, hx, hxT⟩ := hP r hr ((eval_dbodyFormula r T).mp hb)
          exact Bool.or_eq_true _ _ |>.mpr
            (.inr ((eval_disjAll_atoms T r.heads).mpr ⟨x, hx, hxT⟩))

/-- **Pearce's theorem, disjunctive case.** -/
theorem equilibrium_iff_dstable (P : DProgram α) (T : Interp α) :
    IsEquilibrium P.toFormulas T ↔ IsStableModelD P T := by
  constructor
  · rintro ⟨hTot, hMin⟩
    obtain ⟨_, hPT⟩ := (htModels_toFormulasD P T T).mp hTot
    exact ⟨(dmodels_iff_dmodels_dreduct P T).mp hPT,
      fun J hJ hMJ => hMin J hJ ((htModels_toFormulasD P J T).mpr ⟨hMJ, hPT⟩)⟩
  · rintro ⟨hM, hMin⟩
    have hPT : DModels P T := (dmodels_iff_dmodels_dreduct P T).mpr hM
    exact ⟨(htModels_toFormulasD P T T).mpr ⟨hM, hPT⟩,
      fun J hJ hHT => hMin J hJ ((htModels_toFormulasD P J T).mp hHT).1⟩

/-! ## Examples.

Disjunction is minimal, not exclusive: `a; b.` has the two stable models
`{a}` and `{b}`, and adding `a.` leaves only `{a}` — never `{a, b}`. -/

/-- `a; b.` -/
def dEx1 : DProgram String := [{ heads := ["a", "b"] }]

/-- `a; b.  a.` -/
def dEx2 : DProgram String := [{ heads := ["a", "b"] }, { heads := ["a"] }]

/-- `a; b.  a ← b.  b ← a.` — the cycle forces both atoms into one model. -/
def dEx3 : DProgram String :=
  [{ heads := ["a", "b"] }, { heads := ["a"], pos := ["b"] }, { heads := ["b"], pos := ["a"] }]

/-- Minimality is *global*: `a; b.  b ← not c.` has `{b}` as its only
    stable model, because `{a}` does not satisfy the second rule. -/
def dEx4 : DProgram String :=
  [{ heads := ["a", "b"] }, { heads := ["b"], neg := ["c"] }]

/-- The disjunctive reading of a normal program agrees with the normal one. -/
example : IsStableModelD chainProgram.toDProgram ["a", "b"] :=
  (dstable_iff_stable chainProgram ["a", "b"]).mpr (by decide)

/-- …and via equilibrium logic. -/
example : IsStableModelD dEx1 ["a"] :=
  (equilibrium_iff_dstable dEx1 ["a"]).mp ((equilibriumDec_iff _ _).mp (by decide))

end LeanASP
