/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Core

/-!
# Soundness and completeness theorems for the ASP semantics

Headline results (proved below, no `sorry`):

* `step_inflationary`            — `I ⊆ step P I` (set-wise).
* `stepIter_mono_le`             — `n ≤ m → stepIter P n ⊆ stepIter P m`.
* `stepIter_subset_atoms`        — every iterated atom belongs to `P.atoms`.
* `models_iff_models_reduct`     — `Models P I ↔ Models (reduct P I) I`.
* `step_subset_model_positive`   — `step P` cannot escape a model of a *positive* `P`.
* `fixpoint_is_model`            — a fixpoint of `step` is a classical model.
* `exists_fixpoint`              — `stepIter P k` is a `step`-fixpoint for some `k ≤ |atoms(P)|+1`.
* `leastModel_is_model`          — `Models P (leastModel P)` for any `P`.
* `leastModel_subset_model_positive` — least model is the ⊆-least model of a positive `P`.
* `stable_implies_models`        — every stable model is a classical model.
* `equiv_refl`/`equiv_symm`/`equiv_trans` — `Interp.equiv` is an equivalence.
* `reduct_congr`                 — set-equal `I` give a syntactically equal reduct.
* `isStableModel_congr`          — stability is invariant under set-equality.
* `exists_mem_allSubsets`        — `allSubsets` covers every sub-collection.
* `mem_allSubsets_subset`        — and contains nothing else.
* `mem_eraseDups`                — `eraseDups` preserves membership.
* `stableModels_complete`        — every stable model is enumerated (up to set-equality).
* `stableModels_correct`         — soundness and completeness combined.
* `mem_stepIter_support`         — every derived atom has a rule that fired for it.
* `stable_supported_strong`      — genuine support: `∃ r ∈ P, r.head = x ∧ r.fires I`.
* `stable_minimal`               — no subset of a stable model models the reduct.
* `stable_minimal_model`         — stable models are ⊆-minimal models of `P` itself.
* `stable_iff_minimal_reduct`    — Gelfond–Lifschitz in minimality form.
* `reduct_mono`                  — the reduct shrinks as the interpretation grows.
* `stable_antichain`             — distinct stable models are ⊆-incomparable.
* `leastModelFast_equiv`         — early exit computes the same least model.
* `stableModelsFast_correct`     — the same models, enumerating open heads only.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-! ## Membership in a single `step`. -/

theorem mem_step_iff (P : Program α) (I : Interp α) (x : α) :
    x ∈ step P I ↔ x ∈ I ∨ ∃ r ∈ P, r.fires I ∧ r.head = x := by
  unfold step
  rw [List.mem_append]
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact .inl h
    · rcases List.mem_map.mp (List.mem_filter.mp h).1 with ⟨r, hrF, heq⟩
      have ⟨hrP, hf⟩ := List.mem_filter.mp hrF
      exact .inr ⟨r, hrP, of_decide_eq_true hf, heq⟩
  · rintro (h | ⟨r, hrP, hf, heq⟩)
    · exact .inl h
    · by_cases hxI : x ∈ I
      · exact .inl hxI
      · refine .inr (List.mem_filter.mpr ⟨List.mem_map.mpr
          ⟨r, List.mem_filter.mpr ⟨hrP, decide_eq_true hf⟩, heq⟩, ?_⟩)
        simpa using hxI

theorem step_inflationary (P : Program α) (I : Interp α) {x : α} (h : x ∈ I) :
    x ∈ step P I := (mem_step_iff P I x).mpr (.inl h)

theorem mem_step_of_fires (P : Program α) (I : Interp α) {r : Rule α}
    (hr : r ∈ P) (hf : r.fires I) : r.head ∈ step P I :=
  (mem_step_iff P I r.head).mpr (.inr ⟨r, hr, hf, rfl⟩)

/-! ## `stepIter` is set-monotone in `n`. -/

theorem stepIter_succ (P : Program α) (n : Nat) :
    stepIter P (n+1) = step P (stepIter P n) := rfl

theorem stepIter_mono (P : Program α) (n : Nat) {x : α}
    (h : x ∈ stepIter P n) : x ∈ stepIter P (n+1) :=
  step_inflationary P _ h

theorem stepIter_mono_le (P : Program α) {n m : Nat} (h : n ≤ m) {x : α}
    (hx : x ∈ stepIter P n) : x ∈ stepIter P m := by
  induction h with
  | refl => exact hx
  | step _ ih => exact stepIter_mono P _ ih

/-! ## Every iterated atom is an atom of the program. -/

omit [DecidableEq α] in
theorem mem_atoms_of_head (P : Program α) {r : Rule α} (hr : r ∈ P) :
    r.head ∈ P.atoms := by
  unfold Program.atoms
  rw [List.mem_flatMap]
  exact ⟨r, hr, List.mem_cons_self⟩

omit [DecidableEq α] in
theorem mem_atoms_of_mem_pos {P : Program α} {r : Rule α} (hr : r ∈ P) {p : α}
    (hp : p ∈ r.pos) : p ∈ P.atoms := by
  rw [Program.atoms, List.mem_flatMap]
  exact ⟨r, hr, List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl hp)))⟩

omit [DecidableEq α] in
theorem mem_atoms_of_mem_neg {P : Program α} {r : Rule α} (hr : r ∈ P) {n : α}
    (hn : n ∈ r.neg) : n ∈ P.atoms := by
  rw [Program.atoms, List.mem_flatMap]
  exact ⟨r, hr, List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr hn)))⟩

theorem stepIter_subset_atoms (P : Program α) (n : Nat) {x : α}
    (hx : x ∈ stepIter P n) : x ∈ P.atoms := by
  induction n with
  | zero => cases hx
  | succ n ih =>
      rw [stepIter_succ, mem_step_iff] at hx
      rcases hx with h | ⟨r, hrP, _, heq⟩
      · exact ih h
      · exact heq ▸ mem_atoms_of_head P hrP

/-! ## Classical models of `P` ↔ classical models of its reduct (for fixed I). -/

theorem mem_reduct_iff (P : Program α) (I : Interp α) (r' : Rule α) :
    r' ∈ reduct P I ↔ ∃ r ∈ P, (∀ n ∈ r.neg, n ∉ I) ∧
                                r' = { r with neg := [] } := by
  unfold reduct
  rw [List.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hrF, heq⟩
    rcases List.mem_filter.mp hrF with ⟨hr, hd⟩
    exact ⟨r, hr, of_decide_eq_true hd, heq.symm⟩
  · rintro ⟨r, hr, hd, heq⟩
    exact ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hd⟩, heq.symm⟩

theorem models_iff_models_reduct (P : Program α) (I : Interp α) :
    Models P I ↔ Models (reduct P I) I := by
  refine ⟨?_, ?_⟩
  · intro hM r' hr' hf'
    rcases (mem_reduct_iff P I r').mp hr' with ⟨r, hr, hd, heq⟩
    have hf : r.fires I := by
      refine ⟨?_, hd⟩
      intro p hp
      have : p ∈ r'.pos := by rw [heq]; exact hp
      exact hf'.1 p this
    have hh : r.head ∈ I := hM r hr hf
    have : r'.head = r.head := by rw [heq]
    exact this ▸ hh
  · intro hM r hr hf
    let r' : Rule α := { r with neg := [] }
    have hr' : r' ∈ reduct P I :=
      (mem_reduct_iff P I r').mpr ⟨r, hr, hf.2, rfl⟩
    have hf' : r'.fires I := ⟨hf.1, fun n hn => by cases hn⟩
    exact hM r' hr' hf'

omit [DecidableEq α] in
/-- `Models` inspects the interpretation only through membership. -/
theorem models_congr {P : Program α} {I J : Interp α}
    (h : ∀ x, x ∈ I ↔ x ∈ J) (hM : Models P I) : Models P J := by
  intro r hr hf
  exact (h r.head).mp (hM r hr ⟨fun p hp => (h p).mpr (hf.1 p hp),
    fun n hn hnI => hf.2 n hn ((h n).mp hnI)⟩)

/-- The reduct mentions no atom the program does not. -/
theorem atoms_reduct_subset (P : Program α) (I : Interp α) {x : α}
    (hx : x ∈ (reduct P I).atoms) : x ∈ P.atoms := by
  rw [Program.atoms, List.mem_flatMap] at hx
  obtain ⟨r', hr', hxr'⟩ := hx
  obtain ⟨r, hr, _, heq⟩ := (mem_reduct_iff P I r').mp hr'
  rw [heq] at hxr'
  rcases List.mem_cons.mp hxr' with hxH | hxRest
  · have hxr : x = r.head := hxH
    exact hxr ▸ mem_atoms_of_head P hr
  · rcases List.mem_append.mp hxRest with hpos | hneg
    · exact mem_atoms_of_mem_pos hr hpos
    · cases hneg

/-! ## On positive programs, `step` cannot escape a model. -/

theorem step_subset_model_positive {P : Program α} {I J : Interp α}
    (hM : Models P J) (hPos : P.isPositive) (hIJ : ∀ x ∈ I, x ∈ J)
    {x : α} (hx : x ∈ step P I) : x ∈ J := by
  rcases (mem_step_iff P I x).mp hx with h | ⟨r, hr, hf, heq⟩
  · exact hIJ x h
  · have hrPos : r.neg = [] := hPos r hr
    have hfJ : r.fires J := by
      refine ⟨fun p hp => hIJ p (hf.1 p hp), fun n hn => ?_⟩
      rw [hrPos] at hn; cases hn
    exact heq ▸ hM r hr hfJ

theorem stepIter_subset_model_positive {P : Program α} {J : Interp α}
    (hM : Models P J) (hPos : P.isPositive) :
    ∀ n, ∀ x ∈ stepIter P n, x ∈ J := by
  intro n
  induction n with
  | zero => intro x hx; cases hx
  | succ n ih =>
      intro x hx
      exact step_subset_model_positive hM hPos ih hx

theorem leastModel_subset_model_positive {P : Program α} {J : Interp α}
    (hM : Models P J) (hPos : P.isPositive) :
    ∀ x ∈ leastModel P, x ∈ J :=
  stepIter_subset_model_positive hM hPos _

/-! ## A `step`-fixpoint is a classical model. -/

theorem fixpoint_is_model (P : Program α) (I : Interp α)
    (hfix : ∀ x ∈ step P I, x ∈ I) : Models P I := by
  intro r hr hf
  exact hfix _ (mem_step_of_fires P I hr hf)

/-! ## Atom-count termination measure. -/

/-- Number of `atoms`-occurrences not currently in `I`. -/
def absent (atoms I : List α) : Nat := atoms.countP (fun x => decide (x ∉ I))

theorem absent_mono {atoms I J : List α}
    (h : ∀ x ∈ I, x ∈ J) : absent atoms J ≤ absent atoms I := by
  apply List.countP_mono_left
  intro a _ hJ
  have ha : a ∉ J := by simpa using hJ
  exact decide_eq_true (fun hI => ha (h a hI))

theorem absent_lt {atoms I J : List α}
    (hIJ : ∀ x ∈ I, x ∈ J)
    {x : α} (hxA : x ∈ atoms) (hxJ : x ∈ J) (hxI : x ∉ I) :
    absent atoms J < absent atoms I := by
  induction atoms with
  | nil => cases hxA
  | cons a as ih =>
      rcases List.mem_cons.mp hxA with rfl | hxAs
      · -- Head case: `a = x`.
        have hm := absent_mono (atoms := as) hIJ
        unfold absent at *
        simp [hxJ, hxI] at hm ⊢
        omega
      · have hlt := ih hxAs
        unfold absent at *
        by_cases hJ : a ∈ J
        · by_cases hI : a ∈ I
          · simp [hJ, hI] at hlt ⊢; omega
          · simp [hJ, hI] at hlt ⊢; omega
        · have hI : a ∉ I := fun hI' => hJ (hIJ a hI')
          simp [hJ, hI] at hlt ⊢; omega

private theorem absent_initial (P : Program α) :
    absent P.atoms (stepIter P 0) = P.atoms.length := by
  unfold absent stepIter
  rw [List.countP_eq_length_filter]
  apply List.length_filter_eq_length_iff.mpr
  intro a _; simp

omit [DecidableEq α] in
/-- Witness-extraction from a failed bounded ∀, using `Decidable` membership. -/
theorem exists_not_of_not_forall_mem {l : List α} {P : α → Prop}
    [DecidablePred P] (h : ¬ ∀ x ∈ l, P x) : ∃ x ∈ l, ¬ P x := by
  induction l with
  | nil => exact (h (fun x hx => by cases hx)).elim
  | cons a as ih =>
      by_cases hP : P a
      · have h' : ¬ ∀ x ∈ as, P x := by
          intro hAll
          apply h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hP
          · exact hAll x hx
        rcases ih h' with ⟨x, hxAs, hnP⟩
        exact ⟨x, List.mem_cons.mpr (.inr hxAs), hnP⟩
      · exact ⟨a, List.mem_cons_self, hP⟩

private theorem absent_stepIter_chain (P : Program α) (n : Nat) :
    absent P.atoms (stepIter P n) + n ≤ P.atoms.length ∨
    ∃ k ≤ n, ∀ x ∈ step P (stepIter P k), x ∈ stepIter P k := by
  induction n with
  | zero =>
      left
      rw [absent_initial]; omega
  | succ n ih =>
      rcases ih with hLeft | ⟨k, hkn, hfix⟩
      · by_cases hgrow : ∀ x ∈ step P (stepIter P n), x ∈ stepIter P n
        · exact .inr ⟨n, Nat.le_succ n, hgrow⟩
        · rcases exists_not_of_not_forall_mem hgrow with ⟨x, hxStep, hxOld⟩
          have hxIter : x ∈ stepIter P (n+1) := by rw [stepIter_succ]; exact hxStep
          have hxA : x ∈ P.atoms := stepIter_subset_atoms P (n+1) hxIter
          have hsub : ∀ y ∈ stepIter P n, y ∈ stepIter P (n+1) :=
            fun y hy => stepIter_mono P n hy
          have hlt : absent P.atoms (stepIter P (n+1)) < absent P.atoms (stepIter P n) :=
            absent_lt hsub hxA hxIter hxOld
          left; omega
      · exact .inr ⟨k, Nat.le_succ_of_le hkn, hfix⟩

/-! ## Existence of a `step`-fixpoint within `|atoms(P)| + 1` iterations. -/

theorem exists_fixpoint (P : Program α) :
    ∃ k ≤ P.atoms.length + 1,
      ∀ x ∈ step P (stepIter P k), x ∈ stepIter P k := by
  rcases absent_stepIter_chain P (P.atoms.length + 1) with hLeft | ⟨k, hk, hfix⟩
  · exfalso; omega
  · exact ⟨k, hk, hfix⟩

/-! ## Once a fixpoint of `step`, always a fixpoint (set-wise). -/

theorem stepIter_set_eq_of_fixpoint {P : Program α} {k : Nat}
    (hfix : ∀ x ∈ step P (stepIter P k), x ∈ stepIter P k) :
    ∀ m, k ≤ m → ∀ x ∈ stepIter P m, x ∈ stepIter P k := by
  intro m hkm
  induction hkm with
  | refl => intro x hx; exact hx
  | @step m hkm ih =>
      intro x hx
      rw [stepIter_succ] at hx
      rcases (mem_step_iff P _ x).mp hx with h | ⟨r, hr, hf, heq⟩
      · exact ih x h
      · have hfK : r.fires (stepIter P k) := by
          refine ⟨fun p hp => ih p (hf.1 p hp), fun n hn hnk => ?_⟩
          exact hf.2 n hn (stepIter_mono_le P hkm hnk)
        exact heq ▸ hfix _ (mem_step_of_fires P _ hr hfK)

/-! ## `leastModel` is a classical model of `P`. -/

theorem leastModel_is_model (P : Program α) : Models P (leastModel P) := by
  rcases exists_fixpoint P with ⟨k, hk, hfix⟩
  unfold leastModel
  apply fixpoint_is_model
  intro x hx
  have hUp : ∀ y ∈ stepIter P (P.atoms.length + 1), y ∈ stepIter P k :=
    stepIter_set_eq_of_fixpoint hfix _ hk
  have hDown : ∀ y ∈ stepIter P k, y ∈ stepIter P (P.atoms.length + 1) :=
    fun _ hy => stepIter_mono_le P hk hy
  rcases (mem_step_iff P _ x).mp hx with h | ⟨r, hr, hf, heq⟩
  · exact h
  · have hfK : r.fires (stepIter P k) := by
      refine ⟨fun p hp => hUp p (hf.1 p hp), fun n hn hnk => ?_⟩
      exact hf.2 n hn (hDown n hnk)
    exact heq ▸ hDown _ (hfix _ (mem_step_of_fires P _ hr hfK))

/-! ## Reduct is positive (its negative body is set to `[]`). -/

theorem reduct_isPositive (P : Program α) (I : Interp α) :
    (reduct P I).isPositive := by
  intro r' hr'
  rcases (mem_reduct_iff P I r').mp hr' with ⟨_, _, _, heq⟩
  rw [heq]; rfl

/-! ## Every stable model is a classical model. -/

theorem stable_implies_models {P : Program α} {I : Interp α}
    (hS : IsStableModel P I) : Models P I := by
  unfold IsStableModel Interp.equiv at hS
  rw [Bool.and_eq_true] at hS
  obtain ⟨hFwd, hBwd⟩ := hS
  have hForward : ∀ x ∈ I, x ∈ leastModel (reduct P I) := by
    intro x hx
    have := (List.all_eq_true.mp hFwd) x hx
    simpa using this
  have hBack : ∀ x ∈ leastModel (reduct P I), x ∈ I := by
    intro x hx
    have := (List.all_eq_true.mp hBwd) x hx
    simpa using this
  -- (reduct P I) models its own leastModel.
  have hML : Models (reduct P I) (leastModel (reduct P I)) :=
    leastModel_is_model (reduct P I)
  -- Transport to I via set-equivalence.
  have hMI : Models (reduct P I) I := by
    intro r' hr' hf'
    -- r' fires under I → fires under leastModel(...) → head in it → head in I.
    have hfL : r'.fires (leastModel (reduct P I)) := by
      refine ⟨fun p hp => hForward p (hf'.1 p hp), fun n hn hnL => ?_⟩
      exact hf'.2 n hn (hBack n hnL)
    exact hBack _ (hML r' hr' hfL)
  exact (models_iff_models_reduct P I).mpr hMI

/-! ## Minimality: stable models are ⊆-least models of their reduct.

The reduct is positive, the least model of a positive program is a
classical model, and `leastModel_subset_model_positive` says it is
contained in every model. Combined with the stable-model equation
`I ≡ leastModel (reduct P I)`, every model of the reduct contains `I`.
A fortiori, no proper subset of `I` models the reduct. -/

theorem stable_le_models_reduct {P : Program α} {I J : Interp α}
    (hS : IsStableModel P I) (hMJ : Models (reduct P I) J) :
    ∀ x ∈ I, x ∈ J := by
  -- From IsStableModel: every I-atom is in `leastModel (reduct P I)`.
  unfold IsStableModel Interp.equiv at hS
  rw [Bool.and_eq_true] at hS
  have hFwd : ∀ x ∈ I, x ∈ leastModel (reduct P I) := by
    intro x hx
    have := (List.all_eq_true.mp hS.1) x hx
    simpa using this
  -- `leastModel (reduct P I)` is ⊆ J because reduct is positive.
  have hLeast : ∀ x ∈ leastModel (reduct P I), x ∈ J :=
    leastModel_subset_model_positive hMJ (reduct_isPositive P I)
  intro x hx
  exact hLeast x (hFwd x hx)

/-! ## Weak supportedness: every atom in a stable model is mentioned in `P`.

`P.atoms` collects heads *and* body atoms, so this is strictly weaker than
real support. `stable_supported_strong` below gives the genuine witness. -/

theorem stable_supported {P : Program α} {I : Interp α}
    (hS : IsStableModel P I) : ∀ x ∈ I, x ∈ P.atoms := by
  intro x hx
  -- I ≡ leastModel (reduct P I); leastModel ⊆ atoms of (reduct P I) ⊆ atoms of P.
  unfold IsStableModel Interp.equiv at hS
  rw [Bool.and_eq_true] at hS
  have hFwd : x ∈ leastModel (reduct P I) := by
    have := (List.all_eq_true.mp hS.1) x hx
    simpa using this
  have hxR : x ∈ (reduct P I).atoms :=
    stepIter_subset_atoms (reduct P I) _ hFwd
  -- atoms of reduct ⊆ atoms of P (heads/pos preserved; neg stripped).
  unfold Program.atoms at hxR ⊢
  rw [List.mem_flatMap] at hxR
  rcases hxR with ⟨r', hr', hxr'⟩
  rcases (mem_reduct_iff P I r').mp hr' with ⟨r, hr, _, heq⟩
  rw [List.mem_flatMap]
  refine ⟨r, hr, ?_⟩
  -- Inside r', the atom list is `head :: pos ++ []`; inside r, `head :: pos ++ neg`.
  rw [heq] at hxr'
  rcases List.mem_cons.mp hxr' with hxH | hxRest
  · exact List.mem_cons.mpr (.inl hxH)
  · rcases List.mem_append.mp hxRest with hpos | hneg
    · exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl hpos)))
    · cases hneg

/-! ## Soundness of `stableModels`: every enumerated `I` is stable. -/

theorem mem_stableModels_iff (P : Program α) (I : Interp α) :
    I ∈ P.stableModels ↔ I ∈ List.allSubsets P.atoms.eraseDups ∧ IsStableModel P I := by
  unfold Program.stableModels
  rw [List.mem_filter]
  exact ⟨fun ⟨h, hS⟩ => ⟨h, of_decide_eq_true hS⟩,
         fun ⟨h, hS⟩ => ⟨h, decide_eq_true hS⟩⟩

theorem stableModels_sound (P : Program α) :
    ∀ I ∈ P.stableModels, IsStableModel P I :=
  fun _ h => ((mem_stableModels_iff P _).mp h).2

/-! ## `Interp.equiv` is set-equality: bridge, groupoid laws, congruence.

`Interp.equiv` is `Bool`-valued so that `IsStableModel` stays decidable.
`equiv_iff` is the bridge to the `Prop` side; everything below works
through it. -/

theorem equiv_iff (I J : Interp α) :
    Interp.equiv I J = true ↔ (∀ x ∈ I, x ∈ J) ∧ (∀ x ∈ J, x ∈ I) := by
  unfold Interp.equiv
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := (List.all_eq_true.mp h₁) x hx; simpa using this
    · have := (List.all_eq_true.mp h₂) x hx; simpa using this
  · rintro ⟨h₁, h₂⟩
    constructor
    · exact List.all_eq_true.mpr fun x hx => by simpa using h₁ x hx
    · exact List.all_eq_true.mpr fun x hx => by simpa using h₂ x hx

theorem equiv_refl (I : Interp α) : Interp.equiv I I = true :=
  (equiv_iff I I).mpr ⟨fun _ h => h, fun _ h => h⟩

theorem equiv_symm {I J : Interp α} (h : Interp.equiv I J = true) :
    Interp.equiv J I = true :=
  let ⟨h₁, h₂⟩ := (equiv_iff I J).mp h
  (equiv_iff J I).mpr ⟨h₂, h₁⟩

theorem equiv_trans {I J K : Interp α} (hIJ : Interp.equiv I J = true)
    (hJK : Interp.equiv J K = true) : Interp.equiv I K = true :=
  let ⟨h₁, h₂⟩ := (equiv_iff I J).mp hIJ
  let ⟨h₃, h₄⟩ := (equiv_iff J K).mp hJK
  (equiv_iff I K).mpr ⟨fun x hx => h₃ x (h₁ x hx), fun x hx => h₂ x (h₄ x hx)⟩

/-- The reduct only inspects `I` through membership, so set-equal
    interpretations produce a *syntactically identical* reduct. -/
theorem reduct_congr (P : Program α) {I J : Interp α}
    (h : Interp.equiv I J = true) : reduct P I = reduct P J := by
  obtain ⟨hIJ, hJI⟩ := (equiv_iff I J).mp h
  unfold reduct
  congr 1
  apply List.filter_congr
  intro r _
  apply decide_eq_decide.mpr
  constructor
  · intro hI n hn hnJ; exact hI n hn (hJI n hnJ)
  · intro hJ n hn hnI; exact hJ n hn (hIJ n hnI)

/-- Stability is invariant under set-equality of interpretations. -/
theorem isStableModel_congr {P : Program α} {I J : Interp α}
    (h : Interp.equiv I J = true) (hS : IsStableModel P I) : IsStableModel P J := by
  unfold IsStableModel at hS ⊢
  rw [← reduct_congr P h]
  exact equiv_trans (equiv_symm h) hS

/-! ## `List.allSubsets` covers every sub-collection up to set-equality. -/

theorem exists_mem_allSubsets (l : List α) :
    ∀ I : Interp α, (∀ x ∈ I, x ∈ l) →
      ∃ J ∈ List.allSubsets l, Interp.equiv I J = true := by
  induction l with
  | nil =>
      intro I hI
      refine ⟨[], List.mem_cons_self, ?_⟩
      exact (equiv_iff I []).mpr ⟨hI, fun x hx => by cases hx⟩
  | cons a as ih =>
      intro I hI
      have hunfold : List.allSubsets (a :: as)
          = List.allSubsets as ++ (List.allSubsets as).map (a :: ·) := rfl
      -- Everything in `I` other than `a` must already live in `as`.
      have hI'mem : ∀ x, x ∈ I.filter (fun y => decide (y ≠ a)) ↔ (x ∈ I ∧ x ≠ a) := by
        intro x; simp [List.mem_filter]
      have hI'as : ∀ x ∈ I.filter (fun y => decide (y ≠ a)), x ∈ as := by
        intro x hx
        obtain ⟨hxI, hxa⟩ := (hI'mem x).mp hx
        rcases List.mem_cons.mp (hI x hxI) with rfl | h
        · exact absurd rfl hxa
        · exact h
      obtain ⟨J', hJ'mem, hJ'eq⟩ := ih _ hI'as
      obtain ⟨hfwd, hbwd⟩ := (equiv_iff _ J').mp hJ'eq
      by_cases ha : a ∈ I
      · refine ⟨a :: J', ?_, ?_⟩
        · rw [hunfold, List.mem_append]
          exact .inr (List.mem_map.mpr ⟨J', hJ'mem, rfl⟩)
        · refine (equiv_iff I (a :: J')).mpr ⟨?_, ?_⟩
          · intro x hx
            by_cases hxa : x = a
            · exact hxa ▸ List.mem_cons_self
            · exact List.mem_cons.mpr (.inr (hfwd x ((hI'mem x).mpr ⟨hx, hxa⟩)))
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ha
            · exact ((hI'mem x).mp (hbwd x hx')).1
      · refine ⟨J', ?_, ?_⟩
        · rw [hunfold, List.mem_append]; exact .inl hJ'mem
        · refine (equiv_iff I J').mpr ⟨?_, ?_⟩
          · intro x hx
            exact hfwd x ((hI'mem x).mpr ⟨hx, fun hxa => ha (hxa ▸ hx)⟩)
          · intro x hx
            exact ((hI'mem x).mp (hbwd x hx)).1

omit [DecidableEq α] in
/-- Conversely, every member of `allSubsets l` is contained in `l`. -/
theorem mem_allSubsets_subset : ∀ {l J : List α},
    J ∈ List.allSubsets l → ∀ x ∈ J, x ∈ l := by
  intro l
  induction l with
  | nil =>
      intro J hJ x hx
      have : J = [] := by simpa [List.allSubsets] using hJ
      rw [this] at hx; cases hx
  | cons a as ih =>
      intro J hJ x hx
      have hunfold : List.allSubsets (a :: as)
          = List.allSubsets as ++ (List.allSubsets as).map (a :: ·) := rfl
      rw [hunfold, List.mem_append] at hJ
      rcases hJ with h | h
      · exact List.mem_cons.mpr (.inr (ih h x hx))
      · rcases List.mem_map.mp h with ⟨J', hJ', rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons.mpr (.inr (ih hJ' x hx'))

theorem mem_eraseDups {l : List α} {x : α} : x ∈ l.eraseDups ↔ x ∈ l :=
  List.mem_eraseDups

/-! ## Completeness of `stableModels`. -/

/-- Every stable model of `P` is enumerated by `P.stableModels`, up to
    set-equality of interpretations. Together with `stableModels_sound`
    this pins down `stableModels` exactly. -/
theorem stableModels_complete (P : Program α) {I : Interp α}
    (hS : IsStableModel P I) :
    ∃ J ∈ P.stableModels, Interp.equiv I J = true := by
  have hsub : ∀ x ∈ I, x ∈ P.atoms.eraseDups :=
    fun x hx => mem_eraseDups.mpr (stable_supported hS x hx)
  obtain ⟨J, hJmem, hJeq⟩ := exists_mem_allSubsets P.atoms.eraseDups I hsub
  exact ⟨J, (mem_stableModels_iff P J).mpr ⟨hJmem, isStableModel_congr hJeq hS⟩, hJeq⟩

/-- Soundness and completeness in one statement: `P.stableModels` contains
    an interpretation set-equal to `I` exactly when `I` is stable. -/
theorem stableModels_correct (P : Program α) (I : Interp α) :
    (∃ J ∈ P.stableModels, Interp.equiv I J = true) ↔ IsStableModel P I := by
  refine ⟨?_, stableModels_complete P⟩
  rintro ⟨J, hJ, hIJ⟩
  exact isStableModel_congr (equiv_symm hIJ) (stableModels_sound P J hJ)

/-! ## Genuine supportedness.

`stable_supported` only says an atom of `I` is *mentioned* somewhere in `P`.
Real support is stronger: the atom is the head of a rule that actually fires
under `I`. We get it by tracking which rule introduced the atom during the
`stepIter` derivation of `leastModel (reduct P I)`. -/

/-- Every atom derived by round `n` was contributed by a rule that fired at
    some strictly earlier round. -/
theorem mem_stepIter_support (Q : Program α) (x : α) :
    ∀ n : Nat, x ∈ stepIter Q n →
      ∃ k, k < n ∧ ∃ r ∈ Q, r.head = x ∧ r.fires (stepIter Q k) := by
  intro n
  induction n with
  | zero => intro hx; cases hx
  | succ n ih =>
      intro hx
      rw [stepIter_succ, mem_step_iff] at hx
      rcases hx with h | ⟨r, hr, hf, heq⟩
      · obtain ⟨k, hk, hsupp⟩ := ih h
        exact ⟨k, Nat.lt_succ_of_lt hk, hsupp⟩
      · exact ⟨n, Nat.lt_succ_self n, r, hr, heq, hf⟩

/-- Every atom of a stable model is the head of a rule of `P` whose body
    fires under that same model. -/
theorem stable_supported_strong {P : Program α} {I : Interp α}
    (hS : IsStableModel P I) :
    ∀ x ∈ I, ∃ r ∈ P, r.head = x ∧ r.fires I := by
  unfold IsStableModel at hS
  obtain ⟨hFwd, hBwd⟩ := (equiv_iff I (leastModel (reduct P I))).mp hS
  intro x hx
  have hL : x ∈ stepIter (reduct P I) ((reduct P I).atoms.length + 1) := hFwd x hx
  obtain ⟨k, hk, r', hr', hhead, hfires⟩ :=
    mem_stepIter_support (reduct P I) x _ hL
  -- Round `k` precedes the final round, so its atoms are already in `I`.
  have hkI : ∀ y ∈ stepIter (reduct P I) k, y ∈ I :=
    fun y hy => hBwd y (stepIter_mono_le (reduct P I) (Nat.le_of_lt hk) hy)
  obtain ⟨r, hr, hneg, heq⟩ := (mem_reduct_iff P I r').mp hr'
  refine ⟨r, hr, ?_, ?_, hneg⟩
  · rw [heq] at hhead; exact hhead
  · intro p hp
    have hp' : p ∈ r'.pos := by rw [heq]; exact hp
    exact hkI p (hfires.1 p hp')

/-! ## Minimality with respect to `P` itself.

`stable_le_models_reduct` bounds `I` from below among models of the *reduct*.
Transferring it to `P` needs one step: a subset of `I` that models `P` also
models `P`'s reduct, because the reduct's dropped negative bodies are
already false in `I` and hence in any subset. -/

/-- A model of `P` contained in `I` is also a model of `reduct P I`. -/
theorem models_reduct_of_models_subset {P : Program α} {I J : Interp α}
    (hMJ : Models P J) (hSub : ∀ x ∈ J, x ∈ I) : Models (reduct P I) J := by
  intro r' hr' hf'
  obtain ⟨r, hr, hneg, heq⟩ := (mem_reduct_iff P I r').mp hr'
  have hpos : ∀ p ∈ r.pos, p ∈ J := by
    intro p hp
    exact hf'.1 p (by rw [heq]; exact hp)
  have hnegJ : ∀ n ∈ r.neg, n ∉ J := fun n hn hnJ => hneg n hn (hSub n hnJ)
  have hhead : r.head ∈ J := hMJ r hr ⟨hpos, hnegJ⟩
  rw [heq]; exact hhead

/-- No proper subset of a stable model models its reduct. -/
theorem stable_minimal {P : Program α} {I J : Interp α}
    (hS : IsStableModel P I) (hSub : ∀ x ∈ J, x ∈ I)
    (hMJ : Models (reduct P I) J) : Interp.equiv I J = true :=
  (equiv_iff I J).mpr ⟨stable_le_models_reduct hS hMJ, hSub⟩

/-- Stable models are ⊆-minimal models of `P`: any model of `P` contained in a
    stable model is set-equal to it. With `stable_implies_models`, this is the
    classical "every stable model is a minimal model" result. -/
theorem stable_minimal_model {P : Program α} {I J : Interp α}
    (hS : IsStableModel P I) (hSub : ∀ x ∈ J, x ∈ I) (hMJ : Models P J) :
    Interp.equiv I J = true :=
  stable_minimal hS hSub (models_reduct_of_models_subset hMJ hSub)

/-- A sub-program has a smaller least model. -/
theorem leastModel_mono {Q Q' : Program α} (h : ∀ r ∈ Q, r ∈ Q') (hpos : Q.isPositive) :
    ∀ x ∈ leastModel Q, x ∈ leastModel Q' :=
  leastModel_subset_model_positive
    (fun r hr hf => leastModel_is_model Q' r (h r hr) hf) hpos

/-! ## Deleting one atom.

Minimality arguments all have the same shape: remove one atom from `I` and
show the result is still a model. -/

/-- `I` with the atom `x` deleted. -/
def delAtom (I : Interp α) (x : α) : Interp α := I.filter (fun y => decide (y ≠ x))

theorem mem_delAtom {I : Interp α} {x y : α} : y ∈ delAtom I x ↔ (y ∈ I ∧ y ≠ x) := by
  simp [delAtom, List.mem_filter]

theorem delAtom_subset (I : Interp α) (x : α) : ∀ y ∈ delAtom I x, y ∈ I :=
  fun _ hy => (mem_delAtom.mp hy).1

theorem not_mem_delAtom (I : Interp α) (x : α) : x ∉ delAtom I x :=
  fun hx => (mem_delAtom.mp hx).2 rfl

/-! ## Early exit: `leastModelFast`.

`step` appends only atoms it has not already got, so a round that changes
nothing leaves the list *literally* unchanged — a length comparison detects
the fixpoint. Iterating to `|atoms(P)| + 1` is then a worst case rather than
the standing cost. -/

theorem step_eq_of_length_eq {P : Program α} {I : Interp α}
    (h : (step P I).length = I.length) : step P I = I := by
  have hstep : step P I = I ++ ((P.filter (fun r => decide (r.fires I))).map (·.head)).filter
      (fun a => decide (a ∉ I)) := rfl
  rw [hstep, List.length_append] at h
  have hz : (((P.filter (fun r => decide (r.fires I))).map (·.head)).filter
      (fun a => decide (a ∉ I))).length = 0 := by omega
  rw [hstep, List.length_eq_zero_iff.mp hz, List.append_nil]

theorem stepIter_const {P : Program α} {m : Nat}
    (h : stepIter P (m + 1) = stepIter P m) : ∀ k, stepIter P (m + k) = stepIter P m := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      show step P (stepIter P (m + k)) = stepIter P m
      rw [ih]
      exact h

/-- `stepUntil` run from round `m` reaches round `m + n`, up to set-equality. -/
theorem stepUntil_equiv (P : Program α) :
    ∀ (n m : Nat), Interp.equiv (stepUntil P n (stepIter P m)) (stepIter P (m + n)) = true := by
  intro n
  induction n with
  | zero => intro m; exact equiv_refl _
  | succ n ih =>
      intro m
      show Interp.equiv
        (if (step P (stepIter P m)).length = (stepIter P m).length then stepIter P m
          else stepUntil P n (step P (stepIter P m))) _ = true
      by_cases h : (step P (stepIter P m)).length = (stepIter P m).length
      · rw [ite_eq_left h]
        have hconst : stepIter P (m + 1) = stepIter P m := step_eq_of_length_eq h
        rw [stepIter_const hconst (n + 1)]
        exact equiv_refl _
      · rw [ite_eq_right h]
        have : step P (stepIter P m) = stepIter P (m + 1) := rfl
        rw [this]
        have := ih (m + 1)
        rw [show m + 1 + n = m + (n + 1) by omega] at this
        exact this

theorem leastModelFast_equiv (P : Program α) :
    Interp.equiv (leastModelFast P) (leastModel P) = true := by
  have := stepUntil_equiv P (P.atoms.length + 1) 0
  rw [show stepIter P 0 = [] from rfl, Nat.zero_add] at this
  exact this

theorem isStableModelFast_iff (P : Program α) (I : Interp α) :
    IsStableModelFast P I ↔ IsStableModel P I := by
  constructor
  · exact fun h => equiv_trans h (leastModelFast_equiv (reduct P I))
  · exact fun h => equiv_trans h (equiv_symm (leastModelFast_equiv (reduct P I)))

/-! ## Enumerating over head atoms only. -/

theorem mem_headAtoms_of_head {P : Program α} {r : Rule α} (hr : r ∈ P) :
    r.head ∈ P.headAtoms :=
  mem_eraseDups.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem mem_stableModelsFast_iff (P : Program α) (I : Interp α) :
    I ∈ P.stableModelsFast ↔
      I ∈ (List.allSubsets P.openAtoms).map (P.factAtoms ++ ·) ∧ IsStableModel P I := by
  unfold Program.stableModelsFast
  rw [List.mem_filter]
  exact ⟨fun ⟨h, hS⟩ => ⟨h, (isStableModelFast_iff P I).mp (of_decide_eq_true hS)⟩,
         fun ⟨h, hS⟩ => ⟨h, decide_eq_true ((isStableModelFast_iff P I).mpr hS)⟩⟩

theorem stableModelsFast_sound (P : Program α) :
    ∀ I ∈ P.stableModelsFast, IsStableModel P I :=
  fun _ h => ((mem_stableModelsFast_iff P _).mp h).2

/-- Facts hold in every stable model. -/
theorem factAtoms_subset {P : Program α} {I : Interp α} (hS : IsStableModel P I) :
    ∀ a ∈ P.factAtoms, a ∈ I := by
  intro a ha
  rcases List.mem_map.mp (mem_eraseDups.mp ha) with ⟨r, hrF, rfl⟩
  rcases List.mem_filter.mp hrF with ⟨hr, hempty⟩
  have hpos : r.pos = [] := by
    have := (Bool.and_eq_true _ _).mp hempty
    simpa using this.1
  have hneg : r.neg = [] := by
    have := (Bool.and_eq_true _ _).mp hempty
    simpa using this.2
  refine stable_implies_models hS r hr ⟨fun p hp => ?_, fun n hn => ?_⟩
  · rw [hpos] at hp; cases hp
  · rw [hneg] at hn; cases hn

/-- Fixing the facts and choosing among the other heads loses nothing. -/
theorem stableModelsFast_complete (P : Program α) {I : Interp α}
    (hS : IsStableModel P I) :
    ∃ J ∈ P.stableModelsFast, Interp.equiv I J = true := by
  have hfacts : ∀ a ∈ P.factAtoms, a ∈ I := factAtoms_subset hS
  have hheads : ∀ x ∈ I, x ∈ P.headAtoms := by
    intro x hx
    obtain ⟨r, hr, hhead, _⟩ := stable_supported_strong hS x hx
    exact hhead ▸ mem_headAtoms_of_head hr
  have hopen : ∀ x ∈ I.filter (fun y => decide (y ∉ P.factAtoms)), x ∈ P.openAtoms := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hxI, hxF⟩
    exact List.mem_filter.mpr ⟨hheads x hxI, hxF⟩
  obtain ⟨K, hKmem, hKeq⟩ := exists_mem_allSubsets P.openAtoms _ hopen
  obtain ⟨hK₁, hK₂⟩ := (equiv_iff _ K).mp hKeq
  refine ⟨P.factAtoms ++ K, (mem_stableModelsFast_iff P _).mpr
    ⟨List.mem_map.mpr ⟨K, hKmem, rfl⟩, isStableModel_congr ?_ hS⟩, ?_⟩ <;>
    refine (equiv_iff I (P.factAtoms ++ K)).mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxF : x ∈ P.factAtoms
    · exact List.mem_append.mpr (.inl hxF)
    · exact List.mem_append.mpr (.inr
        (hK₁ x (List.mem_filter.mpr ⟨hx, decide_eq_true hxF⟩)))
  · rcases List.mem_append.mp hx with h | h
    · exact hfacts x h
    · exact (List.mem_filter.mp (hK₂ x h)).1
  · by_cases hxF : x ∈ P.factAtoms
    · exact List.mem_append.mpr (.inl hxF)
    · exact List.mem_append.mpr (.inr
        (hK₁ x (List.mem_filter.mpr ⟨hx, decide_eq_true hxF⟩)))
  · rcases List.mem_append.mp hx with h | h
    · exact hfacts x h
    · exact (List.mem_filter.mp (hK₂ x h)).1

theorem stableModelsFast_correct (P : Program α) (I : Interp α) :
    (∃ J ∈ P.stableModelsFast, Interp.equiv I J = true) ↔ IsStableModel P I := by
  refine ⟨?_, stableModelsFast_complete P⟩
  rintro ⟨J, hJ, hIJ⟩
  exact isStableModel_congr (equiv_symm hIJ) (stableModelsFast_sound P J hJ)

/-! ## Gelfond–Lifschitz in minimality form.

`IsStableModel` is stated as an equation with `leastModel`, which is what
makes it executable. The textbook definition is "⊆-minimal model of the
reduct"; the two agree because the reduct is positive. Later layers (HT,
disjunctive programs) work with the minimality form. -/

theorem stable_iff_minimal_reduct (P : Program α) (I : Interp α) :
    IsStableModel P I ↔ Models (reduct P I) I ∧
      ∀ J : Interp α, (∀ x ∈ J, x ∈ I) → Models (reduct P I) J → ∀ x ∈ I, x ∈ J := by
  constructor
  · intro hS
    exact ⟨(models_iff_models_reduct P I).mp (stable_implies_models hS),
           fun _ _ hMJ => stable_le_models_reduct hS hMJ⟩
  · rintro ⟨hMI, hMin⟩
    have hsub : ∀ x ∈ leastModel (reduct P I), x ∈ I :=
      leastModel_subset_model_positive hMI (reduct_isPositive P I)
    exact (equiv_iff I _).mpr ⟨hMin _ hsub (leastModel_is_model (reduct P I)), hsub⟩

/-! ## Stable models are pairwise incomparable.

Growing the interpretation can only delete rules from the reduct, so a model
of the larger reduct is a model of the smaller one. Minimality then squeezes
the two interpretations together. -/

/-- `I ⊆ J` makes `reduct P J` a sub-program of `reduct P I`. -/
theorem reduct_mono {P : Program α} {I J : Interp α} (h : ∀ x ∈ I, x ∈ J) :
    ∀ r ∈ reduct P J, r ∈ reduct P I := by
  intro r' hr'
  obtain ⟨r, hr, hneg, heq⟩ := (mem_reduct_iff P J r').mp hr'
  exact (mem_reduct_iff P I r').mpr ⟨r, hr, fun n hn hnI => hneg n hn (h n hnI), heq⟩

/-- Distinct stable models are ⊆-incomparable: no stable model contains
    another. -/
theorem stable_antichain {P : Program α} {I J : Interp α}
    (hI : IsStableModel P I) (hJ : IsStableModel P J) (hSub : ∀ x ∈ I, x ∈ J) :
    Interp.equiv I J = true :=
  (equiv_iff I J).mpr
    ⟨hSub, stable_le_models_reduct hJ fun r hr =>
      (models_iff_models_reduct P I).mp (stable_implies_models hI) r (reduct_mono hSub r hr)⟩

end LeanASP
