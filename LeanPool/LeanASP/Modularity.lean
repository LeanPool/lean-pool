/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Theorems

/-!
# Modularity: positive programs, constraints, and splitting

Three results about decomposing a program.

* `stable_iff_equiv_leastModel_positive` — a **positive** program has exactly
  one answer set, its least model. Negation is what creates alternatives.
* `stable_append_iff` and `stable_constraints_iff` — rules that cannot fire
  are **filters**: adding constraints removes answer sets and never adds one.
* `splitting_bottom`, `splitting_compose`, `splitting_theorem` — the
  **splitting theorem** of Lifschitz and Turner. If no rule with head in `U`
  mentions an atom outside `U`, the answer sets of `P` are exactly the
  answer sets of the bottom, extended by the answer sets of the top after
  partial evaluation against the bottom.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-! ## Positive programs. -/

omit [DecidableEq α] in
theorem rule_eta {r : Rule α} (h : r.neg = []) : ({ r with neg := [] } : Rule α) = r := by
  cases r; simp_all

theorem leastModel_reduct_positive {P : Program α} (hpos : P.isPositive) (I : Interp α) :
    (∀ x ∈ leastModel (reduct P I), x ∈ leastModel P) ∧
      (∀ x ∈ leastModel P, x ∈ leastModel (reduct P I)) := by
  constructor
  · refine leastModel_mono ?_ (reduct_isPositive P I)
    intro r' hr'
    obtain ⟨r, hr, _, rfl⟩ := (mem_reduct_iff P I r').mp hr'
    exact rule_eta (hpos r hr) ▸ hr
  · refine leastModel_mono ?_ hpos
    intro r hr
    refine (mem_reduct_iff P I r).mpr ⟨r, hr, ?_, (rule_eta (hpos r hr)).symm⟩
    intro n hn
    rw [hpos r hr] at hn
    cases hn

/-- **A positive program has one answer set**: its least model. -/
theorem stable_iff_equiv_leastModel_positive {P : Program α} (hpos : P.isPositive)
    (I : Interp α) : IsStableModel P I ↔ Interp.equiv I (leastModel P) = true := by
  obtain ⟨h₁, h₂⟩ := leastModel_reduct_positive hpos I
  constructor
  · intro hS
    exact equiv_trans hS ((equiv_iff _ _).mpr ⟨h₁, h₂⟩)
  · intro hS
    exact equiv_trans hS ((equiv_iff _ _).mpr ⟨h₂, h₁⟩)

theorem stable_leastModel_positive {P : Program α} (hpos : P.isPositive) :
    IsStableModel P (leastModel P) :=
  (stable_iff_equiv_leastModel_positive hpos _).mpr (equiv_refl _)

/-- Any two answer sets of a positive program are the same set. -/
theorem stable_unique_positive {P : Program α} (hpos : P.isPositive) {I J : Interp α}
    (hI : IsStableModel P I) (hJ : IsStableModel P J) : Interp.equiv I J = true :=
  equiv_trans ((stable_iff_equiv_leastModel_positive hpos I).mp hI)
    (equiv_symm ((stable_iff_equiv_leastModel_positive hpos J).mp hJ))

/-! ## Constraints only filter.

A rule that does not fire under `I` cannot help derive anything, and cannot
be violated either; so it may be added or removed freely. The `bot ← body,
not bot` idiom is the special case where the rule can never fire in a model
at all. -/

theorem stable_append_iff {P C : Program α} {I : Interp α}
    (hC : ∀ r ∈ C, ¬ r.fires I) : IsStableModel (P ++ C) I ↔ IsStableModel P I := by
  -- the reduct of `C` never fires under anything below `I`
  have hCsub : ∀ J : Interp α, (∀ x ∈ J, x ∈ I) →
      ∀ r' ∈ reduct C I, ¬ r'.fires J := by
    intro J hJ r' hr' hf'
    obtain ⟨r, hr, hneg, rfl⟩ := (mem_reduct_iff C I r').mp hr'
    exact hC r hr ⟨fun p hp => hJ p (hf'.1 p hp), hneg⟩
  have hsplit : ∀ r' : Rule α, r' ∈ reduct (P ++ C) I ↔
      (r' ∈ reduct P I ∨ r' ∈ reduct C I) := by
    intro r'
    constructor
    · intro hr'
      obtain ⟨r, hr, hneg, heq⟩ := (mem_reduct_iff (P ++ C) I r').mp hr'
      rcases List.mem_append.mp hr with h | h
      · exact .inl ((mem_reduct_iff P I r').mpr ⟨r, h, hneg, heq⟩)
      · exact .inr ((mem_reduct_iff C I r').mpr ⟨r, h, hneg, heq⟩)
    · rintro (hr' | hr')
      · obtain ⟨r, hr, hneg, heq⟩ := (mem_reduct_iff P I r').mp hr'
        exact (mem_reduct_iff (P ++ C) I r').mpr
          ⟨r, List.mem_append.mpr (.inl hr), hneg, heq⟩
      · obtain ⟨r, hr, hneg, heq⟩ := (mem_reduct_iff C I r').mp hr'
        exact (mem_reduct_iff (P ++ C) I r').mpr
          ⟨r, List.mem_append.mpr (.inr hr), hneg, heq⟩
  -- the two least models agree
  have hmono : ∀ x ∈ leastModel (reduct P I), x ∈ leastModel (reduct (P ++ C) I) :=
    leastModel_mono (fun r hr => (hsplit r).mpr (.inl hr)) (reduct_isPositive P I)
  constructor
  · intro hS
    obtain ⟨hFwd, hBwd⟩ := (equiv_iff I _).mp hS
    have hPmodel : ∀ x ∈ leastModel (reduct (P ++ C) I), x ∈ leastModel (reduct P I) := by
      refine leastModel_subset_model_positive ?_ (reduct_isPositive (P ++ C) I)
      intro r' hr' hf'
      rcases (hsplit r').mp hr' with h | h
      · exact leastModel_is_model (reduct P I) r' h hf'
      · exact absurd hf' (hCsub _ (fun x hx => hBwd x (hmono x hx)) r' h)
    exact (equiv_iff I _).mpr ⟨fun x hx => hPmodel x (hFwd x hx), fun x hx => hBwd x (hmono x hx)⟩
  · intro hS
    obtain ⟨hFwd, hBwd⟩ := (equiv_iff I _).mp hS
    have hPmodel : ∀ x ∈ leastModel (reduct (P ++ C) I), x ∈ leastModel (reduct P I) := by
      refine leastModel_subset_model_positive ?_ (reduct_isPositive (P ++ C) I)
      intro r' hr' hf'
      rcases (hsplit r').mp hr' with h | h
      · exact leastModel_is_model (reduct P I) r' h hf'
      · exact absurd hf' (hCsub _ hBwd r' h)
    exact (equiv_iff I _).mpr ⟨fun x hx => hmono x (hFwd x hx), fun x hx => hBwd x (hPmodel x hx)⟩

omit [DecidableEq α] in
/-- A rule with its own head in its negative body — the `bot ← body, not bot`
    idiom — never fires in a model of the program. -/
theorem constraint_not_fires {r : Rule α} (hr : r.head ∈ r.neg) {I : Interp α}
    (hM : r.fires I → r.head ∈ I) : ¬ r.fires I :=
  fun hf => hf.2 r.head hr (hM hf)

/-- **Constraints filter.** Adding constraints to a program keeps exactly the
    answer sets that violate none of them. -/
theorem stable_constraints_iff {P C : Program α} {I : Interp α}
    (hC : ∀ r ∈ C, r.head ∈ r.neg) :
    IsStableModel (P ++ C) I ↔ (IsStableModel P I ∧ ∀ r ∈ C, ¬ r.fires I) := by
  constructor
  · intro hS
    have hnofire : ∀ r ∈ C, ¬ r.fires I := by
      intro r hr
      exact constraint_not_fires (hC r hr) fun hf =>
        stable_implies_models hS r (List.mem_append.mpr (.inr hr)) hf
    exact ⟨(stable_append_iff hnofire).mp hS, hnofire⟩
  · rintro ⟨hS, hnofire⟩
    exact (stable_append_iff hnofire).mpr hS

/-! ## Splitting: the syntax.

`U` splits `P` when no rule that can derive an atom of `U` looks outside `U`.
The *bottom* is the part of `P` that derives `U`, the *top* the rest, and the
top is partially evaluated against an answer set of the bottom: rules whose
`U`-literals are settled keep their remaining body, the others go. -/

/-- No rule with head in `U` mentions an atom outside `U`. -/
def Splits (P : Program α) (U : List α) : Prop :=
  ∀ r ∈ P, r.head ∈ U → (∀ p ∈ r.pos, p ∈ U) ∧ (∀ n ∈ r.neg, n ∈ U)

instance (P : Program α) (U : List α) : Decidable (Splits P U) := by
  unfold Splits; exact inferInstance

/-- The rules whose heads lie in the splitting set. -/
def bottomOf (P : Program α) (U : List α) : Program α :=
  P.filter (fun r => decide (r.head ∈ U))

/-- The rules whose heads lie outside the splitting set. -/
def topOf (P : Program α) (U : List α) : Program α :=
  P.filter (fun r => decide (r.head ∉ U))

/-- `r` with its `U`-literals deleted. -/
def stripU (U : List α) (r : Rule α) : Rule α :=
  { head := r.head
  , pos := r.pos.filter (fun p => decide (p ∉ U))
  , neg := r.neg.filter (fun n => decide (n ∉ U)) }

@[simp] theorem stripU_head (U : List α) (r : Rule α) : (stripU U r).head = r.head := rfl

@[simp] theorem stripU_pos (U : List α) (r : Rule α) :
    (stripU U r).pos = r.pos.filter (fun p => decide (p ∉ U)) := rfl

@[simp] theorem stripU_neg (U : List α) (r : Rule α) :
    (stripU U r).neg = r.neg.filter (fun n => decide (n ∉ U)) := rfl

/-- Partial evaluation of the top against `X`: keep the rules whose `U`-part
    of the body holds in `X`, and delete that part. -/
def evalTop (P : Program α) (U : List α) (X : Interp α) : Program α :=
  ((topOf P U).filter fun r =>
      decide ((∀ p ∈ r.pos, p ∈ U → p ∈ X) ∧ (∀ n ∈ r.neg, n ∈ U → n ∉ X))).map
    (stripU U)

theorem mem_bottomOf {P : Program α} {U : List α} {r : Rule α} :
    r ∈ bottomOf P U ↔ (r ∈ P ∧ r.head ∈ U) := by
  simp [bottomOf, List.mem_filter]

theorem mem_topOf {P : Program α} {U : List α} {r : Rule α} :
    r ∈ topOf P U ↔ (r ∈ P ∧ r.head ∉ U) := by
  simp [topOf, List.mem_filter]

theorem mem_evalTop {P : Program α} {U : List α} {X : Interp α} {r' : Rule α} :
    r' ∈ evalTop P U X ↔ ∃ r ∈ P, r.head ∉ U ∧
      (∀ p ∈ r.pos, p ∈ U → p ∈ X) ∧ (∀ n ∈ r.neg, n ∈ U → n ∉ X) ∧
      r' = stripU U r := by
  unfold evalTop
  rw [List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases List.mem_filter.mp hr with ⟨hrTop, hcond⟩
    obtain ⟨hrP, hhead⟩ := mem_topOf.mp hrTop
    obtain ⟨hpos, hneg⟩ := of_decide_eq_true hcond
    exact ⟨r, hrP, hhead, hpos, hneg, rfl⟩
  · rintro ⟨r, hrP, hhead, hpos, hneg, rfl⟩
    exact ⟨r, List.mem_filter.mpr ⟨mem_topOf.mpr ⟨hrP, hhead⟩,
      decide_eq_true ⟨hpos, hneg⟩⟩, rfl⟩

/-- The bottom derives only `U`-atoms. -/
theorem leastModel_bottom_subset {P : Program α} {U : List α} :
    ∀ x ∈ leastModel (bottomOf P U), x ∈ U := by
  intro x hx
  obtain ⟨_, _, r, hr, hhead, _⟩ := mem_stepIter_support (bottomOf P U) x _ hx
  exact hhead ▸ (mem_bottomOf.mp hr).2

/-- The evaluated top derives no `U`-atom. -/
theorem leastModel_evalTop_not_mem {P : Program α} {U : List α} {X : Interp α} :
    ∀ x ∈ leastModel (evalTop P U X), x ∉ U := by
  intro x hx
  obtain ⟨_, _, r', hr', hhead, _⟩ := mem_stepIter_support (evalTop P U X) x _ hx
  obtain ⟨r, _, hnot, _, _, rfl⟩ := mem_evalTop.mp hr'
  exact hhead ▸ hnot

/-! ## Splitting a positive program. -/

theorem evalTop_isPositive {P : Program α} {U : List α} {X : Interp α}
    (hpos : P.isPositive) : (evalTop P U X).isPositive := by
  intro r' hr'
  obtain ⟨r, hrP, _, _, _, rfl⟩ := mem_evalTop.mp hr'
  show (stripU U r).neg = []
  rw [stripU_neg, hpos r hrP]
  rfl

/-- **The least model splits.** For a positive program, what is derived is the
    least model of the bottom together with the least model of the top,
    evaluated against it. -/
theorem leastModel_split {Q : Program α} {U : List α} (hpos : Q.isPositive)
    (hU : Splits Q U) :
    (∀ x ∈ leastModel Q, x ∈ leastModel (bottomOf Q U) ++
        leastModel (evalTop Q U (leastModel (bottomOf Q U)))) ∧
      (∀ x ∈ leastModel (bottomOf Q U) ++
        leastModel (evalTop Q U (leastModel (bottomOf Q U))), x ∈ leastModel Q) := by
  have hM := leastModel_is_model (bottomOf Q U)
  have hN := leastModel_is_model (evalTop Q U (leastModel (bottomOf Q U)))
  constructor
  · refine leastModel_subset_model_positive ?_ hpos
    intro r hr hf
    by_cases hhead : r.head ∈ U
    · -- a bottom rule: its body lies inside `U`, hence inside the bottom's model
      have hrB : r ∈ bottomOf Q U := mem_bottomOf.mpr ⟨hr, hhead⟩
      refine List.mem_append.mpr (.inl (hM r hrB ⟨fun p hp => ?_, ?_⟩))
      · have hpU : p ∈ U := (hU r hr hhead).1 p hp
        rcases List.mem_append.mp (hf.1 p hp) with h | h
        · exact h
        · exact absurd hpU (leastModel_evalTop_not_mem p h)
      · intro n hn
        rw [hpos r hr] at hn; cases hn
    · -- a top rule: its `U`-body is settled, its rest lies in the top's model
      have hcondPos : ∀ p ∈ r.pos, p ∈ U → p ∈ leastModel (bottomOf Q U) := by
        intro p hp hpU
        rcases List.mem_append.mp (hf.1 p hp) with h | h
        · exact h
        · exact absurd hpU (leastModel_evalTop_not_mem p h)
      have hcondNeg : ∀ n ∈ r.neg, n ∈ U → n ∉ leastModel (bottomOf Q U) := by
        intro n hn
        rw [hpos r hr] at hn; cases hn
      have hr' : stripU U r ∈ evalTop Q U (leastModel (bottomOf Q U)) :=
        mem_evalTop.mpr ⟨r, hr, hhead, hcondPos, hcondNeg, rfl⟩
      refine List.mem_append.mpr (.inr (hN (stripU U r) hr' ⟨fun p hp => ?_, fun n hn => ?_⟩))
      · rw [stripU_pos] at hp
        rcases List.mem_filter.mp hp with ⟨hpos', hpU⟩
        rcases List.mem_append.mp (hf.1 p hpos') with h | h
        · exact absurd (leastModel_bottom_subset p h) (of_decide_eq_true hpU)
        · exact h
      · rw [stripU_neg] at hn
        rcases List.mem_filter.mp hn with ⟨hn', _⟩
        rw [hpos r hr] at hn'; cases hn'
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact leastModel_mono (fun r hr => (mem_bottomOf.mp hr).1) (fun r hr =>
        hpos r (mem_bottomOf.mp hr).1) x h
    · refine leastModel_subset_model_positive ?_ (evalTop_isPositive hpos) x h
      intro r' hr' hf'
      obtain ⟨r, hrQ, hhead, hcond, _, rfl⟩ := mem_evalTop.mp hr'
      show r.head ∈ leastModel Q
      refine leastModel_is_model Q r hrQ ⟨fun p hp => ?_, fun n hn => ?_⟩
      · by_cases hpU : p ∈ U
        · exact leastModel_mono (fun s hs => (mem_bottomOf.mp hs).1)
            (fun s hs => hpos s (mem_bottomOf.mp hs).1) p (hcond p hp hpU)
        · refine hf'.1 p ?_
          rw [stripU_pos]
          exact List.mem_filter.mpr ⟨hp, decide_eq_true hpU⟩
      · rw [hpos r hrQ] at hn; cases hn

/-! ## Splitting: reduct and evaluation commute. -/

theorem leastModel_equiv_of_mem_iff {Q Q' : Program α} (h : ∀ r, r ∈ Q ↔ r ∈ Q')
    (hpos : Q.isPositive) (hpos' : Q'.isPositive) :
    (∀ x ∈ leastModel Q, x ∈ leastModel Q') ∧ (∀ x ∈ leastModel Q', x ∈ leastModel Q) :=
  ⟨leastModel_mono (fun r hr => (h r).mp hr) hpos,
   leastModel_mono (fun r hr => (h r).mpr hr) hpos'⟩

theorem evalTop_congr {P : Program α} {U : List α} {X X' : Interp α}
    (h : ∀ x, x ∈ X ↔ x ∈ X') (r' : Rule α) :
    r' ∈ evalTop P U X ↔ r' ∈ evalTop P U X' := by
  constructor <;> intro hr' <;>
    obtain ⟨r, hrP, hhead, hpos, hneg, rfl⟩ := mem_evalTop.mp hr'
  · exact mem_evalTop.mpr ⟨r, hrP, hhead, fun p hp hpU => (h p).mp (hpos p hp hpU),
      fun n hn hnU hnX => hneg n hn hnU ((h n).mpr hnX), rfl⟩
  · exact mem_evalTop.mpr ⟨r, hrP, hhead, fun p hp hpU => (h p).mpr (hpos p hp hpU),
      fun n hn hnU hnX => hneg n hn hnU ((h n).mp hnX), rfl⟩

/-- The bottom of the reduct is the reduct of the bottom: the negative body of
    a bottom rule lies inside `U`, so only `I ∩ U` matters to it. -/
theorem bottom_reduct_iff {P : Program α} {U : List α} (hU : Splits P U) (I : Interp α)
    (r' : Rule α) :
    r' ∈ bottomOf (reduct P I) U ↔
      r' ∈ reduct (bottomOf P U) (I.filter (fun x => decide (x ∈ U))) := by
  have hXmem : ∀ x, x ∈ I.filter (fun y => decide (y ∈ U)) ↔ (x ∈ I ∧ x ∈ U) := by
    intro x; simp [List.mem_filter]
  constructor
  · intro hr'
    obtain ⟨hr'R, hhead⟩ := mem_bottomOf.mp hr'
    obtain ⟨r, hrP, hneg, rfl⟩ := (mem_reduct_iff P I r').mp hr'R
    refine (mem_reduct_iff _ _ _).mpr ⟨r, mem_bottomOf.mpr ⟨hrP, hhead⟩, ?_, rfl⟩
    exact fun n hn hnX => hneg n hn ((hXmem n).mp hnX).1
  · intro hr'
    obtain ⟨r, hrB, hneg, rfl⟩ := (mem_reduct_iff _ _ r').mp hr'
    obtain ⟨hrP, hhead⟩ := mem_bottomOf.mp hrB
    refine mem_bottomOf.mpr ⟨(mem_reduct_iff P I _).mpr ⟨r, hrP, ?_, rfl⟩, hhead⟩
    intro n hn hnI
    exact hneg n hn ((hXmem n).mpr ⟨hnI, (hU r hrP hhead).2 n hn⟩)

/-- The evaluated top of the reduct is the reduct of the evaluated top. -/
theorem evalTop_reduct_iff {P : Program α} {U : List α} (I : Interp α) (r'' : Rule α) :
    r'' ∈ evalTop (reduct P I) U (I.filter (fun x => decide (x ∈ U))) ↔
      r'' ∈ reduct (evalTop P U (I.filter (fun x => decide (x ∈ U))))
        (I.filter (fun x => decide (x ∉ U))) := by
  have hXmem : ∀ x, x ∈ I.filter (fun y => decide (y ∈ U)) ↔ (x ∈ I ∧ x ∈ U) := by
    intro x; simp [List.mem_filter]
  have hYmem : ∀ x, x ∈ I.filter (fun y => decide (y ∉ U)) ↔ (x ∈ I ∧ x ∉ U) := by
    intro x; simp [List.mem_filter]
  constructor
  · intro hr''
    obtain ⟨q, hqR, hqhead, hqpos, _, rfl⟩ := mem_evalTop.mp hr''
    obtain ⟨r, hrP, hneg, rfl⟩ := (mem_reduct_iff P I q).mp hqR
    refine (mem_reduct_iff _ _ _).mpr ⟨stripU U r, mem_evalTop.mpr ⟨r, hrP, hqhead, hqpos,
      fun n hn _ hnX => hneg n hn ((hXmem n).mp hnX).1, rfl⟩, ?_, ?_⟩
    · intro n hn hnY
      rw [stripU_neg] at hn
      exact hneg n (List.mem_filter.mp hn).1 ((hYmem n).mp hnY).1
    · rfl
  · intro hr''
    obtain ⟨s, hs, hsneg, rfl⟩ := (mem_reduct_iff _ _ r'').mp hr''
    obtain ⟨r, hrP, hhead, hpos, hneg, rfl⟩ := mem_evalTop.mp hs
    have hnegI : ∀ n ∈ r.neg, n ∉ I := by
      intro n hn hnI
      by_cases hnU : n ∈ U
      · exact hneg n hn hnU ((hXmem n).mpr ⟨hnI, hnU⟩)
      · refine hsneg n ?_ ((hYmem n).mpr ⟨hnI, hnU⟩)
        rw [stripU_neg]
        exact List.mem_filter.mpr ⟨hn, decide_eq_true hnU⟩
    exact mem_evalTop.mpr ⟨{ r with neg := [] },
      (mem_reduct_iff P I _).mpr ⟨r, hrP, hnegI, rfl⟩, hhead, hpos,
      (fun n hn => by cases hn), rfl⟩

/-! ## The splitting theorem. -/

theorem splits_reduct {P : Program α} {U : List α} (hU : Splits P U) (I : Interp α) :
    Splits (reduct P I) U := by
  intro q hq hhead
  obtain ⟨r, hrP, _, rfl⟩ := (mem_reduct_iff P I q).mp hq
  exact ⟨(hU r hrP hhead).1, fun n hn => by cases hn⟩

/-- **The splitting theorem** (Lifschitz–Turner). `I` is an answer set of `P`
    exactly when its `U`-part is an answer set of the bottom and its rest is
    an answer set of the top, partially evaluated against that `U`-part. -/
theorem splitting_theorem {P : Program α} {U : List α} (hU : Splits P U) (I : Interp α) :
    IsStableModel P I ↔
      (IsStableModel (bottomOf P U) (I.filter (fun x => decide (x ∈ U))) ∧
        IsStableModel (evalTop P U (I.filter (fun x => decide (x ∈ U))))
          (I.filter (fun x => decide (x ∉ U)))) := by
  have hXmem : ∀ x, x ∈ I.filter (fun y => decide (y ∈ U)) ↔ (x ∈ I ∧ x ∈ U) := by
    intro x; simp [List.mem_filter]
  have hYmem : ∀ x, x ∈ I.filter (fun y => decide (y ∉ U)) ↔ (x ∈ I ∧ x ∉ U) := by
    intro x; simp [List.mem_filter]
  -- the reduct, split
  have hQpos := reduct_isPositive P I
  have hQU := splits_reduct hU I
  obtain ⟨hfwd, hbwd⟩ := leastModel_split hQpos hQU
  -- the bottom parts agree
  have hMpos : (bottomOf (reduct P I) U).isPositive :=
    fun r hr => hQpos r (mem_bottomOf.mp hr).1
  have hM'pos : (reduct (bottomOf P U) (I.filter (fun x => decide (x ∈ U)))).isPositive :=
    reduct_isPositive _ _
  obtain ⟨hM₁, hM₂⟩ :=
    leastModel_equiv_of_mem_iff (bottom_reduct_iff hU I) hMpos hM'pos
  constructor
  · intro hS
    obtain ⟨hIfwd, hIbwd⟩ := (equiv_iff I _).mp hS
    -- `I ∩ U` is the bottom's least model
    have hXM : Interp.equiv (I.filter (fun x => decide (x ∈ U)))
        (leastModel (bottomOf (reduct P I) U)) = true := by
      refine (equiv_iff _ _).mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨hxI, hxU⟩ := (hXmem x).mp hx
        rcases List.mem_append.mp (hfwd x (hIfwd x hxI)) with h | h
        · exact h
        · exact absurd hxU (leastModel_evalTop_not_mem x h)
      · exact (hXmem x).mpr
          ⟨hIbwd x (hbwd x (List.mem_append.mpr (.inl hx))), leastModel_bottom_subset x hx⟩
    have hXstable : IsStableModel (bottomOf P U) (I.filter (fun x => decide (x ∈ U))) :=
      equiv_trans hXM ((equiv_iff _ _).mpr ⟨hM₁, hM₂⟩)
    refine ⟨hXstable, ?_⟩
    -- and the rest is the evaluated top's least model
    obtain ⟨hXM₁, hXM₂⟩ := (equiv_iff _ _).mp hXM
    obtain ⟨hE₁, hE₂⟩ := leastModel_equiv_of_mem_iff
      (fun r => Iff.trans (evalTop_congr (fun x => ⟨fun h => hXM₂ x h, fun h => hXM₁ x h⟩) r)
        (evalTop_reduct_iff I r))
      (evalTop_isPositive hQpos) (reduct_isPositive _ _)
    refine equiv_trans ((equiv_iff _ _).mpr ⟨fun x hx => ?_, fun x hx => ?_⟩)
      ((equiv_iff _ _).mpr ⟨hE₁, hE₂⟩)
    · obtain ⟨hxI, hxU⟩ := (hYmem x).mp hx
      rcases List.mem_append.mp (hfwd x (hIfwd x hxI)) with h | h
      · exact absurd (leastModel_bottom_subset x h) hxU
      · exact h
    · exact (hYmem x).mpr
        ⟨hIbwd x (hbwd x (List.mem_append.mpr (.inr hx))), leastModel_evalTop_not_mem x hx⟩
  · rintro ⟨hXstable, hYstable⟩
    -- `I ∩ U` is the bottom's least model, so the evaluated tops agree
    have hXM : Interp.equiv (I.filter (fun x => decide (x ∈ U)))
        (leastModel (bottomOf (reduct P I) U)) = true :=
      equiv_trans hXstable ((equiv_iff _ _).mpr ⟨hM₂, hM₁⟩)
    obtain ⟨hXM₁, hXM₂⟩ := (equiv_iff _ _).mp hXM
    obtain ⟨hE₁, hE₂⟩ := leastModel_equiv_of_mem_iff
      (fun r => Iff.trans (evalTop_congr (fun x => ⟨fun h => hXM₂ x h, fun h => hXM₁ x h⟩) r)
        (evalTop_reduct_iff I r))
      (evalTop_isPositive hQpos) (reduct_isPositive _ _)
    obtain ⟨hY₁, hY₂⟩ := (equiv_iff _ _).mp hYstable
    refine (equiv_iff I _).mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · refine hbwd x ?_
      by_cases hxU : x ∈ U
      · exact List.mem_append.mpr (.inl (hXM₁ x ((hXmem x).mpr ⟨hx, hxU⟩)))
      · exact List.mem_append.mpr (.inr (hE₂ x (hY₁ x ((hYmem x).mpr ⟨hx, hxU⟩))))
    · rcases List.mem_append.mp (hfwd x hx) with h | h
      · exact ((hXmem x).mp (hXM₂ x h)).1
      · exact ((hYmem x).mp (hY₂ x (hE₁ x h))).1

/-! ## Splitting at work.

    p ← not q.   q ← not p.        -- the bottom, over `U = {p, q}`
    r ← p, not s.   s ← q.         -- the top

The bottom chooses between `p` and `q`; the top is then deterministic. With
`X = {p}` the rule `s ← q` disappears and `r ← p, not s` becomes `r ← not s`,
whose answer set `{r}` is exactly the non-`U` part of the answer set. -/

/-- A program with two choices in the bottom and a dependent top rule. -/
def splitEx : Program String :=
  [ { head := "p", neg := ["q"] }
  , { head := "q", neg := ["p"] }
  , { head := "r", pos := ["p"], neg := ["s"] }
  , { head := "s", pos := ["q"] } ]

/-- The splitting set for the modularity example. -/
def splitU : List String := ["p", "q"]

theorem splitEx_splits : Splits splitEx splitU := by decide

/-- Stability of `{p, r}`, obtained by splitting rather than by computing the
    reduct of the whole program. -/
example : IsStableModel splitEx ["p", "r"] :=
  (splitting_theorem splitEx_splits ["p", "r"]).mpr (by decide)

/-- Constraints filter: forbidding `r` leaves only the `q`-answer set. -/
example : IsStableModel (splitEx ++ [{ head := "bot", pos := ["r"], neg := ["bot"] }])
    ["q", "s"] :=
  (stable_constraints_iff (by decide)).mpr ⟨by decide, by decide⟩

end LeanASP
