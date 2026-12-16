/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Disjunctive

/-!
# Choice rules, cardinality and weight constraints, aggregates

`clingo` adds three things to normal rules: choice heads `{a₁;…;aₙ}`,
cardinality/weight bounds `lo #count{…} hi`, and aggregate bodies. All three
are propositional formulas once the equilibrium semantics of
`LeanASP/HT.lean` is available, and that is how they are defined here — no
auxiliary atoms, no translation to justify.

The two facts that make the encoding faithful rather than merely classical:

* a *monotone* bound (`#sum ≥ k`) is a positive formula, so HT reads it in
  the **here** world — `htEval_atLeastW`;
* an *antimonotone* bound (`#sum ≤ k`) sits under a negation, so HT reads it
  in the **there** world — `htEval_atMostW`.

That is precisely the standard treatment of monotone and antimonotone
aggregates, obtained here as a theorem about the encoding rather than
stipulated.

* `sumOf`, `sumTrue`, `atLeastW_spec` — the combinatorics of weight bounds.
* `atLeastW`, `atMostW`, `cardBound` — the formulas, with `eval_*`/`htEval_*`.
* `aggFormula` — Ferraris' encoding of an *arbitrary* aggregate, with
  `eval_aggFormula` and `htEval_aggFormula`: in here-and-there the aggregate
  is evaluated in both worlds, which is where the monotone and antimonotone
  special cases come from.
* `choiceOn`, `choiceRule` — choice heads; `equilibrium_choiceOn` pins down
  what a bare choice rule generates.
* `Program.stableModels`-style enumeration comes from `equilibriumModels`.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-! ## Weighted sums over an interpretation. -/

/-- Total weight of a list of weighted atoms. -/
def sumOf : List (α × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 + sumOf ps

/-- Total weight of the atoms of `w` that are true in `I`. -/
def sumTrue (w : List (α × Nat)) (I : Interp α) : Nat :=
  sumOf (w.filter (fun p => decide (p.1 ∈ I)))

theorem sumTrue_nil (I : Interp α) : sumTrue [] I = 0 := rfl

theorem sumTrue_cons_pos {w : List (α × Nat)} {q : α × Nat} {I : Interp α}
    (h : q.1 ∈ I) : sumTrue (q :: w) I = q.2 + sumTrue w I := by
  unfold sumTrue
  rw [List.filter_cons_of_pos (p := fun r : α × Nat => decide (r.1 ∈ I)) (decide_eq_true h)]
  rfl

theorem sumTrue_cons_neg {w : List (α × Nat)} {q : α × Nat} {I : Interp α}
    (h : q.1 ∉ I) : sumTrue (q :: w) I = sumTrue w I := by
  unfold sumTrue
  rw [List.filter_cons_of_neg (p := fun r : α × Nat => decide (r.1 ∈ I)) (by simpa using h)]

/-- The witnessing subset: everything of `w` that passes `p`. -/
theorem filter_mem_allSubsets {β : Type} (p : β → Bool) :
    ∀ w : List β, w.filter p ∈ List.allSubsets w := by
  intro w
  induction w with
  | nil => exact List.mem_cons_self
  | cons a as ih =>
      have hunfold : List.allSubsets (a :: as)
          = List.allSubsets as ++ (List.allSubsets as).map (a :: ·) := rfl
      rw [hunfold, List.mem_append]
      by_cases h : p a
      · rw [List.filter_cons_of_pos h]
        exact .inr (List.mem_map.mpr ⟨as.filter p, ih, rfl⟩)
      · rw [List.filter_cons_of_neg (by simpa using h)]
        exact .inl ih

/-- No subset of `w` whose atoms are all true can outweigh the true part. -/
theorem sumOf_le_sumTrue {I : Interp α} :
    ∀ (w S : List (α × Nat)), S ∈ List.allSubsets w →
      (∀ q ∈ S, q.1 ∈ I) → sumOf S ≤ sumTrue w I := by
  intro w
  induction w with
  | nil =>
      intro S hS _
      have : S = [] := by simpa [List.allSubsets] using hS
      rw [this]; exact Nat.le_refl 0
  | cons a as ih =>
      intro S hS hmem
      have hunfold : List.allSubsets (a :: as)
          = List.allSubsets as ++ (List.allSubsets as).map (a :: ·) := rfl
      rw [hunfold, List.mem_append] at hS
      by_cases ha : a.1 ∈ I
      · rw [sumTrue_cons_pos ha]
        rcases hS with h | h
        · exact Nat.le_trans (ih S h hmem) (Nat.le_add_left _ _)
        · rcases List.mem_map.mp h with ⟨S', hS', rfl⟩
          have := ih S' hS' fun q hq => hmem q (List.mem_cons.mpr (.inr hq))
          show a.2 + sumOf S' ≤ a.2 + sumTrue as I
          omega
      · rw [sumTrue_cons_neg ha]
        rcases hS with h | h
        · exact ih S h hmem
        · rcases List.mem_map.mp h with ⟨S', _, rfl⟩
          exact absurd (hmem a (List.mem_cons_self)) ha

/-- **The specification of a weight bound.** Some sub-collection of `w` with
    all atoms true carries weight `k` exactly when the true part of `w` does. -/
theorem atLeastW_spec (k : Nat) (w : List (α × Nat)) (I : Interp α) :
    (∃ S ∈ List.allSubsets w, k ≤ sumOf S ∧ ∀ q ∈ S, q.1 ∈ I) ↔ k ≤ sumTrue w I := by
  constructor
  · rintro ⟨S, hS, hk, hmem⟩
    exact Nat.le_trans hk (sumOf_le_sumTrue w S hS hmem)
  · intro hk
    refine ⟨w.filter (fun p => decide (p.1 ∈ I)), filter_mem_allSubsets _ w, hk, ?_⟩
    intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2

/-! ## The formulas. -/

/-- `#sum { w } ≥ k`, as the disjunction of the conjunctions of all
    sub-collections carrying weight `k`. -/
def atLeastW (k : Nat) (w : List (α × Nat)) : Formula α :=
  Formula.disjAll
    (((List.allSubsets w).filter (fun S => decide (k ≤ sumOf S))).map
      fun S => Formula.conjAll (S.map (fun q => Formula.atom q.1)))

/-- `#sum { w } ≤ k`, as the negation of `≥ k+1`. -/
def atMostW (k : Nat) (w : List (α × Nat)) : Formula α :=
  Formula.neg (atLeastW (k + 1) w)

private theorem eval_conjAll_fst (S : List (α × Nat)) (I : Interp α) :
    (Formula.conjAll (S.map (fun q => Formula.atom q.1))).eval I = true
      ↔ ∀ q ∈ S, q.1 ∈ I := by
  rw [Formula.eval_conjAll]
  constructor
  · intro h q hq
    have := h (Formula.atom q.1) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    simpa [Formula.eval] using this
  · rintro h φ hφ
    rcases List.mem_map.mp hφ with ⟨q, hq, rfl⟩
    simpa [Formula.eval] using h q hq

private theorem htEval_conjAll_fst (S : List (α × Nat)) (H T : Interp α) :
    htEval H T (Formula.conjAll (S.map (fun q => Formula.atom q.1))) = true
      ↔ ∀ q ∈ S, q.1 ∈ H := by
  rw [htEval_conjAll]
  constructor
  · intro h q hq
    have := h (Formula.atom q.1) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    simpa [htEval] using this
  · rintro h φ hφ
    rcases List.mem_map.mp hφ with ⟨q, hq, rfl⟩
    simpa [htEval] using h q hq

/-- Classically, `atLeastW` is the weight bound it is meant to be. -/
theorem eval_atLeastW (k : Nat) (w : List (α × Nat)) (I : Interp α) :
    (atLeastW k w).eval I = true ↔ k ≤ sumTrue w I := by
  rw [atLeastW, Formula.eval_disjAll, ← atLeastW_spec k w I]
  constructor
  · rintro ⟨φ, hφ, hev⟩
    rcases List.mem_map.mp hφ with ⟨S, hS, rfl⟩
    rcases List.mem_filter.mp hS with ⟨hSmem, hk⟩
    exact ⟨S, hSmem, of_decide_eq_true hk, (eval_conjAll_fst S I).mp hev⟩
  · rintro ⟨S, hSmem, hk, hmem⟩
    exact ⟨_, List.mem_map.mpr ⟨S, List.mem_filter.mpr ⟨hSmem, decide_eq_true hk⟩, rfl⟩,
      (eval_conjAll_fst S I).mpr hmem⟩

/-- **A lower bound is monotone, so HT reads it here.** -/
theorem htEval_atLeastW (k : Nat) (w : List (α × Nat)) (H T : Interp α) :
    htEval H T (atLeastW k w) = true ↔ k ≤ sumTrue w H := by
  rw [atLeastW, htEval_disjAll, ← atLeastW_spec k w H]
  constructor
  · rintro ⟨φ, hφ, hev⟩
    rcases List.mem_map.mp hφ with ⟨S, hS, rfl⟩
    rcases List.mem_filter.mp hS with ⟨hSmem, hk⟩
    exact ⟨S, hSmem, of_decide_eq_true hk, (htEval_conjAll_fst S H T).mp hev⟩
  · rintro ⟨S, hSmem, hk, hmem⟩
    exact ⟨_, List.mem_map.mpr ⟨S, List.mem_filter.mpr ⟨hSmem, decide_eq_true hk⟩, rfl⟩,
      (htEval_conjAll_fst S H T).mpr hmem⟩

theorem eval_atMostW (k : Nat) (w : List (α × Nat)) (I : Interp α) :
    (atMostW k w).eval I = true ↔ sumTrue w I ≤ k := by
  show (!(atLeastW (k+1) w).eval I) = true ↔ _
  constructor
  · intro hnot
    have hfalse : (atLeastW (k+1) w).eval I = false := by
      cases hh : (atLeastW (k+1) w).eval I with
      | true => rw [hh] at hnot; simp at hnot
      | false => rfl
    have hno : ¬ (k + 1 ≤ sumTrue w I) := fun hk => by
      rw [(eval_atLeastW (k+1) w I).mpr hk] at hfalse; exact Bool.noConfusion hfalse
    omega
  · intro hle
    have hno : ¬ (k + 1 ≤ sumTrue w I) := by omega
    have hfalse : (atLeastW (k+1) w).eval I = false := by
      cases hh : (atLeastW (k+1) w).eval I with
      | true => exact absurd ((eval_atLeastW (k+1) w I).mp hh) hno
      | false => rfl
    rw [hfalse]; rfl

/-- **An upper bound is antimonotone, so HT reads it there.** -/
theorem htEval_atMostW (k : Nat) (w : List (α × Nat)) (H T : Interp α) :
    htEval H T (atMostW k w) = true ↔ sumTrue w T ≤ k := by
  show (!(atLeastW (k+1) w).eval T) = true ↔ _
  exact eval_atMostW k w T

/-! ## Cardinality constraints and aggregates. -/

/-- Weight-1 view of a plain atom list: `#count` is `#sum` with unit weights. -/
def unitWeights (as : List α) : List (α × Nat) := as.map (fun a => (a, 1))

/-- Number of atoms of `as` that are true in `I`. -/
def countTrue (as : List α) (I : Interp α) : Nat :=
  (as.filter (fun a => decide (a ∈ I))).length

theorem countTrue_cons_pos {as : List α} {a : α} {I : Interp α} (h : a ∈ I) :
    countTrue (a :: as) I = 1 + countTrue as I := by
  unfold countTrue
  rw [List.filter_cons_of_pos (p := fun b : α => decide (b ∈ I)) (decide_eq_true h),
      List.length_cons]
  omega

theorem countTrue_cons_neg {as : List α} {a : α} {I : Interp α} (h : a ∉ I) :
    countTrue (a :: as) I = countTrue as I := by
  unfold countTrue
  rw [List.filter_cons_of_neg (p := fun b : α => decide (b ∈ I)) (by simpa using h)]

theorem sumTrue_unitWeights (as : List α) (I : Interp α) :
    sumTrue (unitWeights as) I = countTrue as I := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      by_cases h : a ∈ I
      · rw [unitWeights, List.map_cons, sumTrue_cons_pos (q := (a, 1)) h,
            countTrue_cons_pos h]
        show 1 + sumTrue (unitWeights as) I = 1 + countTrue as I
        rw [ih]
      · rw [unitWeights, List.map_cons, sumTrue_cons_neg (q := (a, 1)) h,
            countTrue_cons_neg h]
        show sumTrue (unitWeights as) I = countTrue as I
        rw [ih]

/-- `#count { as } ≥ k`. -/
def countAtLeast (k : Nat) (as : List α) : Formula α := atLeastW k (unitWeights as)

/-- `#count { as } ≤ k`. -/
def countAtMost (k : Nat) (as : List α) : Formula α := atMostW k (unitWeights as)

theorem eval_countAtLeast (k : Nat) (as : List α) (I : Interp α) :
    (countAtLeast k as).eval I = true ↔ k ≤ countTrue as I := by
  rw [countAtLeast, eval_atLeastW, sumTrue_unitWeights]

theorem eval_countAtMost (k : Nat) (as : List α) (I : Interp α) :
    (countAtMost k as).eval I = true ↔ countTrue as I ≤ k := by
  rw [countAtMost, eval_atMostW, sumTrue_unitWeights]

/-- The `smodels` cardinality bound `lo { as } hi`. -/
def cardBound (lo hi : Nat) (as : List α) : Formula α :=
  Formula.conj (countAtLeast lo as) (countAtMost hi as)

theorem eval_cardBound (lo hi : Nat) (as : List α) (I : Interp α) :
    (cardBound lo hi as).eval I = true ↔ (lo ≤ countTrue as I ∧ countTrue as I ≤ hi) := by
  show ((countAtLeast lo as).eval I && (countAtMost hi as).eval I) = true ↔ _
  rw [Bool.and_eq_true, eval_countAtLeast, eval_countAtMost]

/-! ## Arbitrary aggregates, the Ferraris way.

`atLeastW` and `atMostW` are monotone and antimonotone; a general aggregate
(`#sum` with negative weights, parity, `#count = k`) is neither, and the
subset-disjunction encoding no longer works. Ferraris' encoding does: for
every sub-collection `S` of the domain that *fails* the aggregate, assert

    ⋀ S  →  ⋁ (dom \ S),

which rules out exactly the interpretations whose true part inside `dom` is
`S`. `htEval_aggFormula` shows what this means in here-and-there: the
aggregate is evaluated in *both* worlds, which is where the monotone and
antimonotone special cases come from. -/

/-- The part of `dom` that is true in `X`. -/
def trueIn (dom : List α) (X : Interp α) : List α :=
  dom.filter (fun a => decide (a ∈ X))

theorem mem_trueIn {dom : List α} {X : Interp α} {a : α} :
    a ∈ trueIn dom X ↔ (a ∈ dom ∧ a ∈ X) := by
  simp [trueIn, List.mem_filter]

/-- Sub-collections of `dom` that fail the aggregate. -/
def failing (dom : List α) (sat : List α → Bool) : List (List α) :=
  (List.allSubsets dom).filter (fun S => !sat S)

/-- **Ferraris' encoding of an aggregate.** -/
def aggFormula (dom : List α) (sat : List α → Bool) : Formula α :=
  Formula.conjAll ((failing dom sat).map fun S =>
    Formula.imp (Formula.conjAll (S.map Formula.atom))
      (Formula.disjAll ((dom.filter (fun a => decide (a ∉ S))).map Formula.atom)))

theorem eval_conjAll_atoms (S : List α) (X : Interp α) :
    (Formula.conjAll (S.map Formula.atom)).eval X = true ↔ ∀ x ∈ S, x ∈ X := by
  rw [Formula.eval_conjAll]
  constructor
  · intro h x hx
    exact of_decide_eq_true (h _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  · rintro h φ hφ
    rcases List.mem_map.mp hφ with ⟨x, hx, rfl⟩
    exact decide_eq_true (h x hx)

theorem htEval_conjAll_atoms (S : List α) (H T : Interp α) :
    htEval H T (Formula.conjAll (S.map Formula.atom)) = true ↔ ∀ x ∈ S, x ∈ H := by
  rw [htEval_conjAll]
  constructor
  · intro h x hx
    exact of_decide_eq_true (h _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  · rintro h φ hφ
    rcases List.mem_map.mp hφ with ⟨x, hx, rfl⟩
    exact decide_eq_true (h x hx)

theorem htEval_disjAll_atoms (L : List α) (H T : Interp α) :
    htEval H T (Formula.disjAll (L.map Formula.atom)) = true ↔ ∃ x ∈ L, x ∈ H := by
  rw [htEval_disjAll]
  constructor
  · rintro ⟨φ, hφ, hev⟩
    rcases List.mem_map.mp hφ with ⟨x, hx, rfl⟩
    exact ⟨x, hx, of_decide_eq_true hev⟩
  · rintro ⟨x, hx, hxH⟩
    exact ⟨Formula.atom x, List.mem_map.mpr ⟨x, hx, rfl⟩, decide_eq_true hxH⟩

/-- The condition the encoding imposes on one world. Both `eval` and `htEval`
    reduce to this; only the world changes. -/
theorem agg_world_iff {dom : List α} {sat : List α → Bool}
    (hsat : ∀ S S' : List α, (∀ x, x ∈ S ↔ x ∈ S') → sat S = sat S') (X : Interp α) :
    (∀ S ∈ failing dom sat, (∀ x ∈ S, x ∈ X) → ∃ a ∈ dom, a ∉ S ∧ a ∈ X)
      ↔ sat (trueIn dom X) = true := by
  constructor
  · intro h
    by_cases hsatX : sat (trueIn dom X) = true
    · exact hsatX
    · exfalso
      have hmem : trueIn dom X ∈ failing dom sat :=
        List.mem_filter.mpr ⟨filter_mem_allSubsets _ dom, by simp [hsatX]⟩
      obtain ⟨a, hadom, haS, haX⟩ := h _ hmem fun x hx => (mem_trueIn.mp hx).2
      exact haS (mem_trueIn.mpr ⟨hadom, haX⟩)
  · intro hsatX S hS hSX
    rcases List.mem_filter.mp hS with ⟨hSsub, hSfail⟩
    by_cases hex : ∃ a ∈ dom, a ∉ S ∧ a ∈ X
    · exact hex
    · exfalso
      -- `S` and the true part of `dom` coincide, so `sat S` after all
      have hcongr : ∀ x, x ∈ S ↔ x ∈ trueIn dom X := by
        intro x
        constructor
        · intro hx
          exact mem_trueIn.mpr ⟨mem_allSubsets_subset hSsub x hx, hSX x hx⟩
        · intro hx
          obtain ⟨hxdom, hxX⟩ := mem_trueIn.mp hx
          by_cases hxS : x ∈ S
          · exact hxS
          · exact absurd ⟨x, hxdom, hxS, hxX⟩ hex
      rw [hsat S (trueIn dom X) hcongr, hsatX] at hSfail
      simp at hSfail

/-- Classically, the encoding says exactly what the aggregate says. -/
theorem eval_aggFormula {dom : List α} {sat : List α → Bool}
    (hsat : ∀ S S' : List α, (∀ x, x ∈ S ↔ x ∈ S') → sat S = sat S') (X : Interp α) :
    (aggFormula dom sat).eval X = true ↔ sat (trueIn dom X) = true := by
  rw [aggFormula, Formula.eval_conjAll, ← agg_world_iff hsat X]
  constructor
  · intro h S hS hSX
    have := (Formula.eval_imp X _ _).mp (h _ (List.mem_map.mpr ⟨S, hS, rfl⟩))
      ((eval_conjAll_atoms S X).mpr hSX)
    obtain ⟨a, ha, haX⟩ := (eval_disjAll_atoms X _).mp this
    exact ⟨a, (List.mem_filter.mp ha).1, of_decide_eq_true (List.mem_filter.mp ha).2, haX⟩
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨S, hS, rfl⟩
    refine (Formula.eval_imp X _ _).mpr fun hconj => ?_
    obtain ⟨a, hadom, haS, haX⟩ := h S hS ((eval_conjAll_atoms S X).mp hconj)
    exact (eval_disjAll_atoms X _).mpr
      ⟨a, List.mem_filter.mpr ⟨hadom, decide_eq_true haS⟩, haX⟩

/-- **In here-and-there an aggregate is evaluated in both worlds.** Monotone
    aggregates are then decided by the *here* world and antimonotone ones by
    the *there* world, which is `atLeastW`/`atMostW` all over again. -/
theorem htEval_aggFormula {dom : List α} {sat : List α → Bool}
    (hsat : ∀ S S' : List α, (∀ x, x ∈ S ↔ x ∈ S') → sat S = sat S') (H T : Interp α) :
    htEval H T (aggFormula dom sat) = true ↔
      (sat (trueIn dom H) = true ∧ sat (trueIn dom T) = true) := by
  rw [aggFormula, htEval_conjAll, ← agg_world_iff hsat H, ← agg_world_iff hsat T]
  constructor
  · intro h
    constructor
    · intro S hS hSH
      obtain ⟨hhere, _⟩ := (htEval_imp H T _ _).mp (h _ (List.mem_map.mpr ⟨S, hS, rfl⟩))
      obtain ⟨a, ha, haH⟩ :=
        (htEval_disjAll_atoms _ H T).mp (hhere ((htEval_conjAll_atoms S H T).mpr hSH))
      exact ⟨a, (List.mem_filter.mp ha).1, of_decide_eq_true (List.mem_filter.mp ha).2, haH⟩
    · intro S hS hST
      obtain ⟨_, hthere⟩ := (htEval_imp H T _ _).mp (h _ (List.mem_map.mpr ⟨S, hS, rfl⟩))
      obtain ⟨a, ha, haT⟩ :=
        (eval_disjAll_atoms T _).mp (hthere ((eval_conjAll_atoms S T).mpr hST))
      exact ⟨a, (List.mem_filter.mp ha).1, of_decide_eq_true (List.mem_filter.mp ha).2, haT⟩
  · rintro ⟨hH, hT⟩ φ hφ
    rcases List.mem_map.mp hφ with ⟨S, hS, rfl⟩
    refine (htEval_imp H T _ _).mpr ⟨fun hconj => ?_, fun hconj => ?_⟩
    · obtain ⟨a, hadom, haS, haH⟩ := hH S hS ((htEval_conjAll_atoms S H T).mp hconj)
      exact (htEval_disjAll_atoms _ H T).mpr
        ⟨a, List.mem_filter.mpr ⟨hadom, decide_eq_true haS⟩, haH⟩
    · obtain ⟨a, hadom, haS, haT⟩ := hT S hS ((eval_conjAll_atoms S T).mp hconj)
      exact (eval_disjAll_atoms T _).mpr
        ⟨a, List.mem_filter.mpr ⟨hadom, decide_eq_true haS⟩, haT⟩

/-! ## Choice rules. -/

/-- The choice head `{a₁; …; aₙ}`: each atom is free. -/
def choiceOn (as : List α) : Formula α :=
  Formula.conjAll (as.map fun a => Formula.disj (Formula.atom a) (Formula.neg (Formula.atom a)))

theorem htEval_choiceOn (as : List α) (H T : Interp α) :
    htEval H T (choiceOn as) = true ↔ ∀ a ∈ as, (a ∈ H ∨ a ∉ T) := by
  rw [choiceOn, htEval_conjAll]
  constructor
  · intro h a ha
    have := h _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    rcases Bool.or_eq_true _ _ |>.mp this with h' | h'
    · exact .inl (of_decide_eq_true h')
    · exact .inr (by simpa [htEval, Formula.eval] using h')
  · rintro h φ hφ
    rcases List.mem_map.mp hφ with ⟨a, ha, rfl⟩
    rcases h a ha with h' | h'
    · exact Bool.or_eq_true _ _ |>.mpr (.inl (decide_eq_true h'))
    · exact Bool.or_eq_true _ _ |>.mpr (.inr (by simpa [htEval, Formula.eval] using h'))

/-- **A bare choice rule generates exactly the subsets of its head.** -/
theorem equilibrium_choiceOn (as : List α) (T : Interp α) :
    IsEquilibrium [choiceOn as] T ↔ ∀ x ∈ T, x ∈ as := by
  constructor
  · rintro ⟨_, hMin⟩ x hx
    by_cases hxa : x ∈ as
    · exact hxa
    · exfalso
      have hH : HTModels (delAtom T x) T [choiceOn as] := by
        intro φ hφ
        rcases List.mem_singleton.mp hφ with rfl
        refine (htEval_choiceOn as _ T).mpr fun a ha => ?_
        by_cases haT : a ∈ T
        · exact .inl (mem_delAtom.mpr ⟨haT, fun hax => hxa (hax ▸ ha)⟩)
        · exact .inr haT
      exact not_mem_delAtom T x (hMin _ (delAtom_subset T x) hH x hx)
  · intro hsub
    constructor
    · intro φ hφ
      rcases List.mem_singleton.mp hφ with rfl
      refine (htEval_choiceOn as T T).mpr fun a _ => ?_
      by_cases h : a ∈ T
      · exact .inl h
      · exact .inr h
    · intro H hHT hH x hx
      have := (htEval_choiceOn as H T).mp (hH _ (List.mem_singleton.mpr rfl)) x (hsub x hx)
      rcases this with h | h
      · exact h
      · exact absurd hx h

/-- A choice rule with a body and cardinality bounds:
    `lo { as } hi ← body`, as the pair of formulas clingo compiles it to. -/
def choiceRule (lo hi : Nat) (as : List α) (body : Formula α) : List (Formula α) :=
  [Formula.imp body (choiceOn as),
   Formula.imp (Formula.conj body (Formula.neg (cardBound lo hi as))) Formula.fls]

/-- A constraint `⊥ ← body`. -/
def constraintOn (body : Formula α) : List (Formula α) := [Formula.imp body Formula.fls]

/-! ## A genuinely non-monotone aggregate: parity. -/

/-- Whether an even number of the atoms of `dom` are true. Adding an atom can
    make it true or false, so it is neither monotone nor antimonotone. -/
def evenOn (dom : List α) (S : List α) : Bool := decide ((trueIn dom S).length % 2 = 0)

theorem trueIn_congr (dom : List α) {S S' : List α} (h : ∀ x, x ∈ S ↔ x ∈ S') :
    trueIn dom S = trueIn dom S' := by
  unfold trueIn
  apply List.filter_congr
  intro a _
  exact decide_eq_decide.mpr (h a)

theorem evenOn_congr (dom : List α) :
    ∀ S S' : List α, (∀ x, x ∈ S ↔ x ∈ S') → evenOn dom S = evenOn dom S' := by
  intro S S' h
  unfold evenOn
  rw [trueIn_congr dom h]

/-! ## Examples.

`equilibriumModels` is the solver for all of this; it agrees with clingo on
each of the following. -/

/-- `{a; b}.` — four answer sets. -/
def choiceEx : List (Formula String) := [choiceOn ["a", "b"]]

/-- `1 { a; b; c } 1.` — pick exactly one. -/
def pickOne : List (Formula String) := choiceRule 1 1 ["a", "b", "c"] Formula.tru

/-- `{a; b}.  p ← #count{a, b} ≥ 2.` — `p` follows only in the full choice. -/
def countEx : List (Formula String) :=
  choiceOn ["a", "b"] ::
    [Formula.imp (countAtLeast 2 ["a", "b"]) (Formula.atom "p")]

/-- `{a; b}.  ⊥ ← #sum{a = 2, b = 3} ≥ 4.` — only the full choice reaches
    weight 4, so it is the one answer set the constraint kills. -/
def weightEx : List (Formula String) :=
  choiceOn ["a", "b"] ::
    constraintOn (atLeastW 4 [("a", 2), ("b", 3)])

/-- `{a; b}.  ⊥ ← not even{a, b}.` — the parity constraint leaves `∅` and
    `{a, b}`, which no monotone or antimonotone bound can express. -/
def parityEx : List (Formula String) :=
  choiceOn ["a", "b"] ::
    constraintOn (Formula.neg (aggFormula ["a", "b"] (evenOn ["a", "b"])))

/-- `{a; b; c}.  ⊥ ← not #count{a,b,c} = 2.` -/
def exactlyTwo : List (Formula String) :=
  choiceOn ["a", "b", "c"] ::
    constraintOn (Formula.neg (aggFormula ["a", "b", "c"]
      (fun S => decide ((trueIn ["a", "b", "c"] S).length = 2))))

/-- The encoding evaluates as the aggregate does. -/
example : (aggFormula ["a", "b"] (evenOn ["a", "b"])).eval ["a", "b"] = true :=
  (eval_aggFormula (evenOn_congr _) _).mpr (by decide)

example : (aggFormula ["a", "b"] (evenOn ["a", "b"])).eval ["a"] = false := by decide

/-- Choice is genuinely free: `{a}` alone has two answer sets, unlike the
    normal program `a ← not a'`. -/
example : IsEquilibrium [choiceOn ["a"]] ["a"] :=
  (equilibrium_choiceOn ["a"] ["a"]).mpr (by decide)

example : IsEquilibrium [choiceOn ["a"]] [] :=
  (equilibrium_choiceOn ["a"] []).mpr (by decide)

end LeanASP
