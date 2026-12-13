/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Theorems

/-!
# The alternating fixpoint and the well-founded approximation

`Γ P I = leastModel (reduct P I)` is the Gelfond–Lifschitz operator: stable
models are exactly its fixpoints. `Γ` is *antitone* — a larger interpretation
falsifies more negative bodies, so fewer rules survive the reduct — hence
`Γ²` is monotone, and iterating it from `∅` produces atoms every stable model
must contain, while one more `Γ` bounds it from above. That is Van Gelder's
alternating fixpoint, and its limit is the well-founded model.

* `gamma`, `gamma_antitone`.
* `stable_subset_gamma_of_subset` — the step that does all the work: from a
  lower bound on a stable model, `Γ` gives an upper bound.
* `wfLower`, `wfIter`, `Program.wfLowerC`, `Program.wfUpperC` — the sequence
  and its executable form, which stops as soon as it stalls.
* `wfLowerC_subset_stable`, `stable_subset_wfUpperC` — **every stable model
  sits inside the window**. This is the propagation a solver does before
  searching at all.
* `Program.stableModelsWF` — the enumerator restricted to the window, with
  `stableModelsWF_correct`. On a program the approximation settles — any
  positive or stratified one — the search collapses to a single candidate.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-! ## The operator. -/

/-- `Γ P I` — the least model of the reduct, computed with early exit.
    Stable models are exactly its fixpoints (`stable_iff_gamma`). -/
def gamma (P : Program α) (I : Interp α) : Interp α := leastModelFast (reduct P I)

theorem gamma_equiv (P : Program α) (I : Interp α) :
    Interp.equiv (gamma P I) (leastModel (reduct P I)) = true :=
  leastModelFast_equiv _

theorem stable_iff_gamma {P : Program α} {I : Interp α} :
    IsStableModel P I ↔ Interp.equiv I (gamma P I) = true :=
  (isStableModelFast_iff P I).symm

/-- **`Γ` is antitone.** More assumptions kill more rules. -/
theorem gamma_antitone {P : Program α} {I J : Interp α} (h : ∀ x ∈ I, x ∈ J) :
    ∀ x ∈ gamma P J, x ∈ gamma P I := by
  intro x hx
  obtain ⟨hJ₁, _⟩ := (equiv_iff _ _).mp (gamma_equiv P J)
  obtain ⟨_, hI₂⟩ := (equiv_iff _ _).mp (gamma_equiv P I)
  exact hI₂ x (leastModel_mono (reduct_mono h) (reduct_isPositive P J) x (hJ₁ x hx))

/-- From any lower bound on a stable model, `Γ` returns an upper bound. -/
theorem stable_subset_gamma_of_subset {P : Program α} {I L : Interp α}
    (hS : IsStableModel P I) (h : ∀ x ∈ L, x ∈ I) : ∀ x ∈ I, x ∈ gamma P L :=
  fun x hx => gamma_antitone h x (((equiv_iff I _).mp (stable_iff_gamma.mp hS)).1 x hx)

/-! ## The alternating sequence. -/

/-- Atoms forced true after `n` rounds of `Γ²`. -/
def wfLower (P : Program α) : Nat → Interp α
  | 0 => []
  | n + 1 => gamma P (gamma P (wfLower P n))

theorem wfLower_subset_stable {P : Program α} {I : Interp α} (hS : IsStableModel P I) :
    ∀ n, ∀ x ∈ wfLower P n, x ∈ I := by
  intro n
  induction n with
  | zero => intro x hx; cases hx
  | succ n ih =>
      intro x hx
      have hup : ∀ y ∈ I, y ∈ gamma P (wfLower P n) := stable_subset_gamma_of_subset hS ih
      exact ((equiv_iff I _).mp (stable_iff_gamma.mp hS)).2 x (gamma_antitone hup x hx)

/-! ## Running it, with early exit.

Correctness does not depend on how many rounds are run — every `wfLower P n`
is a lower bound — so the loop may stop as soon as it stops making progress. -/

/-- Iterate the alternating lower-bound operator from a supplied interpretation with early exit. -/
def wfIter (P : Program α) : Nat → Interp α → Interp α
  | 0, L => L
  | n + 1, L =>
      let L' := gamma P (gamma P L)
      if L'.length ≤ L.length then L else wfIter P n L'

theorem wfIter_eq_wfLower (P : Program α) :
    ∀ (n m : Nat), ∃ k, wfIter P n (wfLower P m) = wfLower P k := by
  intro n
  induction n with
  | zero => intro m; exact ⟨m, rfl⟩
  | succ n ih =>
      intro m
      show ∃ k, (if (gamma P (gamma P (wfLower P m))).length ≤ (wfLower P m).length
        then wfLower P m else wfIter P n (gamma P (gamma P (wfLower P m)))) = wfLower P k
      by_cases h : (gamma P (gamma P (wfLower P m))).length ≤ (wfLower P m).length
      · rw [ite_eq_left h]; exact ⟨m, rfl⟩
      · rw [ite_eq_right h]
        exact ih (m + 1)

/-- The computed lower bound: iterate `Γ²` from `∅`. -/
def Program.wfLowerC (P : Program α) : Interp α := wfIter P (P.atoms.length + 1) []

/-- The matching upper bound. -/
def Program.wfUpperC (P : Program α) : Interp α := gamma P P.wfLowerC

theorem wfLowerC_eq (P : Program α) : ∃ k, P.wfLowerC = wfLower P k :=
  wfIter_eq_wfLower P _ 0

theorem wfLowerC_subset_stable {P : Program α} {I : Interp α} (hS : IsStableModel P I) :
    ∀ x ∈ P.wfLowerC, x ∈ I := by
  obtain ⟨k, hk⟩ := wfLowerC_eq P
  rw [hk]
  exact wfLower_subset_stable hS k

theorem stable_subset_wfUpperC {P : Program α} {I : Interp α} (hS : IsStableModel P I) :
    ∀ x ∈ I, x ∈ P.wfUpperC :=
  stable_subset_gamma_of_subset hS (wfLowerC_subset_stable hS)

/-! ## Searching only the window.

Two prunings apply at once. Propagation fixes `wfLowerC` true and everything
outside `wfUpperC` false; support fixes the facts true and everything that is
not a head false. Intersecting the two leaves the atoms actually worth
searching. -/

/-- Atoms fixed true before the search: derived by propagation, or facts. -/
def Program.wfFixed (P : Program α) : Interp α := (P.wfLowerC ++ P.factAtoms).eraseDups

/-- Heads within an upper bound that have not been fixed true. -/
def Program.headsInWindow (P : Program α) (upper fixed : Interp α) : Interp α :=
  (P.headAtoms.filter (fun a => decide (a ∈ upper ∧ a ∉ fixed))).eraseDups

/-- The atoms left undecided: heads that propagation neither forces nor rules
    out. -/
def Program.wfOpen (P : Program α) : Interp α := P.headsInWindow P.wfUpperC P.wfFixed

/-- Enumerate the stable models inside that window. -/
def Program.stableModelsWF (P : Program α) : List (Interp α) :=
  let lower := P.wfLowerC
  let fixed := (lower ++ P.factAtoms).eraseDups
  let openAtoms := P.headsInWindow (gamma P lower) fixed
  ((List.allSubsets openAtoms).map (fixed ++ ·)).filter (IsStableModelFast P ·)

theorem mem_stableModelsWF_iff (P : Program α) (I : Interp α) :
    I ∈ P.stableModelsWF ↔
      I ∈ (List.allSubsets P.wfOpen).map (P.wfFixed ++ ·) ∧ IsStableModel P I := by
  unfold Program.stableModelsWF
  rw [List.mem_filter]
  exact ⟨fun ⟨h, hS⟩ => ⟨h, (isStableModelFast_iff P I).mp (of_decide_eq_true hS)⟩,
         fun ⟨h, hS⟩ => ⟨h, decide_eq_true ((isStableModelFast_iff P I).mpr hS)⟩⟩

theorem stableModelsWF_sound (P : Program α) :
    ∀ I ∈ P.stableModelsWF, IsStableModel P I :=
  fun _ h => ((mem_stableModelsWF_iff P _).mp h).2

theorem stableModelsWF_complete (P : Program α) {I : Interp α} (hS : IsStableModel P I) :
    ∃ J ∈ P.stableModelsWF, Interp.equiv I J = true := by
  have hup := stable_subset_wfUpperC hS
  have hfixed : ∀ a ∈ P.wfFixed, a ∈ I := by
    intro a ha
    rcases List.mem_append.mp (mem_eraseDups.mp ha) with h | h
    · exact wfLowerC_subset_stable hS a h
    · exact factAtoms_subset hS a h
  have hhead : ∀ x ∈ I, x ∈ P.headAtoms := by
    intro x hx
    obtain ⟨r, hr, hrhead, _⟩ := stable_supported_strong hS x hx
    exact hrhead ▸ mem_headAtoms_of_head hr
  have hopen : ∀ x ∈ I.filter (fun y => decide (y ∉ P.wfFixed)), x ∈ P.wfOpen := by
    intro x hx
    obtain ⟨hxI, hxF⟩ := List.mem_filter.mp hx
    refine mem_eraseDups.mpr (List.mem_filter.mpr ⟨hhead x hxI, decide_eq_true ⟨hup x hxI, ?_⟩⟩)
    exact of_decide_eq_true hxF
  obtain ⟨K, hKmem, hKeq⟩ := exists_mem_allSubsets P.wfOpen _ hopen
  obtain ⟨hK₁, hK₂⟩ := (equiv_iff _ K).mp hKeq
  have hequiv : Interp.equiv I (P.wfFixed ++ K) = true := by
    refine (equiv_iff _ _).mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hxF : x ∈ P.wfFixed
      · exact List.mem_append.mpr (.inl hxF)
      · exact List.mem_append.mpr (.inr
          (hK₁ x (List.mem_filter.mpr ⟨hx, decide_eq_true hxF⟩)))
    · rcases List.mem_append.mp hx with h | h
      · exact hfixed x h
      · exact (List.mem_filter.mp (hK₂ x h)).1
  exact ⟨P.wfFixed ++ K,
    (mem_stableModelsWF_iff P _).mpr
      ⟨List.mem_map.mpr ⟨K, hKmem, rfl⟩, isStableModel_congr hequiv hS⟩, hequiv⟩

theorem stableModelsWF_correct (P : Program α) (I : Interp α) :
    (∃ J ∈ P.stableModelsWF, Interp.equiv I J = true) ↔ IsStableModel P I := by
  refine ⟨?_, stableModelsWF_complete P⟩
  rintro ⟨J, hJ, hIJ⟩
  exact isStableModel_congr (equiv_symm hIJ) (stableModelsWF_sound P J hJ)

/-! ## The well-founded model.

The two bounds together are the well-founded model: the atoms propagation
forces true, and the heads it rules out. -/

/-- `(true atoms, false atoms)` after propagation. -/
def Program.wellFounded (P : Program α) : Interp α × Interp α :=
  let lower := P.wfLowerC
  let upper := gamma P lower
  (lower, P.headAtoms.filter (fun a => decide (a ∉ upper)))

theorem wellFounded_sound {P : Program α} {I : Interp α} (hS : IsStableModel P I) :
    (∀ x ∈ P.wellFounded.1, x ∈ I) ∧ (∀ x ∈ P.wellFounded.2, x ∉ I) := by
  refine ⟨wfLowerC_subset_stable hS, fun x hx hxI => ?_⟩
  exact of_decide_eq_true (List.mem_filter.mp hx).2 (stable_subset_wfUpperC hS x hxI)

/-! ## Examples: what propagation decides before searching.

On a stratified or positive program the window closes completely and no
search happens; on a genuine choice it stays open, as it must. -/

/-- `p ← not q.  r ← p.` — stratified. -/
def stratEx : Program String :=
  [ { head := "p", neg := ["q"] }, { head := "r", pos := ["p"] } ]

/-- `p ← not q.  q ← not p.` — a real choice. -/
def choiceEx2 : Program String :=
  [ { head := "p", neg := ["q"] }, { head := "q", neg := ["p"] } ]

end LeanASP
