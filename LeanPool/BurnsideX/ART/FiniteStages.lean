/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.OrderIsoNat
public import Lean.Elab.Tactic.Omega

/-!
# FiniteStages

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- There are finitely many free-group elements of bounded reduced-word length
over a finite alphabet. Reuse mathlib's finite set of bounded-length lists. -/
theorem finite_freeGroup_length_le {α : Type*} [Finite α] [DecidableEq α] (L : ℕ) :
    Set.Finite {x : FreeGroup α | x.toWord.length ≤ L} := by
  apply ((List.finite_length_le (α × Bool) L).image FreeGroup.mk).subset
  intro x hx
  exact ⟨x.toWord, hx, FreeGroup.mk_toWord⟩

/-- Compatible finite-stage extensions give one family satisfying every local
invariant. Each invariant depends only on the prefix through its own index.
This separates ordinary dependent choice from a paper's substantive rank step. -/
theorem exists_prefix_limit {α : Type*} (Inv : ℕ → (ℕ → α) → Prop)
    (hcongr : ∀ r f g, (∀ i, i ≤ r → f i = g i) → Inv r f → Inv r g)
    (hzero : ∃ f : ℕ → α, Inv 0 f)
    (hstep : ∀ r (f : ℕ → α), (∀ i, i ≤ r → Inv i f) →
      ∃ g : ℕ → α, (∀ i, i ≤ r → g i = f i) ∧ ∀ i, i ≤ r + 1 → Inv i g) :
    ∃ f : ℕ → α, ∀ r, Inv r f := by
  classical
  have hbase : ∀ i, i ≤ 0 → Inv i (Classical.choose hzero) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    exact Classical.choose_spec hzero
  let first : {f : ℕ → α // ∀ i, i ≤ 0 → Inv i f} := ⟨Classical.choose hzero, hbase⟩
  let next (r : ℕ) (f : {f : ℕ → α // ∀ i, i ≤ r → Inv i f}) :
      {g : ℕ → α // ∀ i, i ≤ r + 1 → Inv i g} :=
    ⟨Classical.choose (hstep r f.val f.property),
      (Classical.choose_spec (hstep r f.val f.property)).2⟩
  let stage : (r : ℕ) → {f : ℕ → α // ∀ i, i ≤ r → Inv i f} := Nat.rec first next
  have hagree (r i : ℕ) (hi : i ≤ r) : (stage (r + 1)).val i = (stage r).val i :=
    (Classical.choose_spec (hstep r (stage r).val (stage r).property)).1 i hi
  have hsame : ∀ r s, r ≤ s → ∀ i, i ≤ r → (stage s).val i = (stage r).val i := by
    intro r s hrs
    induction s, hrs using Nat.le_induction with
    | base => intro i _; rfl
    | succ s hrs ih =>
      intro i hi
      exact (hagree s i (hi.trans hrs)).trans (ih i hi)
  refine ⟨fun i => (stage i).val i, ?_⟩
  intro r
  apply hcongr r (stage r).val _ ?_ ((stage r).property r le_rfl)
  intro i hi
  exact hsame i r hi i le_rfl

/-- Finitely many individually ranked objects have witnesses below one common
rank. This supplies the finite-bound step in the repaired power-subword proof. -/
theorem exists_uniform_rank_bound {α : Type*} {s : Set α} (hs : s.Finite)
    (P : α → ℕ → Prop) (h : ∀ x ∈ s, ∃ r, P x r) :
    ∃ R, ∀ x ∈ s, ∃ r < R, P x r := by
  classical
  let : Finite s := hs.to_subtype
  choose k hk using fun x : s => h x.val x.property
  obtain ⟨N, hN⟩ := (Set.finite_range k).bddAbove
  refine ⟨N + 1, ?_⟩
  intro x hx
  exact ⟨k ⟨x, hx⟩, Nat.lt_succ_of_le (hN (Set.mem_range_self _)), hk ⟨x, hx⟩⟩

/-- The decreasing prefixes in the canonical-triangle argument eventually stop
changing. This uses mathlib's well-founded antitone-chain theorem. -/
theorem exists_eventually_eq_of_isPrefix {α : Type*} (w : ℕ → List α)
    (hw : ∀ i j, i ≤ j → w j <+: w i) :
    ∃ r, ∀ i, r ≤ i → w i = w r := by
  have hlen : Antitone (fun i => (w i).length) := fun i j hij => (hw i j hij).length_le
  obtain ⟨r, hr⟩ := WellFoundedLT.antitone_chain_condition hlen
  exact ⟨r, fun i hi => (hw r i hi).eq_of_length (hr i hi).symm⟩

/-- The corresponding stabilization fact for decreasing suffixes. -/
theorem exists_eventually_eq_of_isSuffix {α : Type*} (w : ℕ → List α)
    (hw : ∀ i j, i ≤ j → w j <:+ w i) :
    ∃ r, ∀ i, r ≤ i → w i = w r := by
  have hlen : Antitone (fun i => (w i).length) := fun i j hij => (hw i j hij).length_le
  obtain ⟨r, hr⟩ := WellFoundedLT.antitone_chain_condition hlen
  exact ⟨r, fun i hi => (hw r i hi).eq_of_length (hr i hi).symm⟩

/-- A successorwise decreasing prefix sequence is decreasing at arbitrary ranks. -/
theorem isPrefix_of_succ_isPrefix {α : Type*} (w : ℕ → List α)
    (hw : ∀ i, w (i + 1) <+: w i) : ∀ i j, i ≤ j → w j <+: w i := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j hij ih => exact (hw j).trans ih

/-- The corresponding arbitrary-rank statement for decreasing suffixes. -/
theorem isSuffix_of_succ_isSuffix {α : Type*} (w : ℕ → List α)
    (hw : ∀ i, w (i + 1) <:+ w i) : ∀ i j, i ≤ j → w j <:+ w i := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ j hij ih => exact (hw j).trans ih

/-- The stabilization argument needs coherence only between consecutive selected
witnesses, rather than comparison with every admissible witness. -/
theorem exists_eventually_eq_of_prefix_suffix_succ {α β : Type*}
    (a b : ℕ → List α) (c : ℕ → β)
    (ha : ∀ i, a (i + 1) <+: a i)
    (hb : ∀ i, b (i + 1) <:+ b i)
    (hc : ∀ i, a (i + 1) = a i → b (i + 1) = b i → c (i + 1) = c i) :
    ∃ r, ∀ i, r ≤ i → c i = c r := by
  obtain ⟨ra, hra⟩ := exists_eventually_eq_of_isPrefix a (isPrefix_of_succ_isPrefix a ha)
  obtain ⟨rb, hrb⟩ := exists_eventually_eq_of_isSuffix b (isSuffix_of_succ_isSuffix b hb)
  let r := max ra rb
  have hstep : ∀ i, r ≤ i → c (i + 1) = c i := by
    intro i hi
    apply hc i
    · exact (hra (i + 1) ((le_max_left _ _).trans (hi.trans (Nat.le_succ i)))).trans
        (hra i ((le_max_left _ _).trans hi)).symm
    · exact (hrb (i + 1) ((le_max_right _ _).trans (hi.trans (Nat.le_succ i)))).trans
        (hrb i ((le_max_right _ _).trans hi)).symm
  refine ⟨r, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (hstep i hi).trans ih

end ART
