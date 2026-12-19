/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability.Canonical
public import LeanPool.ErdosNesetril.Certificate.LabelledDensity
public import Mathlib.Order.Prod.Lex.Basic

/-! The canonical key from Definition 3.1 and gen2.py for two arbitrary marks. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

local notation "pairIndex" => LabelledPattern.pairIndex

theorem pairIndex_comm {a : ℕ} (i j : Fin a) : pairIndex i j = pairIndex j i := by
  simp [LabelledPattern.pairIndex, min_comm, max_comm]

theorem adjacent_comm {a : ℕ} (T : LabelledPattern a) (i j : Fin a) :
    T.adjacent i j = T.adjacent j i := by
  by_cases h : i = j
  · simp [h]
  · have hij : (i != j) = true := bne_iff_ne.mpr h
    have hji : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [LabelledPattern.adjacent, hij, hji, pairIndex_comm (i := i)]

/-- Order the two endpoints of an unordered edge using their indices. -/
def orient {a : ℕ} (p : Fin a × Fin a) : Fin a × Fin a :=
  if p.1 < p.2 then p else (p.2, p.1)

private theorem orient_ne {a : ℕ} (p : Fin a × Fin a) (h : p.1 ≠ p.2) :
    (orient p).1 < (orient p).2 := by
  unfold orient
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt ‹¬_›) h.symm

/-- Relabel the active graph, orient the marks, and sort their pair indices. -/
def relabel {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (σ : Equiv.Perm (Fin (n.val + 2))) : LabelledPattern (n.val + 2) :=
  let R := Stability.relabelMarkedPattern T σ
  let p := R.firstMark
  let q := orient (σ T.secondMark.1, σ T.secondMark.2)
  if pairIndex p.1 p.2 ≤ pairIndex q.1 q.2 then {R with firstMark := p, secondMark := q}
  else {R with firstMark := q, secondMark := p}

theorem relabel_adj {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (σ : Equiv.Perm (Fin (n.val + 2))) (i j : Fin (n.val + 2)) :
    (relabel T σ).adjacent (σ i) (σ j) = T.adjacent i j := by
  unfold relabel
  dsimp only
  split <;> exact Stability.relabelMarkedPattern_adj T σ i j

theorem relabel_leaves {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (σ : Equiv.Perm (Fin (n.val + 2))) (i : Fin (n.val + 2)) :
    (relabel T σ).leaves i = T.leaves (σ.symm i) := by
  unfold relabel
  dsimp only
  split <;> rfl

private theorem relabel_marks {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (σ : Equiv.Perm (Fin (n.val + 2))) :
    (MarkRel σ T.firstMark (relabel T σ).firstMark ∧
      MarkRel σ T.secondMark (relabel T σ).secondMark) ∨
      (MarkRel σ T.firstMark (relabel T σ).secondMark ∧
        MarkRel σ T.secondMark (relabel T σ).firstMark) := by
  have pRel : MarkRel σ T.firstMark (Stability.relabelMarkedPattern T σ).firstMark := by
    unfold MarkRel Stability.relabelMarkedPattern
    dsimp only
    split <;> simp
  have qRel : MarkRel σ T.secondMark (orient (σ T.secondMark.1, σ T.secondMark.2)) := by
    unfold MarkRel orient
    split <;> simp
  unfold relabel
  dsimp only
  split
  · exact Or.inl ⟨pRel, qRel⟩
  · exact Or.inr ⟨pRel, qRel⟩

private theorem pairIndex_of_markRel {a : ℕ} {σ : Equiv.Perm (Fin a)}
    {p q : Fin a × Fin a} (h : MarkRel σ p q) (τ : Equiv.Perm (Fin a)) :
    pairIndex (τ q.1) (τ q.2) = pairIndex ((σ.trans τ) p.1) ((σ.trans τ) p.2) := by
  rcases h with h | h
  · rw [← h]
    rfl
  · rw [← h]
    exact pairIndex_comm _ _

/-- Keys compose with relabellings, including the possible exchange of marks. -/
theorem relabel_key {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (σ τ : Equiv.Perm (Fin (n.val + 2))) :
    (relabel T σ).key τ = T.key (σ.trans τ) := by
  let T' := {T with secondMark := T.firstMark}
  have h := congrArg List.head? (Stability.key_relabel T' rfl σ τ)
  have hmask := Option.some.inj (show some _ = some _ from h)
  unfold LabelledPattern.key
  have hmask' :
      (∑ i, ∑ j, if i < j ∧ (relabel T σ).adjacent i j = true then
        2 ^ pairIndex (τ i) (τ j) else 0) =
      ∑ i, ∑ j, if i < j ∧ T.adjacent i j = true then
        2 ^ pairIndex ((σ.trans τ) i) ((σ.trans τ) j) else 0 := by
    have hadj (i j : Fin (n.val + 2)) :
        (relabel T σ).adjacent i j = (Stability.relabelMarkedPattern T' σ).adjacent i j := by
      obtain ⟨i, rfl⟩ := σ.surjective i
      obtain ⟨j, rfl⟩ := σ.surjective j
      rw [relabel_adj, Stability.relabelMarkedPattern_adj]
      rfl
    simp_rw [hadj]
    exact hmask
  simp only [hmask', relabel_leaves, Equiv.trans_apply]
  have hp (f : Fin (n.val + 2) × Fin (n.val + 2)) (p : Fin (n.val + 2) × Fin (n.val + 2))
      (hp : MarkRel σ p f) :
      pairIndex (τ f.1) (τ f.2) = pairIndex (τ (σ p.1)) (τ (σ p.2)) :=
    pairIndex_of_markRel hp τ
  rcases relabel_marks T σ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [hp _ _ h₁, hp _ _ h₂]
    rfl
  · rw [hp _ _ h₁, hp _ _ h₂, min_comm, max_comm]
    rfl

/-- The ordered comparison key of a labelled pattern after a vertex permutation. -/
def permKey {a : ℕ} (T : LabelledPattern a) (σ : Equiv.Perm (Fin a)) :
    List ℕ ×ₗ List (Fin a) :=
  toLex (T.key σ, List.ofFn σ)

theorem permKey_injective {a : ℕ} (T : LabelledPattern a) :
    Function.Injective (permKey T) := by
  intro σ τ h
  have hf : List.ofFn σ = List.ofFn τ :=
    congrArg (fun x => (ofLex x).2) h
  exact Equiv.ext fun i => congrFun (List.ofFn_injective hf) i

/-- Choose a permutation minimising the key, breaking ties by its list of images. -/
def canonicalPerm {a : ℕ} (T : LabelledPattern a) : Equiv.Perm (Fin a) :=
  letI : LinearOrder (Equiv.Perm (Fin a)) := LinearOrder.lift' (permKey T) (permKey_injective T)
  Finset.univ.min' ⟨Equiv.refl _, Finset.mem_univ _⟩

theorem canonicalPerm_min {a : ℕ} (T : LabelledPattern a) (σ : Equiv.Perm (Fin a)) :
    T.key (canonicalPerm T) ≤ T.key σ := by
  let : LinearOrder (Equiv.Perm (Fin a)) := LinearOrder.lift' (permKey T) (permKey_injective T)
  have h : canonicalPerm T ≤ σ := Finset.min'_le Finset.univ σ (Finset.mem_univ _)
  exact (Prod.Lex.toLex_le_toLex'.mp (show permKey T (canonicalPerm T) ≤ permKey T σ from h)).1

/-- Canonicalize a connected labelled graph with two adjacent marked pairs. -/
def canonicalData {n : Fin 6} (T : LabelledPattern (n.val + 2)) :
    LabelledPattern (n.val + 2) := relabel T (canonicalPerm T)

theorem canonicalData_valid {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (hs : n.val + 2 + ∑ i, (T.leaves i).val ≤ 7) (hc : T.activeConnected)
    (hp : T.adjacent T.firstMark.1 T.firstMark.2 = true)
    (hq : T.adjacent T.secondMark.1 T.secondMark.2 = true) :
    (canonicalData T).valid := by
  let σ := canonicalPerm T
  let R := Stability.relabelMarkedPattern T σ
  have conn : (relabel T σ).activeConnected := by
    have hr := Stability.activeConnected_relabel T σ hc
    have hadj (i j : Fin (n.val + 2)) :
        (relabel T σ).adjacent i j = R.adjacent i j := by
      obtain ⟨i, rfl⟩ := σ.surjective i
      obtain ⟨j, rfl⟩ := σ.surjective j
      rw [relabel_adj, Stability.relabelMarkedPattern_adj]
    simpa only [LabelledPattern.activeConnected, hadj] using hr
  have hpNe : σ T.firstMark.1 ≠ σ T.firstMark.2 := by
    intro h
    simp [σ.injective h, LabelledPattern.adjacent] at hp
  have hqNe : σ T.secondMark.1 ≠ σ T.secondMark.2 := by
    intro h
    simp [σ.injective h, LabelledPattern.adjacent] at hq
  have sortedP : R.firstMark.1 < R.firstMark.2 :=
    orient_ne (σ T.firstMark.1, σ T.firstMark.2) hpNe
  have sortedQ := orient_ne (σ T.secondMark.1, σ T.secondMark.2) hqNe
  have edge (p q : Fin (n.val + 2) × Fin (n.val + 2))
      (hr : MarkRel σ p q) (he : T.adjacent p.1 p.2 = true) :
      (relabel T σ).adjacent q.1 q.2 = true := by
    rcases hr with hr | hr
    · rw [← hr, relabel_adj]
      exact he
    · rw [← hr, relabel_adj, adjacent_comm]
      exact he
  have edges : (relabel T σ).adjacent (relabel T σ).firstMark.1
          (relabel T σ).firstMark.2 = true ∧
        (relabel T σ).adjacent (relabel T σ).secondMark.1
          (relabel T σ).secondMark.2 = true := by
    rcases relabel_marks T σ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨edge _ _ h₁ hp, edge _ _ h₂ hq⟩
    · exact ⟨edge _ _ h₂ hq, edge _ _ h₁ hp⟩
  change (relabel T σ).valid
  refine ⟨?_, conn, ?_, edges.1, ?_, edges.2, ?_, ?_⟩
  · simp only [relabel_leaves]
    rw [σ.symm.sum_comp (fun i => (T.leaves i).val)]
    exact hs
  · unfold relabel
    dsimp only
    split
    · exact sortedP
    · exact sortedQ
  · unfold relabel
    dsimp only
    split
    · exact sortedQ
    · exact sortedP
  · unfold relabel
    dsimp only
    split
    · assumption
    · exact le_of_not_ge ‹¬_›
  · intro τ
    rw [relabel_key, relabel_key, Equiv.trans_refl]
    exact canonicalPerm_min T _

/-- The verified canonical representative of admissible reduced data. -/
def canonicalPattern {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (hs : n.val + 2 + ∑ i, (T.leaves i).val ≤ 7) (hc : T.activeConnected)
    (hp : T.adjacent T.firstMark.1 T.firstMark.2 = true)
    (hq : T.adjacent T.secondMark.1 T.secondMark.2 = true) : Pattern :=
  ⟨⟨n, canonicalData T⟩, canonicalData_valid T hs hc hp hq⟩

theorem density_canonical {n : Fin 6} {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (T : LabelledPattern (n.val + 2))
    (hs : n.val + 2 + ∑ i, (T.leaves i).val ≤ 7) (hc : T.activeConnected)
    (hp : T.adjacent T.firstMark.1 T.firstMark.2 = true)
    (hq : T.adjacent T.secondMark.1 T.secondMark.2 = true) :
    tK (canonicalPattern T hs hc hp hq) H w D =
      density H w D T.adjacent T.firstMark T.secondMark (fun i => (T.leaves i).val) := by
  rw [← density_eq_tK]
  symm
  exact density_relabel_or_swap H w D (canonicalPerm T) _ _ _ _ _ _ _ _
    (fun i j => (relabel_adj T _ i j).symm)
    (fun i => by
      change (T.leaves i).val = ((relabel T (canonicalPerm T)).leaves ((canonicalPerm T) i)).val
      rw [relabel_leaves, (canonicalPerm T).symm_apply_apply])
    (relabel_marks T _)

end EN.Certificate
