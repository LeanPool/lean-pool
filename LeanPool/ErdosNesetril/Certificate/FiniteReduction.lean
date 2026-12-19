/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ObjectiveRecipes
public import LeanPool.ErdosNesetril.Certificate.FlagDecode
public import Mathlib.Data.List.NodupEquivFin

/-! The finite implementation of the reduced density, with the same
canonical keys as the degree and objective tables. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- Enumerate a finite domain for transporting labelled density data. -/
def numbering (A : Type*) [Fintype A] [LinearOrder A] : A ≃ Fin (Fintype.card A) :=
  let S : Finset A := Finset.univ
  ((S.sort_nodup (· ≤ ·)).getEquivOfForallMemList _
    (fun _ => by simp [S])).symm.trans (finCongr (S.length_sort (· ≤ ·)))

/-- Build a proof-carrying reduced label from adjacency, a pair of marks,
and attachment counts indexed by an arbitrary finite active domain. -/
def finiteLabel {A : Type*} [Fintype A]
    (enumerate : A ≃ Fin (Fintype.card A)) (adj : A → A → Bool) (p q : A × A) (leaves : A → ℕ)
    (_symm : ∀ i j, adj i j = adj j i) (_loopless : ∀ i, adj i i = false) :
    Option (Σ n : Fin 6, CertifiedLabel n) := do
  if fits : 2 ≤ Fintype.card A ∧ Fintype.card A ≤ 7 then
    let n : Fin 6 := ⟨Fintype.card A - 2, by omega⟩
    have hn : Fintype.card A = n.val + 2 := by
      dsimp [n]
      omega
    let e := enumerate.trans (finCongr hn)
    let a (i j : Fin (n.val + 2)) := adj (e.symm i) (e.symm j)
    let ps := Prod.map e e p
    let qs := Prod.map e e q
    let l (i : Fin (n.val + 2)) := leaves (e.symm i)
    let mask := encodeMaskFast n a
    if h : (n.val + 2 + ∑ i, l i ≤ 7) ∧ (graphFromMask (n.val + 2) mask.val).Connected ∧
        maskAdj mask ps.1 ps.2 = true ∧ maskAdj mask qs.1 qs.2 = true then
      return ⟨n, labelWithLeaves mask ps qs l h.1 ((maskGraph_connected mask).mp h.2.1) h.2.2.1
        h.2.2.2⟩
    else none
  else none

theorem finiteLabel_density {A V : Type*} [Fintype A] [DecidableEq A]
    [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → ℝ) (D : ℕ) (enumerate : A ≃ Fin (Fintype.card A)) (adj : A → A → Bool) (p q :
      A × A) (leaves : A → ℕ)
    (symm : ∀ i j, adj i j = adj j i) (loopless : ∀ i, adj i i = false)
    (label : Σ n : Fin 6, CertifiedLabel n)
    (h : finiteLabel (A := A) enumerate adj p q leaves symm loopless = some label) :
    tK label.2.pattern H w D = density H w D adj p q leaves := by
  unfold finiteLabel at h
  split at h
  next fits =>
    dsimp only at h
    split at h
    next hb =>
      have he := Option.some.inj h
      rw [← he]
      rw [labelWithLeaves_density]
      symm
      let n : Fin 6 := ⟨Fintype.card A - 2, by omega⟩
      have hn : Fintype.card A = n.val + 2 := by
        dsimp [n]
        omega
      let e := enumerate.trans (finCongr hn)
      apply density_relabel H w D e
      · intro i j
        let a (u v : Fin (n.val + 2)) := adj (e.symm u) (e.symm v)
        have ha := Stability.encodeMask_correct a (fun u v => symm (e.symm u) (e.symm v))
          (fun u => loopless (e.symm u)) (e i) (e j)
        change adj i j = maskAdj (encodeMaskFast n a) (e i) (e j)
        rw [encodeMaskFast_eq, show maskAdj (Stability.encodeMask a) (e i) (e j) = a (e i) (e j)
          from ha]
        simp [a]
      · intro i
        change leaves i = leaves (e.symm (e i))
        rw [e.symm_apply_apply]
      · exact Or.inl rfl
      · exact Or.inl rfl
    next _ => contradiction
  next _ => contradiction

end EN.Certificate
