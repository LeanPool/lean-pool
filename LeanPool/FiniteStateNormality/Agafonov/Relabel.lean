/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.AgafonovTheorem
public import Mathlib.Data.Fintype.EquivFin

/-!
# Relabel
-/

@[expose] public section

namespace Agafonov.Selector
variable {α : Type u} {Q : Type v} {R : Type w}

/-- Rename states without changing any pre-read selection decision. -/
def relabel (M : Selector α Q) (e : Q ≃ R) : Selector α R where
  step r a := e (M.step (e.symm r) a)
  keep r := M.keep (e.symm r)
  start := e M.start

theorem select_relabel (M : Selector α Q) (e : Q ≃ R) (q : Q) (u : List α) :
    (M.relabel e).select (e q) u = M.select q u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    cases h : M.keep q
    · simp only [select, relabel, Equiv.symm_apply_apply, h, Bool.false_eq_true, ↓reduceIte]
      exact ih (M.step q a)
    · simp only [select, relabel, Equiv.symm_apply_apply, h, ↓reduceIte]
      exact congrArg (List.cons a) (ih (M.step q a))

theorem produces_relabel_iff (M : Selector α Q) (e : Q ≃ R) (x y : ℕ → α) :
    (M.relabel e).Produces x y ↔ M.Produces x y := by
  change (∀ n, (M.relabel e).select (e M.start) (prefixList x n) =
    prefixList y ((M.relabel e).select (e M.start) (prefixList x n)).length) ↔ _
  simp only [select_relabel]
  rfl

theorem infiniteOutput_relabel_iff (M : Selector α Q) (e : Q ≃ R) (x : ℕ → α) :
    (M.relabel e).InfiniteOutput x ↔ M.InfiniteOutput x := by
  change (∀ k, ∃ n, k ≤ ((M.relabel e).select (e M.start) (prefixList x n)).length) ↔ _
  simp only [select_relabel]
  rfl

theorem properOutput_relabel_iff (M : Selector α Q) (e : Q ≃ R) (x : ℕ → α) :
    ProperOutput (M.relabel e) x ↔ ProperOutput M x := by
  change (∃ c : ℕ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    n ≤ c * ((M.relabel e).select (e M.start) (prefixList x n)).length) ↔ _
  simp only [select_relabel]
  rfl

/-- The canonical Fin-state theorem covers every finitely enumerated state type. -/
theorem normal_output_of_finite {b : ℕ} (hb : 2 ≤ b) [Finite Q]
    (M : Selector (Fin b) Q) {x y : ℕ → Fin b}
    (hx : IsNormal x) (hI : M.InfiniteOutput x) (hy : M.Produces x y) : IsNormal y := by
  classical
  let := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  exact agafonov b hb (Fintype.card Q) (M.relabel e) x y hx
    ((M.infiniteOutput_relabel_iff e x).mpr hI) ((M.produces_relabel_iff e x y).mpr hy)

theorem normal_infinite_proper_of_finite {b : ℕ} [Finite Q]
    (M : Selector (Fin b) Q) {x : ℕ → Fin b}
    (hx : IsNormal x) (hI : M.InfiniteOutput x) : ProperOutput M x := by
  classical
  let := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  exact (M.properOutput_relabel_iff e x).mp
    ((M.relabel e).normal_infinite_proper hx ((M.infiniteOutput_relabel_iff e x).mpr hI))

theorem InfiniteOutput.length_tendsto_atTop {M : Selector α Q} {x : ℕ → α}
    (h : M.InfiniteOutput x) :
    Filter.Tendsto (fun n => (M.select M.start (prefixList x n)).length)
      Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro k
  obtain ⟨N, hN⟩ := h k
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn =>
    le_trans hN (M.select_prefix_length_mono M.start x hn)⟩

end Agafonov.Selector
