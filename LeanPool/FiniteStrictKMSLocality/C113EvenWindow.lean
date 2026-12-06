/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! The even-sector two-sided row argument of C113 Appendix A.3. -/

@[expose] public section

namespace C113

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private def splitRows (k j : ℕ) : Fin (2 * k) ↪ Fin (4 * k) where
  toFun i := ⟨if i.val < 2 * j then i.val else 2 * k + i.val, by split <;> omega⟩
  inj' := by
    intro a b hab
    apply Fin.ext
    have h : (if a.val < 2 * j then a.val else 2 * k + a.val) =
        (if b.val < 2 * j then b.val else 2 * k + b.val) := congrArg Fin.val hab
    split at h <;> split at h <;> omega

private theorem splitRows_prefix_or_tail (k j : ℕ) (i : Fin (2 * k)) :
    (splitRows k j i).val < 2 * j ∨ 2 * (k + j) ≤ (splitRows k j i).val := by
  change (if i.val < 2 * j then i.val else 2 * k + i.val) < 2 * j ∨
    2 * (k + j) ≤ (if i.val < 2 * j then i.val else 2 * k + i.val)
  split <;> omega

private theorem splitRows_final (k : ℕ) (i : Fin (2 * k)) :
    (splitRows k k i).val < 2 * k := by
  change (if i.val < 2 * k then i.val else 2 * k + i.val) < 2 * k
  simp [i.isLt]

private theorem alternating_zero_of_contraction_zero {p : ℕ}
    (α : AlternatingMap F V F (Fin (p + 1))) (v : Fin (p + 1) → V)
    (i : Fin (p + 1)) (hi : α.curryLeft (v i) = 0) :
    α v = 0 := by
  let swapped := v ∘ Equiv.swap 0 i
  have hzero : swapped 0 = v i := by simp [swapped]
  have hcons : Matrix.vecCons (v i) (Matrix.vecTail swapped) = swapped := by
    rw [← hzero]
    exact Matrix.cons_head_tail swapped
  have heval := DFunLike.congr_fun hi (Matrix.vecTail swapped)
  have hswap : α swapped = 0 := by
    simpa only [AlternatingMap.curryLeft_apply_apply, zero_apply, hcons] using heval
  by_cases h : i = 0
  · simpa [swapped, h] using hswap
  · rw [show α swapped = -α v from α.map_swap v (Ne.symm h)] at hswap
    exact neg_eq_zero.mp hswap

private theorem contraction_zero_on_tail {p m : ℕ}
    (α : AlternatingMap F V F (Fin (p + 1))) (v : V)
    (w : Fin m → V) (lo : ℕ)
    (h : ∀ r : Fin p → Fin m, StrictMono r → (∀ i, lo ≤ (r i).val) →
      α.curryLeft v (w ∘ r) = 0)
    (r : Fin p → Fin m) (hr : ∀ i, lo ≤ (r i).val) :
    α.curryLeft v (w ∘ r) = 0 := by
  by_cases hi : Function.Injective r
  · let σ := Tuple.sort r
    have hmono : StrictMono (r ∘ σ) :=
      (Tuple.monotone_sort r).strictMono_of_injective (hi.comp σ.injective)
    have hsorted := h (r ∘ σ) hmono (fun i ↦ hr (σ i))
    rw [(α.curryLeft v).map_congr_perm (w ∘ r) σ]
    rw [Function.comp_assoc, hsorted, smul_zero]
  · apply (α.curryLeft v).map_eq_zero_of_not_injective
    exact fun hj ↦ hi (fun _ _ he ↦ hj (congrArg w he))

/-- The ordered forbidden tuples in (A.5) detect every even-sector input.
The coefficient space has dimension `2 * k` and any `2 * k` distinct rows
of the `2 * k`-site window are independent. Indices here are zero based. -/
theorem even_window_eq_zero [FiniteDimensional F V] {k p : ℕ}
    (w : Fin (4 * k) → V) (hdim : finrank F V = 2 * k)
    (hrows : ∀ r : Fin (2 * k) ↪ Fin (4 * k), LinearIndependent F (w ∘ r))
    (α : AlternatingMap F V F (Fin (p + 1)))
    (hTail : ∀ (j : Fin k) (s : Fin (4 * k)), 2 * j.val ≤ s.val → s.val < 2 * j.val + 2 →
      ∀ r : Fin p → Fin (4 * k), StrictMono r → (∀ i, 2 * (k + j.val) ≤ (r i).val) →
      α.curryLeft (w s) (w ∘ r) = 0) :
    α = 0 := by
  let b (j : ℕ) : Basis (Fin (2 * k)) F V :=
    Basis.mk (hrows (splitRows k j)) ((hrows (splitRows k j)).span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, hdim])).ge
  have hb (j : ℕ) (i : Fin (2 * k)) : b j i = w (splitRows k j i) := Basis.mk_apply _ _ _
  have hkill (j : ℕ) (hj : j ≤ k) (s : Fin (4 * k)) (hs : s.val < 2 * j) :
      α.curryLeft (w s) = 0 := by
    induction j generalizing s with
    | zero => omega
    | succ j ih =>
      by_cases hprev : s.val < 2 * j
      · exact ih (by omega) s hprev
      · let hv := α.curryLeft (w s)
        apply AlternatingMap.coe_multilinearMap_injective
        simp only [AlternatingMap.toMultilinearMap_zero]
        apply Basis.ext_multilinear (fun _ ↦ b j)
        intro a
        simp only [hb, zero_apply, AlternatingMap.coe_multilinearMap]
        let r (i : Fin p) := splitRows k j (a i)
        change hv (w ∘ r) = 0
        by_cases ho : ∃ i, (r i).val < 2 * j
        · obtain ⟨i, hi⟩ := ho
          have hold := ih (by omega) (r i) hi
          rw [AlternatingMap.curryLeft_apply_apply]
          apply alternating_zero_of_contraction_zero α _ i.succ
          simpa only [Matrix.cons_val_succ, Function.comp_apply] using hold
        · have hsLo : 2 * j ≤ s.val := by omega
          have hsHi : s.val < 2 * j + 2 := by omega
          refine contraction_zero_on_tail α (w s) w (2 * (k + j))
            (hTail ⟨j, by omega⟩ s hsLo hsHi) r (fun i ↦ ?_)
          exact (splitRows_prefix_or_tail k j (a i)).resolve_left (fun hi ↦ ho ⟨i, hi⟩)
  have hc : α.curryLeft = 0 := by
    apply (b k).ext
    intro i
    rw [hb, LinearMap.zero_apply]
    exact hkill k le_rfl _ (splitRows_final k i)
  ext v
  have hz := DFunLike.congr_fun (LinearMap.congr_fun hc (Matrix.vecHead v)) (Matrix.vecTail v)
  simpa only [AlternatingMap.curryLeft_apply_apply, LinearMap.zero_apply,
    zero_apply, Matrix.cons_head_tail] using hz

end C113

end
