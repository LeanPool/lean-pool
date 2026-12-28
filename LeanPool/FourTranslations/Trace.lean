/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Span

/-! # Endpoint sums in a single unoriented direction

The results in this file require no assumptions about the pieces.
The linear test uses the identity map. Quadratic tests use products
of arbitrary rational - linear forms annihilating the motion differences.
-/
@[expose] public section

namespace FourTranslations
open Finset Module
noncomputable section

variable {m n i j : ℕ} {r s d : ℂ} {E : Type} [AddCommGroup E]

/-- The weighted endpoint differences along edges parallel to `d`. -/
def trace (n : ℕ) (o r d : ℂ) (f : ℂ → E) : E :=
  ∑ i ∈ range n, if cross d (side n r i) = 0 then
    f (o + radial n r i) - f (o + radial n r (i + 1)) else 0

/-- The directional boundary trace with the identity as its weight. -/
def LinearTest (n : ℕ) (r d : ℂ) := trace n 0 r d id

/-- A rational linear form on the complex plane. -/
abbrev Form := ℂ →ₗ[ℚ] ℚ
/-- The linear form vanishes on the specified rational subspace. -/
def Kills (V : Space) (F : Form) := ∀ z ∈ V, F z = 0

/-- The pointwise product of two rational linear forms. -/
def test (F G : Form) (x : ℂ) := F x * G x

/-- The directional boundary trace weighted by a product of linear forms. -/
def moment (n : ℕ) (r d : ℂ) (F G : Form) := trace n 0 r d (test F G)

theorem linear_center (o : ℂ) : trace n o r d id = LinearTest n r d := by
  classical
  simp [LinearTest, trace]

theorem antipodes {h : ℕ} (hh : 0 < h) (o r d : ℂ) (f : ℂ → E) :
    trace (h + h) o r d f =
    ∑ i ∈ range h, if cross d (side (h + h) r i) = 0 then
        (f (o + radial (h + h) r i) + f (o - radial (h + h) r i)) -
        (f (o + radial (h + h) r (i + 1)) + f (o - radial (h + h) r (i + 1))) else 0 := by
  classical
  rw [trace, sum_range_add,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [side_half hh, cross_neg, neg_eq_zero, radial_half hh, add_assoc h i 1,
    sub_eq_add_neg]
  split <;> abel

theorem linear_even (hn : 3 ≤ n) (ev : Even n) : LinearTest n r d = 0 := by
  classical
  obtain ⟨h, rfl⟩ := ev
  rw [LinearTest, antipodes (by omega : 0 < h)]
  simp

theorem linear_odd (hn : 3 ≤ n) (hr : r ≠ 0) (odd : ¬Even n) (hi : i < n) :
    LinearTest n r (side n r i) = -side n r i := by
  classical
  rw [LinearTest, trace, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [side]
  intro j hj ne
  rw [ite_eq_right]
  intro p
  rcases parallel_index hn hr hi (mem_range.mp hj) p with e | e | e
  · exact ne e.symm
  · exact odd ⟨i - j, by omega⟩
  exact odd ⟨j - i, by omega⟩

theorem trace_empty {o : ℂ} {f : ℂ → E}
    (h : ∀ j < n, cross d (side n r j) ≠ 0) : trace n o r d f = 0 :=
  sum_eq_zero (fun i hi => ite_eq_right (h i (mem_range.mp hi)))

theorem common_parallel {a b c : ℂ} (hc : c ≠ 0)
    (h : cross a c = 0) (g : cross b c = 0) : cross a b = 0 := by
  classical
  rw [cross_comm, neg_eq_zero] at g
  obtain ⟨t, rfl⟩ := scaled_of_cross_zero hc g
  rw [← Complex.real_smul, cross_smul, h, mul_zero]

/-- If the first k directions are distinct, fewer than k lines miss one. -/
theorem missing {k l : ℕ} (hn : 3 ≤ n) (hr : r ≠ 0) (hm : 3 ≤ m) (hs : s ≠ 0)
    (hk : k ≤ n) (unique : ¬Even n ∨ 2 * k ≤ n) (lt : l < k) :
    ∃ i < k, ∀ j < l, cross (side n r i) (side m s j) ≠ 0 := by
  classical
  by_contra! h
  have ex (i : Fin k) : ∃ j : Fin l, cross (side n r i) (side m s j) = 0 := by
    obtain ⟨j, hj, e⟩ := h i i.isLt
    exact ⟨⟨j, hj⟩, e⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j e
    have a := hf i
    rw [e] at a
    have g := common_parallel (side_ne hm hs _) a (hf j)
    apply Fin.ext
    rcases parallel_index hn hr (i.isLt.trans_le hk) (j.isLt.trans_le hk) g with u | u | u
    · exact u
    · exfalso
      exact unique.elim (fun d => d ⟨i.val - j.val, by omega⟩) (by omega)
    exfalso
    exact unique.elim (fun d => d ⟨j.val - i.val, by omega⟩) (by omega)
  exact (not_le_of_gt lt) (by simpa using Fintype.card_le_of_injective f inj)

/-- Linear endpoint tests already force both side counts to be even. -/
theorem parity (hm : 3 ≤ m) (lt : m < n) (hr : r ≠ 0) (hs : s ≠ 0)
    (same : ∀ d, LinearTest m r d = LinearTest n s d) : Even m ∧ Even n := by
  classical
  have hn : 3 ≤ n := by omega
  have ev : Even n := by
    by_contra h
    obtain ⟨i, hi, miss⟩ := missing hn hs hm hr le_rfl (.inl h) lt
    have e := same (side n s i)
    rw [linear_odd hn hs h hi, LinearTest, trace_empty miss] at e
    exact side_ne hn hs i (neg_eq_zero.mp e.symm)
  refine ⟨?_, ev⟩
  by_contra h
  have e := same (side m r 0)
  rw [linear_odd hm hr h (by omega : 0 < m), linear_even hn ev] at e
  exact side_ne hm hr 0 (neg_eq_zero.mp e)

theorem quadratic_even {h : ℕ} (hh : 0 < h) (o r d : ℂ) (F G : Form) :
    trace (h + h) o r d (test F G) =
    ∑ i ∈ range h, if cross d (side (h + h) r i) = 0 then
        2 * (test F G (radial (h + h) r i) - test F G (radial (h + h) r (i + 1))) else 0 := by
  classical
  rw [antipodes hh]
  refine sum_congr rfl fun i _ => ?_
  split
  · simp only [test, map_add, map_sub]; ring
  rfl

theorem quadratic_center (hn : 3 ≤ n) (ev : Even n) (o r d : ℂ) (F G : Form) :
    trace n o r d (test F G) = moment n r d F G := by
  classical
  obtain ⟨h, rfl⟩ := ev
  rw [moment, quadratic_even (by omega : 0 < h), quadratic_even (by omega : 0 < h)]

theorem moment_at (hn : 3 ≤ n) (ev : Even n) (hr : r ≠ 0) (hi : i < n / 2) (F G : Form) :
    moment n r (side n r i) F G =
    2 * (test F G (radial n r i) - test F G (radial n r (i + 1))) := by
  classical
  obtain ⟨h, rfl⟩ := ev
  have hi' : i < h := by omega
  rw [moment, quadratic_even (by omega : 0 < h), sum_eq_single_of_mem i (mem_range.mpr hi')]
  · simp
  intro j hj ne
  have hj' := mem_range.mp hj
  rw [ite_eq_right]
  intro p
  rcases parallel_index hn hr (by omega : i < h + h) (by omega : j < h + h) p with u | u | u <;>
    omega

/-- If a quadratic test disappears in every direction, it is constant
on all the radii, including the opposite half of the polygon. -/
theorem constant_of_zero (hn : 3 ≤ n) (ev : Even n) (hr : r ≠ 0) {F G : Form}
    (h : ∀ d, moment n r d F G = 0) (i : ℕ) (hi : i < n) :
    test F G (radial n r i) = test F G r := by
  classical
  have mid (j : ℕ) (hj : j ≤ n / 2) : test F G (radial n r j) = test F G r := by
    induction j with
    | zero => rw [radial_zero]
    | succ j ih =>
      have e := h (side n r j)
      rw [moment_at hn ev hr (by omega : j < n / 2)] at e
      linarith only [e, ih (by omega)]
  obtain ⟨k, rfl⟩ := ev
  by_cases lo : i ≤ k
  · exact mid i (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ i)
  rw [radial_half (by omega : 0 < k)]
  simpa [test] using mid j (by omega)

end
end FourTranslations
