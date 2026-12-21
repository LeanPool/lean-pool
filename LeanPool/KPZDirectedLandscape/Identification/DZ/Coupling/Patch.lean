/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The patched function `F` of Dauvergne–Zhang Lemma 3.12

Dauvergne–Zhang (arXiv:2412.13032, Lemma 3.12) glue the profiles `H_i` along the intervals of the
sets `A_i` into one function `F` with `F - H_i` constant on each interval of `A_i`. Here `F` is
built on a grid of cells `[a + m g, a + (m+1) g]`, `m < n`: on a cell selected by some index, `F`
has the increments of the first selected `H_i`; on the other cells and off the window `F` is
constant. So `F` is continuous and finite everywhere (DZ's `-∞` off the `A_i` is not needed):

* `patch_sub_eq`: `F x - F y = H_i x - H_i y` if every cell between `x` and `y` is selected by
  `i` and all profiles selecting it have the same increments there;
* `abs_patch_sub_le`: a chained modulus of continuity;
* `measurable_patch`: measurability in the selection and the profiles.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ.Coupling

/-- The clipping of `x` to the cell `[a + m g, a + (m + 1) g]`. -/
@[expose] noncomputable def cellClip (a g : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  max (a + m * g) (min x (a + (m + 1) * g))

theorem continuous_cellClip (a g : ℝ) (m : ℕ) : Continuous (cellClip a g m) := by
  unfold cellClip; fun_prop

theorem cellClip_mem {a g : ℝ} (hg : 0 ≤ g) (m : ℕ) (x : ℝ) :
    cellClip a g m x ∈ Icc (a + m * g) (a + (m + 1) * g) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- Cells whose clippings separate `z ≤ x` meet `(z, x)`. -/
theorem cellClip_ne {a g : ℝ} {m : ℕ} {x z : ℝ} (hzx : z ≤ x)
    (h : cellClip a g m x ≠ cellClip a g m z) : a + m * g < x ∧ z < a + (m + 1) * g := by
  unfold cellClip at h
  constructor
  · by_contra hc
    rw [not_lt] at hc
    exact h (by rw [max_eq_left ((min_le_left _ _).trans hc),
      max_eq_left ((min_le_left _ _).trans (hzx.trans hc))])
  · by_contra hc
    rw [not_lt] at hc
    exact h (by rw [min_eq_right (hc.trans hzx), min_eq_right hc])

/-- The first index selecting the cell `m`. -/
@[expose] def FirstSel {k : ℕ} (c : Fin k → ℕ → Prop) (i : Fin k) (m : ℕ) : Prop :=
  c i m ∧ ∀ j < i, ¬c j m

theorem FirstSel.unique {k : ℕ} {c : Fin k → ℕ → Prop} {i j : Fin k} {m : ℕ}
    (hi : FirstSel c i m) (hj : FirstSel c j m) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.1 (hj.2 i h)
  · exact h
  · exact absurd hj.1 (hi.2 j h)

theorem exists_firstSel {k : ℕ} {c : Fin k → ℕ → Prop} {i : Fin k} {m : ℕ} (h : c i m) :
    ∃ j, FirstSel c j m := by
  classical
  have hne : (Finset.univ.filter fun j => c j m).Nonempty := ⟨i, by simp [h]⟩
  refine ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun j hj hcj => ?_⟩
  exact absurd (Finset.min'_le _ j (by simp [hcj])) (not_le.mpr hj)

open Classical in
/-- The increment of the patched function over the part of cell `m` left of `x`. -/
@[expose] noncomputable def patchTerm {k : ℕ} (a g : ℝ) (c : Fin k → ℕ → Prop)
    (H : Fin k → C(ℝ, ℝ)) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i, if FirstSel c i m then H i (cellClip a g m x) - H i (a + m * g) else 0

open Classical in
theorem patchTerm_of_firstSel {k : ℕ} {a g : ℝ} {c : Fin k → ℕ → Prop} {H : Fin k → C(ℝ, ℝ)}
    {m : ℕ} {j : Fin k} (hj : FirstSel c j m) (x : ℝ) :
    patchTerm a g c H m x = H j (cellClip a g m x) - H j (a + m * g) := by
  classical
  unfold patchTerm
  rw [Finset.sum_eq_single j (fun i _ hij => ite_eq_right fun hi => hij (hi.unique hj))
    (fun h => absurd (Finset.mem_univ j) h), ite_eq_left hj]

open Classical in
theorem patchTerm_of_not {k : ℕ} {a g : ℝ} {c : Fin k → ℕ → Prop} {H : Fin k → C(ℝ, ℝ)}
    {m : ℕ} (hm : ∀ j, ¬FirstSel c j m) (x : ℝ) : patchTerm a g c H m x = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right (hm i)

open Classical in
theorem continuous_patchTerm {k : ℕ} (a g : ℝ) (c : Fin k → ℕ → Prop) (H : Fin k → C(ℝ, ℝ))
    (m : ℕ) : Continuous (patchTerm a g c H m) := by
  classical
  unfold patchTerm
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases h : FirstSel c i m
  · simp only [h, ite_true]
    exact ((H i).continuous.comp (continuous_cellClip a g m)).sub continuous_const
  · simp only [h, ite_false]
    exact continuous_const

open Classical in
/-- **The patched function** (DZ Lemma 3.12) on the grid `a + m g`, `m < n`. -/
@[expose] noncomputable def patch {k : ℕ} (a g : ℝ) (n : ℕ) (c : Fin k → ℕ → Prop)
    (H : Fin k → C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => ∑ m ∈ Finset.range n, patchTerm a g c H m x,
    continuous_finsetSum _ fun m _ => continuous_patchTerm a g c H m⟩

open Classical in
theorem patch_apply {k : ℕ} (a g : ℝ) (n : ℕ) (c : Fin k → ℕ → Prop) (H : Fin k → C(ℝ, ℝ))
    (x : ℝ) : patch a g n c H x = ∑ m ∈ Finset.range n, patchTerm a g c H m x := rfl

open Classical in
/-- Telescoping over the cells. -/
theorem sum_cellClip_sub (φ : ℝ → ℝ) {a g : ℝ} (hg : 0 ≤ g) (n : ℕ) (x : ℝ) :
    ∑ m ∈ Finset.range n, (φ (cellClip a g m x) - φ (a + m * g)) =
      φ (max a (min x (a + n * g))) - φ a := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
    rw [max_eq_left (min_le_right _ _), sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hn : (0 : ℝ) ≤ n * g := by positivity
    unfold cellClip
    push_cast
    rcases le_total x (a + n * g) with h | h
    · rw [min_eq_left h, min_eq_left (h.trans (by linarith)), max_eq_left h]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith : a ≤ a + n * g),
        max_eq_right (le_min h (by linarith)),
        max_eq_right (le_min (by linarith) (by linarith) : a ≤ min x (a + (n + 1) * g))]
      ring

open Classical in
/-- **Local agreement.** -/
theorem patch_sub_eq {k : ℕ} {a g : ℝ} (hg : 0 ≤ g) {n : ℕ} {c : Fin k → ℕ → Prop}
    {H : Fin k → C(ℝ, ℝ)} {i : Fin k} {x y : ℝ} (hx : x ∈ Icc a (a + n * g))
    (hy : y ∈ Icc a (a + n * g))
    (hsel : ∀ m < n, cellClip a g m x ≠ cellClip a g m y → c i m ∧ ∀ j, c j m →
      ∀ u ∈ Icc (a + m * g) (a + (m + 1) * g), ∀ v ∈ Icc (a + m * g) (a + (m + 1) * g),
        H j u - H j v = H i u - H i v) :
    patch a g n c H x - patch a g n c H y = H i x - H i y := by
  have hterm : ∀ m ∈ Finset.range n, patchTerm a g c H m x - patchTerm a g c H m y =
      (H i (cellClip a g m x) - H i (a + m * g)) - (H i (cellClip a g m y) - H i (a + m * g)) := by
    intro m hm
    by_cases hne : cellClip a g m x = cellClip a g m y
    · by_cases hs : ∃ j, FirstSel c j m
      · obtain ⟨j, hj⟩ := hs
        rw [patchTerm_of_firstSel hj, patchTerm_of_firstSel hj, hne]; ring
      · rw [patchTerm_of_not (not_exists.mp hs), patchTerm_of_not (not_exists.mp hs), hne]; ring
    · obtain ⟨hci, hall⟩ := hsel m (Finset.mem_range.mp hm) hne
      obtain ⟨j, hj⟩ := exists_firstSel hci
      rw [patchTerm_of_firstSel hj, patchTerm_of_firstSel hj]
      have := hall j hj.1 _ (cellClip_mem hg m x) _ (cellClip_mem hg m y)
      linarith
  rw [patch_apply, patch_apply, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm,
    Finset.sum_sub_distrib, sum_cellClip_sub (H i) hg, sum_cellClip_sub (H i) hg,
    min_eq_left hx.2, min_eq_left hy.2, max_eq_right hx.1, max_eq_right hy.1]
  ring

open Classical in
/-- The number of cells meeting an interval. -/
private theorem card_cells_le {a g x z : ℝ} (hg : 0 < g) (hzx : z ≤ x) {T : Finset ℕ}
    (hT : ∀ m ∈ T, a + m * g < x ∧ z < a + (m + 1) * g) : (T.card : ℝ) ≤ (x - z) / g + 2 := by
  have h0 : 0 ≤ (x - z) / g := div_nonneg (by linarith) hg.le
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]; linarith
  set p := T.min' hne
  set q := T.max' hne
  have hpq : p ≤ q := T.min'_le_max' hne
  have hsub : T ⊆ Finset.Icc p q := fun m hm =>
    Finset.mem_Icc.mpr ⟨T.min'_le m hm, T.le_max' m hm⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc' : (T.card : ℝ) ≤ q + 1 - p := by
    have h1 : T.card + p ≤ q + 1 := by omega
    have h2 : (T.card : ℝ) + p ≤ q + 1 := by exact_mod_cast h1
    linarith
  have h1 := (hT q (T.max'_mem hne)).1
  have h2 := (hT p (T.min'_mem hne)).2
  have h3 : (q : ℝ) - p - 1 ≤ (x - z) / g := by
    rw [le_div_iff₀ hg]; nlinarith
  linarith

open Classical in
/-- **Chained modulus of continuity.** -/
theorem abs_patch_sub_le {k : ℕ} {a g : ℝ} (hg : 0 < g) {n : ℕ} (c : Fin k → ℕ → Prop)
    {H : Fin k → C(ℝ, ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hH : ∀ i, ∀ m < n, ∀ u ∈ Icc (a + m * g) (a + (m + 1) * g),
      ∀ v ∈ Icc (a + m * g) (a + (m + 1) * g), |H i u - H i v| ≤ B) (x z : ℝ) :
    |patch a g n c H x - patch a g n c H z| ≤ (|x - z| / g + 2) * B := by
  classical
  wlog hzx : z ≤ x generalizing x z
  · rw [abs_sub_comm, abs_sub_comm x z]
    exact this z x (le_of_not_ge hzx)
  rw [patch_apply, patch_apply, ← Finset.sum_sub_distrib, abs_of_nonneg (sub_nonneg.mpr hzx)]
  set T := (Finset.range n).filter fun m => cellClip a g m x ≠ cellClip a g m z
  have hterm : ∀ m ∈ Finset.range n, |patchTerm a g c H m x - patchTerm a g c H m z| ≤
      if cellClip a g m x ≠ cellClip a g m z then B else 0 := by
    intro m hm
    by_cases hs : ∃ j, FirstSel c j m
    · obtain ⟨j, hj⟩ := hs
      rw [patchTerm_of_firstSel hj, patchTerm_of_firstSel hj]
      split_ifs with hne
      · rw [sub_sub_sub_cancel_right]
        exact hH j m (Finset.mem_range.mp hm) _ (cellClip_mem hg.le m x) _ (cellClip_mem hg.le m z)
      · rw [not_not.mp hne, sub_self, abs_zero]
    · rw [patchTerm_of_not (not_exists.mp hs), patchTerm_of_not (not_exists.mp hs), sub_self,
        abs_zero]
      split_ifs <;> simp [hB]
  calc _ ≤ ∑ m ∈ Finset.range n, |patchTerm a g c H m x - patchTerm a g c H m z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range n, if cellClip a g m x ≠ cellClip a g m z then B else 0 :=
        Finset.sum_le_sum hterm
    _ = T.card * B := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (card_cells_le hg hzx fun m hm => cellClip_ne hzx (Finset.mem_filter.mp hm).2) hB

open Classical in
/-- **Measurability of the patched function.** -/
theorem measurable_patch {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (a g : ℝ) (n : ℕ)
    {c : Ω → Fin k → ℕ → Prop} (hc : ∀ i m, MeasurableSet {ω | c ω i m})
    {H : Ω → Fin k → C(ℝ, ℝ)} (hH : ∀ i, Measurable fun ω => H ω i) :
    Measurable fun ω => patch a g n (c ω) (H ω) := by
  classical
  refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
  simp only [patch_apply, patchTerm]
  refine Finset.measurable_fun_sum _ fun m _ => Finset.measurable_fun_sum _ fun i _ => ?_
  have hset : MeasurableSet {ω | FirstSel (c ω) i m} := by
    have e : {ω | FirstSel (c ω) i m} =
        {ω | c ω i m} ∩ ⋂ j, ⋂ (_ : j < i), {ω | c ω j m}ᶜ := by
      ext ω; simp [FirstSel]
    rw [e]
    exact (hc i m).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hc j m).compl)
  exact Measurable.ite hset (((continuous_eval_const _).measurable.comp (hH i)).sub
    ((continuous_eval_const _).measurable.comp (hH i))) measurable_const

end KPZIdentification.DZ.Coupling

end
