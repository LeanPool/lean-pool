/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Corners
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Telescoping on parallel lines

An elementary step - function lemma gives zero total change on each
line. In particular the first moment is translation invariant for
*each * moving region.
-/

@[expose] public section

namespace FourTranslations
open Filter Topology Set
noncomputable section

/-- A compactly supported step function has zero total change.
The breakpoints may be repeated. -/
theorem sum_changes {α : Type} (S : Finset α) (q : α → ℝ) (w : α → ℤ)
    (L R : ℝ → ℤ) (left : ∀ t, ∀ᶠ y in 𝓝[<] t, R y = L t)
    (right : ∀ t, ∀ᶠ y in 𝓝[>] t, R y = R t)
    (diff : ∀ t, R t - L t = ∑ a ∈ S, if q a = t then w a else 0)
    (bound : ∃ b, ∀ t, b < |t| → R t = 0) : ∑ a ∈ S, w a = 0 := by
  classical
  let f (t : ℝ) := R t - ∑ a ∈ S, if q a ≤ t then w a else 0
  have const : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    rw [← nhdsNE_sup_pure,← nhdsLT_sup_nhdsGT, eventually_sup, eventually_sup]
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · have ev : ∀ᶠ y in 𝓝[<] t, ∀ a ∈ S, q a ≤ y ↔ q a < t := by
        apply (eventually_all_finite S.finite_toSet).mpr
        intro a _
        by_cases h : q a < t
        · filter_upwards [(eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with y hy
          exact iff_of_true hy.le h
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact iff_of_false (fun e => h (lt_of_le_of_lt e hy)) h
      filter_upwards [ev, left t] with y e ey
      have eq : (∑ a ∈ S, if q a ≤ t then w a else 0) =
          (∑ a ∈ S, if q a ≤ y then w a else 0) + (R t - L t) := by
        rw [diff,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a ha
        simp only [e a ha]
        rcases lt_trichotomy (q a) t with h | h | h
        · simp [h, h.le, h.ne]
        · simp [h]
        simp [not_le.mpr h, not_lt.mpr h.le, h.ne']
      simp only [f, eq, ey]; abel
    have ev : ∀ᶠ y in 𝓝[>] t, ∀ a ∈ S, q a ≤ y ↔ q a ≤ t := by
      apply (eventually_all_finite S.finite_toSet).mpr
      intro a _
      by_cases h : q a ≤ t
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact iff_of_true (h.trans (le_of_lt hy)) h
      filter_upwards [(eventually_lt_nhds (lt_of_not_ge h)).filter_mono nhdsWithin_le_nhds] with y
        hy
      exact iff_of_false (not_le.mpr hy) h
    filter_upwards [ev, right t] with y e ey
    exact congrArg₂ (· - ·) ey (Finset.sum_congr rfl fun a ha => if_congr (e a ha) rfl rfl)
  obtain ⟨b, hb⟩ := bound
  obtain ⟨m, hm⟩ := (S.image fun a => |q a|).exists_le
  let c := |m| + |b| + 1
  have hc : b < c := by unfold c; linarith [abs_nonneg m, le_abs_self b]
  have h (a) (ha : a ∈ S) : -c < q a ∧ q a ≤ c := by
    have h' : |q a| ≤ m := hm _ (Finset.mem_image_of_mem _ ha)
    unfold c
    constructor <;> linarith [abs_nonneg b, le_abs_self m, le_abs_self (q a), neg_le_abs (q a)]
  have g := const.apply_eq_of_preconnectedSpace c (-c)
  have a : (∑ a ∈ S, if q a ≤ c then w a else 0) = ∑ a ∈ S, w a :=
    Finset.sum_congr rfl fun a ha => ite_eq_left (h a ha).2
  have z : (∑ a ∈ S, if q a ≤ -c then w a else 0) = 0 :=
    Finset.sum_eq_zero fun a ha => ite_eq_right (not_le.mpr (h a ha).1)
  simpa only [f, a, z, hb c (hc.trans_le (le_abs_self c)),
    hb (-c) (by rw [abs_neg]; exact hc.trans_le (le_abs_self c)), zero_sub, neg_zero,
    neg_eq_zero] using g

variable {P : Set ℂ} {d x : ℂ} {s u : ℝ}

theorem closed_region (l : List Face) : IsClosed (region l) := by
  classical
  have e : region l = ⋃ f ∈ {z : Face | z ∈ l}, f.closed := by ext; simp [region]
  rw [e]
  exact Set.Finite.isClosed_biUnion (List.finite_toSet l) fun _ _ => closed_triangle _ _ _

theorem Polygonal.isClosed (hp : Polygonal P) : IsClosed P := by
  classical
  obtain ⟨l, _, rfl⟩ := hp
  exact closed_region l

private theorem bound_triangle (f : Face) (d x : ℂ) (h : x ∈ f.closed)
    (b : ℝ) (ha : |proj d f.a| ≤ b) (hb : |proj d f.b| ≤ b) (hc : |proj d f.c| ≤ b) :
    |proj d x| ≤ b := by
  classical
  have e := weights d x f.a f.b f.c
  simp only [proj_sub] at e
  have s := turns f.a f.b f.c x
  have v (A B C y z w t : ℝ) (hp : 0 ≤ A) (hq : 0 ≤ B) (hr : 0 ≤ C)
      (hs : 0 < A + B + C) (he : A * (y - t) + B * (z - t) + C * (w - t) = 0)
      (hy : |y| ≤ b) (hz : |z| ≤ b) (hw : |w| ≤ b) : |t| ≤ b := by
    rw [abs_le] at hy hz hw ⊢
    constructor
    · apply le_of_mul_le_mul_left _ hs
      linarith only [he, mul_le_mul_of_nonneg_left hy.1 hp, mul_le_mul_of_nonneg_left hz.1 hq,
        mul_le_mul_of_nonneg_left hw.1 hr]
    apply le_of_mul_le_mul_left _ hs
    linarith only [he, mul_le_mul_of_nonneg_left hy.2 hp, mul_le_mul_of_nonneg_left hz.2 hq,
      mul_le_mul_of_nonneg_left hw.2 hr]
  exact v _ _ _ _ _ _ _ h.2.1 h.2.2 h.1 (s.symm ▸ f.pos) e ha hb hc

theorem Polygonal.proj_bound (hp : Polygonal P) (d : ℂ) :
    ∃ b : ℝ, ∀ x ∈ P, |proj d x| ≤ b := by
  classical
  obtain ⟨l, _, rfl⟩ := hp
  let corners (f : Face) := ({f.a, f.b, f.c} : Finset ℂ)
  obtain ⟨b, v⟩ := ((l.toFinset.biUnion corners).image fun a => |proj d a|).exists_le
  refine ⟨b, ?_⟩
  rintro x ⟨f, h, hx⟩
  have g (a) (ha : a ∈ corners f) : |proj d a| ≤ b :=
    v _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr h, ha⟩))
  exact bound_triangle f d x hx b (g _ (by simp [corners])) (g _ (by simp [corners]))
    (g _ (by simp [corners]))

private theorem left_near (a b x d : ℂ) (hs : s ≠ 0) (u : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), leftOf a b (x + (t * s) • d) d 1 u ↔ leftOf a b x d s u := by
  classical
  have eq (t : ℝ) : turn a b (x + (t * s) • d) = turn a b x + t * (s * cross (b - a) d) := by
    rw [turn, add_sub_right_comm, cross_add, cross_smul, turn, mul_assoc]
  by_cases h : cross (b - a) d = 0
  · simp only [leftOf, eq, h, mul_zero, add_zero, iff_self, eventually_true]
  have e := lead_spec (turn a b x) (s * cross (b - a) d) 0 (.inl (mul_ne_zero hs h))
  simp only [mul_zero, add_zero] at e
  filter_upwards [e] with t ev
  simp only [leftOf, eq, lead, ite_eq_right ev.1]
  simpa only [lead, ite_eq_right (mul_ne_zero hs h)] using ev.2

private theorem hit_near (hp : Polygonal P) (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (x : ℂ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), hit P (x + (t * s) • d) d 1 u = hit P x d s u := by
  classical
  obtain ⟨l, _, rfl⟩ := hp
  have h := (eventually_all_finite (walls l).finite_toSet).mpr
    (fun e _ => left_near e.1 e.2 x d hs u)
  filter_upwards [h] with t e
  exact hit_congr hd one_ne_zero hu hs hu fun a b v => e (a, b) v

theorem jump_near (hp : Polygonal P) (hd : d ≠ 0) (hs : s ≠ 0) (x : ℂ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), jump P d (x + (t * s) • d) 1 = jump P d x s := by
  classical
  filter_upwards [hit_near hp hd hs one_ne_zero x, hit_near hp hd hs
    (by norm_num : (-1 : ℝ) ≠ 0) x] with t v w
  rw [jump, jump, v, w]

theorem proj_line (x d : ℂ) (t : ℝ) : proj d (x + t • d) = proj d x + t*‖d‖^2 := by
  classical
  rw [proj_add,← proj_self]
  simp [proj]; ring

private theorem jump_bound (hp : Polygonal P) (hd : d ≠ 0) (x : ℂ) :
    ∃ b, ∀ t : ℝ, b < |t| → jump P d (x + t • d) 1 = 0 := by
  classical
  obtain ⟨b, h⟩ := hp.proj_bound d
  refine ⟨(b+|proj d x|)/‖d‖^2, fun t ht => ?_⟩
  have out : x + t • d ∉ P := by
    intro u
    have e := h _ u
    rw [proj_line] at e
    rw [div_lt_iff₀ (pow_pos (norm_pos_iff.mpr hd) 2)] at ht
    have g := abs_sub (proj d x + t * ‖d‖^2) (proj d x)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg ‖d‖)] at g
    linarith
  have z (u : ℝ) : ¬occupied P (x + t • d) d 1 u := fun e =>
    out (hp.isClosed.mem_of_tendsto (probe_lim _ _ _ _) e)
  simp only [jump, hit, ite_eq_right (z _), sub_zero]

theorem sum_corner_fiber (hp : Polygonal P) (hd : d ≠ 0)
    (S : Finset ℂ) (hS : ∀ y, corner P d y ≠ 0 → y ∈ S) (x : ℂ) :
    ∑ y ∈ S with cross d y = cross d x, corner P d y = 0 := by
  classical
  refine sum_changes _ (fun y => (proj d y - proj d x)/‖d‖^2) (corner P d)
    (fun t => jump P d (x + t • d) (-1)) (fun t => jump P d (x + t • d) 1)
    ?_ ?_ ?_ (jump_bound hp hd x)
  · intro t
    have m : Tendsto (fun y => t - y) (𝓝[<] t) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := t)).sub
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto id (𝓝[<] t) (𝓝 t))
      filter_upwards [self_mem_nhdsWithin] with z h
      exact sub_pos.mpr (show z < t from h)
    filter_upwards [m.eventually (jump_near hp hd (by norm_num : (-1 : ℝ) ≠ 0)
      (x + t • d))] with y hy
    simpa only [add_assoc,← add_smul, show t + (t - y) * (-1) = y by ring] using hy
  · intro t
    have m : Tendsto (fun y => y - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto id (𝓝[>] t) (𝓝 t)).sub
          (tendsto_const_nhds (x := t))
      filter_upwards [self_mem_nhdsWithin] with z h
      exact sub_pos.mpr (show t < z from h)
    filter_upwards [m.eventually (jump_near hp hd one_ne_zero (x + t • d))] with y hy
    simpa only [add_assoc,← add_smul, show t + (y - t) * 1 = y by ring] using hy
  intro t
  let z := x + t • d
  have cz : cross d z = cross d x := by simp only [z, cross_add, cross_smul, cross_self, mul_zero,
    add_zero]
  have iff (y : ℂ) (hy : cross d y = cross d x) :
      (proj d y - proj d x)/‖d‖^2 = t ↔ y = z := by
    rw [div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))]
    have p : proj d z = proj d x + t*‖d‖^2 := proj_line _ _ _
    constructor
    · intro e
      exact sub_eq_zero.mp (proj_cross_inj hd (by rw [proj_sub, p]; linarith)
        (by rw [cross_sub, hy, cz, sub_self]))
    rintro rfl; linarith
  let T := S.filter (fun y => cross d y = cross d x)
  change corner P d z = _
  have eq : (∑ y ∈ T, if (proj d y - proj d x)/‖d‖^2 = t then corner P d y else 0) =
      ∑ y ∈ T, if y = z then corner P d y else 0 :=
    Finset.sum_congr rfl fun y hy => if_congr (iff y (Finset.mem_filter.mp hy).2) rfl rfl
  rw [eq, Finset.sum_ite_eq']
  split
  · rfl
  next h => exact Classical.byContradiction fun e => h (Finset.mem_filter.mpr ⟨hS _ e, cz⟩)

theorem sum_corner (hp : Polygonal P) (hd : d ≠ 0) (S : Finset ℂ)
    (hS : ∀ y, corner P d y ≠ 0 → y ∈ S) : ∑ y ∈ S, corner P d y = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := cross d)
    (t := S.image (cross d)) (fun _ h => Finset.mem_image_of_mem _ h)]
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
  exact sum_corner_fiber hp hd S hS x

end
end FourTranslations
