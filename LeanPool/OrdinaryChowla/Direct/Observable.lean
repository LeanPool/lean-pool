/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Freezing a bounded equicontinuous family

At each fixed tolerance we retain actual observables from a compact
model. This keeps all their Lipschitz and pointwise bounds.
-/

@[expose] public section
open Finset

namespace Chowla.Direct

/-- One representative of every occupied label, allowing an empty domain. -/
theorem finite_representatives {X Y : Type*} [Fintype Y] (label : X → Y) :
    ∃ D : Finset X, D.card ≤ Fintype.card Y ∧ ∀ x, ∃ z ∈ D, label z = label x := by
  classical
  choose f hf using fun y : Set.range label => y.property
  refine ⟨univ.image f, ?_, fun x => ?_⟩
  · exact card_image_le.trans (by
      rw [card_univ]
      exact Fintype.card_subtype_le _)
  · exact ⟨f ⟨_, x, rfl⟩, mem_image_of_mem _ (mem_univ _), hf ⟨_, x, rfl⟩⟩

/-- The closed unit disk admits a finite labeling with mesh η/2. -/
theorem disk_labels {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 9 / η ∧
      ∃ label : {z : ℂ // ‖z‖ ≤ 1} → Fin n × Fin n,
        ∀ x y, label x = label y → ‖x.val - y.val‖ ≤ η / 2 := by
  let r := η / 4
  have hr : 0 < r := by unfold r; positivity
  let n := ⌊2 / r⌋₊ + 1
  have hn : (n : ℝ) ≤ 9 / η := by
    dsimp only [n]
    rw [Nat.cast_add, Nat.cast_one]
    refine (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 2 / r)) 1).trans ?_
    unfold r
    field_simp
    linarith
  let f (x : ℝ) (hx : |x| ≤ 1) : Fin n :=
    ⟨⌊(x + 1) / r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hr.le))⟩
  have hstep (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : f x hx = f y hy) :
      |x - y| ≤ r := by
    have hb (z : ℝ) (hz : |z| ≤ 1) :
        (f z hz : ℝ) * r ≤ z + 1 ∧ z + 1 < ((f z hz : ℝ) + 1) * r :=
      ⟨(le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hz).1]) hr.le)),
        (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)⟩
    have h₁ := hb x hx
    have h₂ := hb y hy
    rw [he] at h₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let tag (z : {z : ℂ // ‖z‖ ≤ 1}) :=
    (f z.val.re ((Complex.abs_re_le_norm _).trans z.property),
      f z.val.im ((Complex.abs_im_le_norm _).trans z.property))
  refine ⟨n, Nat.succ_pos _, hn, tag, ?_⟩
  intro x y he
  have h₁ := hstep x.val.re y.val.re
    ((Complex.abs_re_le_norm _).trans x.property) ((Complex.abs_re_le_norm _).trans y.property)
      (congrArg Prod.fst he)
  have h₂ := hstep x.val.im y.val.im
    ((Complex.abs_im_le_norm _).trans x.property) ((Complex.abs_im_le_norm _).trans y.property)
      (congrArg Prod.snd he)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add h₁ h₂).trans_eq (by unfold r; ring)

/-- A fixed finite family suffices at any fixed positive tolerance. -/
theorem finite_observables {X A : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (F : A → X → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hunit : ∀ a x, ‖F a x‖ ≤ 1)
    (hlip : ∀ a x y, ‖F a x - F a y‖ ≤ K * dist x y)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ D : Finset A, ∀ a, ∃ b ∈ D, ∀ x, ‖F a x - F b x‖ ≤ η := by
  classical
  let r := η / (4 * (K + 1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨S, _, hfin, hcov⟩ := finite_cover_balls_of_compact (X := X) isCompact_univ hr
  let : Fintype S := hfin.fintype
  obtain ⟨n, _, _, lab, hlabel⟩ := disk_labels hη hη1
  let tag (a : A) (y : S) := lab ⟨F a y.val, hunit a y.val⟩
  obtain ⟨D, _, hD⟩ := finite_representatives tag
  refine ⟨D, fun a => ?_⟩
  obtain ⟨b, hb, he⟩ := hD a
  refine ⟨b, hb, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
  have ht : ∀ i, ‖F i x - F i y‖ ≤ η / 4 := by
    intro i
    refine (hlip i x y).trans ?_
    have hdist : dist x y < η / (4 * (K + 1)) := Metric.mem_ball.mp hxy
    have hh := (lt_div_iff₀ (by positivity : 0 < 4 * (K + 1))).mp hdist
    linarith [dist_nonneg (x := x) (y := y)]
  have hh : ‖F a y - F b y‖ ≤ η / 2 :=
    hlabel ⟨_, hunit a y⟩ ⟨_, hunit b y⟩ (congrFun he.symm ⟨y, hy⟩)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F a y) _).trans
  have hlast := norm_sub_le_norm_sub_add_norm_sub (F a y) (F b y) (F b x)
  rw [norm_sub_rev (F b y)] at hlast
  linarith [ht a, ht b]

end Chowla.Direct
