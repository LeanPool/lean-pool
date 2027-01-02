/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Subdivide

/-!
# A zero theorem for odd maps on spheres
-/

@[expose] public section

noncomputable section
namespace OddZero
open Set
/-- Real coordinate space of dimension n with the supremum norm. -/
abbrev V (n : ℕ) := Fin n → ℝ
variable {n m : ℕ}

/-- The positive unit coordinate vector in direction `i`. -/
def axis (i : Fin n) : V n := Pi.single i 1
/-- The linear functional summing coordinates with signs prescribed by `a`. -/
def support (a : Fin n → Bool) : V n →ₗ[ℝ] ℝ :=
  ∑ i, (if a i then (1 : ℝ) else -1) • LinearMap.proj i

lemma supp_axis (a : Fin n → Bool) (i : Fin n) :
    support a (axis i) = if a i then 1 else -1 := by
  simp only [support, LinearMap.sum_apply, axis, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  simp [Pi.single_apply]

/-- The slice of the unit cube where the signed coordinate sum equals one. -/
def patch (a : Fin n → Bool) (x : V n) := ‖x‖ ≤ 1 ∧ support a x = 1

lemma patch_avg (a : Fin n → Bool) : ClosedAvg (patch a) := by
  intro l hn h
  have hh : ∀ s : List (V n), (∀ x ∈ s, support a x = 1) → support a s.sum = (s.length : ℝ) := by
    intro s
    induction s with
    | nil => simp
    | cons x s ih =>
      intro he
      simp only [List.sum_cons, map_add, he x (by simp), List.length_cons, Nat.cast_succ]
      rw [ih (fun y hy => he _ (by simp [hy])), add_comm]
  constructor
  · rw [←dist_zero_right];exact closed_ball 0 1 l hn
      (by intro x hx;rw [dist_zero_right];exact (h x hx).1)
  have hl : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.mpr hn
  rw [avg, map_smul, hh _ (fun x hx => (h x hx).2), smul_eq_mul, inv_mul_cancel₀ hl.ne']

/-- The union of the cube slices for all choices of coordinate signs. -/
def shell (n : ℕ) : Set (V n) := ⋃ a, {x | patch (n:=n) a x}

lemma shell_compact (n : ℕ) : IsCompact (shell n) := by
  apply isCompact_iUnion
  intro a
  rw [show {x | patch a x} = Metric.closedBall (0 : V n) 1 ∩ {y | support a y = 1} by
    ext x; simp [patch, Metric.mem_closedBall]]
  exact
    (isCompact_closedBall (0 : V n) 1).inter_right
      (isClosed_eq (support a).continuous_of_finiteDimensional (continuous_const (y:= (1 : ℝ))))

lemma axisbound (i : Fin n) : ‖axis i‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro j
  simp only [axis, Pi.single_apply]
  split <;> simp

lemma signs (l : List (Fin n)) (hl : l.Nodup) {s : List (V n)}
    (hs : Signed (l.map axis) s) :
    ∃ a : Fin n → Bool, ∀ x ∈ s, ∃ i ∈ l, x = if a i then axis i else -axis i := by
  induction l generalizing s with
  | nil =>
    cases hs
    exact ⟨fun _ => true, by simp⟩
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons] at hs
    cases hs with
    | @cons _ s _ y ht hy =>
      obtain ⟨a, ha⟩ := ih hl.2 ht
      refine ⟨Function.update a i (decide (y = axis i)), ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with hx|hx
      · subst x
        refine ⟨i, by simp, ?_⟩
        simp only [Function.update_self, decide_eq_true_eq]
        split
        · assumption
        tauto
      obtain ⟨j, hj, hj'⟩ := ha _ hx
      have ne : j ≠ i := by rintro rfl;exact hl.1 hj
      exact ⟨j, by simp [hj], by rw [Function.update_of_ne ne];exact hj'⟩

lemma facets (n : ℕ) (s : List (V n)) (hs : Signed ((List.finRange n).map axis) s) :
    Region (· ∈ shell n) s := by
  obtain ⟨a, ha⟩ := signs _ (List.nodup_finRange n) hs
  refine ⟨patch a, patch_avg a, fun x hx => mem_iUnion.mpr ⟨a, hx⟩, ?_⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := ha _ hx
  cases h : a i <;> simp [patch, supp_axis, h, axisbound]

variable [NeZero m]
/-- A coordinate index where the vector attains its largest entry. -/
def peak (v : V m) : Fin m := (Finite.exists_max v).choose

theorem odd_zero (f : V (m + 1) → V m) (hf : Continuous f) (ho : ∀ x, f (-x) = -f x) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! h
  let l := (List.finRange (m + 1)).map axis
  have len : l.length = m + 1 := by simp [l]
  have bound : ∀ x ∈ shell (m + 1), ‖x‖ ≤ 1 := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    exact ha.1
  have hne : ∀ x ∈ shell (m + 1), f x ≠ 0 := by
    intro x hx
    apply h
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    intro he
    have := ha.2
    simp [he] at this
  have hnc : (shell (m + 1)).Nonempty :=
    ⟨axis 0, mem_iUnion.mpr ⟨fun _ => true, axisbound _, by simp [supp_axis]⟩⟩
  let choose (x : V (m + 1)) := peak (fun i => |f x i|)
  have eqneg (x) : choose (-x) = choose x := by simp [choose, ho]
  have hm (x) : ‖f x‖ ≤ |f x (choose x)| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    exact (Finite.exists_max (fun i => |f x i|)).choose_spec i
  obtain ⟨a, ha, minA⟩ := (shell_compact _).exists_isMinOn hnc hf.norm.continuousOn
  have hpos := norm_pos_iff.mpr (hne _ ha)
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((shell_compact _).uniformContinuousOn_of_continuous hf.continuousOn) _ hpos
  let p : Paint (V (m + 1)) := ⟨fun x => (choose x).val, fun x => decide (0 < f x (choose x))⟩
  have hp : p.OddOn (· ∈ shell (m + 1)) := by
    constructor
    · intro x _;simp [p, eqneg]
    intro x hx
    have hl := (norm_pos_iff.mpr (hne x hx)).trans_le (hm x)
    simp only [p, ho, eqneg, Pi.neg_apply]
    rcases lt_or_gt_of_ne (abs_pos.mp hl) with he|he
    · simp [he, he.not_gt]
    simp [he, he.not_gt]
  refine obstruction bound l (facets (m + 1)) (by omega) p hp ?_ hd ?_
  · intro x _
    rw [len]
    exact Nat.succ_lt_succ (choose x).isLt
  intro x hx y hy hxy he
  have e : choose x = choose y := Fin.ext he
  have hdiff := (dist_le_pi_dist _ _ (choose x)).trans_lt (hu x hx y hy hxy)
  rw [Real.dist_eq] at hdiff
  have hv := hdiff.trans_le ((minA hx).trans (hm x))
  simp only [p, ←e]
  apply decide_eq_decide.mpr
  rw [abs_lt] at hv
  rcases le_or_gt 0 (f x (choose x)) with hg|hg
  · rw [abs_of_nonneg hg] at hv
    constructor <;> intro <;> linarith
  rw [abs_of_neg hg] at hv
  constructor <;> intro <;> linarith

end OddZero
