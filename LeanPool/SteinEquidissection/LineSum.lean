/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanPool.SteinEquidissection.Sides

/-!
# The sides of an equidissection of a balanced polygon are balanced

Let a set `P` with an oriented boundary be dissected into positively oriented triangles. This
file proves that for every line `ℓ`, the counterclockwise side vectors of the triangles lying on
`ℓ` have the same sum as the oriented boundary vectors of `P` lying on `ℓ`
(`sum_sides_on_line`). Consequently, if the boundary is balanced, then for every direction `u`
the side vectors of the triangles parallel to `u` sum to zero (`sum_sides_parallel_eq_zero`).

The proof parametrises the line as `s ↦ x₀ + s u`. For all but finitely many `s`, the germ
identities of `SteinEquidissection.Sides` give an identity between the signed indicators of the
triangle sides and of the boundary segments at the point `x₀ + s u`; integrating it over `s`
gives the identity between signed lengths.
-/

@[expose] public section

namespace SteinEquidissection

open MeasureTheory

/-! ### Integrating the signed indicator along a line -/

theorem mem_openSegment_line_iff {u : ℝ × ℝ} (hu : u ≠ 0) (x₀ : ℝ × ℝ) (s₁ c s : ℝ) :
    x₀ + s • u ∈ openSegment ℝ (x₀ + s₁ • u) (x₀ + s₁ • u + c • u) ↔
      ∃ b : ℝ, 0 < b ∧ b < 1 ∧ s = s₁ + b * c := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hx⟩
    refine ⟨b, hb, by linarith, ?_⟩
    have h1 : a • (x₀ + s₁ • u) + b • (x₀ + s₁ • u + c • u) = x₀ + (s₁ + b * c) • u := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      module
    rw [h1] at hx
    have h2 : (s₁ + b * c - s) • u = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel hx
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 hu
  · rintro ⟨b, hb0, hb1, rfl⟩
    refine ⟨1 - b, b, by linarith, hb0, by ring, ?_⟩
    module

open scoped Classical in
/-- The signed step function of an interval of signed length `c` has integral `c`. -/
theorem integral_step (s₁ c : ℝ) (hc : c ≠ 0) :
    Integrable (fun s : ℝ => if (∃ b : ℝ, 0 < b ∧ b < 1 ∧ s = s₁ + b * c) then
      ((if 0 < c then (1 : ℝ) else 0) - (if c < 0 then (1 : ℝ) else 0)) else 0) ∧
    ∫ s : ℝ, (if (∃ b : ℝ, 0 < b ∧ b < 1 ∧ s = s₁ + b * c) then
      ((if 0 < c then (1 : ℝ) else 0) - (if c < 0 then (1 : ℝ) else 0)) else 0) = c := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hset : ∀ s : ℝ, (∃ b : ℝ, 0 < b ∧ b < 1 ∧ s = s₁ + b * c) ↔
        s ∈ Set.Ioo (s₁ + c) s₁ := by
      intro s
      constructor
      · rintro ⟨b, hb0, hb1, rfl⟩
        constructor <;> nlinarith
      · rintro ⟨h1, h2⟩
        refine ⟨(s - s₁) / c, div_pos_of_neg_of_neg (by linarith) hneg, ?_, ?_⟩
        · rw [div_lt_one_of_neg hneg]; linarith
        · rw [div_mul_cancel₀ _ hc]; ring
    have hfun : (fun s : ℝ => if (∃ b : ℝ, 0 < b ∧ b < 1 ∧ s = s₁ + b * c) then
        ((if 0 < c then (1 : ℝ) else 0) - (if c < 0 then (1 : ℝ) else 0)) else 0) =
        (Set.Ioo (s₁ + c) s₁).indicator fun _ => (-1 : ℝ) := by
      funext s
      simp only [hset, Set.indicator, ite_eq_right (not_lt.2 hneg.le), ite_eq_left hneg,
        zero_sub]
    rw [hfun]
    refine ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo, ?_⟩
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith)]
    simp
  · have hset : ∀ s : ℝ, (∃ b : ℝ, 0 < b ∧ b < 1 ∧ s = s₁ + b * c) ↔
        s ∈ Set.Ioo s₁ (s₁ + c) := by
      intro s
      constructor
      · rintro ⟨b, hb0, hb1, rfl⟩
        constructor <;> nlinarith
      · rintro ⟨h1, h2⟩
        refine ⟨(s - s₁) / c, div_pos (by linarith) hpos, ?_, ?_⟩
        · rw [div_lt_one hpos]; linarith
        · rw [div_mul_cancel₀ _ hc]; ring
    have hfun : (fun s : ℝ => if (∃ b : ℝ, 0 < b ∧ b < 1 ∧ s = s₁ + b * c) then
        ((if 0 < c then (1 : ℝ) else 0) - (if c < 0 then (1 : ℝ) else 0)) else 0) =
        (Set.Ioo s₁ (s₁ + c)).indicator fun _ => (1 : ℝ) := by
      funext s
      simp only [hset, Set.indicator, ite_eq_left hpos, ite_eq_right (not_lt.2 hpos.le),
        sub_zero]
    rw [hfun]
    refine ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo, ?_⟩
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith)]
    simp

/-- The vector of an oriented segment if it lies on the line through `x₀` in direction `u`, and
zero otherwise. -/
noncomputable def onLine (u x₀ p w : ℝ × ℝ) : ℝ × ℝ :=
  open scoped Classical in
  if areaForm w u = 0 ∧ areaForm u (p - x₀) = 0 then w else 0

/-- **Integral of the signed indicator along a line.** For an oriented segment from `p` with
vector `w ≠ 0`, the function `s ↦ sgnInd u p w (x₀ + s u)` is integrable, and its integral times
`u` is `w` if the segment lies on the line `x₀ + ℝ u`, and zero otherwise. -/
theorem integral_sgnInd {u : ℝ × ℝ} (hu : u ≠ 0) (x₀ p : ℝ × ℝ) {w : ℝ × ℝ} (hw : w ≠ 0) :
    Integrable (fun s : ℝ => sgnInd u p w (x₀ + s • u)) ∧
      (∫ s : ℝ, sgnInd u p w (x₀ + s • u)) • u = onLine u x₀ p w := by
  classical
  have hq : 0 < u.1 * u.1 + u.2 * u.2 := normSq_pos hu
  unfold onLine
  by_cases hpar : areaForm w u = 0
  swap
  · have h0 : ∀ s : ℝ, sgnInd u p w (x₀ + s • u) = 0 := fun s => by
      simp [sgnInd, PosAt, NegAt, hpar]
    simp only [h0, integral_zero, zero_smul, hpar, false_and, ite_false]
    exact ⟨integrable_zero _ _ _, trivial⟩
  by_cases hon : areaForm u (p - x₀) = 0
  swap
  · have h0 : ∀ s : ℝ, sgnInd u p w (x₀ + s • u) = 0 := fun s =>
      sgnInd_eq_zero_of_notMem fun hmem => hon (by
        obtain ⟨a, b, -, -, hab, hx⟩ := hmem
        have h1 : p - x₀ = s • u - b • w := by
          have ha' : a = 1 - b := by linarith
          rw [ha'] at hx
          have h2 : (1 - b) • p + b • (p + w) = p + b • w := by module
          rw [h2] at hx
          rw [sub_eq_sub_iff_add_eq_add, hx]
          abel
        rw [h1, areaForm_sub_right, areaForm_smul_right, areaForm_smul_right, areaForm_self,
          areaForm_swap w u, hpar]
        ring)
    simp only [h0, integral_zero, zero_smul, hon, and_false, ite_false]
    exact ⟨integrable_zero _ _ _, trivial⟩
  -- the segment lies on the line
  obtain ⟨c, hc⟩ : ∃ c : ℝ, w = c • u := ⟨_, eq_smul_of_parallel hu hpar⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℝ, p = x₀ + s₁ • u := by
    have hpar' : areaForm (p - x₀) u = 0 := by rw [areaForm_swap, hon, neg_zero]
    exact ⟨_, by rw [← eq_smul_of_parallel hu hpar']; abel⟩
  have hc0 : c ≠ 0 := fun h => hw (by rw [hc, h, zero_smul])
  have hβ : areaForm w (leftNormal u) = c * (u.1 * u.1 + u.2 * u.2) := by
    rw [hc, areaForm_smul_left, areaForm_leftNormal]
  have hfun : (fun s : ℝ => sgnInd u p w (x₀ + s • u)) =
      fun s : ℝ => if (∃ b : ℝ, 0 < b ∧ b < 1 ∧ s = s₁ + b * c) then
        ((if 0 < c then (1 : ℝ) else 0) - (if c < 0 then (1 : ℝ) else 0)) else 0 := by
    funext s
    have hiff := mem_openSegment_line_iff hu x₀ s₁ c s
    rw [← hs₁, ← hc] at hiff
    by_cases hmem : x₀ + s • u ∈ openSegment ℝ p (p + w)
    · rw [sgnInd_eq_of_mem hpar hmem, ite_eq_left (hiff.1 hmem), hβ]
      have e1 : (0 < c * (u.1 * u.1 + u.2 * u.2)) ↔ 0 < c := by
        constructor
        · intro h
          by_contra hcon
          exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hq.le))
        · intro h
          exact mul_pos h hq
      have e2 : (c * (u.1 * u.1 + u.2 * u.2) < 0) ↔ c < 0 := by
        constructor
        · intro h
          by_contra hcon
          exact absurd h (not_lt.2 (mul_nonneg (not_lt.1 hcon) hq.le))
        · intro h
          exact mul_neg_of_neg_of_pos h hq
      simp only [e1, e2]
    · rw [sgnInd_eq_zero_of_notMem hmem, ite_eq_right fun h => hmem (hiff.2 h)]
  obtain ⟨hint, hval⟩ := integral_step s₁ c hc0
  rw [hfun]
  refine ⟨hint, ?_⟩
  rw [hval, ite_eq_left ⟨hpar, hon⟩, hc]

/-! ### Generic points of a line -/

theorem ae_affine_ne_zero (α : ℝ) {β : ℝ} (hβ : β ≠ 0) : ∀ᵐ s : ℝ, α + s * β ≠ 0 := by
  have hsub : {s : ℝ | α + s * β = 0}.Subsingleton := by
    intro s hs s' hs'
    have h1 : (s - s') * β = 0 := by
      have h2 : α + s * β = 0 := hs
      have h3 : α + s' * β = 0 := hs'
      linear_combination h2 - h3
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact absurd h hβ
  exact measure_eq_zero_iff_ae_notMem.1 (hsub.measure_zero volume)

theorem ae_line_notMem {u : ℝ × ℝ} (hu : u ≠ 0) (x₀ : ℝ × ℝ) {A : Set (ℝ × ℝ)}
    (hA : A.Subsingleton) : ∀ᵐ s : ℝ, x₀ + s • u ∉ A := by
  have hsub : {s : ℝ | x₀ + s • u ∈ A}.Subsingleton := by
    intro s hs s' hs'
    have h1 : x₀ + s • u = x₀ + s' • u := hA hs hs'
    have h2 : (s - s') • u = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel h1
    rcases smul_eq_zero.1 h2 with h | h
    · linarith
    · exact absurd h hu
  exact measure_eq_zero_iff_ae_notMem.1 (hsub.measure_zero volume)

/-! ### The identity on a line -/

/-- **The side identity on a line.** Let `P` have the oriented boundary segments `a j → b j` and
be the union of positively oriented triangles with pairwise disjoint interiors. Then on every
line `x₀ + ℝ u` the side vectors of the triangles lying on the line have the same sum as the
boundary vectors lying on the line. -/
theorem sum_sides_on_line {P : Set (ℝ × ℝ)} {m : ℕ} {a b : Fin m → ℝ × ℝ}
    (hB : IsOrientedBoundary P a b) {n : ℕ} {T : Fin n → Fin 3 → ℝ × ℝ}
    (hD : ∀ i, 0 < det3 (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (interior (triangle (T i))) (interior (triangle (T j))))
    (hunion : ⋃ i, triangle (T i) = P) {u : ℝ × ℝ} (hu : u ≠ 0) (x₀ : ℝ × ℝ) :
    ∑ i, ∑ k, onLine u x₀ (T i (k + 1)) (side (T i) k) =
      ∑ j, onLine u x₀ (a j) (b j - a j) := by
  classical
  have hne := hB.1
  have hsub := hB.2.2.1
  -- generic points of the line
  have c1 : ∀ᵐ s : ℝ, ∀ i k, sideFn (T i) k (x₀ + s • u) = 0 →
      areaForm (side (T i) k) u = 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro k
    by_cases hpar : areaForm (side (T i) k) u = 0
    · exact Filter.Eventually.of_forall fun s _ => hpar
    · filter_upwards [ae_affine_ne_zero (sideFn (T i) k x₀) hpar] with s hs h0
      rw [sideFn_add_smul] at h0
      exact absurd h0 hs
  have c2 : ∀ᵐ s : ℝ, ∀ j, x₀ + s • u ∈ segment ℝ (a j) (b j) →
      areaForm (b j - a j) u = 0 := by
    rw [ae_all_iff]
    intro j
    by_cases hpar : areaForm (b j - a j) u = 0
    · exact Filter.Eventually.of_forall fun s _ => hpar
    · filter_upwards [ae_affine_ne_zero (areaForm (b j - a j) (x₀ - a j)) hpar] with s hs hmem
      exfalso
      apply hs
      obtain ⟨α, β, -, -, hαβ, hx⟩ := hmem
      have h1 : (x₀ - a j) + s • u = β • (b j - a j) := by
        have hα : α = 1 - β := by linarith
        have h2 : x₀ - a j + s • u = x₀ + s • u - a j := by abel
        rw [h2, ← hx, hα]
        module
      have h3 := congrArg (areaForm (b j - a j)) h1
      rw [areaForm_add_right, areaForm_smul_right, areaForm_smul_right, areaForm_self,
        mul_zero] at h3
      exact h3
  have c3 : ∀ᵐ s : ℝ, ∀ j j', j ≠ j' → x₀ + s • u ∈ segment ℝ (a j) (b j) →
      x₀ + s • u ∉ segment ℝ (a j') (b j') := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro j'
    by_cases hjj' : j = j'
    · exact Filter.Eventually.of_forall fun s h => absurd hjj' h
    · filter_upwards [ae_line_notMem hu x₀ (hsub j j' hjj')] with s hs _ h1 h2
      exact hs ⟨h1, h2⟩
  have c4 : ∀ᵐ s : ℝ, ∀ j, x₀ + s • u ≠ a j ∧ x₀ + s • u ≠ b j := by
    rw [ae_all_iff]
    intro j
    filter_upwards [ae_line_notMem hu x₀ (Set.subsingleton_singleton (a := a j)),
      ae_line_notMem hu x₀ (Set.subsingleton_singleton (a := b j))] with s h1 h2
    exact ⟨fun h => h1 h, fun h => h2 h⟩
  -- the pointwise identity at generic points
  have hpt : ∀ᵐ s : ℝ, ∑ i, ∑ k, sgnInd u (T i (k + 1)) (side (T i) k) (x₀ + s • u) =
      ∑ j, sgnInd u (a j) (b j - a j) (x₀ + s • u) := by
    filter_upwards [c1, c2, c3, c4] with s h1 h2 h3 h4
    have hT : ∀ i, ∑ k, sgnInd u (T i (k + 1)) (side (T i) k) (x₀ + s • u) =
        (if RayGerm (triangle (T i)) (x₀ + s • u) (leftNormal u) then (1 : ℝ) else 0) -
          (if RayGerm (triangle (T i)) (x₀ + s • u) (-leftNormal u) then (1 : ℝ) else 0) :=
      fun i => (triangle_germ_identity (hD i) hu (h1 i)).symm
    rw [Finset.sum_congr rfl fun i _ => hT i, Finset.sum_sub_distrib]
    have hgenL : ∀ i k, sideFn (T i) k (x₀ + s • u) = 0 →
        areaForm (side (T i) k) (leftNormal u) ≠ 0 := fun i k h0 =>
      areaForm_leftNormal_ne_zero hu (side_ne_zero (hD i).ne' k) (h1 i k h0)
    have hgenR : ∀ i k, sideFn (T i) k (x₀ + s • u) = 0 →
        areaForm (side (T i) k) (-leftNormal u) ≠ 0 := fun i k h0 => by
      rw [areaForm_neg_right]
      exact neg_ne_zero.2 (hgenL i k h0)
    rw [← germ_iUnion_eq_sum hD hdisj hgenL, ← germ_iUnion_eq_sum hD hdisj hgenR, hunion]
    exact boundary_germ_identity hB hu h2 h3 h4
  -- integrate along the line
  have hintT : ∀ i k, Integrable
      (fun s : ℝ => sgnInd u (T i (k + 1)) (side (T i) k) (x₀ + s • u)) := fun i k =>
    (integral_sgnInd hu x₀ _ (side_ne_zero (hD i).ne' k)).1
  have hintB : ∀ j, Integrable (fun s : ℝ => sgnInd u (a j) (b j - a j) (x₀ + s • u)) :=
    fun j => (integral_sgnInd hu x₀ _ (sub_ne_zero.2 (hne j).symm)).1
  have hI : ∫ s : ℝ, ∑ i, ∑ k, sgnInd u (T i (k + 1)) (side (T i) k) (x₀ + s • u) =
      ∫ s : ℝ, ∑ j, sgnInd u (a j) (b j - a j) (x₀ + s • u) := integral_congr_ae hpt
  have eT : ∫ s : ℝ, ∑ i, ∑ k, sgnInd u (T i (k + 1)) (side (T i) k) (x₀ + s • u) =
      ∑ i, ∑ k, ∫ s : ℝ, sgnInd u (T i (k + 1)) (side (T i) k) (x₀ + s • u) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hintT i k)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hintT i k
  have eB : ∫ s : ℝ, ∑ j, sgnInd u (a j) (b j - a j) (x₀ + s • u) =
      ∑ j, ∫ s : ℝ, sgnInd u (a j) (b j - a j) (x₀ + s • u) :=
    integral_finsetSum _ fun j _ => hintB j
  rw [eT, eB] at hI
  calc ∑ i, ∑ k, onLine u x₀ (T i (k + 1)) (side (T i) k)
      = ∑ i, ∑ k, (∫ s : ℝ, sgnInd u (T i (k + 1)) (side (T i) k) (x₀ + s • u)) • u :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
          ((integral_sgnInd hu x₀ _ (side_ne_zero (hD i).ne' k)).2).symm
    _ = (∑ i, ∑ k, ∫ s : ℝ, sgnInd u (T i (k + 1)) (side (T i) k) (x₀ + s • u)) • u := by
        simp only [Finset.sum_smul]
    _ = (∑ j, ∫ s : ℝ, sgnInd u (a j) (b j - a j) (x₀ + s • u)) • u := by rw [hI]
    _ = ∑ j, (∫ s : ℝ, sgnInd u (a j) (b j - a j) (x₀ + s • u)) • u := Finset.sum_smul
    _ = ∑ j, onLine u x₀ (a j) (b j - a j) :=
        Finset.sum_congr rfl fun j _ =>
          (integral_sgnInd hu x₀ _ (sub_ne_zero.2 (hne j).symm)).2

/-- **The sides of the triangles are balanced.** Let `P` have an oriented boundary which is
balanced, and let `P` be the union of positively oriented triangles with pairwise disjoint
interiors. Then for every direction `u`, the counterclockwise side vectors of the triangles
which are parallel to `u` sum to zero. -/
theorem sum_sides_parallel_eq_zero {P : Set (ℝ × ℝ)} {m : ℕ} {a b : Fin m → ℝ × ℝ}
    (hB : IsOrientedBoundary P a b)
    (hbal : ∀ u : ℝ × ℝ, u ≠ 0 → ∑ j with areaForm (b j - a j) u = 0, (b j - a j) = 0)
    {n : ℕ} {T : Fin n → Fin 3 → ℝ × ℝ} (hD : ∀ i, 0 < det3 (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (interior (triangle (T i))) (interior (triangle (T j))))
    (hunion : ⋃ i, triangle (T i) = P) {u : ℝ × ℝ} (hu : u ≠ 0) :
    ∑ e : Fin n × Fin 3 with areaForm (side (T e.1) e.2) u = 0, side (T e.1) e.2 = 0 := by
  have hq0 : 0 < u.1 * u.1 + u.2 * u.2 := normSq_pos hu
  -- the heights of the lines carrying the segments
  set hT : Fin n × Fin 3 → ℝ := fun e => areaForm u (T e.1 (e.2 + 1)) with hhT
  set hBd : Fin m → ℝ := fun j => areaForm u (a j) with hhBd
  set C : Finset ℝ := Finset.univ.image hT ∪ Finset.univ.image hBd with hC
  have hline : ∀ c : ℝ,
      ∑ e : Fin n × Fin 3,
        (if areaForm (side (T e.1) e.2) u = 0 ∧ hT e = c then side (T e.1) e.2 else 0) =
      ∑ j, (if areaForm (b j - a j) u = 0 ∧ hBd j = c then b j - a j else 0) := by
    intro c
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ × ℝ, areaForm u x₀ = c := by
      refine ⟨(c / (u.1 * u.1 + u.2 * u.2)) • leftNormal u, ?_⟩
      rw [areaForm_smul_right, areaForm_leftNormal, div_mul_cancel₀ _ hq0.ne']
    have e1 : ∀ p : ℝ × ℝ, areaForm u (p - x₀) = 0 ↔ areaForm u p = c := fun p => by
      rw [areaForm_sub_right, hx₀, sub_eq_zero]
    have key := sum_sides_on_line hB hD hdisj hunion hu x₀
    rw [Fintype.sum_prod_type]
    calc ∑ i, ∑ k, (if areaForm (side (T i) k) u = 0 ∧ hT (i, k) = c then side (T i) k else 0)
        = ∑ i, ∑ k, onLine u x₀ (T i (k + 1)) (side (T i) k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
            if_congr (and_congr_right fun _ => (e1 _).symm) rfl rfl
      _ = ∑ j, onLine u x₀ (a j) (b j - a j) := key
      _ = _ := Finset.sum_congr rfl fun j _ =>
            if_congr (and_congr_right fun _ => e1 _) rfl rfl
  calc ∑ e : Fin n × Fin 3 with areaForm (side (T e.1) e.2) u = 0, side (T e.1) e.2
      = ∑ c ∈ C, ∑ e ∈ (Finset.univ.filter fun e : Fin n × Fin 3 =>
          areaForm (side (T e.1) e.2) u = 0) with hT e = c, side (T e.1) e.2 :=
        (Finset.sum_fiberwise_of_maps_to (fun e _ => by simp [hC]) _).symm
    _ = ∑ c ∈ C, ∑ e : Fin n × Fin 3,
          (if areaForm (side (T e.1) e.2) u = 0 ∧ hT e = c then side (T e.1) e.2 else 0) :=
        Finset.sum_congr rfl fun c _ => by rw [Finset.filter_filter, Finset.sum_filter]
    _ = ∑ c ∈ C, ∑ j, (if areaForm (b j - a j) u = 0 ∧ hBd j = c then b j - a j else 0) :=
        Finset.sum_congr rfl fun c _ => hline c
    _ = ∑ c ∈ C, ∑ j ∈ (Finset.univ.filter fun j : Fin m =>
          areaForm (b j - a j) u = 0) with hBd j = c, (b j - a j) :=
        Finset.sum_congr rfl fun c _ => by rw [Finset.filter_filter, Finset.sum_filter]
    _ = ∑ j with areaForm (b j - a j) u = 0, (b j - a j) :=
        Finset.sum_fiberwise_of_maps_to (fun j _ => by simp [hC]) _
    _ = 0 := hbal u hu

end SteinEquidissection
