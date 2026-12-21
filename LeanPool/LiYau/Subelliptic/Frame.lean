/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Words
public import LeanPool.LiYau.Vector.UniformRank

/-! # A common gain for every direction on a compact support -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
variable [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
variable {u v : ℝ → 𝓓_{K}(E, ℝ)} {s t : ℝ}
variable [FiniteDimensional ℝ E] [Fintype ι] {X : ι → VF E} {T : VF E}
  {W : Set (ℝ → 𝓓_{K}(E, ℝ))} {U V Z : VF E}

open VectorForm (Word)
/-- The transport field together with the bracket words in the spatial fields. -/
def frame (T : VF E) (X : ι → VF E) : Option (Word ι) → VF E
  | none => T
  | some w => word X w

/-- The frame detects each unit covector at every point of the compact set. -/
def Rank (T : VF E) (X : ι → VF E) (K : TopologicalSpace.Compacts E) :=
  ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ, ‖l‖ = 1 → ∃ w, 0 < (l ((frame T X w).val x))^2

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem frame_control {α : Type*} [Fintype α] {Y : α → VF E} {c : ℝ} (p : 0 < c)
    (b : ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ, c * ‖l‖^2 ≤ ∑ i, (l ((Y i).val x))^2)
    (Z : VF E) :
    ∃ B : ℝ, ∀ f : D, size ν (diff Z f)^2 ≤ B * ∑ i, size ν (diff (Y i) f)^2 := by
  obtain ⟨M,h⟩ := K.isCompact.exists_bound_of_continuousOn Z.property.continuous.continuousOn
  refine ⟨M^2/c,fun f => ?_⟩
  have t (g : D) : Integrable (fun x => g x * g x) ν :=
    (g.continuous.fun_mul g.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left
  simp only [size_sq,dot_eq]
  rw [← integral_finsetSum _ (fun i _ => t (diff (Y i) f)),← integral_const_mul]
  apply integral_mono (t _) ((integrable_finsetSum _ (fun i _ => t (diff (Y i) f))).const_mul _)
  intro x
  by_cases l : x ∈ K
  · have m := ((fderiv ℝ f x).le_opNorm (Z.val x)).trans
      (mul_le_mul_of_nonneg_left (h _ l) (norm_nonneg _))
    simp only [diff_apply,← sq]
    calc
      _ ≤ (‖fderiv ℝ f x‖ * M)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) m _
      _ = M^2/c * (c * ‖fderiv ℝ f x‖^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (b x l _) (by positivity)
  simp [ContDiffMapSupportedIn.zero_on_compl _ l]

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem control_gain {α : Type*} [Fintype α] {Y : α → VF E} {c : ℝ} (p : 0 < c)
    (b : ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ, c * ‖l‖^2 ≤ ∑ i, (l ((Y i).val x))^2)
    (h : ∀ i, Gain ν s W (Y i) t) (Z : VF E) : Gain ν s W Z t := by
  obtain ⟨B,m⟩ := frame_control (ν := ν) p b Z
  intro u l
  have a := (Rate.sum fun i => Rate.sq (h i u l)).const_mul B
  apply Rate.of_sq _ le_rfl
  apply a.le
  intro r
  rw [abs_of_nonneg (sq_nonneg _)]
  exact m _


omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem Rank.finite (b : Rank T X K) :
    ∃ (S : Finset (Option (Word ι))) (c : ℝ), 0 < c ∧
      ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ, c * ‖l‖^2 ≤ ∑ i : S, (l ((frame T X i).val x))^2 := by
  obtain ⟨S,c,p,h⟩ := VectorForm.compact_frame_bound (fun w => (frame T X w).val)
    (fun w => (frame T X w).property.continuous) K.isCompact b
  refine ⟨S,c,p,fun x i l => ?_⟩
  specialize h x i l
  rw [← Finset.sum_attach S (fun w => (l ((frame T X w).val x))^2)] at h
  exact h

/-- The gain assigned to a frame element, including the transport field. -/
def fraction' : Option (Word ι) → ℝ
  | none => 1/2
  | some w => fraction w

omit [Fintype ι] in
theorem minimum (S : Finset (Option (Word ι))) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i ∈ S, ε ≤ fraction' i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
  | @insert i S _ h =>
    obtain ⟨ε,p,q,l⟩ := h
    have d : 0 < fraction' i := by
      cases i with
      | none => norm_num [fraction']
      | some w => exact (fraction_range w).1
    refine ⟨min ε (fraction' i),lt_min p d,(min_le_left _ _).trans q,?_⟩
    intro j k
    rcases Finset.mem_insert.mp k with rfl|r
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (l _ r)

theorem Rank.gain (b : Rank T X K) (ν : Measure E) [ν.IsAddHaarMeasure] :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ W : Set (ℝ → 𝓓_{K}(E, ℝ)), Stable W → Resolves T X W →
      ∀ s, Order ν s W → ∀ Z : VF E, Gain ν s W Z ε := by
  obtain ⟨S,c,p,h⟩ := b.finite
  obtain ⟨ε,r,l,k⟩ := minimum S
  refine ⟨ε,r,l,fun W d q s a Z => ?_⟩
  apply control_gain (Y := fun i : S => frame T X i) p h _ Z
  intro i
  have t (w : Option (Word ι)) : Gain ν s W (frame T X w) (fraction' w) := by
    cases w with
    | none => exact temporal d a q
    | some w => exact word_gain d a q w
  intro u m
  exact (t _ u m).mono (sub_le_sub_left (k _ i.property) _)

end
end LiYau.Subelliptic
