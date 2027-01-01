/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Words

/-! # A common gain from uniform quantitative rank -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
variable [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
variable {u v : ℝ → 𝓓_{K}(E, ℝ)} {s t : ℝ}
variable [FiniteDimensional ℝ E] [Fintype ι] {X : ι → Fields E} {T : Fields E}
  {W : Set (ℝ → 𝓓_{K}(E, ℝ))} {U V Z : Fields E}

open VectorForm (Word)
/-- The transport family together with the iterated spatial bracket families. -/
def frame (T : Fields E) (X : ι → Fields E) : Option (Word ι) → Fields E
  | none => T
  | some w => word X w

/-- Uniform detection of unit covectors by a finite selection of frame elements. -/
def Rank (T : Fields E) (X : ι → Fields E) (K : TopologicalSpace.Compacts E) :=
  ∃ (S : Finset (Option (Word ι))) (c : ℝ), 0 < c ∧
    ∀ r, ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ,
      c * ‖l‖^2 ≤ ∑ i : S, (l (((frame T X i).val r).val x))^2

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem frame_control {α : Type*} [Fintype α] {Y : α → Fields E} {c : ℝ} (p : 0 < c)
    (b : ∀ r, ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ, c * ‖l‖^2 ≤ ∑ i, (l (((Y i).val r).val x))^2)
    (Z : Fields E) :
    ∃ B : ℝ, ∀ r, ∀ f : D, size ν (diff (Z.val r) f)^2 ≤ B
      * ∑ i, size ν (diff ((Y i).val r) f)^2 := by
  obtain ⟨M,h⟩ := Z.property.bound K
  refine ⟨M^2/c,fun r f => ?_⟩
  have t (g : D) : Integrable (fun x => g x * g x) ν :=
    (g.continuous.fun_mul g.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left
  simp only [size_sq,dot_eq]
  rw [← integral_finsetSum _ (fun i _ => t (diff ((Y i).val r) f)),← integral_const_mul]
  apply integral_mono (t _) ((integrable_finsetSum _ (fun i _ => t (diff
    ((Y i).val r) f))).const_mul _)
  intro x
  by_cases l : x ∈ K
  · have m := ((fderiv ℝ f x).le_opNorm ((Z.val r).val x)).trans
      (mul_le_mul_of_nonneg_left (h r _ l) (norm_nonneg _))
    simp only [Subelliptic.diff_apply,← sq]
    calc
      _ ≤ (‖fderiv ℝ f x‖ * M)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) m _
      _ = M^2/c * (c * ‖fderiv ℝ f x‖^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (b r x l _) (by positivity)
  simp [ContDiffMapSupportedIn.zero_on_compl _ l]

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem control_gain {α : Type*} [Fintype α] {Y : α → Fields E} {c : ℝ} (p : 0 < c)
    (b : ∀ r, ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ, c * ‖l‖^2 ≤ ∑ i, (l (((Y i).val r).val x))^2)
    (h : ∀ i, Gain ν s W (Y i) t) (Z : Fields E) : Gain ν s W Z t := by
  obtain ⟨B,m⟩ := frame_control (ν := ν) p b Z
  intro u l
  have a := (Rate.sum fun i => Rate.sq (h i u l)).const_mul B
  apply Rate.of_sq _ le_rfl
  apply a.le
  intro r
  rw [abs_of_nonneg (sq_nonneg _)]
  exact m _ _

theorem Rank.gain (b : Rank T X K) (ν : Measure E) [ν.IsAddHaarMeasure] :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ W : Set (ℝ → 𝓓_{K}(E, ℝ)), Stable W → Resolves T X W →
      ∀ s, Order ν s W → ∀ Z : Fields E, Gain ν s W Z ε := by
  obtain ⟨S,c,p,h⟩ := b
  obtain ⟨ε,r,l,k⟩ := Subelliptic.minimum S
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
end LiYau.Varying
