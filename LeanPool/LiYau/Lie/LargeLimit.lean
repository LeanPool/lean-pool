/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LargeScale

/-! # The limiting Lie generators span every layer at infinity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Large
variable {N : ℕ}
local notation "U" => layers V N
variable (W : Weights (layers V N))
omit [Fintype ι]


variable (nil : tower V (N + 1) = ⊥)
include nil

omit [I.Boundaryless] in
theorem down_limit (i : ι) {n : ℕ} (l : n < N) {w : E} (j : w ∈ U (n + 1)) :
    down W i 0 (W.normalized (n+1) 0 w) = W.normalized n 0 (bracketOp (V i) w) := by
  have b : bracketOp (V i) w ∈ U n := by
    have e := tower_step (N-(n+1)) i j
    rw [show N-(n+1)+1=N-n by omega] at e
    exact e
  have a : Continuous (fun t => down W i t (W.normalized (n+1) t w)) :=
    (down_continuous W i).clm_apply ((W.normalized_continuous _).clm_apply continuous_const)
  have c : Continuous (fun t => W.normalized n t (bracketOp (V i) w)) :=
    (W.normalized_continuous _).clm_apply continuous_const
  refine tendsto_nhds_unique_of_eventuallyEq
    ((a.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))
    ((c.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : t ≠ 0 := ht
  rw [down_apply W nil i p,W.normalized_eq j p,W.cancel p,W.normalized_eq b p,
    map_smul,map_smul,map_smul,smul_smul,pow_succ _ (n+1),mul_left_comm,inv_mul_cancel₀ p,mul_one]

theorem limit_generates (g : Generates V) (S : Submodule ℝ E)
    (b : ∀ i, W.normalized N 0 (T (V i)) ∈ S)
    (k : ∀ i, ∀ w ∈ S, down W i 0 w ∈ S) : S = ⊤ := by
  have l (n : ℕ) (u : n ≤ N) : tower V n ≤ S.comap (W.normalized (N-n) 0).toLinearMap := by
    induction n with
    | zero =>
      rw [tower,Nat.sub_zero]
      apply le_of_eq
      symm
      apply g _ b
      intro i w _
      change W.normalized N 0 (infinitesimal (V i) w) ∈ S
      rw [← bracketOp_apply]
      have h := tower_step (V:=V) 0 i (w:=w) (by rw [tower];trivial)
      cases N with
      | zero => rw [nil,Submodule.mem_bot] at h; simp [h]
      | succ N =>
        have j : bracketOp (V i) w ∈ layers V (N+1) N := by simpa [layers] using h
        rw [Weights.normalized,Weights.diag_apply]
        apply S.sum_mem
        intro z _
        by_cases f : N < W.level z
        · simp [W.vanishes _ _ j z f]
        simp [zero_pow (by omega : N+1-W.level z ≠ 0)]
    | succ n ih =>
      rw [tower]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,w,j,rfl⟩
      change W.normalized (N-(n+1)) 0 (bracketOp (V i) w) ∈ S
      have e : N-(n+1)+1=N-n := by omega
      have f : w ∈ U (N-(n+1)+1) := by unfold layers; rwa [show N-(N-(n+1)+1)=n by omega]
      rw [← down_limit W nil i (by omega : N-(n+1) < N) f,e]
      exact k i _ (ih (by omega) j)
  apply top_unique
  rw [← W.B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have q : W.normalized (N-(N-W.level i)) 0 (W.B i) ∈ S :=
    l _ (Nat.sub_le _ _) (W.mem i)
  rwa [Nat.sub_sub_self (level_le W i),W.normalized_basis] at q

end Large
end Horizontal
end
end LiYau
