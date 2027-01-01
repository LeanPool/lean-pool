/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Scale

/-! # Generation of all limiting layers by the rescaled bracket -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
open LiYau.Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {L R : E →L[ℝ] E →L[ℝ] E} {t r s : ℝ} {N : ℕ}
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
local notation "U" => layers L N
variable (W : Weights (layers L N))
variable (nil : tower L (N + 1) = ⊥)
include nil

theorem down_limit (i : E) {n : ℕ} (l : n < N) {w : E} (j : w ∈ U (n + 1)) :
    down W i 0 (W.normalized (n+1) 0 w) = W.normalized n 0 (L i w) := by
  have b : L i w ∈ U n := by
    have e := tower_step (N-(n+1)) i j
    rw [show N-(n+1)+1=N-n by omega] at e
    exact e
  have a : Continuous (fun t => down W i t (W.normalized (n+1) t w)) :=
    (down_continuous W i).clm_apply ((W.normalized_continuous _).clm_apply continuous_const)
  have c : Continuous (fun t => W.normalized n t (L i w)) :=
    (W.normalized_continuous _).clm_apply continuous_const
  refine tendsto_nhds_unique_of_eventuallyEq
    ((a.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))
    ((c.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : t ≠ 0 := ht
  rw [down_apply W nil i p,W.normalized_eq j p,W.cancel p,W.normalized_eq b p,
    map_smul,map_smul,map_smul,smul_smul,pow_succ _ (n+1),mul_left_comm,inv_mul_cancel₀ p,mul_one]

theorem limit_generates (S : Submodule ℝ E)
    (b : ∀ i, W.normalized N 0 (i) ∈ S)
    (k : ∀ i, ∀ w ∈ S, down W i 0 w ∈ S) : S = ⊤ := by
  have l (n : ℕ) (u : n ≤ N) : tower L n ≤ S.comap (W.normalized (N-n) 0).toLinearMap := by
    induction n with
    | zero =>
      intro w _
      rw [Nat.sub_zero]
      exact b w
    | succ n ih =>
      rw [tower]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,w,j,rfl⟩
      change W.normalized (N-(n+1)) 0 (L i w) ∈ S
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


end Blow
end
end LiYau.Horizontal
