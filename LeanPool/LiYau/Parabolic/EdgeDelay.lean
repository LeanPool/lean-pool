/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.EdgeChain

/-! # Uniform lower bounds on any fixed interval of positive delays -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X} {K : TopologicalSpace.Compacts (ℝ × X)}
  [FiniteDimensional ℝ X] [Fintype ι]
local notation "F" => 𝓓_{K}(ℝ × X, ℝ)
local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}
variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure]
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable {p : ℝ → X → X → ℝ}
variable {x : X} {t a r R : ℝ} {U : Set X} {f : X → ℝ}
local notation "A" => euclideanCorrection Y

theorem lower_delay (ν : Measure X) [ν.IsAddHaarMeasure] [Nontrivial X]
    (c : BoundedSystem Y) (b : ∀ x, BracketRank Y x) (u : IsCompact U) (i : U ∈ 𝓝 x)
    (j : 0 < a) (l : 0 < t) :
    ∃ B ∈ 𝓝 x, IsCompact B ∧ B ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ s ∈ Icc a t, LowerMass ν Y U B C s := by
  obtain ⟨d,r,g,p,h⟩ := short_lower ν c b u i
  obtain ⟨n,q⟩ := exists_nat_gt (t/r)
  have f : 0 < (n:ℝ) := (div_pos l p).trans q
  obtain ⟨B,m,k,v,y⟩ := h (a/n) (by positivity)
  have w : 0 < ν.real B := ENNReal.toReal_pos (ν.measure_pos_of_mem_nhds m).ne'
    k.measure_lt_top.ne
  have P (N : ℕ) (e : 0 < N) : ∃ C : ℝ, 0 < C ∧
      ∀ s ∈ Icc (a/n) r, LowerMass ν Y U B C (N*s) := by
    induction N with
    | zero => omega
    | succ N ih =>
      by_cases z : N = 0
      · subst N
        exact ⟨d,g,by simpa using y⟩
      obtain ⟨C,j₀,k₀⟩ := ih (by omega)
      refine ⟨d * ν.real B * C,by positivity,fun s hs => ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      have o := (div_pos j f).trans_le hs.1
      exact LowerMass.add k v (by positivity) o g (k₀ _ hs) (y _ hs)
  obtain ⟨C,m₁,z⟩ := P n (by exact_mod_cast f)
  refine ⟨B,m,k,v,C,m₁,fun s hs => ?_⟩
  have R := z (s/n) ⟨div_le_div_of_nonneg_right hs.1 f.le,
    (div_le_iff₀ f).mpr (by linarith [(div_lt_iff₀ p).mp q,hs.2])⟩
  rwa [mul_div_cancel₀ _ f.ne'] at R

end
end LiYau.VectorForm.Parabolic
