/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Edge
public import LeanPool.LiYau.Parabolic.EdgeChain

/-! # Uniform control over compact intervals of delays -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff Manifold
namespace LiYau.Varying
noncomputable section
open VectorForm VectorForm.Parabolic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ι → LiYau.VectorForm.Field 𝓘(ℝ, X) X} {A : Set P}
local notation "D" => ℝ × X

local notation "J" => 𝓘(ℝ,X)
variable [Fintype ι] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure] {x : X} {U B : Set X} {r a t : ℝ}
  {p : P → ℝ → X → X → ℝ}
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable (k : IsCompact A) (c : ∀ i, ContDiff ℝ ∞ (fun z : P × X => ((Y z.1 i).val z.2 : X)))
  (b : ∀ l ∈ A, ∀ x, BracketRank (Y l) x)
  (e : ∀ l ∈ A, Evolution ν (Y l) (p l))
include k c b e

theorem delay [Nontrivial X] (u : IsCompact U) (i : U ∈ 𝓝 x)
    (j : 0 < a) (l : 0 < t) :
    ∃ B ∈ 𝓝 x, IsCompact B ∧ B ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ A, ∀ s ∈ Icc a t, LowerMass ν (Y α) U B C s := by
  obtain ⟨d,r,g,p,h⟩ := short k c b e u i
  obtain ⟨n,q⟩ := exists_nat_gt (t/r)
  have f : 0 < (n:ℝ) := (div_pos l p).trans q
  obtain ⟨B,m,k,v,y⟩ := h (a/n) (by positivity)
  have w : 0 < ν.real B := ENNReal.toReal_pos (ν.measure_pos_of_mem_nhds m).ne'
    k.measure_lt_top.ne
  have P (N : ℕ) (e : 0 < N) : ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ A, ∀ s ∈ Icc (a/n) r, LowerMass ν (Y α) U B C (N*s) := by
    induction N with
    | zero => omega
    | succ N ih =>
      by_cases z : N = 0
      · subst N
        exact ⟨d,g,by simpa using y⟩
      obtain ⟨C,j₀,k₀⟩ := ih (by omega)
      refine ⟨d * ν.real B * C,by positivity,fun α hα s hs => ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      have o := (div_pos j f).trans_le hs.1
      exact LowerMass.add k v (by positivity) o g (k₀ α hα _ hs) (y α hα _ hs)
  obtain ⟨C,m₁,z⟩ := P n (by exact_mod_cast f)
  refine ⟨B,m,k,v,C,m₁,fun α hα s hs => ?_⟩
  have R := z α hα (s/n) ⟨div_le_div_of_nonneg_right hs.1 f.le,
    (div_le_iff₀ f).mpr (by linarith [(div_lt_iff₀ p).mp q,hs.2])⟩
  rwa [mul_div_cancel₀ _ f.ne'] at R

end
end LiYau.Varying
