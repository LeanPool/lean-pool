/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Segments.Selection

/-! # Congruence of segment data across paths -/

@[expose] public section

namespace Halving.Segments

open Finset Real

noncomputable section

namespace FlagTree

variable {Ω : Type*} [Fintype Ω] (T : FlagTree Ω) {β : Type*} (P : Ω → β)

open scoped Classical in
theorem mc_congr (τ : Ω → ℕ) (lam0 : ℝ) (good : ℕ → Ω → Prop) {p : ℕ} {ω ω' : Ω}
    (h : T.key p ω' = T.key p ω) {i : ℕ} (hi : i ≤ p + 1) :
    (T.pathOf τ lam0 good ω').mc i = (T.pathOf τ lam0 good ω).mc i := by
  unfold PathData.mc
  congr 1
  apply filter_congr
  intro k hk
  change lam0 ≤ T.sb k ω' ↔ lam0 ≤ T.sb k ω
  rw [T.sb_congr (T.key_eq_of_le (show k ≤ p by have := mem_range.1 hk; omega) h)]

open scoped Classical in
theorem sel_congr (τ : Ω → ℕ) (hτ : T.IsStop τ) (lam0 : ℝ) (good : ℕ → Ω → Prop)
    (hgoodc : ∀ i ω ω', ω' ∈ T.cellP P i ω → (good i ω' ↔ good i ω))
    {p : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P p ω) (K B : ℕ) (g ν Λ : ℝ) :
    (T.pathOf τ lam0 good ω').Sel K B g ν Λ p ↔ (T.pathOf τ lam0 good ω).Sel K B g ν Λ p := by
  have hk : T.key p ω' = T.key p ω := ((T.mem_cellP P).1 h).2
  have hg : ∀ i ≤ p, (good i ω' ↔ good i ω) := fun i hi => hgoodc i ω ω' (T.cellP_mono P hi ω h)
  have hmc : ∀ i ≤ p + 1, (T.pathOf τ lam0 good ω').mc i = (T.pathOf τ lam0 good ω).mc i :=
    fun i hi => T.mc_congr τ lam0 good hk hi
  have hitv : (T.pathOf τ lam0 good ω').itv K p = (T.pathOf τ lam0 good ω).itv K p := by
    unfold PathData.itv
    apply filter_congr
    intro i hi
    rw [hmc p (by omega), hmc (i + 1) (by have := mem_range.1 hi; omega)]
  have hlt : ∀ i ∈ (T.pathOf τ lam0 good ω).itv K p, i < p := fun i hi =>
    ((PathData.mem_itv _).1 hi).1
  have hinfo : (T.pathOf τ lam0 good ω').itvInfo K p = (T.pathOf τ lam0 good ω).itvInfo K p := by
    unfold PathData.itvInfo
    rw [hitv]
    refine sum_congr rfl fun i hi => ?_
    exact T.J_congr (T.key_eq_of_le (show i + 1 ≤ p from hlt i hi) hk)
  have hgf : ((T.pathOf τ lam0 good ω').itv K p).filter (T.pathOf τ lam0 good ω').good =
      ((T.pathOf τ lam0 good ω).itv K p).filter (T.pathOf τ lam0 good ω).good := by
    rw [hitv]
    exact filter_congr fun i hi => hg i (hlt i hi).le
  have hunc : ∀ F, (T.pathOf τ lam0 good ω').uncov K B p F =
      (T.pathOf τ lam0 good ω).uncov K B p F := by
    intro F
    unfold PathData.uncov
    rw [hitv]
    exact filter_congr fun i hi => and_congr_left' (hg i (hlt i hi).le)
  have hcov : (T.pathOf τ lam0 good ω').Cover K B ν Λ p ↔
      (T.pathOf τ lam0 good ω).Cover K B ν Λ p := by
    unfold PathData.Cover
    simp only [hitv, hinfo, hunc]
  unfold PathData.Sel
  rw [hgf, hinfo, hcov, hmc p (by omega)]
  exact and_congr (hτ p ω ω' hk) (and_congr_left' (hg p le_rfl))

open scoped Classical in
theorem nM_le (τ : Ω → ℕ) (Θ : ℝ) (hΘ : 0 ≤ Θ) (hthr : ∀ ω i, i < τ ω → (2 : ℝ) ^ (-Θ) < T.cm i ω)
    (lam0 : ℝ) (hlam0 : 0 < lam0) (hlam01 : lam0 < 1) (good : ℕ → Ω → Prop) (ω : Ω) :
    ((T.pathOf τ lam0 good ω).nM : ℝ) ≤ Θ / (-logb 2 (1 - lam0)) + 1 := by
  have h := T.count_balanced_le τ Θ hΘ hthr lam0 hlam0 hlam01 ω
  rw [sum_boole] at h
  exact h

end FlagTree
end

end Halving.Segments
