/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Pages

/-! # The optimal coefficient for the explicit Euclidean book kernel -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
variable {x y : Page d}

theorem HasLY.spine_bound (L : HasLY d N A δ) (p : 2 ≤ N) (a : 0 ≤ r) :
    dim d * δ / 2 + (threshold N - δ) / 4 * r^2 ≤ A := by
  let x : Page d := (0,r)
  let y : Page d := (0,0)
  have h : Tendsto (fun s : ℝ => ((0:Base d),s)) (𝓝[>] 0) (𝓝 y) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have b := (score_continuous δ p one_pos (x := x) (y := y) a le_rfl).tendsto.comp h
  have e := le_of_tendsto b (show ∀ᶠ s in 𝓝[>] (0:ℝ),
      score d N true δ 1 x.2 s (‖(0:Base d)-x.1‖^2) ≤ A from
    eventually_mem_nhdsWithin.mono fun s hs => L.on_page p one_pos (x := x) a (0,s) hs)
  refine le_trans (le_of_eq ?_) e
  simp [score,x,y,gap,adjust,q_zero p,threshold]
  ring

theorem HasLY.necessary (L : HasLY d N A δ) (p : 2 ≤ N) : threshold N ≤ δ := by
  by_contra! h
  have k : 0 < (threshold N - δ)/4 := by linarith
  let M := (A - dim d * δ/2) / ((threshold N - δ)/4)
  have e := L.spine_bound p (Real.sqrt_nonneg (|M|+1))
  rw [Real.sq_sqrt (by positivity)] at e
  have b : M < |M|+1 := (le_abs_self M).trans_lt (lt_add_one _)
  unfold M at b
  rw [div_lt_iff₀ k] at b
  unfold M at e
  linarith

theorem coefficient_iff (d : ℕ) (p : 2 ≤ N) (δ : ℝ) :
    (∃ A > 0, HasLY d N A δ) ↔ threshold N ≤ δ := by
  constructor
  · rintro ⟨_,_,L⟩
    exact L.necessary p
  exact fun e => ⟨_,cost_pos d p e,sufficient d p e⟩

/-- Proposition euclidean-books in the pagewise gradient formulation. -/
theorem optimal (d : ℕ) (p : 2 ≤ N) :
    IsLeast {δ : ℝ | ∃ A : ℝ, HasLY d N A δ} (((N:ℝ)-1)^2) := by
  refine ⟨⟨_,sufficient d p le_rfl⟩,?_⟩
  rintro δ ⟨A,h⟩
  exact h.necessary p

end
end LiYau.Book
