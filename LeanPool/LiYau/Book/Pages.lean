/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanPool.LiYau.Book.Upper

/-! # The a.e. Li–Yau inequality with respect to Lebesgue measure on each page -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
variable {x y : Page d}

/-- The open half-space forming the interior of a page. -/
def openPage (d : ℕ) := {y : Page d | 0 < y.2}

theorem isOpen_page (d : ℕ) : IsOpen (openPage d) := isOpen_lt continuous_const continuous_snd

/-- All base points, including the spine. The target variable is tested
almost everywhere for Lebesgue measure on every page. -/
def HasLY (d N : ℕ) (A δ : ℝ) : Prop :=
  ∀ t > 0, ∀ (i : Fin N) (x : Page d), 0 ≤ x.2 → ∀ j : Fin N,
    ∀ᵐ y ∂volume.restrict (openPage d), energy (fun z => log (kernel t i x j z)) y ≤
      δ * (deriv (fun u => kernel u i x j y) t / kernel t i x j y) + A/t

theorem sufficient (d : ℕ) (p : 2 ≤ N) (e : threshold N ≤ δ) : HasLY d N (cost d N δ) δ := by
  intro t h i x a j
  filter_upwards [ae_restrict_mem (isOpen_page d).measurableSet] with y b
  have l : 0 < y.2 := b
  exact (criterion (decide (i = j)) p h a l.le).mpr
    (score_bound d _ p e h a l.le (sq_nonneg _))

theorem score_continuous (δ : ℝ) (p : 2 ≤ N) (h : 0 < t) (a : 0 ≤ x.2) (b : 0 ≤ y.2) :
    ContinuousAt (fun z : Page d => score d N true δ t x.2 z.2 (‖z.1-x.1‖^2)) y := by
  have i := (positive p (div_nonneg (mul_nonneg a b) h.le)).ne'
  simp only [score,adjust,ite_true,gap,q]
  fun_prop (disch := first | exact i | positivity)

theorem HasLY.on_page (L : HasLY d N A δ) (p : 2 ≤ N) (h : 0 < t) (a : 0 ≤ x.2) :
    ∀ y ∈ openPage d, score d N true δ t x.2 y.2 (‖y.1-x.1‖^2) ≤ A := by
  let i : Fin N := ⟨0,by omega⟩
  let F (z : Page d) := score d N true δ t x.2 z.2 (‖z.1-x.1‖^2)
  have c : ContinuousOn F (openPage d) := fun y hy =>
    (score_continuous δ p h a (show 0 < y.2 from hy).le).continuousWithinAt
  have w : (fun y => min (F y) A) =ᵐ[volume.restrict (openPage d)] F := by
    filter_upwards [L t h i x a i,ae_restrict_mem (isOpen_page d).measurableSet] with y e b
    simp only [kernel,decide_true] at e
    exact min_eq_left ((criterion true p h a (show 0 < y.2 from b).le).mp e)
  intro y j
  exact (Measure.eqOn_of_ae_eq w (fun z hz => ((score_continuous δ p h a (show 0
    < z.2 from hz).le).min continuousAt_const).mono_left nhdsWithin_le_nhds) c
    (by rw [(isOpen_page d).interior_eq];exact subset_closure) j).symm.trans_le (min_le_right _ _)

end
end LiYau.Book
