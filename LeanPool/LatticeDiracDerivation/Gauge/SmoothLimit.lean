/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.Gauge.Maxwell
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Consistency of the lattice Maxwell operator on smooth samples -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

open Filter Set

/-- On each coordinate plane, s moves backward along the outer derivative,
t forward along the inner one. Allow the two directions to coincide. -/
structure Slice where
  /-- Potential on a two-parameter slice. -/
  f : ℝ → ℝ → ℝ
  /-- First partial derivative in the first coordinate. -/
  ds : ℝ → ℝ → ℝ
  /-- Derivative of the first partial in the second coordinate. -/
  dst : ℝ → ℝ → ℝ
  /-- Differentiability in the first variable. -/
  first : ∀ s t, HasDerivAt (fun u => f u t) (ds s t) s
  /-- Differentiability of the partial in the second variable. -/
  second : ∀ s t, HasDerivAt (ds s) (dst s t) t
  /-- Continuity of the mixed partial at the base point. -/
  regular : ContinuousAt (fun p : ℝ × ℝ => dst p.1 p.2) (0,0)

/-- Mixed backward-forward difference quotient on a slice. -/
def rect (p : Slice) (h : ℝ) :=
  ((p.f 0 h - p.f 0 0)/h - (p.f (-h) h - p.f (-h) 0)/h)/h

theorem rectangle_mvt (p : Slice) (h : ℝ) (hp : 0 < h) :
    ∃ s ∈ Ioo (-h) 0, ∃ t ∈ Ioo 0 h, p.dst s t = rect p h := by
  let g (s : ℝ) := (p.f s h - p.f s 0)/h
  let dg (s : ℝ) := (p.ds s h - p.ds s 0)/h
  have hg (s : ℝ) : HasDerivAt g (dg s) s :=
    ((p.first s h).sub (p.first s 0)).div_const h
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope g dg (neg_neg_of_pos hp)
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  obtain ⟨t,ht,d⟩ := exists_hasDerivAt_eq_slope (p.ds s) (p.dst s) hp
    (fun x _ => (p.second s x).continuousAt.continuousWithinAt) (fun x _ => p.second s x)
  refine ⟨s,hs,t,ht,?_⟩
  rw [sub_zero] at d
  rw [zero_sub, neg_neg] at e
  exact d.trans e

theorem rect_limit (p : Slice) (h : ℕ → ℝ) (hp : ∀ n, 0 < h n)
    (hz : Tendsto h atTop (nhds 0)) :
    Tendsto (fun n => rect p (h n)) atTop (nhds (p.dst 0 0)) := by
  choose s hs t ht he using fun n => rectangle_mvt p (h n) (hp n)
  have sn : Tendsto s atTop (nhds 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hz.neg : Tendsto (fun n => -h n) atTop (nhds 0)) tendsto_const_nhds
      (fun n => (hs n).1.le) (fun n => (hs n).2.le)
  have tn : Tendsto t atTop (nhds 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hz (fun n => (ht n).1.le) (fun n => (ht n).2.le)
  exact (p.regular.tendsto.comp (sn.prodMk_nhds tn)).congr' (Eventually.of_forall he)

/-- Four sample identities, with no assumption on the convergence of derivatives. -/
structure Samples (p : Slice) (a : Site4 → ℝ) (x : Site4) (h : ℝ) (i k : Axis) : Prop where
  /-- Sample at the base point. -/
  origin : a x = p.f 0 0
  /-- Sample after one positive step. -/
  forward : a (x + step k) = p.f 0 h
  /-- Sample after one negative step. -/
  backward : a (x - step i) = p.f (-h) 0
  /-- Sample at the opposite corner. -/
  diagonal : a (x - step i + step k) = p.f (-h) h

theorem sampled_term (h : ℝ) (a : Potential) (x : Site4) (i j : Axis) (p q : Slice)
    (hp : Samples p (a j) x h i i) (hq : Samples q (a i) x h i j) :
    divergenceTerm h a j x i = eta i * eta j * (rect p h - rect q h) := by
  unfold divergenceTerm field D rect
  rw [hp.forward, hp.origin, hp.diagonal, hp.backward,
    hq.forward, hq.origin, hq.diagonal, hq.backward]
  ring

/-- For samples on a common smooth potential, stationarity implies the sourced
Maxwell equation at the observation point, in contravariant components. -/
theorem smooth_maxwell (h : ℕ → ℝ) (hp : ∀ n, 0 < h n) (hz : Tendsto h atTop (nhds 0))
    (a : ℕ → Potential) (x : ℕ → Site4) (j : Axis) (p q : Axis → Slice)
    (sp : ∀ i n, Samples (p i) (a n j) (x n) (h n) i i)
    (sq : ∀ i n, Samples (q i) (a n i) (x n) (h n) i j)
    (source : ℕ → ℝ) (current : ℝ) (hs : Tendsto source atTop (nhds current))
    (he : ∀ n, HasDerivAt (localAction (h n) (a n) j (x n) (source n)) 0 0) :
    ∑ i, eta i * eta j * ((p i).dst 0 0 - (q i).dst 0 0) = current := by
  apply maxwell_limit h a j x source current _ he hs
  intro i
  exact (((rect_limit (p i) h hp hz).sub (rect_limit (q i) h hp hz)).const_mul
    (eta i * eta j)).congr' (Eventually.of_forall fun n =>
      (sampled_term _ _ _ _ _ _ _ (sp i n) (sq i n)).symm)

end
end LeanGauge
