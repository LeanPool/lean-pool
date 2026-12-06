/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Poisson.Limit

/-!
# Total variation of block counts

Discrete convergence in total variation for the Poisson count approximation.
-/

@[expose] public section

noncomputable section
open Filter Finset
open scoped Topology NNReal
namespace C185Poisson

/-- Discrete total variation, in the half-L1 convention. -/
def tv {X : Type*} (u v : X → ℝ) := (∑' x, |u x - v x|) / 2

private theorem scheffe {X : Type*} {u : ℕ → X → ℝ} {v : X → ℝ}
    (hu : ∀ n, HasSum (u n) 1) (hv : HasSum v 1)
    (hp : ∀ n x, 0 ≤ u n x) (hq : ∀ x, 0 ≤ v x)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => tv (u n) v) atTop (𝓝 0) := by
  let w (n : ℕ) (x : X) := min (u n x) (v x)
  have hw₀ : ∀ n x, 0 ≤ w n x := fun n x => le_min (hp n x) (hq x)
  have hws : ∀ n, Summable (w n) := fun n =>
    Summable.of_nonneg_of_le (hw₀ n) (fun x => min_le_right ..) hv.summable
  have hwl : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (v x)) := fun x => by
    simpa [w] using (hlim x).min (tendsto_const_nhds (x := v x))
  have hd := tendsto_tsum_of_dominated_convergence hv.summable hwl
    (Eventually.of_forall fun n x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ n x)]
      exact min_le_right ..)
  rw [hv.tsum_eq] at hd
  have heq (n : ℕ) : tv (u n) v = 1 - ∑' x, w n x := by
    have hadd := ((hu n).add hv).sub ((hws n).hasSum.add (hws n).hasSum)
    have hs : HasSum (fun x => |u n x-v x|) (1+1 - ((∑' x, w n x)+(∑' x, w n x))) := by
      convert hadd using 1
      funext x
      dsimp [w]
      rcases le_total (u n x) (v x) with h|h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    rw [tv, hs.tsum_eq]; ring
  simpa only [heq, sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hd

/-- Finite-alphabet marked law of small numbers; no requirement that limiting rates be positive. -/
theorem independent_blocks_poisson_tv {ι : Type*} [Fintype ι] {b : ℕ → ℕ}
    {p : ℕ → ι → ℝ} {r : ι → ℝ≥0}
    (hb : Tendsto b atTop atTop) (hp : ∀ t i, 0 ≤ p t i) (hq : ∀ t, q (p t) ≤ 1)
    (hr : ∀ i, Tendsto (fun t => (b t : ℝ) * p t i) atTop (𝓝 (r i : ℝ))) :
    Tendsto (fun t => tv (occ (b t) (p t)) (pois r)) atTop (𝓝 0) :=
  scheffe (fun _ => occ_hasSum ..) (pois_hasSum r)
    (fun t => occ_nonneg (hp t) (hq t)) (fun _ => ENNReal.toReal_nonneg)
    (occ_pointwise hb hr)

end C185Poisson
