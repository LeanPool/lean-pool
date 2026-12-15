/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Poisson.Shuffle

/-!
# Fixed-pair testing distances

Total variation estimates for the lumped independent block experiment.
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology NNReal
namespace C185Poisson

private theorem tv_triangle {X : Type*} {u v w : X → ℝ}
    (hu : Summable u) (hv : Summable v) (hw : Summable w) :
    tv u w ≤ tv u v + tv v w := by
  have h (x : X) : |u x-w x| ≤ |u x-v x| + |v x-w x| := by
    simpa [sub_add_sub_cancel] using abs_add_le (u x-v x) (v x-w x)
  have hh := ((hu.sub hw).abs).tsum_le_tsum h (((hu.sub hv).abs).add ((hv.sub hw).abs))
  simp only [Summable.tsum_add ((hu.sub hv).abs) ((hv.sub hw).abs)] at hh
  unfold tv
  linarith

private theorem tv_swap {X : Type*} (u v : X → ℝ) : tv u v = tv v u := by
  unfold tv
  congr 1
  apply tsum_congr
  intro i
  exact abs_sub_comm ..

/-- For two specified alternatives, their distance as experiments on retained
histograms converges to the distance of their product Poisson laws. -/
theorem binary_block_distance {ι : Type*} [Fintype ι] {b : ℕ → ℕ}
    {p g : ℕ → ι → ℝ} {r z : ι → ℝ≥0}
    (hb : Tendsto b atTop atTop)
    (hp : ∀ t i, 0 ≤ p t i) (hq : ∀ t, q (p t) ≤ 1)
    (hr : ∀ i, Tendsto (fun t => (b t : ℝ) * p t i) atTop (𝓝 (r i : ℝ)))
    (hg : ∀ t i, 0 ≤ g t i) (hgq : ∀ t, q (g t) ≤ 1)
    (hz : ∀ i, Tendsto (fun t => (b t : ℝ) * g t i) atTop (𝓝 (z i : ℝ))) :
    Tendsto (fun t => tv (trials (b t) (p t)) (trials (b t) (g t))) atTop (𝓝 (tv (pois r) (pois
      z))) := by
  simp_rw [trials_eq_occ]
  have hP := independent_blocks_poisson_tv hb hp hq hr
  have hQ := independent_blocks_poisson_tv hb hg hgq hz
  have hsum := hP.add hQ
  let D := tv (pois r) (pois z)
  have hlo := (tendsto_const_nhds (x := D)).sub hsum
  have hup := (tendsto_const_nhds (x := D)).add hsum
  simp only [add_zero, sub_zero] at hlo hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
  · intro t
    have a := (occ_hasSum (b t) (p t)).summable
    have c := (occ_hasSum (b t) (g t)).summable
    have z' := (pois_hasSum z).summable
    have x := tv_triangle (pois_hasSum r).summable a z'
    have y := tv_triangle a c z'
    rw [tv_swap (pois r) (occ (b t) (p t))] at x
    dsimp [D] at *
    linarith
  · intro t
    have a := (occ_hasSum (b t) (p t)).summable
    have c := (occ_hasSum (b t) (g t)).summable
    have z' := (pois_hasSum z).summable
    have x := tv_triangle a (pois_hasSum r).summable c
    have y := tv_triangle (pois_hasSum r).summable z' c
    rw [tv_swap (pois z)] at y
    dsimp [D] at *
    linarith

end C185Poisson
