/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMetricDerivation. -/
module

public import LeanPool.LatticeDiracDerivation.Metric.OpticalBridge

/-! Which timing data determine a synchronization convention? -/

@[expose] public section

namespace LeanMetric.Timing
open LeanMetric.Interval LeanMetric.LocalTensor LeanDirac LeanGauge Filter Topology
noncomputable section
variable {S : Type}

/-- One-way time after changing each clock origin by a site-dependent offset. -/
def changeOrigin (t : S → S → ℝ) (offset : S → ℝ) (i j : S) :=
  t i j + offset j - offset i

/-- Sum of the successive leg times including the final return to the starting site. -/
def loopTime (t : S → S → ℝ) (start : S) : List S → S → ℝ
  | [], i => t i start
  | j :: rest, i => t i j + loopTime t start rest j

theorem telescopes (t : S → S → ℝ) (offset : S → ℝ) (s : S) (path : List S) (i : S) :
    loopTime (changeOrigin t offset) s path i =
    loopTime t s path i + offset s - offset i := by
  induction path generalizing i with
  | nil => rfl
  | cons j tail ih => rw [loopTime,loopTime,ih,changeOrigin]; ring

/-- Two-leg loops and triangles based at a single reference suffice.
In the second premise the last leg goes from j back to the base. -/
theorem reconstruct (t u : S → S → ℝ) (s : S)
    (pair : ∀ i, u s i + u i s = t s i + t i s)
    (tri : ∀ i j, u s i + u i j + u j s = t s i + t i j + t j s) :
    u = changeOrigin t (fun i => u s i - t s i) := by
  funext i j
  unfold changeOrigin
  linarith [pair j, tri i j]

theorem all_returns (t u : S → S → ℝ) (s : S) :
    (∀ path, loopTime u s path s = loopTime t s path s) ↔
    ∃ offset, u = changeOrigin t offset := by
  constructor
  · intro eq
    refine ⟨_,reconstruct t u s ?_ ?_⟩
    · intro i; exact eq [i]
    · intro i j
      simpa only [loopTime,add_assoc] using eq [i,j]
  · rintro ⟨offset,rfl⟩ path
    rw [telescopes,add_sub_cancel_right]

/-- A reciprocal representative exists exactly when triangular circuits
take equal times in both directions. -/
theorem reciprocal_iff (t : S → S → ℝ) (s : S) :
    (∃ u, (∀ path, loopTime u s path s = loopTime t s path s) ∧
      ∀ i j, u i j = u j i) ↔
    ∀ i j, t s i + t i j + t j s = t s j + t j i + t i s := by
  constructor
  · rintro ⟨u,eq,sym⟩ i j
    have l := eq [i,j]
    have r := eq [j,i]
    simp only [loopTime] at l r
    linarith [sym i j,sym s i,sym s j]
  · intro tri
    let c (i : S) := (t i s - t s i)/2
    refine ⟨changeOrigin t c,(all_returns ..).mpr ⟨c,rfl⟩,?_⟩
    intro i j
    unfold changeOrigin c
    linarith [tri i j]

/-- All positive splits give the same inferred ruler. -/
theorem split_radar {x z d ε : ℝ} (hx : 0 < x) (hz : 0 < z) (hd : 0 < d)
    (he : |ε| < d / Real.sqrt (fast x z)) :
    let D := d / Real.sqrt (fast x z)
    0 < D+ε ∧ 0 < D-ε ∧ (D+ε = D-ε ↔ ε = 0) ∧
    rangeRatio (Real.sqrt x*((D+ε)+(D-ε))/2) d = spatial x z := by
  intro D
  obtain ⟨l,r⟩ := abs_lt.mp he
  change -D < ε at l
  change ε < D at r
  refine ⟨by linarith,by linarith,⟨fun _ => by linarith,fun _ => by linarith⟩,?_⟩
  rw [show D+ε+(D-ε) = 2*d/Real.sqrt (fast x z) by unfold D; ring]
  exact radar_metric hx hz hd

/-- Any measured squared speed tending to the outer root gives the
same limiting round-trip ruler even for mesh-dependent timing splits. -/
theorem radar_limit {x z d : ℝ} (hx : 0 < x) (hz : 0 < z) (hd : 0 < d)
    {v out back : ℕ → ℝ} (lim : Tendsto v atTop (𝓝 (fast x z)))
    (legs : ∀ᶠ n in atTop, out n + back n = 2 * d / Real.sqrt (v n)) :
    Tendsto (fun n => rangeRatio (Real.sqrt x * (out n + back n) / 2) d)
      atTop (𝓝 (spatial x z)) := by
  have pos : 0 < fast x z := by linarith [(fast_law (x:=x) hz).1]
  have t := ((tendsto_const_nhds (x:=2*d)).div lim.sqrt (Real.sqrt_pos.mpr pos).ne')
  rw [← radar_metric hx hz hd]
  apply ((((t.const_mul (Real.sqrt x)).div_const 2).div_const d).pow 2).congr'
  filter_upwards [legs] with n h
  rw [h]; rfl

/-- Direction independence requires the same limiting mode and the
return-time law. A finite-mesh one-way equality is never used. -/
theorem c19_radar {x z d i j k : ℝ} (hx : 0 < x) (hz : 0 < z) (hd : 0 < d)
    {a e T y out back : ℕ → ℝ} (dir : i ^ 2 + j ^ 2 + k ^ 2 = 1)
    (ha : Tendsto a atTop (𝓝 0))
    (nz : ∀ᶠ n in atTop, a n ≠ 0 ∧ e n ≠ 0 ∧ T n ≠ 0)
    (branch : Tendsto (fun n => y n ^ 2) atTop (𝓝 (fast x z)))
    (legs : ∀ᶠ n in atTop, out n + back n = 2 * d / Real.sqrt
      ((T n * y n / (T n * e n) / (a n / pitch (a n) (e n) i j k)) ^ 2)) :
    Tendsto (fun n => rangeRatio (Real.sqrt x * (out n + back n) / 2) d)
      atTop (𝓝 (spatial x z)) :=
  radar_limit hx hz hd (speedLimitEventually dir ha nz branch) legs

end
end LeanMetric.Timing
