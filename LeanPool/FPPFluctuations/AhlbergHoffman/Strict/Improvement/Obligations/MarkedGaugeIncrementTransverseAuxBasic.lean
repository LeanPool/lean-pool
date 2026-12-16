/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExteriorProjectionAuxBasic

/-!
# Helpers for `markedGauge_increment_transverse`: the geometry of the two tubes

Source: Part V, Lemma 4.2, (4.4). All points are in scaled space and are read in the `(A, B)`
coordinates `ξ = abCoord g`.

* `tube`: the radius-`11` tube of a copy over a window of levels.
* `region`: the region `J = (T_X ∩ U_x) ∪ (T_Y ∩ U_y)` of the paper, the union of the gauge windows
of the two cuts cut
  down to the tubes of the two copies over the levels `[i - 6, i + 101]`.
* `tube_near_subset`: the tubes of the near trip lie in `J`.
* `region_subset_ball`: `J` lies in the `(A, B)` ball of radius `45` about the nominal point of the
`A`-copy.
* `region_inter_tubeA`, `region_inter_tubeB`: the trace of `J` on the tube of a copy is the trace of
its own window,
  because the tubes of the two transverse copies meet only near the crossing.
* `exists_crossing`: the nominal lines of an `A`-copy and a `B`-copy at nearby cuts cross, at
parameters within four of
  the cut levels.
-/

@[expose] public section

open Set
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux (coord_sub coord_smul coord_injective
  abCoord_le)
open AhlbergHoffman.Strict.Improvement.ExteriorProjectionAux (coord_add coord_copyNominal_nominal
  coord_copyNominal_sub copyParameterAt_copyNominal)

namespace AhlbergHoffman.Strict.Improvement.MarkedGaugeIncrementTransverseAux

variable {μ : PlaneNorm} {f : FlatFace μ} {Λ : Type}

/-- The radius-`11` tube of a copy over the nominal levels `[lo, hi]`. -/
def tube (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (lo hi : ℝ) : Set Plane :=
  {y : Plane | ∃ t ∈ Icc lo hi, ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n c t)‖ ≤ 11}

/-- The region `J = (T_X ∩ U_x) ∪ (T_Y ∩ U_y)`. -/
noncomputable def region (g : RoadGeometry f) (n : ℕ+) (cA cB : RoadCopy Λ)
    (i i' : ℤ) : Set Plane :=
  (tube g n cA ((i : ℝ) - 6) ((i : ℝ) + 101) ∩ gaugeWindow g n cA i) ∪
    (tube g n cB ((i' : ℝ) - 6) ((i' : ℝ) + 101) ∩ gaugeWindow g n cB i')

/-- The `(A, B)` norm is subadditive. -/
theorem norm_coord_add_le (g : RoadGeometry f) (x y : Plane) :
    ‖abCoord g (x + y)‖ ≤ ‖abCoord g x‖ + ‖abCoord g y‖ := by
  have h : abCoord g (x + y) = abCoord g x + abCoord g y := funext fun k => coord_add g x y k
  rw [h]
  exact norm_add_le _ _

/-- A coordinate is at most the `(A, B)` norm. -/
theorem abs_coord_le_norm (g : RoadGeometry f) (x : Plane) (k : Fin 2) :
    |abCoord g x k| ≤ ‖abCoord g x‖ := by
  have := norm_le_pi_norm (abCoord g x) k
  rwa [Real.norm_eq_abs] at this

/-- A point of a tube is within `44 / 3` in each `(A, B)` coordinate of a nominal point of the copy.
-/
theorem coord_tube_le {g : RoadGeometry f} {n : ℕ+} {c : RoadCopy Λ} {lo hi : ℝ} {y : Plane}
    (hy : y ∈ tube g n c lo hi) :
    ∃ t ∈ Icc lo hi, ∀ k : Fin 2, |abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c t) k| ≤
      44 / 3 := by
  obtain ⟨t, ht, h⟩ := hy
  refine ⟨t, ht, fun k => ?_⟩
  have := abCoord_le g ((1 / (n : ℝ)) • y - copyNominal g n c t) k
  linarith

/-- Two nominal points of a copy differ by at most the difference of their levels in each
coordinate.
-/
theorem coord_nominal_le (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (t t' : ℝ) (k : Fin 2) :
    |abCoord g (copyNominal g n c t - copyNominal g n c t') k| ≤ |t - t'| := by
  rw [coord_copyNominal_nominal, abs_mul]
  have h : |(cond c.isB ![(0 : ℝ), 1] ![1, 0]) k| ≤ 1 := by
    cases c.isB <;> fin_cases k <;> simp
  exact mul_le_of_le_one_right (abs_nonneg _) h

/-- The second coordinate does not move along an `A`-copy. -/
theorem coord_nominal_A1 (g : RoadGeometry f) (n : ℕ+) {c : RoadCopy Λ} (hc : c.isB = false) (t t'
  : ℝ) :
    abCoord g (copyNominal g n c t - copyNominal g n c t') 1 = 0 := by
  rw [coord_copyNominal_nominal, hc]
  simp

/-- The first coordinate does not move along a `B`-copy. -/
theorem coord_nominal_B0 (g : RoadGeometry f) (n : ℕ+) {c : RoadCopy Λ} (hc : c.isB = true) (t t' :
  ℝ) :
    abCoord g (copyNominal g n c t - copyNominal g n c t') 0 = 0 := by
  rw [coord_copyNominal_nominal, hc]
  simp

/-- The first coordinate moves at unit speed along an `A`-copy. -/
theorem coord_nominal_A0 (g : RoadGeometry f) (n : ℕ+) {c : RoadCopy Λ} (hc : c.isB = false) (t t'
  : ℝ) :
    abCoord g (copyNominal g n c t - copyNominal g n c t') 0 = t - t' := by
  rw [coord_copyNominal_nominal, hc]
  simp

/-- The second coordinate moves at unit speed along a `B`-copy. -/
theorem coord_nominal_B1 (g : RoadGeometry f) (n : ℕ+) {c : RoadCopy Λ} (hc : c.isB = true) (t t' :
  ℝ) :
    abCoord g (copyNominal g n c t - copyNominal g n c t') 1 = t - t' := by
  rw [coord_copyNominal_nominal, hc]
  simp

/-- The tubes of the near trip lie in the window of the cut and in the tube over the levels `[i - 6,
i + 101]`.
-/
theorem tube_near_subset (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (i : ℤ) (tc : ℝ)
    (htc : |(i : ℝ) - tc| ≤ 4) :
    tube g n c (min (i : ℝ) (tc - 1) - 1) (max (i : ℝ) (tc + 1) + 1) ⊆
      tube g n c ((i : ℝ) - 6) ((i : ℝ) + 101) ∩ gaugeWindow g n c i := by
  intro y hy
  obtain ⟨t, ht, hc⟩ := coord_tube_le hy
  obtain ⟨h1, h2⟩ := abs_le.1 htc
  have hmin : (i : ℝ) - 5 ≤ min (i : ℝ) (tc - 1) := le_min (by linarith) (by linarith)
  have hmax : max (i : ℝ) (tc + 1) ≤ (i : ℝ) + 5 := max_le (by linarith) (by linarith)
  have hlo : (i : ℝ) - 6 ≤ t := by linarith [ht.1]
  have hhi : t ≤ (i : ℝ) + 6 := by linarith [ht.2]
  refine ⟨?_, ?_⟩
  · obtain ⟨t', ht', h'⟩ := hy
    exact ⟨t', ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, h'⟩
  · change ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c i)‖ ≤ 40
    have e : (1 / (n : ℝ)) • y - copyNominal g n c i =
        ((1 / (n : ℝ)) • y - copyNominal g n c t) + (copyNominal g n c t - copyNominal g n c i) :=
          by abel
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => ?_
    rw [Real.norm_eq_abs, e, coord_add]
    have h3 := coord_nominal_le g n c t i k
    have h4 := hc k
    have h5 : |t - i| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
    have h6 := abs_add_le (abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c t) k)
      (abCoord g (copyNominal g n c t - copyNominal g n c i) k)
    linarith

/-- The region `J` lies in the `(A, B)` ball of radius `45` about the nominal point of the `A`-copy
at level `i`.
-/
theorem region_subset_ball (g : RoadGeometry f) (n : ℕ+) (cA cB : RoadCopy Λ) (i i' : ℤ)
    (hnear : ‖abCoord g (copyNominal g n cB i' - copyNominal g n cA i)‖ ≤ 4) :
    ∀ y ∈ region g n cA cB i i', ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n cA i)‖ ≤ 45 := by
  rintro y (⟨-, hy⟩ | ⟨-, hy⟩)
  · have hy' : ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n cA i)‖ ≤ 40 := hy
    linarith
  · have hy' : ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n cB i')‖ ≤ 40 := hy
    have e : (1 / (n : ℝ)) • y - copyNominal g n cA i =
        ((1 / (n : ℝ)) • y - copyNominal g n cB i') + (copyNominal g n cB i' - copyNominal g n cA
          i) := by abel
    rw [e]
    have := norm_coord_add_le g ((1 / (n : ℝ)) • y - copyNominal g n cB i')
      (copyNominal g n cB i' - copyNominal g n cA i)
    linarith

/-- A point on the tube of an `A`-copy and the tube of a `B`-copy lies in the window of the
`A`-copy.
-/
theorem cross_window_A (g : RoadGeometry f) (n : ℕ+) (cA cB : RoadCopy Λ) (i i' : ℤ)
    (hcA : cA.isB = false) (hcB : cB.isB = true)
    (hnear : ‖abCoord g (copyNominal g n cB i' - copyNominal g n cA i)‖ ≤ 4)
    {lo hi lo' hi' : ℝ} {y : Plane} (hyA : y ∈ tube g n cA lo hi) (hyB : y ∈ tube g n cB lo' hi') :
    y ∈ gaugeWindow g n cA i := by
  obtain ⟨t, -, hA⟩ := coord_tube_le hyA
  obtain ⟨t', -, hB⟩ := coord_tube_le hyB
  change ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n cA i)‖ ≤ 40
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => ?_
  rw [Real.norm_eq_abs]
  have hn := abs_coord_le_norm g (copyNominal g n cB i' - copyNominal g n cA i) k
  fin_cases k
  · have e : (1 / (n : ℝ)) • y - copyNominal g n cA i =
        (((1 / (n : ℝ)) • y - copyNominal g n cB t') + (copyNominal g n cB t' - copyNominal g n cB
          i')) +
          (copyNominal g n cB i' - copyNominal g n cA i) := by abel
    simp only [Fin.zero_eta, Fin.isValue] at hn hA hB ⊢
    rw [e, coord_add, coord_add, coord_nominal_B0 g n hcB, add_zero]
    have h4 := hB 0
    have h6 := abs_add_le (abCoord g ((1 / (n : ℝ)) • y - copyNominal g n cB t') 0)
      (abCoord g (copyNominal g n cB i' - copyNominal g n cA i) 0)
    linarith
  · have e : (1 / (n : ℝ)) • y - copyNominal g n cA i =
        ((1 / (n : ℝ)) • y - copyNominal g n cA t) + (copyNominal g n cA t - copyNominal g n cA i)
          := by abel
    simp only [Fin.mk_one, Fin.isValue] at hn hA hB ⊢
    rw [e, coord_add, coord_nominal_A1 g n hcA, add_zero]
    have h4 := hA 1
    linarith

/-- A point on the tube of an `A`-copy and the tube of a `B`-copy lies in the window of the
`B`-copy.
-/
theorem cross_window_B (g : RoadGeometry f) (n : ℕ+) (cA cB : RoadCopy Λ) (i i' : ℤ)
    (hcA : cA.isB = false) (hcB : cB.isB = true)
    (hnear : ‖abCoord g (copyNominal g n cB i' - copyNominal g n cA i)‖ ≤ 4)
    {lo hi lo' hi' : ℝ} {y : Plane} (hyA : y ∈ tube g n cA lo hi) (hyB : y ∈ tube g n cB lo' hi') :
    y ∈ gaugeWindow g n cB i' := by
  obtain ⟨t, -, hA⟩ := coord_tube_le hyA
  obtain ⟨t', -, hB⟩ := coord_tube_le hyB
  change ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n cB i')‖ ≤ 40
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => ?_
  rw [Real.norm_eq_abs]
  have hn := abs_coord_le_norm g (copyNominal g n cB i' - copyNominal g n cA i) k
  fin_cases k
  · have e : (1 / (n : ℝ)) • y - copyNominal g n cB i' =
        ((1 / (n : ℝ)) • y - copyNominal g n cB t') + (copyNominal g n cB t' - copyNominal g n cB
          i') := by abel
    simp only [Fin.zero_eta, Fin.isValue] at hn hA hB ⊢
    rw [e, coord_add, coord_nominal_B0 g n hcB, add_zero]
    have h4 := hB 0
    linarith
  · have e : (1 / (n : ℝ)) • y - copyNominal g n cB i' =
        (((1 / (n : ℝ)) • y - copyNominal g n cA t) + (copyNominal g n cA t - copyNominal g n cA
          i)) -
          (copyNominal g n cB i' - copyNominal g n cA i) := by abel
    simp only [Fin.mk_one, Fin.isValue] at hn hA hB ⊢
    rw [e, coord_sub, coord_add, coord_nominal_A1 g n hcA, add_zero]
    have h4 := hA 1
    have h6 := abs_sub (abCoord g ((1 / (n : ℝ)) • y - copyNominal g n cA t) 1)
      (abCoord g (copyNominal g n cB i' - copyNominal g n cA i) 1)
    linarith

/-- The trace of `J` on a tube of the `A`-copy through the levels `[i - 1, i + 101]` is the trace of
the window.
-/
theorem region_inter_tubeA (g : RoadGeometry f) (n : ℕ+) (cA cB : RoadCopy Λ) (i i' : ℤ)
    (hcA : cA.isB = false) (hcB : cB.isB = true)
    (hnear : ‖abCoord g (copyNominal g n cB i' - copyNominal g n cA i)‖ ≤ 4) :
    region g n cA cB i i' ∩ tube g n cA ((i : ℝ) - 1) ((i : ℝ) + 100 + 1) =
      gaugeWindow g n cA i ∩ tube g n cA ((i : ℝ) - 1) ((i : ℝ) + 100 + 1) := by
  ext y
  constructor
  · rintro ⟨(⟨-, hy⟩ | ⟨hyB, -⟩), hyA⟩
    · exact ⟨hy, hyA⟩
    · exact ⟨cross_window_A g n cA cB i i' hcA hcB hnear hyA hyB, hyA⟩
  · rintro ⟨hy, hyA⟩
    refine ⟨Or.inl ⟨?_, hy⟩, hyA⟩
    obtain ⟨t, ht, h⟩ := hyA
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h⟩

/-- The trace of `J` on a tube of the `B`-copy through the levels `[i' - 1, i' + 101]` is the trace
of its window.
-/
theorem region_inter_tubeB (g : RoadGeometry f) (n : ℕ+) (cA cB : RoadCopy Λ) (i i' : ℤ)
    (hcA : cA.isB = false) (hcB : cB.isB = true)
    (hnear : ‖abCoord g (copyNominal g n cB i' - copyNominal g n cA i)‖ ≤ 4) :
    region g n cA cB i i' ∩ tube g n cB ((i' : ℝ) - 1) ((i' : ℝ) + 100 + 1) =
      gaugeWindow g n cB i' ∩ tube g n cB ((i' : ℝ) - 1) ((i' : ℝ) + 100 + 1) := by
  ext y
  constructor
  · rintro ⟨(⟨hyA, -⟩ | ⟨-, hy⟩), hyB⟩
    · exact ⟨cross_window_B g n cA cB i i' hcA hcB hnear hyA hyB, hyB⟩
    · exact ⟨hy, hyB⟩
  · rintro ⟨hy, hyB⟩
    refine ⟨Or.inr ⟨?_, hy⟩, hyB⟩
    obtain ⟨t, ht, h⟩ := hyB
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h⟩

/-- The nominal lines of an `A`-copy and a `B`-copy at nearby cuts cross, at nominal parameters
within four of the
levels of the cuts. -/
theorem exists_crossing (g : RoadGeometry f) (n : ℕ+) (cA cB : RoadCopy Λ) (i i' : ℤ)
    (hcA : cA.isB = false) (hcB : cB.isB = true)
    (hnear : ‖abCoord g (copyNominal g n cB i' - copyNominal g n cA i)‖ ≤ 4) :
    ∃ o : Plane, (∃ t : ℝ, copyNominal g n cA t = o) ∧ (∃ t : ℝ, copyNominal g n cB t = o) ∧
      |(i : ℝ) - copyParameterAt g n cA o| ≤ 4 ∧ |(i' : ℝ) - copyParameterAt g n cB o| ≤ 4 := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = abCoord g (copyNominal g n cB i' - copyNominal g n cA i) 0 :=
  ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = abCoord g (copyNominal g n cB i' - copyNominal g n cA i) 1 :=
  ⟨_, rfl⟩
  have h0 : |e₀| ≤ 4 := by
    rw [he₀]
    exact (abs_coord_le_norm g _ 0).trans hnear
  have h1 : |e₁| ≤ 4 := by
    rw [he₁]
    exact (abs_coord_le_norm g _ 1).trans hnear
  have hoB : copyNominal g n cB ((i' : ℝ) - e₁) = copyNominal g n cA ((i : ℝ) + e₀) := by
    have h : copyNominal g n cB ((i' : ℝ) - e₁) - copyNominal g n cA (i : ℝ) =
        copyNominal g n cA ((i : ℝ) + e₀) - copyNominal g n cA (i : ℝ) := by
      refine coord_injective g (funext fun k => ?_)
      have e : copyNominal g n cB ((i' : ℝ) - e₁) - copyNominal g n cA (i : ℝ) =
          (copyNominal g n cB ((i' : ℝ) - e₁) - copyNominal g n cB (i' : ℝ)) +
            (copyNominal g n cB (i' : ℝ) - copyNominal g n cA (i : ℝ)) := by abel
      rw [e, coord_add]
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue]
        rw [coord_nominal_B0 g n hcB, coord_nominal_A0 g n hcA, ← he₀]
        ring
      · simp only [Fin.mk_one, Fin.isValue]
        rw [coord_nominal_B1 g n hcB, coord_nominal_A1 g n hcA, ← he₁]
        ring
    exact sub_left_inj.1 h
  refine ⟨copyNominal g n cA ((i : ℝ) + e₀), ⟨_, rfl⟩, ⟨(i' : ℝ) - e₁, hoB⟩, ?_, ?_⟩
  · rw [copyParameterAt_copyNominal]
    have : (i : ℝ) - ((i : ℝ) + e₀) = -e₀ := by ring
    rw [this, abs_neg]
    exact h0
  · rw [← hoB, copyParameterAt_copyNominal]
    have : (i' : ℝ) - ((i' : ℝ) - e₁) = e₁ := by ring
    rw [this]
    exact h1

end AhlbergHoffman.Strict.Improvement.MarkedGaugeIncrementTransverseAux
