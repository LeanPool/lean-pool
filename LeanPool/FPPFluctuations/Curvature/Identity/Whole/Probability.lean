/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Probability
import LeanPool.FPPFluctuations.Curvature.Found.Predicates.Probability

/-! A polynomial union bound over the intervals and initial sites used in l:whole. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The ceiling in the number of response layers fits in the test horizon. -/
theorem whole_respLayers_bound {k : ℕ} (hk : 2 ≤ k) {ζ : ℝ} (hζ : ζ < 1 / 100) :
    2 * (respLayers ζ k : ℝ) * (k : ℝ) ^ 19 ≤
      4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by
  let L : ℝ := (k : ℝ) ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hn : 1 ≤ n := one_le_pow₀ hk₁
  have hL : 0 < L := by dsimp [L]; positivity
  have hpow : n ^ (1 + ζ) ≤ n ^ (101 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hLn : L ≤ n := pow_le_pow_right₀ hk₁ (by decide)
  have hn' : n ≤ n ^ (101 / 100 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (show (1 : ℝ) ≤ 101 / 100 by norm_num)
  have hceil : (respLayers ζ k : ℝ) < n ^ (1 + ζ) / L + 1 := by
    unfold respLayers
    exact Nat.ceil_lt_add_one (by positivity)
  have hh := mul_lt_mul_of_pos_right hceil hL
  rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at hh
  change 2 * (respLayers ζ k : ℝ) * L ≤ 4 * n ^ (101 / 100 : ℝ)
  linarith only [hh, hpow, hLn, hn']

private theorem whole_test_mem_window {k : ℕ} (hk : 2 ≤ k) {ζ : ℝ} (hζ : ζ < 1 / 100)
    {a b y : ℤ} (ha : 0 ≤ a) (hab : a < b)
    (hb : (b * (k ^ 19) : ℝ) ≤ 2 * respLayers ζ k * (k ^ 19))
    (hy : |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3) :
    (a, vtx b y) ∈ endsWindow (k ^ 20) := by
  classical
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := hk; omega)
  have hn : 1 ≤ (k : ℝ) ^ 20 := one_le_pow₀ hk₁
  have hL : 1 ≤ (k : ℝ) ^ 19 := one_le_pow₀ hk₁
  have hb₀ : (0 : ℝ) ≤ b := by exact_mod_cast (ha.trans hab.le)
  have hpow : ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) ≤ ((k : ℝ) ^ 20) ^ 2 := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ 20) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hb' : (b : ℝ) ≤ ((k : ℝ) ^ 20) ^ 4 := by
    calc
      (b : ℝ) ≤ b * (k : ℝ) ^ 19 := le_mul_of_one_le_right hb₀ hL
      _ ≤ 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) :=
        hb.trans (whole_respLayers_bound hk hζ)
      _ ≤ 4 * ((k : ℝ) ^ 20) ^ 2 := by gcongr
      _ ≤ ((k : ℝ) ^ 20) ^ 4 := by
        have hn₂ : 2 ≤ (k : ℝ) ^ 20 := by
          exact (by norm_num : (2 : ℝ) ≤ 2 ^ 20).trans
            (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) _)
        nlinarith only [mul_nonneg (sq_nonneg ((k : ℝ) ^ 20))
          (show 0 ≤ ((k : ℝ) ^ 20) ^ 2 - 4 by nlinarith only [hn₂])]
  have hy' : |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 4 :=
    hy.trans (pow_le_pow_right₀ hn (by decide))
  let I := Finset.Icc (-(2 * ((k ^ 20 : ℕ) : ℤ) ^ 4)) (2 * ((k ^ 20 : ℕ) : ℤ) ^ 4)
  have hm (i : ℤ) (hi : |(i : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 4) : i ∈ I := by
    have hh : |i| ≤ ((k ^ 20 : ℕ) : ℤ) ^ 4 := by exact_mod_cast hi
    apply Finset.mem_Icc.mpr
    rw [abs_le] at hh
    omega
  apply Finset.mem_image.mpr
  refine ⟨(a, b, y), Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, hm y hy'⟩⟩, rfl⟩
  · apply hm
    rw [abs_of_nonneg (by exact_mod_cast ha)]
    exact (by exact_mod_cast hab.le : (a : ℝ) ≤ b).trans hb'
  · exact hm b (by rwa [abs_of_nonneg hb₀])

private abbrev WholeParameter := {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4}
private abbrev WholeSite := WholeParameter × (ℤ × Vertex 1)

private def wholeValid (ζ : ℝ) (s : WholeSite) : Prop :=
  0 ≤ s.2.1 ∧ s.2.1 < s.2.2.1 ∧
  (s.2.2.1 * (s.1.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ s.1.val.1 * (s.1.val.1 ^ 19)

private noncomputable def wholeTestEvent (μ : PtNorm 1) (ζ c u ε T B : ℝ)
    (s : WholeSite) : Set (Config 1) :=
  {ω | wholeValid ζ s →
    intervalZ μ s.1.val.2 ((s.2.2.2 0 : ℝ) - s.1.val.2 * (s.2.1 * (s.1.val.1 ^ 19)))
      (s.1.val.1 ^ 19) s.2.1 s.2.2.1 c u ε T ω ≤
        ENNReal.ofReal (Real.log ((s.1.val.1 : ℝ) ^ 20) ^ B)}

private theorem whole_test_probability
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (μ : PtNorm 1)
    {ζ c u ε T C d κ : ℝ} (hζ : ζ < 1 / 100)
    (hC : 0 < C) (hd : 0 < d) (hκ : 0 < κ) (k₀ : ℕ)
    (htail : ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤
        2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀ h s : ℝ, 0 ≤ s →
      P {ω | ENNReal.ofReal s < intervalZ μ t h (k ^ 19) a b c u ε T ω} ≤
        ENNReal.ofReal (C * Real.exp (-d * s ^ κ))) :
    HoldsWOP P (fun s : WholeSite => s.1.val.1 ^ 20) (wholeTestEvent μ ζ c u ε T (2 / κ)) := by
  classical
  refine ends_log_tail_holdsWOP (fun s : WholeSite => s.1.property.1) k₀ hC hd
    (show (1 : ℝ) < 2 by norm_num) fun s hs => ?_
  by_cases hv : wholeValid ζ s
  · rcases hv with ⟨ha', hab, hb⟩
    have hL : 0 ≤ (s.1.val.1 : ℝ) ^ 19 := by positivity
    have hh : ((s.2.2.1 : ℝ) - s.2.1) * (s.1.val.1 : ℝ) ^ 19 ≤
        2 * (4 * ((s.1.val.1 : ℝ) ^ 20) ^ (101 / 100 : ℝ)) := by
      have hspan := hb.trans (whole_respLayers_bound s.1.property.1 hζ)
      have ha : (0 : ℝ) ≤ s.2.1 := by exact_mod_cast ha'
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ ha) hL).trans
        (hspan.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
    have hlog := zero_le_one.trans (ends_one_le_log s.1.property.1)
    have ht := htail s.1.val.1 hs s.1.val.2 s.1.property.2 s.2.1 s.2.2.1 hab hh
      ((s.2.2.2 0 : ℝ) - s.1.val.2 * (s.2.1 * (s.1.val.1 ^ 19))) _
      (Real.rpow_nonneg hlog (2 / κ))
    rw [← Real.rpow_mul hlog, div_mul_cancel₀ _ hκ.ne'] at ht
    simpa only [wholeTestEvent, Set.compl_ofPred, (show wholeValid ζ s from ⟨ha', hab, hb⟩),
      true_implies, not_le] using ht
  · simp [wholeTestEvent, hv]

/-- The logarithmic test level works simultaneously for the polynomially many starts and intervals.
-/
theorem whole_intervalTests_holdsWOP
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (μ : PtNorm 1)
    {ζ c u ε T C d κ : ℝ} (hζ : ζ < 1 / 100) (hT : 0 ≤ T)
    (hC : 0 < C) (hd : 0 < d) (hκ : 0 < κ) (k₀ : ℕ)
    (htail : ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤
        2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀ h s : ℝ, 0 ≤ s →
      P {ω | ENNReal.ofReal s < intervalZ μ t h (k ^ 19) a b c u ε T ω} ≤
        ENNReal.ofReal (C * Real.exp (-d * s ^ κ))) :
    ∃ B : ℝ, 0 < B ∧
    HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
      {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
        (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
        ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
        IntervalTests μ q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19)))
          (q.val.1 ^ 19) a b c u ε T (Real.log ((q.val.1 : ℝ) ^ 20) ^ B) ω} := by
  classical
  have hE := whole_test_probability P μ hζ hC hd hκ k₀ htail
  have hlen (q : WholeParameter) : 1 ≤ q.val.1 ^ 20 := one_le_pow₀ (by have := q.property.1; omega)
  have he := ends_holdsWOP_window hlen hE
  refine ⟨2 / κ, by positivity, he.mono ?_⟩
  intro q ω hω a b ha hab hb y hy
  simp only [Set.mem_iInter] at hω
  have hm' := whole_test_mem_window q.property.1 hζ ha hab hb hy
  have hZ := hω (a, vtx b y) hm' (show wholeValid ζ (q, (a, vtx b y)) from ⟨ha, hab, hb⟩)
  have hL : 1 ≤ q.val.1 ^ 19 := one_le_pow₀ (by have := q.property.1; omega)
  exact intervalTests_of_intervalZ_le μ q.val.2 _ _ hL a b hab c u ε T hT ω _ hZ

end FPPCurvature
