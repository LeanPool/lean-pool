/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PwB

/-!
# The width of a family of curves in the plane, part C: monotonicity without injectivity

`notes-review/Bounds-blueprint.md` and `notes-review/AL-blueprint-A.md`, package B1, (G1.3). A
holomorphic map of quadrilaterals that respects the horizontal sides does not
decrease the width. **It need not be injective.** The length-area argument of the library
(`WeightWidth.le_width_qc`) needs injectivity; here the proof is Cauchy's theorem for a
rectangle.

* `le_width_holo`: for rectangles.
* `Lines.mono`: for quadrilaterals.
* `wid_le_holo`, `width_le_arc_holo`: for pairs of ideal intervals, `W(I, J) ≤ W(I', J')`.
-/

public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Pw
open MLC.Funnel MLC.Surf MLC.CanonProof MLC.AlignWeight

/-! ## 1. Rectangles -/

/-- **A holomorphic map of rectangles that takes the bottom to the bottom and the top to the top
does not decrease the width.**
Let `G = u + iv`. By Cauchy's theorem the integral of `u` over a vertical line grows, from the
line `x₁` to the line `x₂`, by the integral of `v (·, 1) - v (·, 0) = 1`, so by `x₂ - x₁`; and it
is
between 0 and `B`. -/
theorem le_width_holo {A B : ℝ} {G : ℂ → ℂ} (hB : 0 ≤ B) (hd : DifferentiableOn ℂ G (Bx A))
  (hm : MapsTo G (Bx A) (Bx B))
    (h0 : ∀ x ∈ Ioo 0 A, Tendsto (fun y : ℝ => (G (x + y * I)).im) (𝓝[>] 0) (𝓝 0)) (h1 : ∀ x ∈ Ioo 0
      A, Tendsto (fun y : ℝ => (G (x + y * I)).im) (𝓝[<] 1) (𝓝 1)) : A ≤ B := by
  -- two vertical lines
  have key : ∀ x₁ ∈ Ioo 0 A, ∀ x₂ ∈ Ioo 0 A, x₁ ≤ x₂ → x₂ - x₁ ≤ B := fun x₁ hx₁ x₂ hx₂ hx => by
    have hs : ∀ x ∈ uIcc x₁ x₂, x ∈ Ioo 0 A := fun x hx' => by rw [uIcc_of_le hx] at hx'; exact
      ⟨hx₁.1.trans_le hx'.1, hx'.2.trans_lt hx₂.2⟩
    have hc := hd.continuousOn
    -- the horizontal lines
    have hhor : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousOn (fun x : ℝ => G (x + y * I)) (uIcc x₁ x₂) :=
      fun y hy => hc.comp (by fun_prop) fun x hx' => bx_pt (hs x hx') hy
    have main : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∫ x in x₁..x₂, ((G (x + (1 - ε : ℝ) * I)).im - (G (x + ε
      * I)).im) ≤ B := fun ε hε => by
      have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
      have hε2 : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hle : ε ≤ 1 - ε := by linarith [hε.2]
      have hv : ∀ y ∈ uIcc ε (1 - ε), y ∈ Ioo (0 : ℝ) 1 :=
        fun y hy => by rw [uIcc_of_le hle] at hy; exact ⟨hε.1.trans_le hy.1, hy.2.trans_lt hε2.2⟩
      have hver : ∀ x ∈ Ioo 0 A, ContinuousOn (fun y : ℝ => G (x + y * I)) (uIcc ε (1 - ε)) :=
        fun x hx' => hc.comp (by fun_prop) fun y hy => bx_pt hx' (hv y hy)
      have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G (x₁ + ε * I)
        (x₂ + (1 - ε : ℝ) * I) (hd.mono fun z hz => by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add] at hz
        exact ⟨hs _ hz.1, hv _ hz.2⟩)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at hC
      have i1 : ∀ y ∈ Ioo (0 : ℝ) 1, IntervalIntegrable (fun x : ℝ => G (x + y * I)) volume x₁ x₂ :=
        fun y hy => (hhor y hy).intervalIntegrable
      have i2 : ∀ x ∈ Ioo 0 A, IntervalIntegrable (fun y : ℝ => G (x + y * I)) volume ε (1 - ε) :=
        fun x hx' => (hver x hx').intervalIntegrable
      have e1 : ∀ y ∈ Ioo (0 : ℝ) 1, (∫ x in x₁..x₂, G (x + y * I)).im = ∫ x in x₁..x₂,
        (G (x + y * I)).im := fun y hy =>
        (imCLM.intervalIntegral_comp_comm (i1 y hy)).symm
      have e2 : ∀ x ∈ Ioo 0 A, (∫ y in ε..(1 - ε), G (x + y * I)).re = ∫ y in ε..(1 - ε),
        (G (x + y * I)).re := fun x hx' =>
        (reCLM.intervalIntegral_comp_comm (i2 x hx')).symm
      have hI := congrArg Complex.im hC
      simp only [sub_im, add_im, smul_eq_mul, mul_im, I_re, zero_mul, I_im, one_mul, zero_add,
        zero_im] at hI
      rw [e1 ε hε1, e1 _ hε2, e2 x₁ hx₁, e2 x₂ hx₂] at hI
      have j1 : ∀ y ∈ Ioo (0 : ℝ) 1, IntervalIntegrable (fun x : ℝ => (G (x + y * I)).im)
        volume x₁ x₂ := fun y hy => (continuous_im.comp_continuousOn (hhor y hy)).intervalIntegrable
      rw [intervalIntegral.integral_sub (j1 _ hε2) (j1 _ hε1)]
      have u1 : 0 ≤ ∫ y in ε..(1 - ε), (G (x₁ + y * I)).re := intervalIntegral.integral_nonneg hle
        fun y hy => (hm (bx_pt hx₁ (hv y (by rwa [uIcc_of_le hle])))).1.1.le
      have u2 : ∫ y in ε..(1 - ε), (G (x₂ + y * I)).re ≤ B := by
        calc _ ≤ ∫ y in ε..(1 - ε), B := intervalIntegral.integral_mono_on hle
              (continuous_re.comp_continuousOn (hver x₂ hx₂)).intervalIntegrable
              intervalIntegrable_const
              fun y hy => (hm (bx_pt hx₂ (hv y (by rwa [uIcc_of_le hle])))).1.2.le
          _ = (1 - ε - ε) * B := by simp
          _ ≤ B := by nlinarith [hε.1]
      linarith
    -- `ε → 0`
    have hlim : Tendsto (fun ε : ℝ => ∫ x in x₁..x₂, ((G (x + (1 - ε : ℝ) * I)).im - (G (x + ε *
      I)).im)) (𝓝[>] 0) (𝓝 (∫ x in x₁..x₂, (1 - 0 : ℝ))) := by
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
      have hev' : ∀ ε ∈ Ioo (0 : ℝ) 1, 1 - ε ∈ Ioo (0 : ℝ) 1 := fun ε h => ⟨by linarith [h.2],
        by linarith [h.1]⟩
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hev] with ε hε
        exact ((continuous_im.comp_continuousOn ((hhor _ (hev' ε hε)).mono uIoc_subset_uIcc)).sub
          (continuous_im.comp_continuousOn ((hhor _ hε).mono
            uIoc_subset_uIcc))).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [hev] with ε hε
        refine Eventually.of_forall fun x hx' => ?_
        have a1 := (hm (bx_pt (hs x (uIoc_subset_uIcc hx')) hε)).2
        have a2 := (hm (bx_pt (hs x (uIoc_subset_uIcc hx')) (hev' ε hε))).2
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      · refine Eventually.of_forall fun x hx' => ?_
        have hx'' := hs x (uIoc_subset_uIcc hx')
        have a1 : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝[<] 1) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_,
            by filter_upwards [self_mem_nhdsWithin] with ε hε; simpa using hε⟩
          simpa using ((by fun_prop : Continuous fun ε : ℝ => 1 - ε).tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))
        exact ((h1 x hx'').comp a1).sub (h0 x hx'')
    have := le_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT (by
      norm_num : (0 : ℝ) < 1 / 2)] with ε hε using main ε hε)
    simpa using this
  -- the two lines go to the sides
  by_contra! hAB
  have h2 := key ((A - B) / 4) ⟨by linarith, by linarith⟩ (A - (A - B) / 4) ⟨by linarith,
    by linarith⟩ (by linarith)
  linarith

/-! ## 2. Quadrilaterals -/

/-- **Monotonicity**: `χ` is holomorphic and takes the sides `A`, `B` to `A'`, `B'`. -/
theorem Lines.mono {D D' : Set ℂ} {A B A' B' : Set (Filter ℂ)} {W W' : ℝ} {Φ Ψ χ : ℂ → ℂ}
    (q : Lines D A B W Φ) (q' : Height D' A' B' W' Ψ) (hW' : 0 ≤ W')
    (hχ : DifferentiableOn ℂ χ D) (hm : MapsTo χ D D')
    (hA : ∀ l ∈ A, ∃ l' ∈ A', Tendsto χ l l') (hB : ∀ l ∈ B, ∃ l' ∈ B', Tendsto χ l l') :
    W ≤ W' :=
  by
  refine
    le_width_holo (G := fun w => Ψ (χ (Φ w))) hW'
      (q'.d.comp (hχ.comp q.d q.m) (hm.comp q.m)) (fun w hw => q'.m (hm (q.m hw)))
      (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨l, hl, h1⟩ := q.start x hx
    obtain ⟨l', hl', h2⟩ := hA l hl
    exact (q'.bot l' hl').comp (h2.comp h1)
  · obtain ⟨l, hl, h1⟩ := q.fin x hx
    obtain ⟨l', hl', h2⟩ := hB l hl
    exact (q'.top l' hl').comp (h2.comp h1)

/-! ## 3. Pairs of ideal intervals -/

end MLC.Pw
