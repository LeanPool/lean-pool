/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridInterpolation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicGridMoments

/-! # Brownian temporal grid moment interpolation -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PathLaws.DL

/-- The difference of two anchored classes inherits the pairwise grid bound
from `brownian_public_grid_increment_memLp`. -/
theorem temporalGrid_anchored_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ENNReal} [Fact (1 ≤ p)]
    (A B : Lp ℝ p μ) (f g z : Ω → ℝ)
    (ha : A =ᵐ[μ] fun ω => f ω - z ω)
    (hb : B =ᵐ[μ] fun ω => g ω - z ω)
    (C : ENNReal) (hC : C < ∞) (d : ℝ) (hd : 0 ≤ d)
    (hbound : eLpNorm (fun ω => f ω - g ω) p μ ≤ C * ENNReal.ofReal d) :
    ‖A - B‖ ≤ C.toReal * d := by
  -- The common anchor cancels almost everywhere.
  have heq : (A - B : Lp ℝ p μ) =ᵐ[μ] fun ω => f ω - g ω := by
    filter_upwards [Lp.coeFn_sub A B, ha, hb] with ω hs ha' hb'
    change (A - B) ω = A ω - B ω at hs
    rw [hs, ha', hb']
    ring
  -- Convert the finite extended-real bound to the real Lp norm.
  rw [Lp.norm_def, eLpNorm_congr_ae heq]
  have hfinite : C * ENNReal.ofReal d ≠ ∞ :=
    ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono hfinite hbound
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd] using h

/-- Pairwise moments on the guarded rectangle follow from
`brownian_public_grid_increment_memLp` with the literal grid labels. -/
theorem brownian_temporal_rectangle_pair_memLp (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (n x y t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ)
      (hn : 1 ≤ n) (hx : |x| ≤ b) (hy : |y| ≤ b)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2*b+1) ≤ 1/(2*b))
      (_ht : ∀ i : Fin (N+1), |t₀ + (i.val : ℝ)/n| ≤ b)
      (_hs : ∀ j : Fin (M+1), |s₀ + (j.val : ℝ)/n| ≤ b)
      (hgap : ∀ i : Fin (N+1), ∀ j : Fin (M+1),
        1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+1), ∀ j : Fin (M+1),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
      (hℓ : ∀ i : Fin (N+1), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) =
        -n * (t₀ + (i.val : ℝ)/n))
      (hk : ∀ j : Fin (M+1), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) =
        -n * (s₀ + (j.val : ℝ)/n))
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (i i' : Fin (N+1)) (j j' : Fin (M+1)),
      let F := brownianTemporalRectangleGrid B b n x y t₀ s₀ ℓ₀ k₀ N M hb hn hx hy
        hscale hgap hupper hℓ hk
      let d := max |(t₀ + (i.val : ℝ)/n) - (t₀ + (i'.val : ℝ)/n)|
        |(s₀ + (j.val : ℝ)/n) - (s₀ + (j'.val : ℝ)/n)|
      MemLp (fun ω => F i j ω - F i' j' ω) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun ω => F i j ω - F i' j' ω) (ENNReal.ofReal p) μ ≤
        C * ENNReal.ofReal (d ^ ((1 : ℝ)/6)) := by
  obtain ⟨C, hC, hmom⟩ := brownian_public_grid_increment_memLp b hb p hp
  refine ⟨C, hC, ?_⟩
  intro n x y t₀ s₀ ℓ₀ k₀ N M hn hx hy hscale ht hs hgap hupper hℓ hk Ω _ μ _ B hB hind i i' j j'
  -- Apply the accepted moment theorem to the two literal rectangle vertices.
  have h := hmom n x y (t₀ + (i.val : ℝ)/n) (s₀ + (j.val : ℝ)/n)
    (t₀ + (i'.val : ℝ)/n) (s₀ + (j'.val : ℝ)/n)
    (ℓ₀ - (i.val : ℤ)) (k₀ - (j.val : ℤ))
    (ℓ₀ - (i'.val : ℤ)) (k₀ - (j'.val : ℤ))
    hn (ht i) (hs j) (ht i') (hs j') (hgap i j) (hgap i' j')
    hx hy hscale (hℓ i) (hk j) (hℓ i') (hk j') μ B hB hind
  exact ⟨h.1, h.2.1⟩

private theorem temporal_grid_displacement (n t : ℝ) (hn : 0 < n)
    (a b : ℕ) (hab : a ≤ b) :
    |(t + (b : ℝ)/n) - (t + (a : ℝ)/n)| =
      (1/n) * ((b : ℝ) - (a : ℝ)) := by
  -- Ordered indices give a nonnegative physical displacement.
  have hcast : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hnonneg : 0 ≤ (t + (b : ℝ)/n) - (t + (a : ℝ)/n) := by
    apply sub_nonneg.mpr
    exact add_le_add_right (div_le_div_of_nonneg_right hcast hn.le) t
  -- Remove the absolute value and factor out the mesh width.
  rw [abs_of_nonneg hnonneg]
  ring

/-- The literal Brownian grid interpolant has a uniform temporal Lp increment
bound on a compact guarded rectangle, by `brownian_temporal_rectangle_pair_memLp`
and `temporalGridBilinear_lp_mesh` (DOV §11). -/
theorem brownian_temporal_grid_bilinear_lp (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n x y t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ)
      (hn : 1 ≤ n) (hx : |x| ≤ b) (hy : |y| ≤ b)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2*b+1) ≤ 1/(2*b))
      (_ht : ∀ i : Fin (N+1), |t₀ + (i.val : ℝ)/n| ≤ b)
      (_hs : ∀ j : Fin (M+1), |s₀ + (j.val : ℝ)/n| ≤ b)
      (hgap : ∀ i : Fin (N+1), ∀ j : Fin (M+1),
        1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+1), ∀ j : Fin (M+1),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
      (hℓ : ∀ i : Fin (N+1), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) =
        -n * (t₀ + (i.val : ℝ)/n))
      (hk : ∀ j : Fin (M+1), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) =
        -n * (s₀ + (j.val : ℝ)/n))
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ)
      (i j k l : ℕ) (hi : i+1 ≤ N) (hj : j+1 ≤ N) (hk' : k+1 ≤ M) (hl : l+1 ≤ M)
      (u v u' v' : ℝ) (_hu0 : 0 ≤ u) (_hu1 : u ≤ 1) (_hv0 : 0 ≤ v) (_hv1 : v ≤ 1)
      (_hu'0 : 0 ≤ u') (_hu'1 : u' ≤ 1) (_hv'0 : 0 ≤ v') (_hv'1 : v' ≤ 1),
      let F := brownianTemporalRectangleGrid B b n x y t₀ s₀ ℓ₀ k₀ N M hb hn hx hy
        hscale hgap hupper hℓ hk
      ∃ W : Lp ℝ (ENNReal.ofReal p) μ, W =ᵐ[μ] (fun ω =>
        temporalGridBilinear (F ⟨i, by omega⟩ ⟨k, by omega⟩ ω)
          (F ⟨i+1, by omega⟩ ⟨k, by omega⟩ ω)
          (F ⟨i, by omega⟩ ⟨k+1, by omega⟩ ω)
          (F ⟨i+1, by omega⟩ ⟨k+1, by omega⟩ ω) u v -
        temporalGridBilinear (F ⟨j, by omega⟩ ⟨l, by omega⟩ ω)
          (F ⟨j+1, by omega⟩ ⟨l, by omega⟩ ω)
          (F ⟨j, by omega⟩ ⟨l+1, by omega⟩ ω)
          (F ⟨j+1, by omega⟩ ⟨l+1, by omega⟩ ω) u' v') ∧
      ‖W‖ ≤ 3*C*((1/n) * |((j : ℝ)+u')-((i : ℝ)+u)|) ^ ((1 : ℝ)/6) +
        3*C*((1/n) * |((l : ℝ)+v')-((k : ℝ)+v)|) ^ ((1 : ℝ)/6) := by
  obtain ⟨C, hC, hmom⟩ := brownian_temporal_rectangle_pair_memLp b hb p hp
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro n x y t₀ s₀ ℓ₀ k₀ N M hn hx hy hscale ht hs hgap hupper hℓ hk Ω _ μ _ B hB hind i j k l hi
    hj hk' hl u v u' v' hu0 hu1 hv0 hv1 hu'0 hu'1 hv'0 hv'1
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hnpos : 0 < n := by linarith
  let F := brownianTemporalRectangleGrid B b n x y t₀ s₀ ℓ₀ k₀ N M hb hn hx hy
    hscale hgap hupper hℓ hk
  have hpair := hmom n x y t₀ s₀ ℓ₀ k₀ N M hn hx hy hscale ht hs hgap hupper hℓ hk μ B hB hind
  have hF : ∀ a c, MemLp (fun ω => F a c ω - F 0 0 ω) (ENNReal.ofReal p) μ :=
    fun a c => (hpair a 0 c 0).1
  obtain ⟨V, hV, _⟩ := temporalRectangle_anchored_toLp μ (ENNReal.ofReal p) N M F hF
  -- Supported indices provide the representatives used by the mesh adapter.
  let g : ℕ → ℕ → Ω → ℝ := fun a c ω =>
    if ha : a ≤ N then if hc : c ≤ M then F ⟨a, by omega⟩ ⟨c, by omega⟩ ω - F 0 0 ω else 0 else 0
  have hrepr (a c : ℕ) (ha : a ≤ N) (hc : c ≤ M) : V a c =ᵐ[μ] g a c := by
    simpa only [g, dite_eq_left ha, dite_eq_left hc] using hV ⟨a, by omega⟩ ⟨c, by omega⟩
  -- The pair estimate becomes a row estimate after identifying the displacement.
  have hrow (a q r : ℕ) (hq : q ≤ N) (hr : r ≤ M) (haq : a ≤ q) :
      ‖V q r - V a r‖ ≤ C.toReal * ((1/n) * ((q : ℝ) - (a : ℝ))) ^ ((1 : ℝ)/6) := by
    let A : Fin (N+1) := ⟨a, by omega⟩
    let Q : Fin (N+1) := ⟨q, by omega⟩
    let R : Fin (M+1) := ⟨r, by omega⟩
    have hdist : max |(t₀ + (Q.val : ℝ)/n) - (t₀ + (A.val : ℝ)/n)|
        |(s₀ + (R.val : ℝ)/n) - (s₀ + (R.val : ℝ)/n)| =
        (1/n) * ((q : ℝ) - (a : ℝ)) := by
      simp only [sub_self, abs_zero]
      rw [max_eq_left (abs_nonneg ((t₀ + (Q.val : ℝ)/n) - (t₀ + (A.val : ℝ)/n)))]
      exact temporal_grid_displacement n t₀ hnpos a q haq
    have hbound := (hpair Q A R R).2
    rw [hdist] at hbound
    exact temporalGrid_anchored_norm_le (V q r) (V a r) (F Q R) (F A R) (F 0 0)
      (hV Q R) (hV A R) C hC _ (Real.rpow_nonneg (mul_nonneg (one_div_nonneg.mpr hnpos.le)
        (sub_nonneg.mpr (by exact_mod_cast haq))) _) hbound
  -- The same argument along a column uses the second time coordinate.
  have hcol (a q r : ℕ) (hq : q ≤ M) (hr : r ≤ N) (haq : a ≤ q) :
      ‖V r q - V r a‖ ≤ C.toReal * ((1/n) * ((q : ℝ) - (a : ℝ))) ^ ((1 : ℝ)/6) := by
    let A : Fin (M+1) := ⟨a, by omega⟩
    let Q : Fin (M+1) := ⟨q, by omega⟩
    let R : Fin (N+1) := ⟨r, by omega⟩
    have hdist : max |(t₀ + (R.val : ℝ)/n) - (t₀ + (R.val : ℝ)/n)|
        |(s₀ + (Q.val : ℝ)/n) - (s₀ + (A.val : ℝ)/n)| =
        (1/n) * ((q : ℝ) - (a : ℝ)) := by
      simp only [sub_self, abs_zero]
      rw [max_eq_right (abs_nonneg ((s₀ + (Q.val : ℝ)/n) - (s₀ + (A.val : ℝ)/n)))]
      exact temporal_grid_displacement n s₀ hnpos a q haq
    have hbound := (hpair R R Q A).2
    rw [hdist] at hbound
    exact temporalGrid_anchored_norm_le (V r q) (V r a) (F R Q) (F R A) (F 0 0)
      (hV R Q) (hV R A) C hC _ (Real.rpow_nonneg (mul_nonneg (one_div_nonneg.mpr hnpos.le)
        (sub_nonneg.mpr (by exact_mod_cast haq))) _) hbound
  obtain ⟨W, hW, hnorm⟩ := temporalGridBilinear_lp_mesh g V (1/n) C.toReal
    (one_div_pos.mpr hnpos) ENNReal.toReal_nonneg N M hrepr hrow hcol
    i j k l hi hj hk' hl u v u' v' hu0 hu1 hv0 hv1 hu'0 hu'1 hv'0 hv'1
  refine ⟨W, ?_, hnorm⟩
  -- Both bilinear combinations subtract the same anchor, which cancels.
  filter_upwards [hW] with ω hω
  simp only [g, dite_eq_left (by omega : i ≤ N), dite_eq_left hi, dite_eq_left (by omega : j ≤ N),
    dite_eq_left hj, dite_eq_left (by omega : k ≤ M), dite_eq_left hk', dite_eq_left (by omega : l
      ≤ M), dite_eq_left hl,
    temporalGridBilinear_sub_anchor] at hω
  convert hω using 1; ring

end PathLaws.DL
