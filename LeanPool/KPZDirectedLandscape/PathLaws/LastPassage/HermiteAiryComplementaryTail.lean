/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryComplementaryMesh
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryPrintedRemainder
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.KrasikovHermiteModeBound
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryKernelGaussianComplement
import Mathlib.MeasureTheory.Function.Floor

/-! # Hermite airy complementary tail -/

@[expose] public section
namespace PathLaws
open Filter MeasureTheory
open scoped Topology Function

-- The adjusted coordinate stays in the domain of the outward estimate on a compact window.
private theorem complementary_mode_compact_bound (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ z w : ℝ,
      0 ≤ z → z ≤ R → -M ≤ w →
      let m := n + ⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊
      |(n : ℝ)^((1 : ℝ)/12) * hermiteMode m
        (2*Real.sqrt n + (n : ℝ)^(-(1 : ℝ)/6)*w)| ≤ C := by
  let L := (1+R)^((1 : ℝ)/6) * (M+2*R)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨C, hC, N, hN, hout⟩ := hermiteMode_outward_bound 1 L zero_lt_one hL
  refine ⟨C * Real.exp L, mul_pos hC (Real.exp_pos _), ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn z w hz hzR hw
  let h := (n : ℝ)^(-(1/3 : ℝ))
  let j := ⌊z / h⌋₊
  let m := n+j
  have hnpos : 0 < n := hN.trans_le hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hnpos
  have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_right n j
  have hm : 0 < (m : ℝ) := hn'.trans_le hnm
  have hh : 0 < h := Real.rpow_pos_of_pos hn' _
  -- The floor estimate controls both the signed displacement and the rank ratio.
  have hj : (j : ℝ)*h ≤ R :=
    ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hz hh.le))).trans hzR
  have hnh : 1 ≤ (n : ℝ)*h := by
    dsimp [h]
    conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    exact Real.one_le_rpow h1 (by norm_num)
  have hjn : (j : ℝ) ≤ R * (n : ℝ) := by
    apply (mul_le_mul_iff_right₀ hh).mp
    rw [mul_comm h (j : ℝ), mul_comm h (R * (n : ℝ))]
    calc
      _ ≤ R := hj
      _ = R * 1 := (mul_one _).symm
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnh hR
  have hr : (m : ℝ)/(n : ℝ) ≤ 1+R := by
    apply (div_le_iff₀ hn').mpr
    simp only [m, Nat.cast_add]
    linarith only [hjn]
  let v := (m : ℝ)^((1 : ℝ)/6) *
    (2*Real.sqrt n + (n : ℝ)^(-(1 : ℝ)/6)*w - 2*Real.sqrt m)
  -- Rationalization bounds the displacement by twice the cutoff in mesh units.
  have hv : -L ≤ v := by
    dsimp only [v]
    rw [show -(1 : ℝ)/6 = -(1/6 : ℝ) by ring,
      complementary_adjusted_coordinate n m hnpos (Nat.cast_pos.mp hm)]
    have hp : (0 : ℝ) ≤ ((m : ℝ)/(n : ℝ))^((1 : ℝ)/6) := by positivity
    have hp' := Real.rpow_le_rpow (div_nonneg hm.le hn'.le) hr
      (show (0 : ℝ) ≤ 1/6 by norm_num)
    have hk : 2/(1+Real.sqrt ((m : ℝ)/(n : ℝ))) ≤ 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [Real.sqrt_nonneg ((m : ℝ)/(n : ℝ))]
    have hd : (j : ℝ)*h * (2/(1+Real.sqrt ((m : ℝ)/(n : ℝ)))) ≤ R*2 :=
      mul_le_mul hj hk (by positivity) hR
    have ho : ((n : ℝ) - (m : ℝ)) * h = -((j : ℝ)*h) := by
      simp only [m, Nat.cast_add]
      ring
    change -L ≤ _ * (w + (((n : ℝ) - (m : ℝ)) * h) * _)
    rw [ho]
    calc
      -L = ((1+R)^((1 : ℝ)/6)) * (-(M+2*R)) := by dsimp [L]; ring
      _ ≤ ((m : ℝ)/(n : ℝ))^((1 : ℝ)/6) * (-(M+2*R)) :=
        mul_le_mul_of_nonpos_right hp' (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hw, hd]) hp
  -- Apply the outward bound at degree m, then lower its normalization to rank n.
  have hb := hout m (hn.trans (Nat.le_add_right n j)) v hv
  have he : Real.exp (-1*v-(m : ℝ)^(-(1 : ℝ)/3)*v^2/4) ≤ Real.exp L := by
    apply Real.exp_le_exp.mpr
    have hquad : 0 ≤ (m : ℝ)^(-(1 : ℝ)/3)*v^2/4 := by positivity
    linarith only [hv, hquad]
  change |(n : ℝ)^((1 : ℝ)/12) * hermiteMode m
    (2*Real.sqrt n + (n : ℝ)^(-(1 : ℝ)/6)*w)| ≤ C * Real.exp L
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn'.le _), hermite_occupied_coordinate _ _ w hm]
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hn'.le hnm (by norm_num)) (abs_nonneg _)).trans
      (hb.trans (mul_le_mul_of_nonneg_left he hC.le))
/-- On a compact nonnegative mesh window the signed complementary step integral
converges by `tendsto_hermiteMode_complementary_mesh_weighted`
(Adler–van Moerbeke, Proposition 7.1, `t<s`). -/
theorem tendsto_complementary_step_integral (R : ℝ) (hR : 0 ≤ R)
    {u v d : ℝ} (hd : 0 < d) {x y clock : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v))
    (hc : Tendsto clock atTop (𝓝 d)) :
    let A := fun w : ℝ => (2*Real.pi)⁻¹ * ∫ s : ℝ,
      (Complex.exp ((1+(s : ℂ)*Complex.I)^3/3 - (w : ℂ)*(1+(s : ℂ)*Complex.I))).re;
    let F := fun (n : ℕ) (z : ℝ) =>
      let h := (n : ℝ)^(-(1/3 : ℝ))
      let j := ⌊z/h⌋₊;
      -(Real.exp (-clock n * (h*(j : ℝ))) *
        ((n : ℝ)^((1 : ℝ)/12) * hermiteMode (n+j)
          (2*Real.sqrt n + (n : ℝ)^(-(1/6 : ℝ))*x n)) *
        ((n : ℝ)^((1 : ℝ)/12) * hermiteMode (n+j)
          (2*Real.sqrt n + (n : ℝ)^(-(1/6 : ℝ))*y n)));
    let G := fun z : ℝ => -(Real.exp (-d*z) * A (u-z) * A (v-z));
    (∀ w : ℝ, Integrable (fun s : ℝ =>
      (Complex.exp ((1+(s : ℂ)*Complex.I)^3/3 - (w : ℂ)*(1+(s : ℂ)*Complex.I))).re)) ∧
    (∀ᶠ n in atTop, IntegrableOn (F n) (Set.Icc 0 R)) ∧
    IntegrableOn G (Set.Icc 0 R) ∧
    Tendsto (fun n => ∫ z in Set.Icc 0 R, F n z) atTop (𝓝 (∫ z in Set.Icc 0 R, G z)) := by
  intro A F G
  let M := |u|+|v|+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨C, hC, hb⟩ := complementary_mode_compact_bound M R hM hR
  have hxu : -M < u := by dsimp [M]; linarith only [neg_abs_le u, abs_nonneg v]
  have hyv : -M < v := by dsimp [M]; linarith only [neg_abs_le v, abs_nonneg u]
  -- Bound both normalized modes on the window and use positivity of the clock.
  have hbound : ∀ᶠ n in atTop, ∀ z ∈ Set.Icc (0 : ℝ) R, ‖F n z‖ ≤ C*C := by
    filter_upwards [hb, hx.eventually (Ioi_mem_nhds hxu), hy.eventually (Ioi_mem_nhds hyv),
      hc.eventually (Ioi_mem_nhds hd)] with n hn hxn hyn hcn z hz
    have hU := hn z (x n) hz.1 hz.2 (Set.mem_Ioi.mp hxn).le
    have hV := hn z (y n) hz.1 hz.2 (Set.mem_Ioi.mp hyn).le
    dsimp only [F]
    simp only [neg_div] at hU hV ⊢
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have he : Real.exp (-clock n * ((n : ℝ)^(-(1/3 : ℝ)) *
        (⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊ : ℝ))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Set.mem_Ioi.mp hcn).le)
      positivity
    exact mul_le_mul (mul_le_mul he hU (abs_nonneg _) zero_le_one) hV
      (abs_nonneg _) (by simpa only [one_mul] using hC.le) |>.trans_eq (by rw [one_mul])
  -- The step functions are measurable through the natural floor map.
  have hm (n : ℕ) : Measurable (F n) := by
    let h := (n : ℝ)^(-(1/3 : ℝ))
    have hj : Measurable (fun z : ℝ => ⌊z/h⌋₊) := Nat.measurable_floor.comp
      (measurable_id.div_const h)
    exact (measurable_of_countable (f := fun j : ℕ =>
      -(Real.exp (-clock n * (h*(j : ℝ))) *
        ((n : ℝ)^((1 : ℝ)/12) * hermiteMode (n+j)
          (2*Real.sqrt n + (n : ℝ)^(-(1/6 : ℝ))*x n)) *
        ((n : ℝ)^((1 : ℝ)/12) * hermiteMode (n+j)
          (2*Real.sqrt n + (n : ℝ)^(-(1/6 : ℝ))*y n))))).comp hj
  have hconst : IntegrableOn (fun _ : ℝ => C*C) (Set.Icc 0 R) :=
    integrableOn_const measure_Icc_lt_top.ne
  refine ⟨airyContour_integrable, ?_, ?_, ?_⟩
  · filter_upwards [hbound] with n hn
    exact hconst.mono' (hm n).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hn))
  · exact (show Continuous G from
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_airyContour.2.comp (continuous_const.sub continuous_id))).mul
        (continuous_airyContour.2.comp (continuous_const.sub continuous_id))).neg
      ).integrableOn_Icc
  · -- Apply dominated convergence with the checked pointwise mesh limit.
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C*C)
    · exact Eventually.of_forall fun n => (hm n).aestronglyMeasurable
    · filter_upwards [hbound] with n hn
      exact (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hn)
    · exact hconst
    · apply (ae_restrict_iff' measurableSet_Icc).mpr
      exact ae_of_all _ fun z hz => (tendsto_hermiteMode_complementary_mesh_weighted
        hz.1 hx hy hc).2.2.neg
-- Each floor cell has exactly one mesh width of Lebesgue measure.
private theorem complementary_floor_step_integral {h : ℝ} (hh : 0 < h) (g : ℕ → ℝ)
    (hg : Summable (fun j => |h * g j|)) :
    IntegrableOn (fun z : ℝ => g ⌊z/h⌋₊) (Set.Ici 0) ∧
    IntegrableOn (fun z : ℝ => |g ⌊z/h⌋₊|) (Set.Ici 0) ∧
    (∫ z in Set.Ici (0 : ℝ), g ⌊z/h⌋₊) = ∑' j, h*g j ∧
    (∫ z in Set.Ici (0 : ℝ), |g ⌊z/h⌋₊|) = ∑' j, |h*g j| := by
  let S := fun j : ℕ => Set.Ico ((j : ℝ)*h) (((j : ℝ)+1)*h)
  -- Partition the nonnegative half-line into the disjoint fibers of the floor.
  have hcell (j : ℕ) (z : ℝ) : z ∈ S j ↔ 0 ≤ z ∧ ⌊z/h⌋₊ = j := by
    constructor
    · intro hz
      have hz0 := (mul_nonneg (Nat.cast_nonneg j) hh.le).trans hz.1
      exact ⟨hz0, (Nat.floor_eq_iff (div_nonneg hz0 hh.le)).mpr
        ⟨(le_div_iff₀ hh).mpr hz.1, (div_lt_iff₀ hh).mpr hz.2⟩⟩
    · rintro ⟨hz, hj⟩
      obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff (div_nonneg hz hh.le)).mp hj
      exact ⟨(le_div_iff₀ hh).mp hl, (div_lt_iff₀ hh).mp hu⟩
  have hS : ∀ j, MeasurableSet (S j) := fun _ => measurableSet_Ico
  have hdis : Pairwise (Disjoint on S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hi hj => hij
      (((hcell i z).mp hi).2.symm.trans ((hcell j z).mp hj).2)
  have hcover : (⋃ j, S j) = Set.Ici 0 := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_Ici, hcell]
    exact ⟨fun ⟨_, hz, _⟩ => hz, fun hz => ⟨_, hz, rfl⟩⟩
  have hvol (j : ℕ) : volume.real (S j) = h := by
    rw [Real.volume_real_Ico_of_le (by nlinarith only [hh])]
    ring
  -- Integrate the constant value on each cell, then sum the signed and absolute terms.
  have hvalue (p : ℝ → ℝ) (j : ℕ) :
      (fun z : ℝ => p (g ⌊z/h⌋₊)) =ᵐ[volume.restrict (S j)] fun _ => p (g j) :=
    (ae_restrict_iff' (hS j)).mpr (ae_of_all _ fun z hz =>
      congrArg (p ∘ g) ((hcell j z).mp hz).2)
  have hInt (p : ℝ → ℝ) (j : ℕ) : (∫ z in S j, p (g ⌊z/h⌋₊)) = h*p (g j) := by
    rw [integral_congr_ae (hvalue p j), integral_const]
    rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real, smul_eq_mul]
    rw [hvol]
  have hi : IntegrableOn (fun z : ℝ => g ⌊z/h⌋₊) (Set.Ici 0) := by
    rw [← hcover, IntegrableOn, Measure.restrict_iUnion hdis hS]
    apply integrable_sum_measure
    · intro j
      exact (integrableOn_const measure_Ico_lt_top.ne).congr (hvalue id j).symm
    · simpa only [Real.norm_eq_abs, hInt abs, abs_mul, abs_of_pos hh] using hg
  refine ⟨hi, hi.abs, ?_, ?_⟩
  · rw [← hcover, integral_iUnion hS hdis (hcover.symm ▸ hi)]
    exact tsum_congr (hInt id)
  · rw [← hcover, integral_iUnion hS hdis (hcover.symm ▸ hi.abs)]
    simpa only [abs_mul, abs_of_pos hh] using tsum_congr (hInt abs)
private theorem complementary_step_integral_tail_bound {h R a B : ℝ}
    (hh : 0 < h) (hR : 0 < R) (hhR : h < R) (ha : 0 < a) (hB : 0 ≤ B)
    (g f : ℕ → ℝ) (L : ℕ) (hw : ∀ j, h * g j = f j)
    (hs : Summable (fun j => |f j|))
    (hgeom : ∀ J : ℕ, (∑' j, |f (j + J)|) ≤ B * Real.exp (-a * ((J : ℝ) * h))) :
    let q := fun j => if j < L then g j else 0;
    let P := fun z : ℝ => q ⌊z / h⌋₊;
    IntegrableOn P (Set.Ici 0) → ‖∫ z in Set.Ioi (2 * R), P z‖ ≤ B * Real.exp (-a * R) := by
  intro q P hP
  -- Past 2R, the floor cell begins beyond the first omitted index at R.
  let J := ⌊R / h⌋₊ + 1
  let p := fun j : ℕ => if J ≤ j then g j else 0
  have hpSum : Summable (fun j => |h * p j|) := by
    apply hs.of_nonneg_of_le (fun _ => abs_nonneg _)
    intro j
    by_cases hj : J ≤ j
    · simp [p, hj, hw]
    · simp [p, hj, abs_nonneg]
  have hp := complementary_floor_step_integral hh p hpSum
  have hdom : ∀ z ∈ Set.Ioi (2 * R), ‖P z‖ ≤ ‖p ⌊z / h⌋₊‖ := by
    intro z hz
    have hpos := hh
    have hflo := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one (z / h))
    have hleft : R < (⌊z / h⌋₊ : ℝ) * h := by
      linarith only [hflo, Set.mem_Ioi.mp hz, hhR]
    have hj : J ≤ ⌊z / h⌋₊ :=
      Nat.floor_lt (by positivity : 0 ≤ R / h) |>.mpr ((div_lt_iff₀ hpos).mpr hleft)
    by_cases hz' : ⌊z / h⌋₊ < L
    · simp [P, q, p, hj, hz']
    · simp [P, q, hz']
  have hsub : Set.Ioi (2 * R) ⊆ Set.Ici (0 : ℝ) :=
    fun _ hz => show 0 ≤ _ from by linarith [Set.mem_Ioi.mp hz]
  apply (norm_integral_le_integral_norm _).trans
  apply (setIntegral_mono_on (hP.mono_set hsub).norm (hp.1.mono_set hsub).norm
    measurableSet_Ioi hdom).trans
  apply (setIntegral_mono_set hp.1.norm (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ hz => hsub hz)).trans
  rw [show (fun z : ℝ => ‖p ⌊z / h⌋₊‖) = fun z => |p ⌊z / h⌋₊| from
    funext fun _ => Real.norm_eq_abs _, hp.2.2.2, ← hpSum.sum_add_tsum_nat_add J]
  have hz : (∑ j ∈ Finset.range J, |h * p j|) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [p, not_le_of_gt (Finset.mem_range.mp hj)]
  rw [hz, zero_add]
  simp only [p, show ∀ j : ℕ, J ≤ j + J from fun j => by omega, ite_true, hw]
  have hJR : R ≤ (J : ℝ) * h := by
    simpa only [J, Nat.cast_add, Nat.cast_one] using
      ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (R / h))).le
  exact (hgeom J).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hJR (neg_nonpos.mpr ha.le)))
    hB)

/-- The signed complementary Hermite series converges directly to the negative-energy
integral of Adler–van Moerbeke, Proposition 7.1, `t<s`. The tail is controlled by
the Krasikov estimate (7.8) and the geometric remainder (7.10), and the limit by
`physical_airyContour_weighted_product_bound`. -/
theorem tendsto_complementary_hermite_series
    {u v d : ℝ} (hd : 0 < d) {x y clock : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v))
    (hc : Tendsto clock atTop (𝓝 d)) :
    let A := fun w : ℝ => (2*Real.pi)⁻¹ * ∫ s : ℝ,
      (Complex.exp ((1+(s : ℂ)*Complex.I)^3/3 - (w : ℂ)*(1+(s : ℂ)*Complex.I))).re;
    let f := fun (n j : ℕ) =>
      let h := (n : ℝ)^(-(1 : ℝ)/3);
      -(Real.sqrt h * Real.exp (-clock n * ((j : ℝ)*h)) *
        hermiteMode (n+j) (2*Real.sqrt n + Real.sqrt h*x n) *
        hermiteMode (n+j) (2*Real.sqrt n + Real.sqrt h*y n));
    let K := fun s : ℝ => Real.exp (d*s) * A (u+s) * A (v+s);
    (∀ w : ℝ, Integrable (fun s : ℝ =>
      (Complex.exp ((1+(s : ℂ)*Complex.I)^3/3 - (w : ℂ)*(1+(s : ℂ)*Complex.I))).re)) ∧
    (∀ᶠ n in atTop, Summable (fun j => |f n j|)) ∧
    IntegrableOn K (Set.Iic 0) ∧
    Tendsto (fun n => ∑' j, f n j) atTop (𝓝 (-(∫ s in Set.Iic 0, K s))) := by
  intro A f K
  let h := fun n : ℕ => (n : ℝ)^(-(1 : ℝ)/3)
  let g := fun (n j : ℕ) => -(Real.exp (-clock n * (h n*(j : ℝ))) *
      ((n : ℝ)^((1 : ℝ)/12) * hermiteMode (n+j)
        (2*Real.sqrt n + (n : ℝ)^(-(1 : ℝ)/6)*x n)) *
      ((n : ℝ)^((1 : ℝ)/12) * hermiteMode (n+j)
        (2*Real.sqrt n + (n : ℝ)^(-(1 : ℝ)/6)*y n)))
  let F := fun (n : ℕ) (z : ℝ) => g n ⌊z/h n⌋₊
  let G := fun z : ℝ => -K (-z)
  let a := d/2
  have ha : 0 < a := by dsimp [a]; linarith
  let X := fun n : ℕ => 2*Real.sqrt n + Real.sqrt (h n)*x n
  let Y := fun n : ℕ => 2*Real.sqrt n + Real.sqrt (h n)*y n
  let L := fun n : ℕ => ⌊Real.log n / h n⌋₊ + 1
  let q := fun n j => if j < L n then g n j else 0
  let P := fun n (z : ℝ) => q n ⌊z/h n⌋₊
  obtain ⟨C, hC, N, hmode⟩ := hermiteMode_krasikov_bound
  have hclock : ∀ᶠ n in atTop, a ≤ clock n :=
    (hc.eventually (Ioi_mem_nhds (show a < d by dsimp [a]; linarith))).mono
      (fun _ hn => (Set.mem_Ioi.mp hn).le)
  have hb : ∀ᶠ n in atTop, 1 ≤ n ∧ N ≤ n ∧ a ≤ clock n := by
    filter_upwards [eventually_ge_atTop (max 1 N), hclock] with n hn hc'
    exact ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn, hc'⟩
  have hh (n : ℕ) (hn : 1 ≤ n) : 0 < h n :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  -- Match the signed series with the positive weights used by the printed estimate.
  have hf (n j : ℕ) : |f n j| =
      |Real.sqrt (h n) * (Real.exp (-(j : ℝ) * (clock n * h n)) *
        hermiteMode (n+j) (X n) * hermiteMode (n+j) (Y n))| := by
    dsimp only [f, h, X, Y]
    rw [abs_neg, show -clock n * ((j : ℝ) * (n : ℝ)^(-(1 : ℝ)/3)) =
      -(j : ℝ) * (clock n * (n : ℝ)^(-(1 : ℝ)/3)) by ring]
    congr 1
    ring
  have hs : ∀ᶠ n in atTop, Summable (fun j => |f n j|) := by
    filter_upwards [hb] with n hn
    simpa only [hf] using hermite_complementary_absolute_summable C hC.le N n
      hn.1 hn.2.1 hmode (clock n * h n) (X n) (Y n)
      (mul_pos (ha.trans_le hn.2.2) (hh n hn.1))
  -- Use (7.10) at the exact logarithmic cutoff and at the moving clock.
  have hlog : Tendsto (fun n => ∑' j, |f n (j + L n)|) atTop (𝓝 0) := by
    simpa only [hf, L, h, one_mul, Nat.add_comm] using
      hermite_complementary_log_cutoff_varying_clock_limit C hC.le N hmode
        a 1 ha zero_lt_one X Y clock hclock
  have hrem : Tendsto (fun n => ∑' j, f n (j + L n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hs] with n hn
    have ht := (summable_nat_add_iff (L n)).mpr hn
    exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using ht)
  -- The same geometric sum also bounds any fixed-cutoff tail uniformly.
  let B₀ := 2 * C^2 / a
  have hgeom : ∀ᶠ n in atTop, ∀ J : ℕ,
      (∑' j, |f n (j + J)|) ≤ B₀ * Real.exp (-a * ((J : ℝ)*h n)) := by
    filter_upwards [hb, hermite_complementary_clock_increment_eventually a] with n hn hi J
    have hm := hermite_complementary_tail_clock_mono C hC.le N n J hn.1 hn.2.1 hmode
      (a*h n) (clock n*h n) (X n) (Y n) (mul_pos ha (hh n hn.1))
      (mul_le_mul_of_nonneg_right hn.2.2 (hh n hn.1).le)
    have ht := hermite_complementary_tail_bound C hC.le N n J hn.1 hn.2.1 hmode
      (a*h n) (X n) (Y n) (mul_pos ha (hh n hn.1))
    have he : Real.exp (-(a*h n))^J = Real.exp (-a*((J : ℝ)*h n)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hermite_complementary_rank_mesh_factor C n hn.1, he] at ht
    simp only [hf]
    simp_rw [show ∀ j : ℕ, j + J = J + j from fun j => Nat.add_comm j J]
    exact hm.trans (ht.trans (hermite_complementary_geometric_prefactor C a (h n) _
      ha (hh n hn.1) hi (Real.exp_pos _).le))
  -- Multiplying the step value by the cell width gives the literal series weight.
  have hw (n j : ℕ) : h n * g n j = f n j := by
    have hr : Real.sqrt (h n) = (n : ℝ)^(-(1 : ℝ)/6) := by
      dsimp [h]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1; ring
    have hweight : h n * (n : ℝ)^((1 : ℝ)/12) * (n : ℝ)^((1 : ℝ)/12) =
        (n : ℝ)^(-(1 : ℝ)/6) := by
      dsimp [h]
      rw [← Real.rpow_add' (Nat.cast_nonneg n) (by norm_num),
        ← Real.rpow_add' (Nat.cast_nonneg n) (by norm_num)]
      congr 1; ring
    dsimp only [f, g]
    rw [hr, ← hweight, mul_comm (h n) (j : ℝ)]
    ring
  -- Integrate the cells retained by the logarithmic cutoff.
  have hstep : ∀ᶠ n in atTop, IntegrableOn (P n) (Set.Ici 0) ∧
      (∫ z in Set.Ici (0 : ℝ), P n z) + (∑' j, f n (j + L n)) = ∑' j, f n j := by
    filter_upwards [hb, hs] with n hn hs'
    have hq : Summable (fun j => |h n * q n j|) := by
      apply hs'.of_nonneg_of_le (fun _ => abs_nonneg _)
      intro j
      by_cases hj : j < L n
      · simp [q, hj, hw]
      · simp [q, hj, abs_nonneg]
    obtain ⟨hP, _, hI, _⟩ := complementary_floor_step_integral (hh n hn.1) (q n) hq
    refine ⟨hP, ?_⟩
    change (∫ z in Set.Ici (0 : ℝ), q n ⌊z/h n⌋₊) + _ = _
    rw [hI]
    have hqs : Summable (fun j => h n * q n j) := hq.of_abs
    rw [← hqs.sum_add_tsum_nat_add (L n), ← hs'.of_abs.sum_add_tsum_nat_add (L n)]
    have hz : (∑' j, h n * q n (j + L n)) = 0 := by
      simp [q, show ∀ j : ℕ, ¬j + L n < L n from fun j => by omega]
    rw [hz, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [q, Finset.mem_range.mp hj, hw]
  -- Use the shifted contour bound to integrate the limiting negative-energy product.
  obtain ⟨_, _, B, _, hB⟩ := physical_airyContour_weighted_product_bound d u v
    (show 0 < d/4 by linarith)
  have hK : IntegrableOn K (Set.Iic 0) := by
    have hI := (integrableOn_exp_mul_Iic (show 0 < d-2*(d/4) by linarith) 0).const_mul B
    apply hI.mono' _
    · exact ae_of_all _ hB
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_airyContour.2.comp (continuous_const.add continuous_id))).mul
        (continuous_airyContour.2.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  have hG : IntegrableOn G (Set.Ici 0) := by
    change IntegrableOn ((-K) ∘ Neg.neg) (Set.Ici 0)
    simpa only [Set.neg_preimage, Set.neg_Iic, neg_zero] using
      (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
      (Homeomorph.neg ℝ).measurableEmbedding).2 hK.neg
  have hreflect : (∫ z in Set.Ici (0 : ℝ), G z) = -(∫ s in Set.Iic 0, K s) := by
    dsimp only [G]
    rw [integral_neg, integral_Ici_eq_integral_Ioi]
    congr 1
    simpa only [neg_zero] using (integral_comp_neg_Ioi 0 K)
  -- Enlarge the compact window; both the rank tails and the Airy tails vanish.
  have hh0 : Tendsto h atTop (𝓝 0) := by
    simpa only [h, neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n => ∫ z in Set.Ici (0 : ℝ), P n z) atTop
      (𝓝 (∫ z in Set.Ici (0 : ℝ), G z)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos ha))).const_mul B₀
    have hsmall : ∀ᶠ R : ℝ in atTop, B₀ * Real.exp (-a*R) < ε/3 :=
      (show Tendsto (fun R : ℝ => B₀ * Real.exp (-a*R)) atTop (𝓝 0) by
        simpa only [mul_zero, Function.comp_apply, id_eq] using he).eventually (Iio_mem_nhds (by
          linarith))
    have hcover : (⋃ R : ℝ, Set.Icc (0 : ℝ) (2*R)) = Set.Ici 0 := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun ⟨_, hz, _⟩ => hz, fun hz => ⟨z, hz, by linarith⟩⟩
    have hcompactG := tendsto_setIntegral_of_monotone (fun R : ℝ => measurableSet_Icc)
      (fun a b hab => Set.Icc_subset_Icc_right (by linarith)) (hcover.symm ▸ hG)
    rw [hcover, Metric.tendsto_nhds] at hcompactG
    obtain ⟨R, hR, hsmallR, hGR⟩ :=
      (eventually_gt_atTop (0 : ℝ) |>.and (hsmall.and (hcompactG (ε/3) (by linarith)))).exists
    have hFR := (tendsto_complementary_step_integral (2*R) (by linarith) hd hx hy hc).2.2.2
    have hFR' : Tendsto (fun n => ∫ z in Set.Icc 0 (2*R), F n z) atTop
        (𝓝 (∫ z in Set.Icc 0 (2*R), G z)) := by
      simpa only [F, g, h, G, K, A, sub_eq_add_neg, neg_div, mul_neg, neg_mul] using hFR
    -- The logarithmic cutoff eventually contains the whole fixed window.
    have hFRP : Tendsto (fun n => ∫ z in Set.Icc 0 (2*R), P n z) atTop
        (𝓝 (∫ z in Set.Icc 0 (2*R), G z)) := by
      apply hFR'.congr'
      have hlogInf := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [hb, hlogInf.eventually (eventually_gt_atTop (2*R))] with n hn hlarge
      apply setIntegral_congr_fun measurableSet_Icc
      intro z hz
      have hj : ⌊z / h n⌋₊ < L n :=
        Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
          (hz.2.trans hlarge.le) (hh n hn.1).le))
      simp only [F, P, q, hj, ite_true]
    rw [Metric.tendsto_nhds] at hFRP
    filter_upwards [hb, hs, hgeom, hstep, hh0.eventually (Iio_mem_nhds hR),
      hFRP (ε/3) (by linarith)] with n hn hsn hgn hFn hhR hdist
    have htail : ‖∫ z in Set.Ioi (2 * R), P n z‖ ≤ B₀ * Real.exp (-a * R) :=
      complementary_step_integral_tail_bound (hh n hn.1) hR (Set.mem_Iio.mp hhR) ha
        (by dsimp [B₀]; positivity) (g n) (f n) (L n) (hw n) hsn hgn hFn.1
    -- Split the integral and combine the compact error and the two tails.
    have hsplit : Set.Icc (0 : ℝ) (2*R) ∪ Set.Ioi (2*R) = Set.Ici 0 := by
      ext z
      simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · exact fun hz => hz.elim And.left (fun hz => by linarith)
      · exact fun hz => (le_or_gt z (2*R)).elim (fun hw => Or.inl ⟨hz, hw⟩) Or.inr
    have hdis : Disjoint (Set.Icc (0 : ℝ) (2*R)) (Set.Ioi (2*R)) :=
      Set.disjoint_left.mpr fun _ hz ht => (not_lt_of_ge hz.2) ht
    have hsplitI := setIntegral_union hdis measurableSet_Ioi
      (hFn.1.mono_set Set.Icc_subset_Ici_self)
      (hFn.1.mono_set (fun _ hz => show 0 ≤ _ from by linarith [Set.mem_Ioi.mp hz]))
    rw [hsplit] at hsplitI
    rw [hsplitI, Real.dist_eq]
    rw [Real.dist_eq] at hdist hGR
    rw [Real.norm_eq_abs] at htail
    let I := ∫ z in Set.Icc 0 (2*R), P n z
    let b := ∫ z in Set.Icc 0 (2*R), G z
    let c := ∫ z in Set.Ici 0, G z
    let t := ∫ z in Set.Ioi (2*R), P n z
    change |I+t-c| < ε
    rw [show I+t-c = (I-b)+(b-c)+t by ring]
    have hε' : |I-b| + |b-c| + |t| < ε := by
      change |I-b| < ε/3 at hdist
      change |b-c| < ε/3 at hGR
      change |t| ≤ B₀ * Real.exp (-a*R) at htail
      linarith only [hdist, hGR, htail, hsmallR]
    exact ((abs_add_le ((I-b)+(b-c)) t).trans
      (add_le_add (abs_add_le (I-b) (b-c)) le_rfl)).trans_lt hε'
  refine ⟨airyContour_integrable, hs, hK, ?_⟩
  -- Restore the discarded series using the vanishing printed remainder.
  have hfull := hlim.add hrem
  rw [add_zero] at hfull
  exact hreflect ▸ hfull.congr' (hstep.mono fun _ hn => hn.2)
end PathLaws
