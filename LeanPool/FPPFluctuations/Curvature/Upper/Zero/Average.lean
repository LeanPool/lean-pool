/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Comparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanPool.FPPFluctuations.Lattice.ScBalShift.Limit
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum

/-! The integrated two-offer comparison for a single strip frame. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory Filter Set
open scoped ENNReal Topology

private def upper_zero_start_window (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) n

private theorem upper_zero_zero_mem (n : ℕ) : (0 : ℤ) ∈ upper_zero_start_window n :=
  Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg n), Int.natCast_nonneg n⟩

private theorem upper_zero_eventually_mem (i : ℤ) :
    ∀ᶠ n in atTop, i ∈ upper_zero_start_window n := by
  obtain ⟨n, hn⟩ := exists_nat_ge |i|
  filter_upwards [eventually_ge_atTop n] with m hm
  have hh : |i| ≤ (m : ℤ) := hn.trans (Int.ofNat_le.mpr hm)
  exact Finset.mem_Icc.mpr (abs_le.mp hh)

theorem UpperZeroFrame.avgshift_frame (b : UpperZeroFrame) (μ : PtNorm 1)
    (hk : |b.chart| ≤ 1) (hN : 2 ≤ b.length) (hQ : 0 < b.Q) (hw : 0 < b.gridWidth) (φ : Fin 2 → ℝ →
      ℝ) (ξ : ℝ) (hξ : 0 < ξ)
    (z : EuclideanSpace ℝ (Fin 2)) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (Z : Config 1 → ℝ) (hZ : Integrable Z P)
    (hfree : ∀ᵐ ω ∂P, ∀ i j, -Z ω - (|b.startHeight i| + |b.endHeight j|) / 4 ≤
      (b.kernel μ ω i j).toReal)
    (htest : Integrable (fun ω => (corTime b.chart 0 b.length ω (corVtx b.chart 0 0) (corVtx
      b.chart b.length 0)).toReal) P)
    (hgeo : ∀ᵐ ω ∂P, ∀ i j : ℤ, ∃ p : (latticeGraph 1).Walk (corVtx b.chart 0 i) (corVtx b.chart
      b.length j),
      p.IsPath ∧ corWalkIn (corStripEdges b.chart 0 b.length) p ∧ (walkCost ω p : ℝ≥0∞) =
        corTime b.chart 0 b.length ω (corVtx b.chart 0 i) (corVtx b.chart b.length j))
    (L D C : ℝ) (hL : 1 ≤ L) (hD₀ : 0 ≤ D) (hC : 0 ≤ C)
    (hφ : ∀ i u, |u| / 2 ≤ φ i u)
    (hder : ∀ i u, HasDerivAt (φ i) (deriv (φ i) u) u)
    (hD : ∀ i u v, |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v|)
    (hB : ∀ i u, |deriv (φ i) u| ≤ L) :
    let G := b.shiftStart μ (φ 0) (z 0 - ξ)
    let H := b.shiftStart μ (φ 0) (z 0 + ξ)
    let f := b.shiftEnd μ (φ 1) (z 1)
    (∀ n : ℕ, let S := Finset.Icc (-(n : ℤ)) n
      (∫⁻ l, ∫⁻ ω, corShiftCharge b.chart b.length S S G H f l ω ∂P) ≤ ENNReal.ofReal C) →
    (∀ (σ : ℤ), |σ| = 1 → ∀ n : ℕ, let S := Finset.Icc (-(n : ℤ)) n
      ∀ᵐ l ∂(volume : Measure ℝ), ∃ Q : Measure (Config 1 × Config 1),
        Measure.map Prod.fst Q = P ∧ Measure.map Prod.snd Q = P ∧
        ∀ᵐ ω ∂Q, ∀ (a : Bool) (i : S) (j : ℤ)
          (p : (latticeGraph 1).Walk (corVtx b.chart 0 i) (corVtx b.chart b.length j)),
          p.IsPath → corWalkIn (corStripEdges b.chart 0 b.length) p →
          (((if a then G i else H i + l) + (walkCost ω.1 p : ℝ) + f j : ℝ) : EReal) =
            corBest b.chart b.length (↑S) (↑S) G H f l ω.1 →
          corBest b.chart b.length univ univ G H f l ω.2 ≤
            corBest b.chart b.length (↑S) (↑S) G H f l ω.1 +
            (corShiftCharge b.chart b.length S S G H f l ω.1 : EReal) +
            ((if a then G (i + σ) - G i + f (j + σ) - f j else 0 : ℝ) : EReal)) →
    let win := scOfferSelect univ (b.twoOfferReal μ φ ξ z)
    |∫ r in (-(L + 1))..(L + 1), ∫ ω, b.shiftGradient φ ξ z (win (ω, r)) ∂P| ≤
      (4 * D * (L + 1) + C / 2 + 1) * (1 / b.gridWidth + b.gridWidth / (ξ * b.Q ^ 2)) := by
  intro G H f hcharge hmove
  let cost := b.twoOfferReal μ φ ξ z
  let win (S : Set ℤ) := scOfferSelect S cost
  let s := 2 * ξ * b.Q
  let A := L + 1
  let a := (-A) * s
  let d := A * s
  let ν := (volume : Measure ℝ).restrict (Ioc a d)
  let W (S : Set ℤ) (l : ℝ) (ω : Config 1) := b.Q * cost (ω, l / s) (win S (ω, l / s))
  let J (S : Set ℤ) (l : ℝ) (ω : Config 1) := b.shiftGradient φ ξ z (win S (ω, l / s))
  let charge (n : ℕ) := corShiftCharge b.chart b.length (upper_zero_start_window n)
    (upper_zero_start_window n) G H f
  let R := 2 * D * b.Q / b.gridWidth ^ 2
  have hs : 0 < s := by dsimp only [s]; positivity [hQ]
  have hA : 0 < A := by dsimp only [A]; linarith only [hL]
  have hcost (u : ScOfferIndex) : Measurable (fun v => cost v u) :=
    b.measurable_twoOfferReal μ φ ξ z u
  let arg (v : ℝ × Config 1) : Config 1 × ℝ := (v.2, v.1 / s)
  have ht : Measurable arg := measurable_snd.prodMk (measurable_fst.div_const _)
  have hwin (S : Set ℤ) : Measurable (fun v => win S (arg v)) :=
    (measurable_scOfferSelect S cost hcost).comp ht
  have hmW (S : Set ℤ) : Measurable (Function.uncurry (W S)) := by
    have hg : Measurable (fun v : (Config 1 × ℝ) × ScOfferIndex => cost v.1 v.2) :=
      measurable_from_prod_countable_left hcost
    have hpair : Measurable (fun v => (arg v, win S (arg v))) := ht.prodMk (hwin S)
    have hval := hg.comp hpair
    change Measurable (fun v => cost (arg v) (win S (arg v))) at hval
    change Measurable (fun v => b.Q * cost (arg v) (win S (arg v)))
    exact measurable_const.mul hval
  have hmJ (S : Set ℤ) : Measurable (Function.uncurry (J S)) := by
    change Measurable (fun v => b.shiftGradient φ ξ z (win S (arg v)))
    have hm := (measurable_of_countable (b.shiftGradient φ ξ z)).comp (hwin S)
    exact hm
  have hmin : ∀ᵐ ω ∂P, ∀ (r : ℝ) (S : Set ℤ), 0 ∈ S →
      (win S (ω, r)).2.1 ∈ S ∧ ∀ t : ScOfferIndex, t.2.1 ∈ S →
        cost (ω, r) (win S (ω, r)) ≤ cost (ω, r) t := by
    filter_upwards [hfree] with ω hω r S hS
    exact sc_offer_select_spec S cost (ω, r)
      (b.exists_twoOfferReal_minimizer μ hw φ ξ z (ω, r) (Z ω) hω hφ hS)
  let test (ω : Config 1) := cost (ω, 0) (true, 0, 0)
  have htEq (ω : Config 1) (r : ℝ) : cost (ω, r) (true, 0, 0) = test ω := rfl
  have htInt : Integrable test P := by
    change Integrable (fun ω => (b.kernel μ ω 0 0).toReal +
      (φ 0 (b.startHeight 0 - z 0 + ξ) + φ 1 (b.endHeight 0 - z 1))) P
    simp only [b.kernel_eq μ hk hN, EReal.toReal_coe]
    exact ((htest.sub (integrable_const _)).div_const _).add (integrable_const _)
  let T := (|z 0| + |z 1| + |ξ|) / 2 + 2 * ξ * A
  let B (ω : Config 1) := b.Q * (|test ω| + |Z ω| + T)
  have hBInt : Integrable B P := ((htInt.abs.add hZ.abs).add (integrable_const _)).const_mul _
  have hbound (l : ℝ) (hl : l ∈ Ioc a d) (S : Set ℤ) (hS : 0 ∈ S) :
      ∀ᵐ ω ∂P, ‖W S l ω‖ ≤ B ω := by
    have hr : |l / s| ≤ A := by
      refine abs_le.mpr ⟨(le_div_iff₀ hs).mpr hl.1.le, (div_le_iff₀ hs).mpr hl.2⟩
    filter_upwards [hfree, hmin] with ω hω hm
    let u := win S (ω, l / s)
    have hlow := b.twoOfferReal_lower μ φ ξ z (ω, l / s) (Z ω) hω hφ u
    have hu := (hm (l / s) S hS).2 (true, 0, 0) hS
    rw [htEq] at hu
    have hlag : |2 * ξ * (l / s)| ≤ 2 * ξ * A := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ξ)]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    have hlower : -( |test ω| + |Z ω| + T) ≤ cost (ω, l / s) u := by
      dsimp only [T]
      linarith only [hlow, hlag, le_abs_self (Z ω), abs_nonneg (test ω),
        abs_nonneg (b.startHeight u.2.1), abs_nonneg (b.endHeight u.2.2)]
    change ‖b.Q * cost (ω, l / s) u‖ ≤ B ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hQ]
    apply mul_le_mul_of_nonneg_left _ hQ.le
    refine abs_le.mpr ⟨hlower, hu.trans ?_⟩
    dsimp only [T]
    linarith only [le_abs_self (test ω), abs_nonneg (Z ω), abs_nonneg (z 0),
      abs_nonneg (z 1), abs_nonneg ξ, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤
        2) hξ.le) hA.le]
  have hgrad (u : ScOfferIndex) : ‖b.shiftGradient φ ξ z u‖ ≤ 2 * L := by
    obtain ⟨e, i, j⟩ := u
    cases e
    · simp only [UpperZeroFrame.shiftGradient, Bool.false_eq_true, ite_false, norm_zero]
      linarith only [hL]
    · change ‖deriv (φ 0) (b.startHeight i - z 0 + ξ) +
        deriv (φ 1) (b.endHeight j - z 1)‖ ≤ 2 * L
      simp only [Real.norm_eq_abs]
      exact (abs_add_le ..).trans ((add_le_add (hB 0 _) (hB 1 _)).trans_eq (by ring))
  have hstable (l : ℝ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      win (↑(upper_zero_start_window n)) (ω, l / s) = win univ (ω, l / s) := by
    filter_upwards [hmin] with ω hω
    filter_upwards [upper_zero_eventually_mem (win univ (ω, l / s)).2.1] with n hn
    exact sc_offer_select_eq_of_mem cost _ ⟨_, fun t => (hω _ univ (mem_univ _)).2 t (mem_univ _)⟩
      hn
  have hrestrict : ∀ᵐ l ∂ν, l ∈ Ioc a d := ae_restrict_mem measurableSet_Ioc
  have hcompare (σ : ℤ) (hσ : |σ| = 1) (n : ℕ) :
      ∀ᵐ l ∂ν, (∫ ω, W univ l ω ∂P) ≤
        (∫ ω, W (↑(upper_zero_start_window n)) l ω ∂P) +
        ((((σ : ℝ) * (b.Q / b.gridWidth)) * (∫ ω, J (↑(upper_zero_start_window n)) l ω ∂P) + R) +
          ∫ ω, (charge n l ω).toReal ∂P) := by
    let S := upper_zero_start_window n
    have hme : Measurable (Function.uncurry (charge n)) := sc_shift_measurable_charge ..
    obtain ⟨hfin, _, _⟩ := sc_shift_charge_integral_le P (charge n) hme C hC (hcharge n)
    filter_upwards [ae_restrict_of_ae (hmove σ hσ n), ae_restrict_of_ae hfin, hrestrict] with l hl
      hc hi
    obtain ⟨Q, hfst, hsnd, hroute⟩ := hl
    have eint (I : Set ℤ) (hI : 0 ∈ I) : Integrable (W I l) P :=
      hBInt.mono' ((hmW I).comp measurable_prodMk_left).aestronglyMeasurable (hbound l hi I hI)
    have hJi : Integrable (J (↑S) l) P :=
      (integrable_const (2 * L)).mono' ((hmJ (↑S)).comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun ω => hgrad _)
    have hmk : Measurable (fun ω : Config 1 => (l, ω)) := measurable_prodMk_left
    have hchM := hme.comp hmk
    change Measurable (charge n l) at hchM
    have hchI := integrable_toReal_of_lintegral_ne_top hchM.aemeasurable hc
    let β := (σ : ℝ) * (b.Q / b.gridWidth)
    let e (ω : Config 1) := β * J (↑S) l ω + R + (charge n l ω).toReal
    have hei : Integrable e P := (((hJi.const_mul β).add (integrable_const R)).add hchI)
    have hpull₁ {p : Config 1 → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
        ∀ᵐ v ∂Q, p v.1 := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hp)
    have hpull₂ {p : Config 1 → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
        ∀ᵐ v ∂Q, p v.2 := ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ hp)
    have hpt : ∀ᵐ v ∂Q, W univ l v.2 ≤ W (↑S) l v.1 + e v.1 := by
      filter_upwards [hroute, hpull₁ hgeo, hpull₁ hmin, hpull₂ hmin, hpull₁ (ae_lt_top hchM hc)]
        with v hv hg hp hp' hfin'
      have hl' : s * (l / s) = l := by rw [mul_comm, div_mul_cancel₀ _ hs.ne']
      let u := win (↑S) (v.1, l / s)
      let u' := win univ (v.2, l / s)
      have hu := hp (l / s) (↑S) (upper_zero_zero_mem n)
      have hu' := hp' (l / s) univ (mem_univ _)
      have h := b.shift_comparison μ hk hN hQ φ ξ (l / s) z S σ hσ v.1 v.2 u u' hu.1 hu.2
        (fun t => hu'.2 t (mem_univ _)) hg D hD₀ hder hD
      dsimp only at h
      rw [show 2 * ξ * b.Q * (l / s) = l from hl'] at h
      exact h hfin'.ne hv
    have hh := sc_shift_integral_le_of_coupling P Q hfst hsnd _ _ e
      (eint univ (mem_univ _)) (eint (↑S) (upper_zero_zero_mem n)) hei hpt
    dsimp only [e] at hh
    have eq₁ := integral_add ((hJi.const_mul β).add (integrable_const R)) hchI
    simp only [Pi.add_apply] at eq₁
    have eq₂ : (∫ ω, β * J (↑S) l ω ∂P) = β * (∫ ω, J (↑S) l ω ∂P) :=
      integral_const_mul β _
    rw [eq₁, integral_add (hJi.const_mul β) (integrable_const R), eq₂,
      integral_const, probReal_univ, one_smul] at hh
    exact hh
  have hσBound (σ : ℤ) (hσ : |σ| = 1) :
      0 ≤ ((σ : ℝ) * (b.Q / b.gridWidth)) * (∫ l, ∫ ω, J univ l ω ∂P ∂ν) +
        R * max (d - a) 0 + C :=
    sc_shift_integrated_of_cutoff P a d ν rfl (fun n => W (↑(upper_zero_start_window n)))
      (fun n => J (↑(upper_zero_start_window n))) (W univ) (J univ)
      (fun _ => hmW _) (fun _ => hmJ _) (hmW _) B hBInt (2 * L)
      (hrestrict.mono fun l hl n => hbound l hl _ (upper_zero_zero_mem n))
      (hrestrict.mono fun l hl => hbound l hl _ (mem_univ _))
      (fun _ _ _ => hgrad _)
      (ae_of_all _ fun l => (hstable l).mono fun _ hw => hw.mono fun _ he => by
        dsimp only [W, J]; rw [he]; exact ⟨rfl, rfl⟩)
      charge (fun _ => sc_shift_measurable_charge ..) C hC hcharge _ R (hcompare σ hσ)
  apply sc_shift_rescale_bound P (fun r ω => b.shiftGradient φ ξ z (win univ (ω, r)))
    hξ hQ hw hL hD₀ hC
  intro β hβ
  rcases hβ with h | h
  · have hb : β = b.Q / b.gridWidth := h
    subst β
    simpa only [Int.cast_one, one_mul] using hσBound 1 (by norm_num)
  · have hb : β = -(b.Q / b.gridWidth) := h
    subst β
    simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using hσBound (-1) (by norm_num)

end FPPCurvature
