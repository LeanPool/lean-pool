/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Counting
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.Translation
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated estimates and stationarity for Proposition `shift`

The contact bound and the minimum identity use `paper/growth.tex` l.120 and l.145–147.
The stationarity statement supplies the equality of marginal expectations at l.149.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open scoped ENNReal

namespace FPPFluctuations.Shift

universe u

open Strip

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem basic_trv_pt (t y : ℝ) : trv (pt t y) = y := by
  simp only [trv, pt, Pt.tr_mk, PiLp.single_apply, ite_true]

private theorem basic_pt_ext {x z : Pt 1} (hl : Pt.lon x = Pt.lon z) (ht : trv x = trv z) :
    x = z := by
  apply WithLp.ofLp_injective
  apply Prod.ext hl
  ext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  exact ht

private noncomputable def terminalHeight (n : ℝ) : ℝ ≃ terminal n where
  toFun y := ⟨pt n y, rfl⟩
  invFun x := trv x.val
  left_inv := basic_trv_pt n
  right_inv x := Subtype.ext (basic_pt_ext x.property.symm (basic_trv_pt n _))

private theorem basic_terminal_mem_strip {n : ℝ} (hn : 0 ≤ n) (y : ℝ) :
    pt n y ∈ strip n :=
  ⟨hn, le_rfl⟩

private theorem basic_dist_pt_same_lon (n y z : ℝ) : dist (pt n y) (pt n z) = dist y z := by
  apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
  rw [Proofs.Labels.dist_sq_of_lon_sub (n := n - n) rfl, sub_self, zero_pow two_ne_zero,
    zero_add, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.dist_eq]
  change ‖trv (pt n z) - trv (pt n y)‖ ^ 2 = _
  rw [basic_trv_pt, basic_trv_pt, Real.norm_eq_abs, abs_sub_comm]

private theorem basic_flat_eq_iInf_real (M : ℝ) (σ : Pt 1 → ℝ) (n a : ℝ) :
    flat M σ n a = ⨅ y : ℝ, stripDist M σ n (pt 0 a) (pt n y) :=
  ((terminalHeight n).iInf_comp
    (g := fun z : terminal n => stripDist M σ n (pt 0 a) z)).symm

private theorem basic_flat_eq_iInf_rat {m M : ℝ} {σ : Pt 1 → ℝ} (hσ : DensityBounds m M σ)
    (n a : ℝ) (hn : 0 ≤ n) :
    flat M σ n a = ⨅ q : ℚ, stripDist M σ n (pt 0 a) (pt n (q : ℝ)) := by
  let d (y : ℝ) := stripDist M σ n (pt 0 a) (pt n y)
  have hd_nonneg (y : ℝ) : 0 ≤ d y :=
    (mul_nonneg hσ.pos.le dist_nonneg).trans
      (mul_dist_le_stripDist hσ (pt_zero_mem_strip hn a) (basic_terminal_mem_strip hn y))
  have hd_bound (y z : ℝ) : d y ≤ d z + M * dist y z := by
    have htri := stripDist_triangle hσ (pt_zero_mem_strip hn a)
      (basic_terminal_mem_strip hn z) (basic_terminal_mem_strip hn y)
    have hdist := stripDist_le_mul_dist hσ (basic_terminal_mem_strip hn z)
      (basic_terminal_mem_strip hn y)
    rw [basic_dist_pt_same_lon, dist_comm z y] at hdist
    exact htri.trans (add_le_add_right hdist _)
  have hd_cont : Continuous d := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hσ.upper_pos.le⟩) ?_).continuous
    intro y z
    rw [Real.dist_eq, abs_le]
    have hzy := hd_bound z y
    rw [dist_comm z y] at hzy
    change -(M * dist y z) ≤ d y - d z ∧ d y - d z ≤ M * dist y z
    constructor
    · linarith only [hzy]
    · linarith only [hd_bound y z]
  rw [basic_flat_eq_iInf_real]
  change (⨅ y : ℝ, d y) = ⨅ q : ℚ, d (q : ℝ)
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨y, rfl⟩; exact hd_nonneg y⟩
  have hbdd_rat : BddBelow (range fun q : ℚ => d (q : ℝ)) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact hd_nonneg q⟩
  refine le_antisymm (le_ciInf fun q => ciInf_le hbdd (q : ℝ)) (le_ciInf ?_)
  exact isClosed_property Rat.denseRange_cast
    (isClosed_le continuous_const hd_cont) (fun q => ciInf_le hbdd_rat q)

private theorem basic_densityBounds (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (ω : X.Ω) :
    DensityBounds m M (X.ρ ω) :=
  ⟨hm, X.measurable_ρ.comp (measurable_const.prodMk measurable_id),
    fun x => (hX ω x).1, fun x => (hX ω x).2⟩

/-- `F(a)` is a random variable (needed for the integrals of `increment`). -/
theorem measurable_flatRV (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a : ℝ) (hn : 1 ≤ n) :
    AEMeasurable (flatRV X M n a) X.P := by
  have hEq : flatRV X M n a =
      fun ω => ⨅ q : ℚ, X.slabTime M (e1Slab 0 n) ω (pt 0 a) (pt n (q : ℝ)) :=
    funext fun ω => basic_flat_eq_iInf_rat (basic_densityBounds X hm hX ω) n a
      (zero_le_one.trans hn)
  rw [hEq]
  exact AEMeasurable.iInf fun q =>
    Infra.Slab.aemeasurable_slabTime X (fun ω x => (hX ω x).2) _ _ (pt n (q : ℝ))

private theorem basic_tsum_contacts {m M : ℝ} (Fr : Frame m M) (h c : ℝ)
    (hfin : (Fr.contacts h c).Finite) :
    ∑' p, (Fr.contacts h c).indicator (fun _ => (1 : ℝ≥0∞)) p =
      (Fr.contacts h c).ncard := by
  classical
  rw [← hfin.coe_toFinset, ← sum_eq_tsum_indicator, Finset.sum_const,
    nsmul_eq_mul, mul_one, Set.ncard_coe_finset]

/-- The crude bound (l.120) in integrated form: `J(h) ≤ C h (1 + n + h)²`. -/
theorem contactMass_le (m M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (X : Setting.{u} 1) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ),
    1 ≤ h → contactMass X hm hX n a b hn hab h ≤ ENNReal.ofReal (C * h * (1 + n + h) ^ 2) := by
  classical
  obtain ⟨K, hK, hcount⟩ := crude_contacts m M
  let R := 1 + 2 * |M|
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨K * (2 * R), by positivity, ?_⟩
  intro X hm hX n a b hn hab h hh
  let Fr := frameOf X hm hX n a b hn hab
  let d (ω : X.Ω) := flatRV X M n a ω - flatRV X M n b ω
  let r := R * h
  have hband_radius : (1 + 2 * M) * h ≤ r := by
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hh)
    dsimp [R]
    linarith only [le_abs_self M]
  let B := K * (1 + n + h) ^ 2
  have hB : 0 ≤ B := mul_nonneg hK.le (sq_nonneg _)
  let W (s : ℝ) := Icc (s - r) (s + r)
  have hd : AEMeasurable d X.P :=
    (measurable_flatRV X hm hX n a hn).sub (measurable_flatRV X hm hX n b hn)
  obtain ⟨D, hD, hdD⟩ := hd
  let G (c : ℝ) (ω : X.Ω) := (W (D ω)).indicator (fun _ => ENNReal.ofReal B) c
  have hG : Measurable (Function.uncurry G) := by
    change Measurable (({z : ℝ × X.Ω | z.1 ∈ W (D z.2)}).indicator
      (fun _ => ENNReal.ofReal B))
    apply measurable_const.indicator
    exact (measurableSet_le ((hD.comp measurable_snd).sub_const r) measurable_fst).inter
      (measurableSet_le measurable_fst ((hD.comp measurable_snd).add_const r))
  have hmajor (c : ℝ) : ∀ᵐ ω ∂X.P,
      (∑' p, ((Fr ω).contacts h c).indicator (fun _ => (1 : ℝ≥0∞)) p) ≤ G c ω := by
    filter_upwards [hdD] with ω hω
    change d ω = D ω at hω
    obtain ⟨hfin, hcard⟩ := hcount (Fr ω) h c hh
    by_cases hc : c ∈ W (D ω)
    · rw [basic_tsum_contacts _ _ _ hfin, show G c ω = ENNReal.ofReal B from
        indicator_of_mem hc _, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcard
    · have hnot (p : ℤ × ℤ) : p ∉ (Fr ω).contacts h c := by
        intro hp
        have hband := (Fr ω).abs_sub_le_of_isContact hp
        change |d ω - c| ≤ (1 + 2 * M) * h at hband
        have habs := abs_le.mp (hband.trans hband_radius)
        apply hc
        rw [← hω]
        exact ⟨by linarith only [habs.2], by linarith only [habs.1]⟩
      simp only [indicator_of_notMem (hnot _), tsum_zero, zero_le]
  have hslice (ω : X.Ω) : ∫⁻ c, G c ω = ENNReal.ofReal (B * (2 * r)) := by
    change (∫⁻ c, (W (D ω)).indicator (fun _ => ENNReal.ofReal B) c) = _
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      show D ω + r - (D ω - r) = 2 * r by ring, ← ENNReal.ofReal_mul hB]
  calc
    contactMass X hm hX n a b hn hab h ≤ ∫⁻ c, ∫⁻ ω, G c ω ∂X.P :=
      lintegral_mono fun c => lintegral_mono_ae (hmajor c)
    _ = ∫⁻ ω, (∫⁻ c, G c ω ∂volume) ∂X.P := lintegral_lintegral_swap hG.aemeasurable
    _ = ENNReal.ofReal (K * (2 * R) * h * (1 + n + h) ^ 2) := by
      simp_rw [hslice]
      rw [lintegral_const, measure_univ, mul_one]
      congr 1
      dsimp [B, r]
      ring

/-- The integrated minimum identity (`G-minint`, l.145–147). -/
theorem integral_min_add_eq {f g L : ℝ} (hfg : |f - g| ≤ L) :
    ∫ c in (-L)..L, min f (g + c) = 2 * L * f - (L + f - g) ^ 2 / 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hfg
  have hg : Continuous (fun c : ℝ => g + c) := continuous_const.add continuous_id
  have hmin : Continuous (fun c : ℝ => min f (g + c)) := continuous_const.min hg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hmin.intervalIntegrable (-L) (f - g)) (hmin.intervalIntegrable (f - g) L)]
  have heq₁ : (∫ c in (-L)..(f - g), min f (g + c)) = ∫ c in (-L)..(f - g), g + c := by
    apply intervalIntegral.integral_congr
    intro c hc
    rw [uIcc_of_le hl] at hc
    exact min_eq_right (by linarith only [hc.2])
  have heq₂ : (∫ c in (f - g)..L, min f (g + c)) = ∫ _ in (f - g)..L, f := by
    apply intervalIntegral.integral_congr
    intro c hc
    rw [uIcc_of_le hu] at hc
    exact min_eq_left (by linarith only [hc.1])
  rw [heq₁, heq₂, intervalIntegral.integral_add
    (f := fun _ : ℝ => g) (g := fun c : ℝ => c)
    (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem basic_pt_add_vertical (t a y : ℝ) :
    pt t a + pt 0 y = pt t (a + y) := by
  apply basic_pt_ext
  · rw [Pt.lon_add]
    change t + 0 = t
    exact add_zero _
  · change trv (pt t a) + trv (pt 0 y) = trv (pt t (a + y))
    rw [basic_trv_pt, basic_trv_pt, basic_trv_pt]

theorem integral_flatRV_add (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a y : ℝ) (hn : 1 ≤ n) :
    ∫ ω, flatRV X M n (a + y) ω ∂X.P = ∫ ω, flatRV X M n a ω ∂X.P := by
  let v := pt 0 y
  let g := Proofs.Gain.shiftBy v
  have hmp := X.measurePreserving_act g (Proofs.Gain.isProperRigidMotion_shiftBy v)
  have hmove (ω : X.Ω) : flatRV X M n (a + y) ω = flatRV X M n a (X.act g ω) := by
    unfold flatRV
    rw [basic_flat_eq_iInf_real, basic_flat_eq_iInf_real,
      ← (Equiv.addRight y).iInf_comp]
    refine iInf_congr fun z => ?_
    symm
    change (e1Slab 0 n).passTime M (X.ρ (X.act g ω)) (pt 0 a) (pt n z) =
      (e1Slab 0 n).passTime M (X.ρ ω) (pt 0 (a + y)) (pt n (z + y))
    rw [Proofs.Gain.e1Slab_passTime_translate (show Pt.lon v = 0 from rfl) 0 n M
      (Proofs.Gain.ρ_act_shiftBy X v ω), basic_pt_add_vertical, basic_pt_add_vertical]
  have hF := (measurable_flatRV X hm hX n a hn).aestronglyMeasurable
  simp_rw [hmove]
  exact (integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hF)).symm.trans
    (by rw [hmp.map_eq])

end FPPFluctuations.Shift
