/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Lattice.Dual.Support
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Lower.Dual.Forward
import LeanPool.FPPFluctuations.Curvature.Lower.Orient.Confinement
import LeanPool.FPPFluctuations.Curvature.Lower.Orient.Macroscopic
import LeanPool.FPPFluctuations.Curvature.Lower.Orient.Scales
import LeanPool.FPPFluctuations.Lattice.PowDirect.FreeLocalization
import LeanPool.FPPFluctuations.Lattice.PowDirect.Propagation
import LeanPool.FPPFluctuations.Lattice.PowDirect.Support
import LeanPool.FPPFluctuations.Lattice.PowPatch.ExitHeight
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Symm

/-! Orientation at the first movement distance under a useful law (pl:1362–1392). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem orient_exists_growing_macro_support (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ) (v : Pt 1) (N : ℝ), 0 < N → N / 4 ≤ ‖v‖ →
      μ.val v - fderiv ℝ (fun w => μ.val w) (pt2 1 t) v ≤ δ * N →
      ‖fderiv ℝ (fun w => μ.val w) v - fderiv ℝ (fun w => μ.val w) (pt2 1 t)‖ ≤ θ / 2 := by
  obtain ⟨C, hC, hgap⟩ := exists_pow_direct_support_le_of_gap μ hC1
  let δ := (θ / (2 * C)) ^ (5 : ℕ) / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro t v N hN hv hdef
  let L := fderiv ℝ (fun w => μ.val w)
  have ht₀ : pt2 1 t ≠ 0 := by
    intro ht'
    have hh := congrArg (fun w : Pt 1 => w.fst) ht'
    change (1 : ℝ) = 0 at hh
    exact one_ne_zero hh
  have hv₀ : 0 < ‖v‖ := by linarith only [hN, hv]
  have hupper : (μ.val v - L (pt2 1 t) v) / ‖v‖ ≤ 4 * δ := by
    apply (div_le_iff₀ hv₀).mpr
    exact hdef.trans (by nlinarith only [mul_le_mul_of_nonneg_left hv hδ.le])
  have hlo := sub_nonneg.mpr (fderiv_apply_le_norm μ ht₀ (hC1.1 _ ht₀) v)
  refine (hgap v (pt2 1 t) (norm_pos_iff.mp hv₀) ht₀).trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hlo hv₀.le) hupper (by norm_num))
      hC.le).trans_eq ?_)
  rw [show 4 * δ = (θ / (2 * C)) ^ (5 : ℕ) by dsimp [δ]; ring,
    show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by positivity : 0 ≤ θ / (2 * C)) (by decide : (5 : ℕ) ≠ 0)]
  field_simp

private theorem orient_eventually_delta_small {a B : ℝ} (ha : 0 < a) (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, (Real.log (Real.log n) / 2) ^ (-(a / 10)) ≤ 1 / (60 * B) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog := Real.tendsto_log_atTop.comp hlog
  have hhalf : Tendsto (fun n : ℕ => Real.log (Real.log n) / 2) atTop atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      hloglog.atTop_mul_const (by norm_num : 0 < (2 : ℝ)⁻¹)
  have hlim := (tendsto_rpow_neg_atTop (by positivity : 0 < a / 10)).comp hhalf
  exact (hlim.eventually (eventually_lt_nhds (by positivity : 0 < 1 / (60 * B)))).mono fun _ h =>
    h.le

private theorem orient_eventually_cutoff_inv_le (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1 / ((firstMove n : ℝ) / 4) ≤
      (Real.log (Real.log n) / 2) ^ (-(a / 10)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hhalf : Tendsto (fun n : ℕ => Real.log (Real.log n) / 2) atTop atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      (Real.tendsto_log_atTop.comp hlog).atTop_mul_const (by norm_num : 0 < (2 : ℝ)⁻¹)
  filter_upwards [orient_eventually_first_move_bounds,
    hhalf.eventually (pow_direct_eventually_exp_le_rpow (by norm_num : 0 < (1 : ℝ)) (a / 10))]
    with n hn he
  obtain ⟨_, _, hR, hlogR, _, _⟩ := hn
  let R := (firstMove n : ℝ) / 4
  let u := Real.log (Real.log n) / 2
  have hR₀ : 0 < R := (by norm_num : (0 : ℝ) < 2).trans_le hR
  have h := Real.exp_le_exp.mpr hlogR
  change Real.exp u ≤ Real.exp (Real.log R) at h
  rw [Real.exp_log hR₀] at h
  calc
    1 / R ≤ 1 / Real.exp u := one_div_le_one_div_of_le (Real.exp_pos _) h
    _ = Real.exp (-(1 * u)) := by rw [one_mul, Real.exp_neg, one_div]
    _ ≤ _ := he

/-- Growing-cutoff orientation on a common event for all slopes, prices and starts
in the prescribed range (pl:1362–1392). The smoothness input is PL-B X7. -/
theorem exists_forwardAt_goodEvent_of_useful_of_inputs
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F], UsefulLaw F →
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ (μ : PtNorm 1), IsTimeConstant P μ → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K : ℕ) (A : ℝ) (hA : 0 < A) (κ C₀ : ℝ) (hκ : 0 < κ) (hC₀ : 0 < C₀) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧ ∀ a : ℝ, 0 < a →
      ∀ q : ℝ, 0 < q → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ G : Set (Config 1), MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) ∧
      ∀ p : ℝ, |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      ∀ ψ : ℤ → ℝ, (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      ∀ ω ∈ G, ∀ (k y : ℤ), |(k : ℝ)| ≤ C₀ * n →
      ∀ (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
        PowNearTerminal n ω (fun a => -p * a + ψ a) k y γ 3 →
        ∀ j : ℕ, j ≤ γ.length →
          PowRegularFrom μ n (γ.getVert j) K A a ((firstMove n : ℝ) / 100) ω →
          ForwardAt γ j (firstMove n) β := by
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
      (h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4)
        (by norm_num) (by norm_num)).2.1
  have hrefl := timeConstant_refl F P hP μ hμ
  obtain ⟨β, hβ, hforward⟩ :=
    exists_fst_ge_of_fderiv_close μ (by norm_num) hC1 hrefl κ hκ
  obtain ⟨T, hT, hslope⟩ :=
    exists_deriv_slopeCost_eq_bounded μ (by norm_num) hC1 hrefl κ hκ
  obtain ⟨δ, hδ, hmacrosupport⟩ := orient_exists_growing_macro_support μ hC1 hβ
  obtain ⟨D, hD, hcompare⟩ := exists_pow_direct_support_compare μ hC1
  obtain ⟨B₀, hB₀, hconf⟩ := orient_exists_confinement_event F hU P hP μ hμ κ C₀ hκ hC₀
  let B := max (2 * B₀) (B₀ + C₀)
  have hB : 1 ≤ B := (show 1 ≤ 2 * B₀ by linarith only [hB₀]).trans (le_max_left _ _)
  let η₀ := δ / (8 * (18 + 15 * T) * B)
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  let η := min (κ / 2) η₀
  obtain ⟨K', A', hK', hA', htest⟩ :=
    pow_direct_exists_first_test_event F hU.exp_moment hU.assumptionW P hP μ hμ
  refine ⟨β, η, hβ, lt_min (by positivity) hη₀, ?_⟩
  intro a ha q hq
  obtain ⟨M, _, hmacro⟩ :=
    orient_exists_macroscopic_gap μ hC1 A a B δ T hT.le hA ha hB hδ
  let J := D * (18 * A + 3) ^ (1 / 5 : ℝ)
  let H := D * (18 * A' + 3) ^ (1 / 5 : ℝ)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hb := orient_eventually_growing_budget ha hJ hH (by positivity : 0 < β / 4)
  have hM : ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop M
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hM.and
    (orient_eventually_first_move_bounds.and (hb.and
      ((orient_eventually_delta_small ha hB).and (orient_eventually_cutoff_inv_le a)))))
  obtain ⟨N₁, hN₁, htest⟩ := htest B hB (q + 1) (by positivity)
  obtain ⟨N₂, _, hconf⟩ := hconf (q + 1) (by positivity)
  refine ⟨max (max N₁ N₂) N, hN₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro n hn
  have hn₁ := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hn₂ := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hn₂' := hN₁.trans hn₁
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hMn, ⟨hL, hU₂, hR, hlog, _, hlcut⟩, ⟨budget, hanti, hzero, hbudget, hlow, hhigh⟩,
    hδsmall, hinitial⟩ := hN n ((le_max_right _ _).trans hn)
  obtain ⟨G₁, hG₁, hprob₁, htest⟩ := htest n hn₁
  obtain ⟨G₂, hG₂, hprob₂, hconf⟩ := hconf n hn₂
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂, ?_, ?_⟩
  · rw [compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hprob₁ hprob₂).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn₂'
    calc
      _ = 2 * (n : ℝ) ^ (-(q + 1)) := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(q + 1)) := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = _ := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn₀, show 1 + -(q + 1) = -q by ring]
  intro p hp ψ hψ ω hω k y hk γ hnear j hj hreg
  have hp' : |p| ≤ μ.val (pt2 0 1) - κ := by linarith only [hp, hκ]
  obtain ⟨⟨t, htp⟩, ht⟩ := hslope p hp'
  have hηκ : η ≤ κ := (min_le_left _ _).trans (by linarith only [hκ])
  have hrad := hconf ω hω.2 k hk _ (orient_terminal_lipschitz μ hηκ hp ψ hψ) y γ hnear
  have hbox (i : ℕ) : ‖point (γ.getVert i) - point (γ.getVert j)‖ ≤ B * n := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (point (vtx 0 k)) _).trans ?_
    have hji := hrad j
    rw [norm_sub_rev] at hji
    calc
      _ ≤ (2 * B₀) * n := by linarith only [hrad i, hji]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hn₀.le
  have hmacro' := hmacro hn₂' hMn hlcut hreg (ht t htp)
    (fun u v => by
      rw [htp, show -p * (u : ℝ) + ψ u - (-p * v + ψ v) + p * (↑u - ↑v) =
        ψ u - ψ v by ring]
      exact (hψ u v).trans (mul_le_mul_of_nonneg_right
        (by linarith only [min_le_right (κ / 2) η₀, hη₀]) (abs_nonneg _))) hnear hbox
  let R := (firstMove n : ℝ) / 4
  let v (i : ℕ) := point (γ.getVert (max i j)) - point (γ.getVert (min i j))
  let L := fderiv ℝ (fun w => μ.val w)
  have hx : γ.getVert j ∈ stripCompareBox 0 ⌈(B + 1) * (n : ℝ)⌉₊ := by
    apply stripCompare_mem_box
    have hh := norm_sub_le_norm_sub_add_norm_sub (point (γ.getVert j)) (point (vtx 0 k))
      (point (0 : Vertex 1))
    have hk' : ‖point (vtx 0 k) - point (0 : Vertex 1)‖ ≤ C₀ * n := by
      rw [powPatch_vtx_sub_point]
      change ‖pt2 (((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) ((k : ℝ) - ((0 : ℤ) : ℝ))‖ ≤ C₀ * n
      simp only [Int.cast_zero, sub_zero]
      have h := pow_norm_pt2_le 0 (k : ℝ)
      simp only [abs_zero, zero_add] at h
      exact h.trans hk
    have hB' := mul_le_mul_of_nonneg_right (le_max_right (2 * B₀) (B₀ + C₀)) hn₀.le
    calc
      _ ≤ (B + 1) * (n : ℝ) := hh.trans (by linarith only [hrad j, hk', hB', hn₀])
      _ ≤ _ := Nat.le_ceil _
  have hlarge (i : ℕ) (_hi : i ≤ γ.length) (hi' : (n : ℝ) / 4 ≤ ‖v i‖) :
      ‖L (v i) - L (pt2 1 t)‖ ≤ β / 2 :=
    hmacrosupport t (v i) n hn₀ hi' (hmacro' i)
  have hlocal (r : ℝ) (hr : R ≤ r) (i l : ℕ) (_hi : i ≤ γ.length) (_hl : l ≤ γ.length)
      (hir : r ≤ ‖v i‖) (hri : ‖v i‖ ≤ 3 * r) (hlr : r ≤ ‖v l‖) (hrl : ‖v l‖ ≤ 3 * r) :
      ‖L (v i) - L (v l)‖ ≤ budget r - budget (2 * r) :=
    orient_growing_local_charge μ hD.le hcompare hA hA' hK' ha hB hL hU₂ hR hlog hinitial hδsmall
      hnear hreg hbox (htest ω hω.1 _ hx) budget hlow hhigh r hr i l hir hri hlr hrl
  change ∀ i ≤ γ.length, R ≤ ‖v i‖ → β * ‖v i‖ ≤ (v i).fst
  intro i hi hir
  have hR₁ : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 2).trans hR
  have hclose := pow_direct_propagate_support γ j hj L (L (pt2 1 t)) hR₁ budget hanti
    hzero hlocal hlarge i hi hir
  change ‖L (v i) - L (pt2 1 t)‖ ≤ 2 * budget ‖v i‖ + β / 2 at hclose
  have hsmall' : budget ‖v i‖ ≤ β / 4 := (hanti hir).trans hbudget
  refine orient_mul_norm_le_fst μ (by linarith only [hR₁, hir])
    (fun e he hc => hforward t e he (by rwa [htp]) hc) ?_
  exact hclose.trans (by linarith only [hsmall'])

end FPPCurvature
