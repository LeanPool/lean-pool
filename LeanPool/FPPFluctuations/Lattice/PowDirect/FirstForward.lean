/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDirect
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.PowDirect.FirstLocal
import LeanPool.FPPFluctuations.Lattice.PowDirect.Localization
import LeanPool.FPPFluctuations.Lattice.PowDirect.Macroscopic
import LeanPool.FPPFluctuations.Lattice.PowDirect.Propagation
import LeanPool.FPPFluctuations.Lattice.PowDirect.Support
import LeanPool.FPPFluctuations.Lattice.PowPatch.Terminal
import LeanPool.FPPFluctuations.Lattice.PowPatch.ExitHeight
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.ScRegular
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The orientation theorem at the first movement distance (power.tex, lines 294–326). -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance SimpleGraph

private theorem pow_direct_exists_first_macro_support (μ : PtNorm 1)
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

private theorem pow_direct_eventually_first_delta_small {a B : ℝ} (ha : 0 < a) (hB : 1 ≤ B) :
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

private theorem pow_direct_exists_forwardAt_goodEvent
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (K : ℕ) (A : ℝ) (hA : 0 < A) (a : ℝ) (ha : 0 < a) (ha₁ : a < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℝ, 0 < q → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
      ∃ G : Set (Config 1), MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) ∧
      ∀ (t p : ℝ), |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
      ∀ ψ : ℤ → ℝ, (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      ∀ (ω : Config 1), ω ∈ G → ∀ (k y : ℤ), |(k : ℝ)| ≤ n →
      ∀ (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
        PowNearTerminal n ω (fun a => -p * a + ψ a) k y γ 3 →
        ∀ j : ℕ, j ≤ γ.length →
          PowRegularFrom μ n (γ.getVert j) K A a ((powFirstMove a n : ℝ) / 100) ω →
          PowForwardAt γ j (powFirstMove a n) := by
  obtain ⟨θ, hθ, hforward⟩ := exists_pow_direct_fst_ge_of_support_close μ hS hC1
  obtain ⟨δ, hδ, hmacrosupport⟩ := pow_direct_exists_first_macro_support μ hC1 hθ
  obtain ⟨D, hD, hcompare⟩ := exists_pow_direct_support_compare μ hC1
  obtain ⟨κ, hκ, hpen⟩ := powPatch_exists_penalty_gap μ hS hC1
  obtain ⟨B, M₁, hB, _, hbox⟩ := pow_direct_exists_localization μ A a κ hA ha hκ
  obtain ⟨η₀, M₂, hη₀, _, hmacro⟩ :=
    pow_direct_exists_macroscopic_gap μ hC1 A a B δ hA ha hB hδ
  obtain ⟨K', A', hK', hA', htest⟩ := pow_direct_exists_first_test_event F hexp hW P hP μ hμ
  let η := min (κ / 2) η₀
  let J := D * (18 * A + 3) ^ (1 / 5 : ℝ)
  let H := D * (18 * A' + 3) ^ (1 / 5 : ℝ)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hb := pow_direct_eventually_first_budget ha ha₁ hJ hH (by positivity : 0 < θ / 4)
  have hN : ∀ᶠ n : ℕ in atTop, M₁ ≤ (n : ℝ) ∧ M₂ ≤ (n : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max M₁ M₂)] with n hn
    exact ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hN.and
    ((pow_direct_eventually_first_move_bounds ha ha₁).and (hb.and
      (pow_direct_eventually_first_delta_small ha hB))))
  refine ⟨η, lt_min (by positivity) hη₀, ?_⟩
  intro q hq
  obtain ⟨n₀, hn₀, htest⟩ := htest B hB q hq
  refine ⟨max n₀ N, hn₀.trans (le_max_left _ _), ?_⟩
  intro n hn
  have hn' := (le_max_left n₀ N).trans hn
  have hn₂ := hn₀.trans hn'
  have hn₀' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨⟨hM₁, hM₂⟩, ⟨hL, hU, hR, hlog, _, hlcut⟩, ⟨budget, hanti, hzero, hbudget, hlow, hhigh⟩,
    hδsmall⟩ :=
    hN n ((le_max_right n₀ N).trans hn)
  obtain ⟨G, hG, hprob, htest⟩ := htest n hn'
  refine ⟨G, hG, hprob, ?_⟩
  intro t p ht hp ψ hψ ω hω k y hk γ hnear j hj hreg
  have hpen' := hpen t p η ψ ht (min_le_left _ _) hp hψ
  have hbox' := hbox hM₁ hlcut hreg (fun u v => (hpen' u v).1) hnear
  have hmacro' := hmacro hn₂ hM₂ hlcut hreg ht
    (fun u v => (hpen' u v).2.trans (by
      have hh := mul_le_mul_of_nonneg_right (min_le_right (κ / 2) η₀) (abs_nonneg ((u : ℝ) - v))
      linarith only [hh])) hnear hbox'
  let R := (powFirstMove a n : ℝ) / 4
  let v (i : ℕ) := point (γ.getVert (max i j)) - point (γ.getVert (min i j))
  let L := fderiv ℝ (fun w => μ.val w)
  have hx : γ.getVert j ∈ stripCompareBox 0 ⌈(B + 1) * (n : ℝ)⌉₊ := by
    apply stripCompare_mem_box
    have hh := norm_sub_le_norm_sub_add_norm_sub (point (γ.getVert j)) (point (vtx 0 k))
      (point (0 : Vertex 1))
    have hjk : ‖point (vtx 0 k) - point (γ.getVert j)‖ ≤ B * n := by
      simpa only [Walk.getVert_zero] using hbox' 0
    have hk' : ‖point (vtx 0 k) - point (0 : Vertex 1)‖ ≤ n := by
      rw [powPatch_vtx_sub_point]
      change ‖pt2 (((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) ((k : ℝ) - ((0 : ℤ) : ℝ))‖ ≤ n
      simp only [Int.cast_zero, sub_zero]
      exact (by simpa only [abs_zero, zero_add] using pow_norm_pt2_le 0 (k : ℝ) :
        ‖pt2 0 (k : ℝ)‖ ≤ |(k : ℝ)|).trans hk
    rw [norm_sub_rev] at hjk
    exact (hh.trans (by linarith only [hjk, hk'] : _ ≤ (B + 1) * (n : ℝ))).trans (Nat.le_ceil _)
  have hlarge (i : ℕ) (_hi : i ≤ γ.length) (hi' : (n : ℝ) / 4 ≤ ‖v i‖) :
      ‖L (v i) - L (pt2 1 t)‖ ≤ θ / 2 :=
    hmacrosupport t (v i) n hn₀' hi' (hmacro' i)
  have hlocal (r : ℝ) (hr : R ≤ r) (i l : ℕ) (_hi : i ≤ γ.length) (_hl : l ≤ γ.length)
      (hir : r ≤ ‖v i‖) (hri : ‖v i‖ ≤ 3 * r) (hlr : r ≤ ‖v l‖) (hrl : ‖v l‖ ≤ 3 * r) :
      ‖L (v i) - L (v l)‖ ≤ budget r - budget (2 * r) :=
    pow_direct_first_local_charge μ hD.le hcompare hA hA' hK' ha ha₁ hB hL hU hR hlog hδsmall
      hnear hreg hbox' (htest ω hω _ hx) budget hlow hhigh r hr i l hir hri hlr hrl
  change ∀ i ≤ γ.length, R ≤ ‖v i‖ → ‖v i‖ / 3 ≤ (v i).fst
  intro i hi hir
  have hR₁ : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 2).trans hR
  have hclose := pow_direct_propagate_support γ j hj L (L (pt2 1 t)) hR₁ budget hanti
    hzero hlocal hlarge i hi hir
  change ‖L (v i) - L (pt2 1 t)‖ ≤ 2 * budget ‖v i‖ + θ / 2 at hclose
  have hsmall' : budget ‖v i‖ ≤ θ / 4 := (hanti hir).trans hbudget
  exact hforward t (v i) ht (norm_pos_iff.mp (by linarith only [hR₁, hir]))
    (hclose.trans (by linarith only [hsmall']))

/-- The good event is independent of the slope, terminal perturbation, and starting height. -/
theorem pow_exists_forwardAt_goodEvent_of_inputs
    (h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 3 →
              ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
                c * n ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K : ℕ) (A : ℝ) (hA : 0 < A) (a : ℝ) (ha : 0 < a) (ha₁ : a < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℝ, 0 < q → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
      ∃ G : Set (Config 1), MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) ∧
      ∀ (t p : ℝ), |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
      ∀ ψ : ℤ → ℝ, (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      ∀ (ω : Config 1), ω ∈ G → ∀ (k y : ℤ), |(k : ℝ)| ≤ n →
      ∀ (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
        PowNearTerminal n ω (fun a => -p * a + ψ a) k y γ 3 →
        ∀ j : ℕ, j ≤ γ.length →
          PowRegularFrom μ n (γ.getVert j) K A a ((powFirstMove a n : ℝ) / 100) ω →
          PowForwardAt γ j (powFirstMove a n) := by
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
      isC1HolderOnCircle_of_atom_lt_half_of_inputs
        h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half
        F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  exact pow_direct_exists_forwardAt_goodEvent F hexp hW P hP μ hμ hS hC1 K A hA a ha ha₁

end FPPLattice
