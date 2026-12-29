/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Lattice.PowDirect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
public import LeanPool.FPPFluctuations.Lattice.PowDirect.FirstEvent
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.PowDirect.Propagation
import LeanPool.FPPFluctuations.Lattice.PowDirect.Subpaths
import LeanPool.FPPFluctuations.Lattice.PowDirect.Support
import LeanPool.FPPFluctuations.Lattice.PowDirect.Tests
import LeanPool.FPPFluctuations.Lattice.PowTest.Consequences
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
/-! Local comparisons and the two error sums for the growing movement cutoff (pl:1380–1389). -/

public section

open Filter
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The movement cutoff grows to infinity, and its logarithm is at least half the
logarithm of the outer logarithmic scale. -/
theorem orient_eventually_first_move_bounds :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log n
      let U := Real.log L
      let R := (firstMove n : ℝ) / 4
      1 ≤ L ∧ 2 ≤ U ∧ 2 ≤ R ∧ U / 2 ≤ Real.log R ∧
        U - 4 * Real.log U - Real.log 4 ≤ Real.log R ∧
        (firstMove n : ℝ) / 100 ≤ n := by
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hU := Real.tendsto_log_atTop.comp hL
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hU
  filter_upwards [hL.eventually_ge_atTop 1,
    hU.eventually_ge_atTop (max 2 (4 * Real.log 4)),
    hp.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 32)),
    eventually_ge_atTop 2] with n hLn hUn hpn hn
  let L := Real.log n
  let U := Real.log L
  let X := L / U ^ (4 : ℕ)
  let R := (firstMove n : ℝ) / 4
  have hU₂ : 2 ≤ U := (le_max_left _ _).trans hUn
  have hU₀ : 0 < U := by linarith only [hU₂]
  have hX : 0 < X := div_pos (zero_lt_one.trans_le hLn) (by positivity)
  have hceil : X ≤ (firstMove n : ℝ) := Nat.le_ceil X
  have hXR : X / 4 ≤ R := div_le_div_of_nonneg_right hceil (by norm_num)
  have hR : 0 < R := (by positivity : 0 < X / 4).trans_le hXR
  have heq : Real.log (X / 4) = U - 4 * Real.log U - Real.log 4 := by
    rw [Real.log_div hX.ne' (by norm_num)]
    dsimp only [X]
    rw [Real.log_div (zero_lt_one.trans_le hLn).ne' (pow_ne_zero _ hU₀.ne'), Real.log_pow]
    rfl
  have hbound := Real.log_le_log (by positivity : 0 < X / 4) hXR
  rw [heq] at hbound
  have hpow : U ^ (1 / 2 : ℝ) ≤ U / 32 := by
    have hh := mul_le_mul_of_nonneg_right hpn.le hU₀.le
    change U ^ (-(1 / 2 : ℝ)) * U ≤ (1 / 32) * U at hh
    have he : U ^ (-(1 / 2 : ℝ)) * U = U ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one U]
      rw [← Real.rpow_add hU₀, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    rw [he] at hh
    linarith only [hh]
  have hlogU := Real.log_le_rpow_div hU₀.le (by norm_num : (0 : ℝ) < 1 / 2)
  have hFour : 4 * Real.log 4 ≤ U := (le_max_right 2 _).trans hUn
  have hhalf : U / 2 ≤ Real.log R := by linarith only [hbound, hlogU, hpow, hFour]
  have hR₂ : 2 ≤ R := by
    apply (Real.log_le_log_iff (by norm_num) hR).mp
    have hlog₂ : Real.log 2 ≤ 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
        (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)))
    linarith only [hlog₂, hhalf, hU₂]
  have hXn : X ≤ L := div_le_self (zero_le_one.trans hLn)
    (one_le_pow₀ (by linarith only [hU₂] : 1 ≤ U))
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlast : (firstMove n : ℝ) / 100 ≤ n := by
    have hh := Nat.ceil_lt_add_one hX.le
    change (firstMove n : ℝ) < X + 1 at hh
    linarith only [hh, hXn, Real.log_le_sub_one_of_pos hn₀, hn₀]
  exact ⟨hLn, hU₂, hR₂, hhalf, hbound, hlast⟩

private theorem orient_log_doubling_charge {T r : ℝ} (hr : 2 ≤ r) (hrT : r ≤ T) :
    Real.log 2 ≤ max 0 (Real.log (2 * T) - Real.log (max 2 r)) -
      max 0 (Real.log (2 * T) - Real.log (max 2 (2 * r))) := by
  have hr₀ : 0 < r := by linarith only [hr]
  have hr₂ : 2 ≤ 2 * r := by linarith only [hr]
  have hlog := Real.log_le_log (by positivity : 0 < 2 * r)
    (mul_le_mul_of_nonneg_left hrT (by norm_num : 0 ≤ (2 : ℝ)))
  rw [max_eq_right hr, max_eq_right hr₂, max_eq_right (sub_nonneg.mpr hlog),
    max_eq_right (sub_nonneg.mpr ((Real.log_le_log hr₀ (by linarith only [hr])).trans hlog)),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr₀.ne']
  linarith

/-- The regularity error below the test radius and the power error above it can
both be paid by a nonnegative antitone budget whose initial value tends to zero. -/
theorem orient_eventually_growing_budget {a J H θ : ℝ} (ha : 0 < a)
    (hJ : 0 ≤ J) (hH : 0 ≤ H) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop,
      let R := (firstMove n : ℝ) / 4
      let T := powFirstTestRadius n
      let L := Real.log n
      let U := Real.log L
      ∃ budget : ℝ → ℝ, Antitone budget ∧ (∀ r, 0 ≤ budget r) ∧ budget R ≤ θ ∧
        (∀ r, R ≤ r → r ≤ T →
          J * (U / 2) ^ (-(a / 50)) ≤ budget r - budget (2 * r)) ∧
        (∀ r, R ≤ r → T ≤ r →
          H * (L / r) ^ (1 / 50 : ℝ) ≤ budget r - budget (2 * r)) := by
  let p : ℝ := 1 / 50
  let σ : ℝ := a / 100
  let c := Real.log 2
  let b := 1 - (2 : ℝ) ^ (-p)
  have hp : 0 < p := by dsimp [p]; norm_num
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hb : 0 < b := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos
  hp))
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hU := Real.tendsto_log_atTop.comp hL
  let M := Real.log 8 + 14 / σ
  let Q := J / c * (1 / 2 : ℝ) ^ (-(a / 50)) * M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hq : Tendsto (fun n : ℕ => Q * Real.log (Real.log n) ^ (-σ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop hσ).comp hU).const_mul Q
  have hpow : Tendsto (fun n : ℕ => (H / b) * Real.log (Real.log n) ^ (-(10 * p))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop (by positivity : 0 <
    10 * p)).comp hU).const_mul (H / b)
  filter_upwards [orient_eventually_first_move_bounds,
    (hq.eventually (eventually_lt_nhds (by positivity : 0 < θ / 2))),
    (hpow.eventually (eventually_lt_nhds (by positivity : 0 < θ / 2)))] with n hn hqn hpn
  dsimp only at hn
  obtain ⟨hL₁, hU₂, hR₂, _, hRlog, _⟩ := hn
  let R := (firstMove n : ℝ) / 4
  let T := powFirstTestRadius n
  let L := Real.log n
  let U := Real.log L
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hU₁ : 1 ≤ U := by linarith only [hU₂]
  have hU₀ : 0 < U := zero_lt_one.trans_le hU₁
  have hT₀ : 0 < T := by dsimp [T, powFirstTestRadius]; positivity
  let j := J / c * (U / 2) ^ (-(a / 50))
  let low (r : ℝ) := j * max 0 (Real.log (2 * T) - Real.log (max 2 r))
  let high (r : ℝ) := (H / b) * (L / max T (max 2 r)) ^ p
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hl₀ (r : ℝ) : 0 ≤ low r := mul_nonneg hj (le_max_left _ _)
  have hh₀ (r : ℝ) : 0 ≤ high r := by dsimp [high]; positivity
  have hl : Antitone low := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left (max_le_max_left _ (sub_le_sub_left (Real.log_le_log
      (by linarith only [le_max_left (2 : ℝ) x]) (max_le_max_left _ hxy)) _)) hj
  have hh : Antitone high := by
    intro x y hxy
    have hx : 0 < max T (max 2 x) := hT₀.trans_le (le_max_left _ _)
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hH hb.le)
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hL₀.le hx (max_le_max_left _ (max_le_max_left _ hxy))) hp.le
  refine ⟨fun r => low r + high r, fun x y hxy => add_le_add (hl hxy) (hh hxy),
    fun r => add_nonneg (hl₀ r) (hh₀ r), ?_, ?_, ?_⟩
  · have hlogT : Real.log (2 * T) = c + U + 10 * Real.log U := by
      change Real.log (2 * (L * U ^ (10 : ℕ))) = _
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero hL₀.ne' (pow_ne_zero _ hU₀.ne')),
        Real.log_mul hL₀.ne' (pow_ne_zero _ hU₀.ne'), ← Real.rpow_natCast,
        Real.log_rpow hU₀]
      norm_num [c, U]
      ring
    have hlog8 : Real.log 8 = c + Real.log 4 := by
      rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hlogU := Real.log_le_rpow_div hU₀.le hσ
    have hUσ : 1 ≤ U ^ σ := Real.one_le_rpow hU₁ hσ.le
    have hdiff : max 0 (Real.log (2 * T) - Real.log (max 2 R)) ≤ M * U ^ σ := by
      rw [max_eq_right hR₂, hlogT]
      apply max_le (by positivity)
      change U - 4 * Real.log U - Real.log 4 ≤ Real.log R at hRlog
      dsimp only [M]
      have hlogU' : 14 * Real.log U ≤ (14 / σ) * U ^ σ :=
        (mul_le_mul_of_nonneg_left hlogU (by norm_num : 0 ≤ (14 : ℝ))).trans_eq (by ring)
      have hlog8' := mul_le_mul_of_nonneg_left hUσ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8))
      change c + U + 10 * Real.log U - Real.log R ≤ (Real.log 8 + 14 / σ) * U ^ σ
      linarith only [hlog8, hRlog, hlogU', hlog8']
    have hlow : low R ≤ Q * U ^ (-σ) := by
      refine (mul_le_mul_of_nonneg_left hdiff hj).trans_eq ?_
      dsimp only [j, Q]
      rw [div_eq_mul_inv U 2, mul_comm U, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)⁻¹) hU₀.le]
      have he : U ^ (-(a / 50)) * U ^ σ = U ^ (-σ) := by
        rw [← Real.rpow_add hU₀]
        congr 1
        dsimp only [σ]
        ring
      rw [← he]
      ring_nf
    have hhigh : high R ≤ (H / b) * U ^ (-(10 * p)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hH hb.le)
      refine (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hL₀.le hT₀ (le_max_left _ _)) hp.le).trans_eq ?_
      change (L / (L * U ^ (10 : ℕ))) ^ p = _
      rw [div_mul_eq_div_div, div_self hL₀.ne', one_div, ← Real.rpow_natCast,
        ← Real.rpow_neg hU₀.le, ← Real.rpow_mul hU₀.le]
      congr 1
      ring
    linarith only [hlow, hhigh, hqn, hpn]
  · intro r hr hrT
    have hcharge := mul_le_mul_of_nonneg_left (orient_log_doubling_charge (hR₂.trans hr) hrT) hj
    have he : j * c = J * (U / 2) ^ (-(a / 50)) := by dsimp [j]; field_simp
    rw [he, mul_sub] at hcharge
    change _ ≤ (low r + high r) - (low (2 * r) + high (2 * r))
    have hmono := hh (show r ≤ 2 * r by linarith only [hR₂, hr])
    change _ ≤ low r - low (2 * r) at hcharge
    linarith only [hcharge, hmono]
  · intro r hr hTr
    have hr₂ := hR₂.trans hr
    have hr₀ : 0 < r := by linarith only [hr₂]
    have hr₂' : 2 ≤ 2 * r := by linarith only [hr₂]
    have hTr' : T ≤ 2 * r := hTr.trans (by linarith only [hr₂])
    have he : (L / (2 * r)) ^ p = (L / r) ^ p * (2 : ℝ) ^ (-p) := by
      rw [show L / (2 * r) = L / r * (2 : ℝ)⁻¹ by ring,
        Real.mul_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num), Real.inv_rpow (by
        norm_num)]
    have hcharge : high r - high (2 * r) = H * (L / r) ^ p := by
      dsimp only [high]
      rw [max_eq_right hr₂, max_eq_right hr₂', max_eq_right hTr, max_eq_right hTr', he]
      rw [show H / b * (L / r) ^ p - H / b * ((L / r) ^ p * (2 : ℝ) ^ (-p)) =
        (H / b * b) * (L / r) ^ p by dsimp only [b]; ring, div_mul_cancel₀ _ hb.ne']
    have hmono := hl (show r ≤ 2 * r by linarith only [hr₂])
    change H * (L / r) ^ p ≤ (low r + high r) - (low (2 * r) + high (2 * r))
    linarith only [hcharge, hmono]

private theorem orient_test_triangle (μ : PtNorm 1) {n K s : ℕ} {A δ r : ℝ}
    {ω : Config 1} {f : ℤ → ℝ} {k y : ℤ} {γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)}
    {j : ℕ} (hK : 1 ≤ K) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hnear : PowNearTerminal n ω f k y γ 3)
    (htest : PowLocalTest μ n (γ.getVert j) s K A δ ω)
    (hwidth : 10 * δ * (s : ℝ) ≤ n) (hrs : 3 * r ≤ (s : ℝ)) :
    ∀ a b c : ℕ, a ≤ b → b ≤ c →
      ‖point (γ.getVert a) - point (γ.getVert j)‖ ≤ 3 * r →
      ‖point (γ.getVert b) - point (γ.getVert j)‖ ≤ 3 * r →
      ‖point (γ.getVert c) - point (γ.getVert j)‖ ≤ 3 * r →
      μ.val (point (γ.getVert b) - point (γ.getVert a)) +
        μ.val (point (γ.getVert c) - point (γ.getVert b)) -
        μ.val (point (γ.getVert c) - point (γ.getVert a)) ≤ 3 * (A * δ * (s : ℝ)) + 3 := by
  intro a b c hab hbc ha hb hc
  have hin (i : ℕ) : InStrip 0 n (γ.getVert i) :=
    contact_support_inStrip γ hnear.1 ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support γ i)
  have hfit {i l : ℕ} (hi : ‖point (γ.getVert i) - point (γ.getVert j)‖ ≤ 3 * r)
      (hl : ‖point (γ.getVert l) - point (γ.getVert j)‖ ≤ 3 * r) :=
    powLocalTest_passageTime_bounds hK hA hδ htest (stripCompare_mem_box (hi.trans hrs))
      (stripCompare_mem_box (hl.trans hrs))
  have h₁ := (abs_le.mp (hfit ha hb).1).1
  have h₂ := (abs_le.mp (hfit hb hc).1).1
  have h₃ := (abs_le.mp ((hfit ha hc).2 (hin a) (hin c) hwidth)).2
  exact pow_direct_triangle_of_passageTime_bounds_at_indices μ γ hnear a b c hab hbc
    (by linarith only [h₁]) (by linarith only [h₂]) (by linarith only [h₃])

/-- The selected dyadic test bounds the support change for all comparable displacements. -/
theorem orient_growing_local_charge
    (μ : PtNorm 1) {D : ℝ} (hD : 0 ≤ D)
    (hcompare : ∀ (u v : Pt 1) (r E : ℝ), 0 < r → r ≤ ‖u‖ → r ≤ ‖v‖ →
      (μ.val u + μ.val (v - u) - μ.val v ≤ E ∨
       μ.val v + μ.val (u - v) - μ.val u ≤ E ∨ μ.val u + μ.val v - μ.val (u + v) ≤ E) →
      ‖fderiv ℝ (fun z => μ.val z) u - fderiv ℝ (fun z => μ.val z) v‖ ≤
        D * (E / r) ^ (1 / 5 : ℝ))
    {n K K' : ℕ} {A A' a B : ℝ} {ω : Config 1} {f : ℤ → ℝ}
    {k y : ℤ} {γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)} {j : ℕ}
    (hA : 0 < A) (hA' : 0 < A') (hK' : 1 ≤ K') (ha : 0 < a)
    (hB : 1 ≤ B) (hL : 1 ≤ Real.log n)
    (hU : 2 ≤ Real.log (Real.log n))
    (hR₂ : 2 ≤ (firstMove n : ℝ) / 4)
    (hlog : Real.log (Real.log n) / 2 ≤ Real.log ((firstMove n : ℝ) / 4))
    (hinitial : 1 / ((firstMove n : ℝ) / 4) ≤
      (Real.log (Real.log n) / 2) ^ (-(a / 10)))
    (hsmall : (Real.log (Real.log n) / 2) ^ (-(a / 10)) ≤ 1 / (60 * B))
    (hnear : PowNearTerminal n ω f k y γ 3)
    (hreg : PowRegularFrom μ n (γ.getVert j) K A a ((firstMove n : ℝ) / 100) ω)
    (hbox : ∀ i : ℕ, ‖point (γ.getVert i) - point (γ.getVert j)‖ ≤ B * n)
    (htest : ∀ s : ℕ, powFirstTestRadius n ≤ s → (s : ℝ) ≤ 6 * B * n →
      powFirstTestDelta n s ≤ 1 / (60 * B) ∧
      PowLocalTest μ n (γ.getVert j) s K' A' (powFirstTestDelta n s) ω)
    (budget : ℝ → ℝ)
    (hbudget₁ : ∀ r, (firstMove n : ℝ) / 4 ≤ r → r ≤ powFirstTestRadius n →
      (D * (18 * A + 3) ^ (1 / 5 : ℝ)) * (Real.log (Real.log n) / 2) ^ (-(a / 50)) ≤
        budget r - budget (2 * r))
    (hbudget₂ : ∀ r, (firstMove n : ℝ) / 4 ≤ r → powFirstTestRadius n ≤ r →
      (D * (18 * A' + 3) ^ (1 / 5 : ℝ)) * (Real.log n / r) ^ (1 / 50 : ℝ) ≤
        budget r - budget (2 * r)) :
    ∀ r : ℝ, (firstMove n : ℝ) / 4 ≤ r → ∀ i l : ℕ,
      let v (k : ℕ) := point (γ.getVert (max k j)) - point (γ.getVert (min k j))
      r ≤ ‖v i‖ → ‖v i‖ ≤ 3 * r → r ≤ ‖v l‖ → ‖v l‖ ≤ 3 * r →
      ‖fderiv ℝ (fun z => μ.val z) (v i) - fderiv ℝ (fun z => μ.val z) (v l)‖ ≤
        budget r - budget (2 * r) := by
  intro r hr i l
  let v (k : ℕ) := point (γ.getVert (max k j)) - point (γ.getVert (min k j))
  change r ≤ ‖v i‖ → ‖v i‖ ≤ 3 * r → r ≤ ‖v l‖ → ‖v l‖ ≤ 3 * r → _
  intro hir hri hlr hrl
  let U := Real.log (Real.log n)
  let L := Real.log n
  let α := U / 2
  have hα : 1 ≤ α := by dsimp [α, U]; linarith only [hU]
  have hα₀ : 0 < α := zero_lt_one.trans_le hα
  have hr₂ : 2 ≤ r := hR₂.trans hr
  have hr₀ : 0 < r := by linarith only [hr₂]
  have hlogr : α ≤ Real.log r := hlog.trans (Real.log_le_log (by linarith only [hR₂]) hr)
  have hdist (k : ℕ) : ‖point (γ.getVert k) - point (γ.getVert j)‖ = ‖v k‖ := by
    change ‖point (γ.getVert k) - point (γ.getVert j)‖ =
      ‖point (γ.getVert (max k j)) - point (γ.getVert (min k j))‖
    rcases le_total k j with h | h
    · rw [max_eq_right h, min_eq_left h, norm_sub_rev]
    · rw [max_eq_left h, min_eq_right h]
  have hrB : r ≤ B * n := hir.trans ((hdist i).ge.trans (hbox i))
  have hnode (q : ℕ) (hq : q = j ∨ q = i ∨ q = l) :
      ‖point (γ.getVert q) - point (γ.getVert j)‖ ≤ 3 * r := by
    rcases hq with rfl | rfl | rfl
    · rw [sub_self, norm_zero]
      positivity
    · rwa [hdist]
    · rwa [hdist]
  obtain ⟨s, hs, hrs, hsr⟩ := pow_direct_exists_dyadic_ge (s := 3 * r) (by linarith only [hr₂])
  have hrs' : r ≤ (s : ℝ) := hrs.trans' (by linarith only [hr₂])
  have hs₀ : 0 < (s : ℝ) := hr₀.trans_le hrs'
  have hsB : (s : ℝ) ≤ 6 * B * n := hsr.trans (by linarith only [hrB])
  have hcharge {N : ℕ} {M δ x : ℝ} (hN : 1 ≤ N) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
      (hx : 0 ≤ x) (hδx : δ ≤ x) (hδB : δ ≤ 1 / (60 * B)) (hinv : 1 / r ≤ x)
      (ht : PowLocalTest μ n (γ.getVert j) s N M δ ω) :
      ‖fderiv ℝ (fun z => μ.val z) (v i) - fderiv ℝ (fun z => μ.val z) (v l)‖ ≤
        (D * (18 * M + 3) ^ (1 / 5 : ℝ)) * x ^ (1 / 5 : ℝ) := by
    have hwidth : 10 * δ * (s : ℝ) ≤ n := by
      have hh := (le_div_iff₀ (by positivity : 0 < 60 * B)).mp hδB
      have hh' : 60 * δ * B ≤ 1 := by linarith only [hh]
      have hmul := mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have hmul' := mul_le_mul_of_nonneg_left hsB (show 0 ≤ 10 * δ by positivity)
      nlinarith only [hmul, hmul']
    let E := 3 * (M * δ * (s : ℝ)) + 3
    have htri := orient_test_triangle μ hN hM hδ hnear ht hwidth hrs
    have hdef := pow_direct_compare_at_indices γ μ j i l (E := E)
      (fun a b c hab hbc ha hb hc => htri a b c hab hbc (hnode a ha) (hnode b hb) (hnode c hc))
    have hEr : E / r ≤ (18 * M + 3) * x := by
      have h₁ : δ * (s : ℝ) ≤ x * (6 * r) := mul_le_mul hδx (by linarith only [hsr]) hs₀.le hx
      have h₂ : 1 ≤ x * r := (div_le_iff₀ hr₀).mp hinv
      apply (div_le_iff₀ hr₀).mpr
      dsimp only [E]
      nlinarith only [mul_le_mul_of_nonneg_left h₁ hM, h₂]
    have hbound := hcompare (v i) (v l) r E hr₀ hir hlr hdef
    refine hbound.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg (by dsimp [E]; positivity) hr₀.le) hEr (by norm_num)) hD).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) hx, mul_assoc]
  by_cases hlow : r ≤ powFirstTestRadius n
  · have hslog : α ≤ Real.log (s : ℝ) := hlogr.trans (Real.log_le_log hr₀ hrs')
    have hδs : powDelta a s ≤ α ^ (-(a / 10)) := by
      rw [powDelta, neg_div]
      exact Real.rpow_le_rpow_of_nonpos hα₀ hslog (by linarith only [ha])
    have hδ₀ : 0 ≤ powDelta a s := Real.rpow_nonneg (hα₀.le.trans hslog) _
    have hlcut : (firstMove n : ℝ) / 100 ≤ (s : ℝ) := by
      linarith only [hr, hrs', (Nat.cast_nonneg (firstMove n) : (0 : ℝ) ≤ firstMove n)]
    have hinv : 1 / r ≤ α ^ (-(a / 10)) :=
      (one_div_le_one_div_of_le (by linarith only [hR₂]) hr).trans hinitial
    have hc := hcharge (pow_direct_one_le_K_of_regularFrom hreg) hA.le hδ₀
      (Real.rpow_nonneg hα₀.le _) hδs (hδs.trans hsmall) hinv (hreg s hs hlcut)
    rw [← Real.rpow_mul hα₀.le, show -(a / 10) * (1 / 5) = -(a / 50) by ring] at hc
    exact hc.trans (hbudget₁ r hr hlow)
  · have hhigh := le_of_lt (lt_of_not_ge hlow)
    have hδs : powFirstTestDelta n s ≤ (L / r) ^ (1 / 10 : ℝ) := by
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (zero_le_one.trans hL) hr₀
      hrs')
        (by norm_num)
    obtain ⟨hδB, ht⟩ := htest s (hhigh.trans hrs') hsB
    have hinv : 1 / r ≤ (L / r) ^ (1 / 10 : ℝ) := by
      calc
        _ = r ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ r ^ (-(1 / 10) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hr₂]) (by
        norm_num)
        _ = (1 / r) ^ (1 / 10 : ℝ) := by
          simpa only [one_div] using (Real.rpow_neg_eq_inv_rpow r (1 / 10))
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hL hr₀.le) (by
        norm_num)
    have hc := hcharge hK' hA'.le (by unfold powFirstTestDelta; positivity)
      (Real.rpow_nonneg (by positivity) _) hδs hδB hinv ht
    rw [← Real.rpow_mul (by positivity : 0 ≤ L / r),
      show (1 / 10 : ℝ) * (1 / 5) = 1 / 50 by norm_num] at hc
    exact hc.trans (hbudget₂ r hr hhigh)

end FPPCurvature
