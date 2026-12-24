/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Finite
public import LeanPool.OrdinaryChowla.Mellin.Prime
public import LeanPool.OrdinaryChowla.Mellin.Scales
public import LeanPool.OrdinaryChowla.PeriodicTwists.Bound
public import LeanPool.OrdinaryChowla.PeriodicTwists.Second
public import LeanPool.OrdinaryChowla.LogWeight.Cofactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Uniform Archimedean estimate for the two marked prime bands

The preceding finite Mellin analysis gives a sum of maximal subinterval
norms, with a common polynomial-height Archimedean twist and a separately
chosen periodic multiplier on each interval.

* `Mellin.Nodes` gives an exact partition of unity by equally spaced
  Fejér kernels, with the corresponding coefficient energy identity.
* `Mellin.Localization` labels each node by a value of the interval test.
  Only sites within distance `16*Q^2` of a boundary and the kernel tails
  contribute to the smoothing error.
* `Mellin.Products` extends the coefficients outside the target windows
  by truncating only the cofactor, preserving an exact factorization on
  the finite grid.
* `Mellin.Spectrum` combines the prime and cofactor estimates at the
  threshold `saving X ^ 2`. The high frequencies use the weighted mean
  square from `Mellin.Energy` and the low frequencies use the cofactor
  estimate from `LogWeight.Cofactor`.
-/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open PrimeTwist Levels.Band MarkedArithmetic PeriodicTwists Filter

/-- Archimedean estimate with all character and period costs included. -/
theorem eventually_target (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (ι : Type*) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in atTop, Target ι X C := by
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    prime_bound hGRH (C + 3) (by linarith), LogWeight.eventually_cofactor hGRH]
    with X hX hL hprime hlow
  intro S P D Q H K τ j hS hT hDQ hd hQ hQ' hD hb hK hKP hKU hτ A B w hw
  have hX₁ : 1 ≤ X := by linarith
  have hq := hT.ppos.trans hT.ple
  have hq₀ := zero_lt_one.trans_le hq
  have hq' := hQ'.trans (Real.rpow_le_self_of_one_le hX₁ (by norm_num))
  have hU := saving_ge hL
  have hu := zero_lt_one.trans_le hU
  have hU₂ := saving_sq hL
  have hU₇ := saving_prime hL hQ
  have hUQ : saving X ^ 2 ≤ Q :=
    (pow_le_pow_right₀ hU (by decide : 2 ≤ 7)).trans hU₇
  have hU' : saving X ≤ saving X ^ 2 := by nlinarith
  obtain ⟨hH, hb'⟩ := budget_lower hS.hpos hb
  have hS' : LargePrimes S K :=
    fun p hp => ⟨hS.prime p hp, hKP.trans_le (hS.ple.trans (hS.span p hp).1)⟩
  have hT' : LargePrimes (dyadicPrimes Q) K :=
    fun p hp => ⟨hT.prime p hp, hKP.trans_le (hT.ple.trans (hT.span p hp).1)⟩
  refine periodic_bound hS' hT' hK hq₀.le (by positivity :
    0 ≤ 10 ^ 20 / saving X) w hw ?_
  intro g hg hg'
  let Y := X / g / Q
  have hyx : Q * Y = X / g := mul_div_cancel₀ _ hq₀.ne'
  obtain ⟨hY₀, hY'⟩ := cofactor_scale hX₁ hq hQ' hg
    (hg'.trans (hKU.trans (hU'.trans hUQ)))
  have hY : 1 ≤ Y := (Real.one_le_rpow hX₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hY₀
  let m := ⌈Y⌉₊
  have hm : Y ≤ (m : ℝ) := Nat.le_ceil _
  have hm' : (m : ℝ) ≤ 2 * Y := by
    dsimp only [m]
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hY)]
  have hν := second_nu hS hY hb'
  have hw' := second_joint hS hT hd hDQ (one_le_mul_of_one_le_of_one_le hq hY) hb
  rw [← hyx]
  intro I J win hs q _ hχ χ
  have hχ' := hχ.trans hKU
  have hχ'' : (q : ℝ) ≤ X ^ (C + 3) :=
    ((hχ'.trans (hU'.trans hUQ)).trans hq').trans
      (Real.self_le_rpow_of_one_le hX₁ (by linarith))
  refine windowed_character hS hT hd hY hU hUQ hm hm' χ hν hw' ?_ ?_ win hs
  · exact fun z hz => hprime hT hu hH hU₇ hQ hq' hχ'' χ _
      (grid_height hX hC hτ hY' hm' hz)
  intro s hs'
  exact (hlow χ s hS hD hY₀ (hχ'.trans (hU'.trans hU₂)) (hs'.trans hU₂)).trans
    (div_le_div_of_nonneg_left (by positivity) hu (saving_low hL))

end Chowla.Mellin
