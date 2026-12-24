/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Enlargement
public import LeanPool.OrdinaryChowla.Lift.UniformPoly

/-! # Polynomial logarithmic lifting on the prescribed graph -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter Chowla.PrimeTwist ErdosGRH
universe u

/-- A dense set of vertices admits smooth approximations with a shared denominator and
logarithmic coefficient. -/
def SmoothConclusion {α : Type*} (E : Edges α) (x : α → ℝ) (f : α → ℝ[X])
    (P : Finset ℕ) (k : ℕ) (Y h L M : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (T : ℝ), Y * (P.card : ℝ) ^ 2 / M ≤ countEdges E S S ∧
    0 < b ∧ (b : ℝ) ≤ M ∧ |T| ≤ M * L * Y ^ (k + 1) ∧
    ∀ a ∈ S, Smooth (f a) k b (h * x a) h Y T (M * L)

/-- The polynomial lifting theorem. All choices, including the common
denominator and the surviving vertices, are independent of the enlargement
and derivative order. -/
theorem polynomial (hGRH : GRH.DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q ^ 5 * E₀ ≤ h →
        (P.card : ℝ) ^ (-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀ : ℝ) ≤ 1 / δ ^ D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        SmoothConclusion E x f P k Y h E₀ (A / δ ^ n) := by
  obtain ⟨A, n, a, hA, ha, ht⟩ := uniform_result.{u} hGRH k D
  refine ⟨A, n, a, hA, ha, ?_⟩
  filter_upwards [ht, eventually_scale hGRH] with Y hY hs
  intro Q hq hu P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb hb' hf hc
  have hQ := hp.qpos
  have hδ := density_pos (hs Q hq hu).npos hd
  have h0 := zero_lt_one.trans_le hA
  have h1 := zero_lt_one.trans_le hE
  have h2 : 0 < h := lt_of_lt_of_le (by positivity) hh
  obtain ⟨S, b, T, hc', hpos, hle, hT, hg⟩ := hY Q hq hu hp hsym hE hh hd hd' he hb hb' hf hc
  exact ⟨S, b, T, hc', hpos, hle, hT, fun i hi => (hg i hi).toSmooth (hf i) h2 hp.ypos
    (hp.scale i).1 (by positivity) hT⟩

/-- Lipschitz form used for passage to an abelian phase on integer rows. -/
theorem lipschitz (hGRH : GRH.DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    LipschitzTheorem.{u} k D := by
  obtain ⟨A, n, a, hA, ha, ht⟩ := polynomial.{u} hGRH k D
  have hF : 1 ≤ lipFactor k := le_max_left _ _
  refine ⟨lipFactor k * A, n, a, one_le_mul_of_one_le_of_one_le hF hA, ha, ?_⟩
  filter_upwards [ht, eventually_scale hGRH] with Y hY hs
  intro Q hq hu P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb hb' hf hc
  have hQ := hp.qpos
  have hδ := density_pos (hs Q hq hu).npos hd
  have h0 := zero_lt_one.trans_le hA
  have h1 := zero_lt_one.trans_le hE
  have h2 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hy := hp.ypos
  obtain ⟨S, b, T, hc', hpos, hle, hT, hg⟩ := hY Q hq hu hp hsym hE hh hd hd' he hb hb' hf hc
  have hle' : A / δ ^ n ≤ lipFactor k * A / δ ^ n :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left h0.le hF) (by positivity)
  refine ⟨S, b, T, (div_le_div_of_nonneg_left (by positivity) (by positivity) hle').trans hc',
    hpos, hle.trans hle', hT.trans ?_, ?_⟩
  · gcongr
  intro i hi
  rw [mul_div_assoc, mul_assoc]
  exact (hg i hi).toLocal h2 (by linarith [(hs Q hq hu).y16]) (hp.scale i).1 (by positivity)

end Poly
end
end Chowla.Lift
