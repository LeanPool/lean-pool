/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Last
public import LeanPool.OrdinaryChowla.Lift.Packing
public import LeanPool.OrdinaryChowla.Lift.Scale
public import LeanPool.OrdinaryChowla.Paths.Scale
public import LeanPool.OrdinaryChowla.PrimeTwist.Labels

/-! # Absorbing the two mixing errors with a uniform polynomial density loss -/

@[expose] public section

/-! ## The two mixing inputs on the terminal lifted graph -/

section

namespace Chowla.Lift

open Finset Filter ErdosGRH Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum
noncomputable section

variable {α : Type*} {E : Edges α} {P : Finset ℕ}
  {Y Q D : ℝ} {X : α → ℝ} {d : ℕ}

/-- Error from the residue discrepancy estimate. -/
def residueError (N : ℕ) : ℝ := discrepancyConst * 2 * (N : ℝ) ^ (-(2 : ℝ) / 3)

/-- Cost of controlling the roots in residue classes. -/
def residueCost (d : ℕ) : ℝ := 2 * arithmeticConst * rootLoss d

/-- Discrepancy error for locating endpoints in the allowed intervals. -/
def locationError (D : ℝ) (N : ℕ) : ℝ :=
  2 * (discrepancyConst * (4 * (2 * D + 1) + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3))

/-- Constant multiplying the location estimate. -/
def locationCost : ℝ := 4 * arithmeticConst

theorem residueCost_pos (hd : 0 < d) : 0 < residueCost d := by
  have := arithmeticConst_pos
  unfold residueCost rootLoss
  positivity

theorem locationCost_pos : 0 < locationCost :=
  mul_pos (by norm_num) arithmeticConst_pos

theorem Positions.configuration (h : Positions E X P Y Q) (S : Finset α) :
    Configuration S X Y 2 := by
  refine ⟨?_, h.unit_bound S⟩
  intro x _
  constructor <;> linarith [(h.scale x).1, (h.scale x).2, h.hY]

theorem Positions.located (h : Positions E X (dyadicPrimes Q) Y Q)
    (S : Finset α) (F : Edges α) (hF : ∀ x ∈ S, ∀ y ∈ S, F x y ⊆ E x y) :
    Located S S F X X Q 1 := by
  intro x hx y hy p q hpq
  have h' := hF x hx y hy hpq
  exact ⟨(h.labels h').1, (h.labels h').2, (h.loc h').trans (by linarith [h.hQ])⟩

/-- Graph obtained by exchanging the two labels on each edge. -/
def reverse (E : Edges α) : Edges α := fun x y => (E x y).image Prod.swap

@[simp] theorem mem_reverse {x y : α} {p q : ℕ} :
    (p, q) ∈ reverse E x y ↔ (q, p) ∈ E x y := by
  simp [reverse, Prod.ext_iff, and_comm]

theorem reverse_card (E : Edges α) (x y : α) : (reverse E x y).card = (E x y).card :=
  card_image_of_injective _ Prod.swap_injective

theorem eventually_twisted (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      0 < (dyadicPrimes Q).card → ∀ {α : Type*} (E : Edges α) (X : α → ℝ),
      Positions E X (dyadicPrimes Q) Y Q → ∀ (V : Finset α) (d : ℕ), 0 < d →
      TwistedMix E V (dyadicPrimes Q) d (Y ^ C)
        (residueError (dyadicPrimes Q).card) (residueCost d) := by
  filter_upwards [eventually_self_mixing hGRH C hC] with Y hmix
  intro Q hQ hQY hN α E X h V d hd b hb hR S _ f F hf hF
  let : NeZero b := ⟨hb.ne'⟩
  have hc : Compatible S S F f f d := by
    intro i hi j hj p q hpq
    obtain ⟨_, hp, hq, he⟩ := hF i hi j hj hpq
    exact ⟨(ZMod.isUnit_iff_coprime _ _).mpr hp, (ZMod.isUnit_iff_coprime _ _).mpr hq, he⟩
  have hl := h.located S F (by
    rintro x hx y hy ⟨p, q⟩ hpq
    exact (hF _ hx _ hy hpq).1)
  have H := hmix Q 1 2 hQ hQY (inv_le_one_of_one_le₀ h.hY) le_rfl b hR d hd S X f F
    (h.configuration S) hf hl hc
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((dyadicPrimes Q).card : ℝ) ^ 2)).mp
  apply H.trans
  unfold residueError residueCost
  have hY := h.ypos
  have hroot : 0 ≤ rootLoss d := by unfold rootLoss; positivity
  have ha := arithmeticConst_pos
  calc
    _ ≤ discrepancyConst * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) * S.card +
        arithmeticConst * (rootLoss d / Real.sqrt b) * (1 * (2 * Y) * S.card / Y) := by
      gcongr
      exact h.card_bound S
    _ = _ := by field_simp

theorem eventually_spatial (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      0 < (dyadicPrimes Q).card → ∀ {α : Type*} (E : Edges α) (X : α → ℝ),
      Positions E X (dyadicPrimes Q) Y Q → ∀ (V : Finset α) (D : ℝ), 0 ≤ D →
      SpatialMix E V X (dyadicPrimes Q) Y Q D
        (locationError D (dyadicPrimes Q).card) locationCost := by
  filter_upwards [eventually_location_self hGRH] with Y hmix
  intro Q hQ hQY hN α E X h V D hD S _ v s hs hs' hv hloc
  let M := 4 * (2 * D + 1) + 1
  have hc : Configuration S v Y M :=
    ⟨fun x hx => ⟨(hv x hx).1, (hv x hx).2.1⟩,
      h.inverse_unit_bound S hD (fun x hx => (hv x hx).2.2)⟩
  have hl : Located S S (reverse E) v v Q s := by
    intro i hi j hj p q hpq
    have he := mem_reverse.mp hpq
    exact ⟨(h.labels he).2, (h.labels he).1, hloc i hi j hj he⟩
  have H := hmix Q s M hQ hQY hs hs' S v (reverse E) hc hl
  simp only [reverse_card] at H
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((dyadicPrimes Q).card : ℝ) ^ 2)).mp
  apply H.trans
  have hY := h.ypos
  have hs0 := (inv_pos.mpr hY).trans_le hs
  have hM : 0 < M := by unfold M; positivity
  have ha := arithmeticConst_pos
  have hd := discrepancyConst_pos
  calc
    _ ≤ discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) * (2 * Y) +
        arithmeticConst * (s * (2 * Y) * (2 * Y) / Y) := by
      gcongr <;> exact h.card_bound S
    _ = _ := by unfold locationError locationCost M; field_simp; ring

end
end Chowla.Lift

end

namespace Chowla.Lift

open Filter Chowla.PrimeTwist.Spectrum
noncomputable section

/-- Upper bound for the extracted denominator at threshold `t`. -/
def maxDen (k : ℕ) (t : ℝ) := (2 * residueCost k / t) ^ 2

/-- Density guaranteed after restricting to one denominator. -/
def retained (k : ℕ) (t : ℝ) := t ^ 2 / maxDen k t

/-- Final error bound at the retained density. -/
def errorBound (k : ℕ) (t : ℝ) := errorCost k locationCost (retained k t)

variable {Y Q t : ℝ} {k N : ℕ}

theorem maxDen_pos (hk : 0 < k) (ht : 0 < t) : 0 < maxDen k t := by
  have := residueCost_pos hk
  unfold maxDen
  positivity

theorem retained_pos (hk : 0 < k) (ht : 0 < t) : 0 < retained k t :=
  div_pos (pow_pos ht _) (maxDen_pos hk ht)

theorem errorBound_pos (hk : 0 < k) (ht : 0 < t) : 0 < errorBound k t := by
  have := retained_pos hk ht
  have := locationCost_pos
  have := zero_lt_one.trans_le (cost_pos k)
  unfold errorBound errorCost gain
  positivity

theorem retained_eq (k : ℕ) (t : ℝ) :
    retained k t = t ^ 4 / (2 * residueCost k) ^ 2 := by
  unfold retained maxDen
  rw [div_pow, div_div_eq_mul_div]
  ring

/-- Numerical conditions at the last height. No condition here depends on
the graph, frequency values, initial height, or prescribed density. -/
structure MixingSize (N : ℝ) (k : ℕ) : Prop where
  residue : 4 * (discrepancyConst * 2) * N ^ (-(2 : ℝ) / 3) ≤ N ^ (-(1 : ℝ) / 10)
  modulus : 4 * (2 * residueCost k) ^ 2 * N ^ ((1 : ℝ) / 5) ≤ N ^ ((1 : ℝ))
  location : (2 * (2 * residueCost k) ^ 2 *
    (2 * (discrepancyConst * (4 * (2 * width k + 1) + 1)) + locationCost)) * N ^ (-(2 : ℝ) / 3) ≤
      N ^ (-(2 : ℝ) / 5)

theorem eventually_mixing_size (k : ℕ) : ∀ᶠ N : ℝ in atTop, MixingSize N k := by
  filter_upwards [Paths.absorb (by norm_num : -(2 : ℝ) / 3 < -1 / 10)
    (4 * (discrepancyConst * 2)),
    Paths.absorb (by norm_num : (1 : ℝ) / 5 < 1) (4 * (2 * residueCost k) ^ 2),
    Paths.absorb (by norm_num : -(2 : ℝ) / 3 < -2 / 5)
      (2 * (2 * residueCost k) ^ 2 *
        (2 * (discrepancyConst * (4 * (2 * width k + 1) + 1)) + locationCost))] with N h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem MixingSize.residue_le (h : MixingSize N k)
    (ht : (N : ℝ) ^ (-(1 : ℝ) / 10) ≤ t) : residueError N ≤ t / 4 := by
  unfold residueError
  linarith only [h.residue, ht]

theorem MixingSize.den_lt (h : MixingSize N k) (hs : Scale Y Q N)
    (ht : (N : ℝ) ^ (-(1 : ℝ) / 10) ≤ t) : maxDen k t < Q := by
  have hn := hs.npos
  have ht0 := (Real.rpow_pos_of_pos hn _).trans_le ht
  have h1 : t⁻¹ ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [neg_div, Real.rpow_neg hn.le] at ht
    exact inv_le_of_inv_le₀ (by positivity) ht
  have h2 : (t⁻¹) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := by
    apply (pow_le_pow_left₀ (by positivity) h1 2).trans
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hm := h.modulus
  rw [Real.rpow_one] at hm
  unfold maxDen
  rw [div_eq_mul_inv, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (2 * residueCost k)),
    hm, hs.count, hs.qpos]

theorem MixingSize.location_le (h : MixingSize N k) (hs : Scale Y Q N) (hk : 0 < k)
    (ht : (N : ℝ) ^ (-(1 : ℝ) / 10) ≤ t) :
    locationError (width k) N + locationCost / Y ≤ retained k t / 2 := by
  have hn := hs.npos
  have hY := hs.ypos
  have ha := residueCost_pos hk
  have hb := locationCost_pos
  have hu : Y⁻¹ ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) := by
    have hdiv := one_div_le_one_div_of_le hn hs.size
    rw [one_div, one_div] at hdiv
    apply hdiv.trans
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hs.n16]) (by norm_num)
  have h4 : (N : ℝ) ^ (-(2 : ℝ) / 5) ≤ t ^ 4 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) ht 4)
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hε := h.location.trans h4
  have hcost := mul_le_mul_of_nonneg_left hu hb.le
  rw [retained_eq, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  unfold locationError
  rw [div_eq_mul_inv locationCost Y]
  linarith only [hε, mul_le_mul_of_nonneg_right hcost (sq_nonneg (2 * residueCost k))]

end
end Chowla.Lift
