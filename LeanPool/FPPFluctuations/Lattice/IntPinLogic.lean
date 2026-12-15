/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic.Clipping
import LeanPool.FPPFluctuations.Lattice.IntPinLogic.Averaging
import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The squared clipping height bound from the conditional transfer gain in intrinsic.tex. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance

/-- The box of initial and terminal heights in the intrinsic pinning estimate. -/
@[expose] noncomputable def intPinBox (n N : ℕ) (μ : PtNorm 1) (t r v₀ : ℝ) :
    Set (ℤ × ℤ) :=
  let W := scaleR μ n t ^ 2
  {ia | |(ia.1 : ℝ)| ≤ r * W ∧ |(ia.2 : ℝ) - t * N - v₀ * W| ≤ r * W}

private theorem int_duration_two_le {h : ℚ} (hh : 1 ≤ h) {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ intDuration h n := by
  have hh' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfloor : (2 : ℤ) ≤ ⌊(h : ℝ) * n⌋ := by
    apply Int.le_floor.mpr
    push_cast
    calc
      2 ≤ (n : ℝ) := hn'
      _ = 1 * (n : ℝ) := (one_mul _).symm
      _ ≤ (h : ℝ) * n := mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg _)
  unfold intDuration
  omega

private theorem int_exists_pin_grid {R : ℝ} (m : ℕ) (hm : 0 < m)
    (hR : 16 * (m : ℝ) ≤ R) (center : ℝ) :
    ∃ (B : ℕ) (i a : ℤ), i < 0 ∧ R / (16 * (m : ℝ)) ≤ (B : ℝ) ∧
      (∀ u : ℕ, u < B →
        -(R / 2) ≤ ((i - (u : ℤ) * (m : ℤ) : ℤ) : ℝ) ∧
        ((i - (u : ℤ) * (m : ℤ) : ℤ) : ℝ) ≤ -(R / 4)) ∧
      (∀ v : ℕ, v < B * m → |((a + (v : ℤ) : ℤ) : ℝ) - center| ≤ R) := by
  let B : ℕ := ⌊R / (8 * (m : ℝ))⌋₊
  let i : ℤ := ⌊-(R / 4)⌋
  let a : ℤ := ⌈center - R⌉
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hR₁ : 16 ≤ R := by linarith only [hm₁, hR]
  have hR₀ : 0 < R := by linarith only [hR₁]
  have hden : 0 < 8 * (m : ℝ) := by positivity
  have hBhi : (B : ℝ) ≤ R / (8 * (m : ℝ)) := Nat.floor_le (by positivity)
  have hBlo : R / (8 * (m : ℝ)) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hBmul : (B : ℝ) * m ≤ R / 8 := by
    have hh := (le_div_iff₀ hden).mp hBhi
    linarith only [hh]
  have hB : R / (16 * (m : ℝ)) ≤ (B : ℝ) := by
    have hden' : 0 < 16 * (m : ℝ) := by positivity
    apply (div_le_iff₀ hden').mpr
    have hh := (div_lt_iff₀ hden).mp hBlo
    linarith only [hh, hR]
  have hi₁ : (i : ℝ) ≤ -(R / 4) := Int.floor_le _
  have hi₂ : -(R / 4) < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have hi : i < 0 := by
    exact_mod_cast (show (i : ℝ) < 0 by linarith only [hi₁, hR₀])
  refine ⟨B, i, a, hi, hB, ?_, ?_⟩
  · intro u hu
    have huB : (u : ℝ) ≤ B := by exact_mod_cast hu.le
    have huHi := (mul_le_mul_of_nonneg_right huB hm₀.le).trans hBmul
    have huLo : 0 ≤ (u : ℝ) * m := by positivity
    push_cast
    constructor <;> linarith only [hi₁, hi₂, huHi, huLo, hR₁]
  · intro v hv
    have hvB : (v : ℝ) ≤ (B : ℝ) * m := by exact_mod_cast hv.le
    have hvHi := hvB.trans hBmul
    have hvLo : (0 : ℝ) ≤ v := Nat.cast_nonneg _
    have ha₁ : center - R ≤ (a : ℝ) := Int.le_ceil _
    have ha₂ : (a : ℝ) < center - R + 1 := Int.ceil_lt_add_one _
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [ha₁, ha₂, hvHi, hvLo, hR₁]

/-- A fixed clipped transfer gain bounds the intrinsic width of the start and pin
windows by a multiple of the squared clipping height. -/
theorem int_pin_of_clipped_transfer
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (μ : PtNorm 1)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (hscale : Tendsto (fun j => scaleR μ (n j) (t j)) atTop atTop)
    (m : ℕ) (hm : 0 < m) (bGain lam : ℝ) (hlam : 0 < lam)
    (hGain : 4 * (lam * m) ^ 2 < bGain) :
    ∃ c : ℝ, 0 < c ∧
      ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ r v₀ : ℝ, 0 < r → r < 1 →
      ∀ (H : ℕ → ℝ), (∀ᶠ j in atTop, 2 ≤ H j) →
      ∀ (L : ℕ → ℤ → ℤ → Config 1 → EReal),
      (∀ j i a, Measurable (L j i a)) →
      (∀ j i a ω,
        let q := scaleR μ (n j) (t j)
        let N := intDuration h (n j)
        let b := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
        L j i a ω = powPinCost μ N (t j) b lam i a ω) →
      (∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ i a : ℤ, ∃ x : ℝ, L j i a ω = (x : EReal)) →
      (∀ᶠ j in atTop, ∀ i a : ℤ,
        let W := scaleR μ (n j) (t j) ^ 2
        let N := intDuration h (n j)
        |(a : ℝ) - t j * N - v₀ * W| ≤ r * W →
        -(r * W / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(r * W / 4) →
        (∫ ω, intLagCost (H j) (L j (i - (m : ℤ)) (a - (m : ℤ)) ω) (L j 0 a ω) ∂P) +
          bGain ≤ ∫ ω, intLagCost (H j) (L j i a ω) (L j 0 a ω) ∂P) →
      ∀ᶠ j in atTop, c * r * scaleR μ (n j) (t j) ^ 2 ≤ H j ^ 2 := by
  let δ : ℝ := lam * m
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hbGain : 0 < bGain := (by positivity : 0 ≤ 4 * δ ^ 2).trans_lt hGain
  have hmargin : bGain / 2 ≤ bGain - δ ^ 2 := by
    change 4 * δ ^ 2 < bGain at hGain
    linarith only [hGain, sq_nonneg δ]
  refine ⟨bGain / (256 * m), div_pos hbGain (by positivity), ?_⟩
  intro h hh _hh₂ γ r v₀ hr _hr₁ H hH L hL hcost hfinite hgain
  have hlarge : ∀ᶠ j in atTop, 16 * (m : ℝ) ≤ r * scaleR μ (n j) (t j) ^ 2 := by
    filter_upwards [hscale.eventually_ge_atTop (max 1 (16 * (m : ℝ) / r))] with j hj
    have h₁ := (le_max_left _ _).trans hj
    have h₂ := (le_max_right _ _).trans hj
    exact ((div_le_iff₀ hr).mp h₂).trans (by
      rw [mul_comm (scaleR μ (n j) (t j)) r, pow_two]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (hq j).le) hr.le)
  filter_upwards [hH, hfinite, hgain, hlarge, hn.eventually_ge_atTop 2] with j hHj hfin hgj hR hn₂
  let q := scaleR μ (n j) (t j)
  let W := q ^ 2
  let N := intDuration h (n j)
  let b := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
  let R := r * W
  let center := t j * N + v₀ * W
  have hN : 2 ≤ N := int_duration_two_le hh hn₂
  have hH₀ : 0 ≤ H j := (by norm_num : (0 : ℝ) ≤ 2).trans hHj
  have he (k a : ℤ) (ω : Config 1) : L j k a ω = powPinCost μ N (t j) b lam k a ω :=
    hcost j k a ω
  have hmono (k : ℤ) (hk : k < 0) :
      ∀ᵐ ω ∂P, Monotone fun z : ℤ => (L j k z ω).toReal - (L j 0 z ω).toReal := by
    filter_upwards [hfin] with ω hω
    have hf (i a : ℤ) : ∃ x : ℝ, powPinCost μ N (t j) b lam i a ω = (x : EReal) := by
      rw [← he]
      exact hω i a
    intro a₁ a₂ ha
    rcases ha.lt_or_eq with ha | rfl
    · simpa only [he] using pow_pin_monge μ N hN (t j) b lam hlam.le ω hf k 0 a₁ a₂ hk ha
    · exact le_rfl
  have hLip (k : ℤ) (_hk : k < 0) :
      ∀ᵐ ω ∂P, ∀ z, |(L j k (z - (m : ℤ)) ω).toReal - (L j k z ω).toReal| ≤ δ := by
    filter_upwards [hfin] with ω hω
    intro z
    have hf (a : ℤ) : ∃ x : ℝ, powPinCost μ N (t j) b lam k a ω = (x : EReal) := by
      rw [← he]
      exact hω k a
    have h := pow_pin_cost_abs_sub_le μ N hN (t j) b lam hlam.le ω k (z - (m : ℤ)) z
      (hf _) (hf _)
    have hshift : (((z - (m : ℤ) : ℤ) : ℝ) - (z : ℝ)) = -(m : ℝ) := by push_cast; ring
    rw [hshift, abs_neg, abs_of_nonneg hm₀.le] at h
    simpa only [he] using h
  obtain ⟨B, i, a, hi, hB, hiwindow, hawindow⟩ := int_exists_pin_grid m hm hR center
  have hB₀ : (0 : ℝ) < B :=
    (div_pos (show 0 < R by linarith only [hR, hm₀]) (by positivity)).trans_le hB
  have hA₀ : 0 < (B : ℝ) * m := mul_pos hB₀ hm₀
  have hgrid := int_clipped_transfer_grid_bound P hH₀ (L j) (hL j) hfin hmono
    (B * m) B m i a hi bGain δ hLip (fun u hu v hv => by
      obtain ⟨hlo, hhi⟩ := hiwindow u hu
      have ha := hawindow v hv
      apply hgj (i - (u : ℤ) * (m : ℤ)) (a + (v : ℤ)) ?_ hlo hhi
      simpa only [center, ← sub_sub] using ha)
  push_cast at hgrid
  have hsum : (B : ℝ) * (bGain - δ ^ 2) ≤ 8 * H j ^ 2 := by
    apply (mul_le_mul_iff_right₀ hA₀).mp
    linarith only [hgrid]
  have hfinal : R / (16 * (m : ℝ)) * (bGain / 2) ≤ 8 * H j ^ 2 :=
    (mul_le_mul hB hmargin (by positivity) hB₀.le).trans hsum
  change bGain / (256 * (m : ℝ)) * r * W ≤ H j ^ 2
  calc
    _ = (R / (16 * (m : ℝ)) * (bGain / 2)) / 8 := by
      dsimp only [R]
      ring
    _ ≤ _ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by linarith only [hfinal])

end FPPLattice
