/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LandauOrderInterface.Basic
public import LeanPool.LandauOrderInterface.Evolution

/-! # Landau order interface: obstructions and kill criteria

No function of a single order-parameter,
coefficient, or minimum-energy readout across
systems returns the width: joint scale-width
scaling fixes every readout and moves the width.
Kill criteria are exact: ordered minimum energy
off the quartic curve, curvature off twice the
quartic readout, ordering past the critical
width, negative squared order parameter, or
positive minimum energy each kill the candidate
with no refit. Candidate model only; no added
numbers, declared inputs only.
-/

namespace LeanPool.LandauOrderInterface

public section

theorem degeneracy_obstruction
    {t C H sigma b : Rat} (_hC : 0 < C) (hH : 0 < H)
    (hs : 0 < sigma) (_hb : 0 < b) :
    (¬ ∃ f : Rat → Rat, ∀ H' s' : Rat,
        0 < H' → 0 ≤ s' →
        f (orderSq (quadCoeff t C H' s') b) = s')
    ∧ (¬ ∃ f : Rat → Rat, ∀ H' s' : Rat,
        0 < H' → 0 ≤ s' →
        f (quadCoeff t C H' s') = s')
    ∧ (¬ ∃ f : Rat → Rat, ∀ H' s' : Rat,
        0 < H' → 0 ≤ s' →
        f (minEnergy (quadCoeff t C H' s') b) = s')
    ∧ quadCoeff t C (2 * H) (2 * sigma)
      = quadCoeff t C H sigma := by
  have hscale : quadCoeff t C (2 * H) (2 * sigma)
      = quadCoeff t C H sigma := by
    unfold quadCoeff
    rw [hes_scaling hH (by grind) (by grind : (0:Rat) < 2)]
  refine ⟨?_, ?_, ?_, hscale⟩
  · rintro ⟨f, hf⟩
    have h1 := hf H sigma hH (by grind)
    have h2 := hf (2 * H) (2 * sigma) (by grind)
      (by grind)
    rw [hscale] at h2
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf H sigma hH (by grind)
    have h2 := hf (2 * H) (2 * sigma) (by grind)
      (by grind)
    rw [hscale] at h2
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf H sigma hH (by grind)
    have h2 := hf (2 * H) (2 * sigma) (by grind)
      (by grind)
    rw [hscale] at h2
    grind

theorem falsification_kill_criteria
    {t C H sigma b : Rat} (hC : 0 < C) (hH : 0 < H)
    (_hs : 0 ≤ sigma) (hb : 0 < b)
    (ht1 : -C < t) (ht2 : t < 0) :
    (quadCoeff t C H sigma < 0 →
      minEnergy (quadCoeff t C H sigma) b
        = -(b / 4) * orderSq (quadCoeff t C H sigma) b
            * orderSq (quadCoeff t C H sigma) b)
    ∧ (quadCoeff t C H sigma < 0 →
        curvature (quadCoeff t C H sigma) b
          = 2 * b * orderSq (quadCoeff t C H sigma) b)
    ∧ (critWidth t C H < sigma →
        orderSq (quadCoeff t C H sigma) b = 0)
    ∧ ¬ orderSq (quadCoeff t C H sigma) b < 0
    ∧ ¬ 0 < minEnergy (quadCoeff t C H sigma) b
    ∧ (∀ u : Rat, 0 ≤ u →
        minEnergy (quadCoeff t C H sigma) b
          ≤ freeEnergy (quadCoeff t C H sigma) b u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha
    rw [minEnergy_of_neg ha, orderSq_of_neg ha]
    have hne : b ≠ 0 := by grind
    grind
  · intro ha
    rw [curvature_ordered hb ha, orderSq_of_neg ha]
    have hne : b ≠ 0 := by grind
    grind
  · intro hgt
    have hcrit_pos : 0 < critWidth t C H := by
      unfold critWidth
      exact div_pos_of_pos_of_pos
        (Rat.mul_pos hH (by grind)) (by grind)
    have hcrit_coeff : quadCoeff t C H
          (critWidth t C H) = 0 := by
      unfold quadCoeff critWidth hes
      have hne1 : C + t ≠ 0 := by grind
      have hne2 : H + H * (-t) / (C + t) ≠ 0 := by
        rw [show H + H * (-t) / (C + t)
            = H * C / (C + t) by grind]
        have hpos : 0 < H * C / (C + t) :=
          div_pos_of_pos_of_pos (Rat.mul_pos hH hC)
            (by grind)
        grind
      grind
    have hmono : quadCoeff t C H (critWidth t C H)
        < quadCoeff t C H sigma :=
      quadCoeff_strictMono_sigma hC hH (by grind) hgt
    exact (orderSq_eq_zero_iff hb).mpr (by grind)
  · have h := orderSq_nonneg (a := quadCoeff t C H sigma)
      hb
    grind
  · have h := minEnergy_nonpos (a := quadCoeff t C H sigma)
      hb
    grind
  · intro u hu
    exact freeEnergy_ge_min hb hu

theorem capstone_landau_order_interface
    {t C H sigma b h u0 : Rat} (hC : 0 < C)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hb : 0 < b)
    (ht1 : -C < t) (ht2 : t < 0)
    (hq0 : 0 ≤ 1 - h * b) (hq1 : 1 - h * b < 1) :
    (sigma < critWidth t C H
      ↔ 0 < orderSq (quadCoeff t C H sigma) b)
    ∧ (∀ u : Rat, 0 ≤ u →
        minEnergy (quadCoeff t C H sigma) b
          ≤ freeEnergy (quadCoeff t C H sigma) b u)
    ∧ recoverWidth t C H (quadCoeff t C H sigma)
      = sigma
    ∧ (∃ n : Nat,
        -(1 : Rat) ≤ relaxIter (quadCoeff t C H sigma)
            b h u0 n - (-(quadCoeff t C H sigma) / b)
        ∧ relaxIter (quadCoeff t C H sigma) b h u0 n
            - (-(quadCoeff t C H sigma) / b) ≤ 1)
    ∧ (quadCoeff t C H sigma < 0 →
        curvature (quadCoeff t C H sigma) b
          = -2 * quadCoeff t C H sigma) := by
  have hthresh := threshold_regime_exact hC hH hs hb
    ht1 ht2
  refine ⟨hthresh.2.2.2.1,
    fun u hu => freeEnergy_ge_min hb hu,
    recoverWidth_quadCoeff hC hH hs, ?_,
    fun ha => curvature_ordered hb ha⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : Rat, e0 = u0 - (-(quadCoeff t C H sigma) / b) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hq0 hq1
    (show (0:Rat) < 1 / (e0 * e0 + 1) from
      div_pos_of_pos_of_pos (by grind) (by
        have := sq_nonneg e0; grind))
  have herr := relax_error_closed
    (a := quadCoeff t C H sigma) (b := b) (h := h)
    (u0 := u0) (by grind) n
  have hpow_nn := pow_nonneg_rat hq0 n
  have hbound : (1 - h * b) ^ n * (e0 * e0 + 1) < 1 := by
    have hpos : (0:Rat) < e0 * e0 + 1 := by
      have := sq_nonneg e0; grind
    rw [Rat.lt_div_iff hpos] at hn
    grind
  refine ⟨n, ?_, ?_⟩
  · rw [herr, ← he0]
    have h1 : -(e0 * e0 + 1) ≤ e0 := by
      have hsq := sq_nonneg (e0 + 1)
      have hsq2 := sq_nonneg e0
      grind
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 hpow_nn
    grind
  · rw [herr, ← he0]
    have h1 : e0 ≤ e0 * e0 + 1 := by
      have hsq := sq_nonneg (e0 - 1)
      have hsq2 := sq_nonneg e0
      grind
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 hpow_nn
    grind

end

end LeanPool.LandauOrderInterface
