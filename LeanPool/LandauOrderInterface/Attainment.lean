/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LandauOrderInterface.Basic
public import LeanPool.LandauOrderInterface.Evolution

/-! # Landau order interface: attainment

Every tolerance is attained: narrow width brings
the order parameter within tolerance of the sharp
value, wide width brings the coefficient within
tolerance of its saturation value `t + C`, and
relaxation steps bring the orbit within tolerance
of the fixed point. Exact finite arrival is
obstructed: saturation never at finite width,
sharp coefficient only at zero width, fixed point
in finite steps only from the fixed point.
Driven width, temperature, and coupling attain
declared order-parameter targets uniquely.
Candidate model only; no added numbers.
-/

namespace LeanPool.LandauOrderInterface

public section

theorem tolerance_attainment
    {t C H b tol : Rat} (hC : 0 < C) (hH : 0 < H)
    (hb : 0 < b) (ht : t < 0) (htol : 0 < tol) :
    (∃ sigma : Rat, 0 < sigma
      ∧ quadCoeff t C H sigma < 0
      ∧ orderSq (quadCoeff t C H 0) b
          - orderSq (quadCoeff t C H sigma) b ≤ tol)
    ∧ (∃ sigma : Rat, 0 < sigma
      ∧ (t + C) - quadCoeff t C H sigma ≤ tol)
    ∧ (∀ h u0 : Rat, 0 ≤ 1 - h * b → 1 - h * b < 1 →
        ∃ n : Nat,
          -(tol) ≤ relaxIter t b h u0 n - (-t / b)
          ∧ relaxIter t b h u0 n - (-t / b) ≤ tol) := by
  refine ⟨?_, ?_, ?_⟩
  · -- narrow width witness
    obtain ⟨delta, hdelta⟩ : ∃ delta : Rat,
        delta = (-t) * (b * tol)
          / (2 * C * (-t + b * tol)) := ⟨_, rfl⟩
    have hden : (0:Rat) < 2 * C * (-t + b * tol) := by
      apply Rat.mul_pos (by grind)
      have h1 : (0:Rat) < b * tol := Rat.mul_pos hb htol
      grind
    have hdelta_pos : 0 < delta := by
      rw [hdelta]
      exact div_pos_of_pos_of_pos
        (Rat.mul_pos (by grind) (Rat.mul_pos hb htol))
        hden
    have hCdelta1 : C * delta < -t := by
      rw [hdelta]
      have hne : (2 : Rat) * C * (-t + b * tol) ≠ 0 := by
        grind
      have hkey : C * ((-t) * (b * tol))
          < -t * (2 * C * (-t + b * tol)) := by
        have h1 : (0:Rat) < b * tol := Rat.mul_pos hb htol
        have h2 : C * ((-t) * (b * tol))
            = (-t) * C * (b * tol) := by grind
        have h3 : (-t) * C * (b * tol)
            < (-t) * C * (2 * (-t + b * tol)) := by
          apply Rat.mul_lt_mul_of_pos_left _ _
          · grind
          · exact Rat.mul_pos (by grind) hC
        grind
      have e : C * (-t * (b * tol)
            / (2 * C * (-t + b * tol)))
          = C * (-t * (b * tol))
            / (2 * C * (-t + b * tol)) := by grind
      rw [e, Rat.div_lt_iff hden]
      exact hkey
    have hCdelta2 : C * delta ≤ b * tol / 2 := by
      rw [hdelta]
      have hne : (2 : Rat) * C * (-t + b * tol) ≠ 0 := by
        grind
      have hkey : C * ((-t) * (b * tol))
          ≤ (b * tol / 2) * (2 * C * (-t + b * tol)) := by
        have h1 : (0:Rat) < b * tol := Rat.mul_pos hb htol
        have h2 : C * ((-t) * (b * tol))
            = (b * tol) * C * (-t) := by grind
        have h3 : (b * tol) * C * (-t)
            ≤ (b * tol) * C * (-t + b * tol) := by
          apply Rat.mul_le_mul_of_nonneg_left _ _
          · grind
          · exact Rat.mul_nonneg (by grind) (by grind)
        grind
      have e : C * (-t * (b * tol)
            / (2 * C * (-t + b * tol)))
          = C * (-t * (b * tol))
            / (2 * C * (-t + b * tol)) := by grind
      rw [e, div_le_iff_of_pos hden]
      exact hkey
    have hhes : hes H (H * delta / (1 + delta))
        = delta / (1 + 2 * delta) := by
      unfold hes
      have hne1 : (1 : Rat) + delta ≠ 0 := by grind
      have hne2 : H + H * delta / (1 + delta) ≠ 0 := by
        rw [show H + H * delta / (1 + delta)
            = H * (1 + 2 * delta) / (1 + delta) by grind]
        have hpos : 0 < H * (1 + 2 * delta)
            / (1 + delta) :=
          div_pos_of_pos_of_pos
            (Rat.mul_pos hH (by grind)) (by grind)
        grind
      grind
    have hhes_le : hes H (H * delta / (1 + delta))
        ≤ delta := by
      rw [hhes, div_le_iff_of_pos (by grind : (0:Rat)
        < 1 + 2 * delta)]
      have h3 : (0:Rat) ≤ delta * (2 * delta) :=
        Rat.mul_nonneg (by grind)
          (Rat.mul_nonneg (by grind) (by grind))
      grind
    have hcoeff_neg : quadCoeff t C H
          (H * delta / (1 + delta)) < 0 := by
      unfold quadCoeff
      have h1 : C * hes H (H * delta / (1 + delta))
          ≤ C * delta :=
        Rat.mul_le_mul_of_nonneg_left hhes_le (by grind)
      grind
    refine ⟨H * delta / (1 + delta), ?_, hcoeff_neg, ?_⟩
    · exact div_pos_of_pos_of_pos
        (Rat.mul_pos hH hdelta_pos) (by grind)
    · rw [quadCoeff_zero_width hH,
        orderSq_of_neg ht, orderSq_of_neg hcoeff_neg]
      unfold quadCoeff
      have h1 : C * hes H (H * delta / (1 + delta))
          ≤ C * delta :=
        Rat.mul_le_mul_of_nonneg_left hhes_le (by grind)
      have hne : b ≠ 0 := by grind
      have h2 : (-t / b)
          - (-(t + C * hes H (H * delta / (1 + delta)))
            / b)
          = C * hes H (H * delta / (1 + delta)) / b := by
        grind
      rw [h2, div_le_iff_of_pos hb]
      have h3 : b * tol / 2 ≤ tol * b := by
        have hpos : (0:Rat) < b * tol := Rat.mul_pos hb htol
        grind
      grind
  · refine ⟨C * H / tol, ?_, ?_⟩
    · exact div_pos_of_pos_of_pos
        (Rat.mul_pos hC hH) htol
    · unfold quadCoeff hes
      have hne1 : tol ≠ 0 := by grind
      have hne2 : H + C * H / tol ≠ 0 := by
        have hpos : 0 < H + C * H / tol := by
          have h1 : 0 < C * H / tol :=
            div_pos_of_pos_of_pos (Rat.mul_pos hC hH) htol
          grind
        grind
      have hgap : (t + C) - (t + C * (C * H / tol
            / (H + C * H / tol)))
          = C * H / (H + C * H / tol) := by grind
      rw [hgap]
      rw [div_le_iff_of_pos (by
        have h1 : 0 < C * H / tol :=
          div_pos_of_pos_of_pos (Rat.mul_pos hC hH) htol
        grind : (0:Rat) < H + C * H / tol)]
      have h1 : C * H ≤ tol * (H + C * H / tol) := by
        have h2 : tol * (C * H / tol) = C * H := by grind
        have h3 : (0:Rat) ≤ tol * H :=
          Rat.mul_nonneg (by grind) (by grind)
        grind
      grind
  · intro h u0 hq0 hq1
    obtain ⟨e0, he0⟩ : ∃ e0 : Rat, e0 = u0 - (-t / b) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hq0 hq1
      (show (0:Rat) < tol / (e0 * e0 + 1) from
        div_pos_of_pos_of_pos htol (by
          have := sq_nonneg e0; grind))
    have herr := relax_error_closed (a := t) (b := b)
      (h := h) (u0 := u0) (by grind) n
    have hpow_nn := pow_nonneg_rat hq0 n
    have hbound : (1 - h * b) ^ n * (e0 * e0 + 1)
        < tol := by
      have hpos : (0:Rat) < e0 * e0 + 1 := by
        have := sq_nonneg e0; grind
      rw [Rat.lt_div_iff hpos] at hn
      exact hn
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

theorem finite_arrival_obstruction
    {t C H sigma b h u0 : Rat} (hC : 0 < C)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hb : 0 < b)
    (hq : 1 - h * b ≠ 0) :
    quadCoeff t C H sigma < t + C
    ∧ (quadCoeff t C H sigma = t ↔ sigma = 0)
    ∧ (orderSq (quadCoeff t C H sigma) b = 0
        ↔ 0 ≤ quadCoeff t C H sigma)
    ∧ (minEnergy (quadCoeff t C H sigma) b = 0
        ↔ 0 ≤ quadCoeff t C H sigma)
    ∧ (∀ n : Nat,
        relaxIter (quadCoeff t C H sigma) b h u0 n
            = -(quadCoeff t C H sigma) / b
          ↔ u0 = -(quadCoeff t C H sigma) / b) := by
  refine ⟨(quadCoeff_bounds hC hH hs).2, ?_,
    orderSq_eq_zero_iff hb, minEnergy_eq_zero_iff hb,
    ?_⟩
  · constructor
    · intro he
      refine Classical.byContradiction fun hne => ?_
      have hspos : 0 < sigma := by grind
      have h1 : t < quadCoeff t C H sigma := by
        unfold quadCoeff
        have h2 : 0 < C * hes H sigma :=
          Rat.mul_pos hC (hes_pos hH hspos)
        grind
      grind
    · intro he
      rw [he]
      exact quadCoeff_zero_width hH
  · intro n
    have herr := relax_error_closed
      (a := quadCoeff t C H sigma) (b := b) (h := h)
      (u0 := u0) (by grind) n
    constructor
    · intro he
      rw [he] at herr
      have hpow : (1 - h * b) ^ n ≠ 0 :=
        pow_ne_zero_rat hq n
      grind
    · intro he
      rw [he] at herr
      grind

theorem driven_attainment
    {t C H sigma b u : Rat} (hC : 0 < C) (hH : 0 < H)
    (hs : 0 < sigma) (hb : 0 < b) (hu : 0 < u)
    (_hlo : t < -b * u) (hhi : -b * u < t + C) :
    (orderSq (quadCoeff t C H
        (recoverWidth t C H (-b * u))) b = u
      ∧ ∀ s2 : Rat, 0 ≤ s2 →
          orderSq (quadCoeff t C H s2) b = u →
          s2 = recoverWidth t C H (-b * u))
    ∧ (orderSq (quadCoeff (-b * u - C * hes H sigma)
          C H sigma) b = u
      ∧ ∀ t2 : Rat,
          orderSq (quadCoeff t2 C H sigma) b = u →
          t2 = -b * u - C * hes H sigma)
    ∧ (orderSq (quadCoeff t
          ((-b * u - t) / hes H sigma) H sigma) b = u
      ∧ ∀ C2 : Rat, 0 < C2 →
          orderSq (quadCoeff t C2 H sigma) b = u →
          C2 = (-b * u - t) / hes H sigma) := by
  have hneg : -b * u < 0 := by
    have h1 : 0 < b * u := Rat.mul_pos hb hu
    grind
  have horder_of_coeff : ∀ a : Rat, a = -b * u →
      orderSq a b = u := by
    intro a ha
    rw [ha, orderSq_of_neg hneg]
    have hne : b ≠ 0 := by grind
    grind
  have hcoeff_of_order : ∀ a : Rat,
      orderSq a b = u → a = -b * u := by
    intro a ha
    have hpos : 0 < orderSq a b := by rw [ha]; exact hu
    have haneg : a < 0 := (orderSq_pos_iff hb).mp hpos
    rw [orderSq_of_neg haneg] at ha
    have hne : b ≠ 0 := by grind
    grind
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact horder_of_coeff _
      (quadCoeff_recoverWidth hC hH (by grind))
  · intro s2 hs2 he
    have hc := hcoeff_of_order _ he
    have r1 : recoverWidth t C H (quadCoeff t C H s2)
        = s2 := recoverWidth_quadCoeff hC hH hs2
    rw [hc] at r1
    grind
  · apply horder_of_coeff
    unfold quadCoeff
    grind
  · intro t2 he
    have hc := hcoeff_of_order _ he
    unfold quadCoeff at hc
    grind
  · apply horder_of_coeff
    unfold quadCoeff
    have hhes : hes H sigma ≠ 0 := by
      have := hes_pos hH hs
      grind
    grind
  · intro C2 hC2 he
    have hc := hcoeff_of_order _ he
    unfold quadCoeff at hc
    have hhes : hes H sigma ≠ 0 := by
      have := hes_pos hH hs
      grind
    grind


end

end LeanPool.LandauOrderInterface
