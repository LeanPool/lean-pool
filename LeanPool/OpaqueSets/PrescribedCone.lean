/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.ConeExcess

/-! Uniform quadratic excess for the actual cones with prescribed stretches. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The horizontal scale factors giving the desired John semiaxes. -/
noncomputable def horizontalRadii {m : ℕ} (a : Fin (m + 2) → ℝ) (i : Fin (m + 1)) : ℝ :=
  a i.castSucc / modelR m

/-- The dimension-dependent factor in the prescribed-axis cone estimate. -/
noncomputable def coneUpperConstant (m : ℕ) : ℝ :=
  let k := m + 1
  let q := modelR m / modelH m
  unitVolume k / (modelR m) ^ k * (k : ℝ) * (1 + q ^ 2) ^ k * q ^ 2 / 2

theorem coneUpperConstant_pos (m : ℕ) : 0 < coneUpperConstant m := by
  have hv := unitVolume_pos (m + 1)
  have hr : 0 < modelR m := by unfold modelR; positivity
  have hh : 0 < modelH m := by unfold modelH; positivity
  unfold coneUpperConstant
  dsimp only
  positivity

theorem prescribedCone_upper {m : ℕ} (a : Fin (m + 2) → ℝ)
    (ha : Antitone a) (hpos : ∀ i, 0 < a i)
    (hw : ∀ i, 0 < horizontalRadii a i) (hH : 0 < shortest a / modelH m) :
    let K := stretchedConeMap (horizontalRadii a) hw (shortest a / modelH m) hH ''
      unitSolidCone (Space (m + 1))
    barrierInf K ≤ hmeasure (m + 1) (frontier K) / 2 +
      ENNReal.ofReal (coneUpperConstant m * shape a) := by
  let k := m + 1
  let r := modelR m
  let h := modelH m
  let b := penultimate a
  let v := shortest a
  let q := r / h
  let t := ((v / h) / (b / r)) ^ 2
  have hr : 0 < r := by dsimp [r, modelR]; positivity
  have hh : 0 < h := by dsimp [h, modelH]; positivity
  have hb : 0 < b := hpos _
  have hv : 0 < v := hpos _
  have hvb : v ≤ b := ha (show (⟨m, by omega⟩ : Fin (m + 2)) ≤ ⟨m + 1, by omega⟩ by
    change m ≤ m + 1; omega)
  have hq : 0 < q := div_pos hr hh
  have hvr : 0 ≤ v / b := (div_pos hv hb).le
  have hvr1 : v / b ≤ 1 := (div_le_one hb).2 hvb
  have hid : (v / h) / (b / r) = q * (v / b) := by
    dsimp only [q]
    field_simp [hr.ne', hh.ne', hb.ne']
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht : t ≤ q ^ 2 := by
    dsimp only [t]
    rw [hid]
    apply pow_le_pow_left₀ (mul_nonneg hq.le hvr)
    simpa using mul_le_mul_of_nonneg_left hvr1 hq.le
  have hmin (i : Fin (m + 1)) : b / r ≤ horizontalRadii a i := by
    apply div_le_div_of_nonneg_right _ hr.le
    exact ha (show i.castSucc ≤ (⟨m, by omega⟩ : Fin (m + 2)) by
      change i.val ≤ m; omega)
  have hbase : ∏ i, horizontalRadii a i = (longProduct a * b) / r ^ k := by
    unfold horizontalRadii
    rw [Finset.prod_div_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Fin.prod_univ_castSucc (fun i : Fin (m + 1) => a i.castSucc)]
    rfl
  apply (stretchedCone_excess (horizontalRadii a) hw _ hH (b / r) (div_pos hb hr) hmin).trans
  apply add_le_add le_rfl
  apply ENNReal.ofReal_le_ofReal
  change unitVolume k * (∏ i, horizontalRadii a i) * ((1 + t) ^ k - 1) / 2 ≤ _
  have hfactor : 0 ≤ unitVolume k * (∏ i, horizontalRadii a i) / 2 :=
    div_nonneg (mul_nonneg (unitVolume_pos k).le (Finset.prod_nonneg fun i _ => (hw i).le))
      (by norm_num)
  calc
    _ ≤ unitVolume k * (∏ i, horizontalRadii a i) *
        ((k : ℝ) * (1 + q ^ 2) ^ k * t) / 2 := by
      have hc := mul_le_mul_of_nonneg_left (pow_one_add_excess k ht0 ht) hfactor
      convert hc using 1 <;> ring
    _ = coneUpperConstant m * shape a := by
      rw [hbase]
      change unitVolume k * (longProduct a * b / r ^ k) * ((k : ℝ) * (1 + q ^ 2) ^ k * t) / 2 =
        (unitVolume k / r ^ k * (k : ℝ) * (1 + q ^ 2) ^ k * q ^ 2 / 2) * (longProduct a * v ^ 2 / b)
      dsimp only [t]
      rw [hid]
      field_simp [hb.ne', hr.ne']

end OpaqueSets
