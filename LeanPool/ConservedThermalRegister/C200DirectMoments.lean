/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ReportLaw

/-! # Native moment bounds on the ordinary real-valued report tables -/

@[expose] public section

namespace C200.Coding
open Real Filter Set Finset C200.Physical U3 C200.Entropy.Pulse
open scoped Topology ENNReal
noncomputable section

/-- Low-order true native joint descriptor moment, calculated on a single base block. -/
def lowMoment {X : Type*} (a : X → ℝ≥0∞) (s : ℝ) :=
  ∑' z, (a z).toReal ^ (1 - s)

/-- High-order true conditional moment of the local phase given its actual terminal. -/
def highMoment {T A : Type*} [Fintype A] [DecidableEq A] (a : T × A → ℝ≥0∞) (a₀ : A)
    (s : ℝ) :=
  let m := terminalM a
  let c := phaseGiven (fun t y => a (t, y)) a₀
  ∑' z : T × A, (m z.1).toReal * (c z.1 z.2).toReal ^ (1 + s)

/-- Genuine probabalistic moment bounds in real units. The short-block factors
depend only on the base block law and the order, never on k. -/
theorem direct_moments (R q n k : ℕ) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (d : Fin q → (Fin R → ℤ) → ℤ) {s : ℝ} (hs : 0 < s) (hs' : s < 1 / 2) :
    let P := directLaw R q (k * n) u T d
    let a := nativePair R q n u T d
    (∑ y, (P y).toReal ^ (1 - s)) ≤ (lowMoment a s) ^ k ∧
      (∑ y, (P y).toReal ^ (1 + s)) ≤ (highMoment a (0 : Fin q → U3.G n) s) ^ k :=
  by
  let P := directLaw R q (k * n) u T d
  let a := nativePair R q n u T d
  let m := terminalM a
  let c := phaseGiven (fun t y => a (t, y)) (0 : Fin q → U3.G n)
  have wn := (thermal_grid_law R n u T hT).1
  have an : ∑' z, a z = 1 := image_normalized _ wn _
  have mn : ∑' t, m t = 1 := by
    rw [tsum_prod'] at an
    simpa [m, terminalM, tsum_fintype] using an
  have sp := split_descriptor (fun t y => a (t, y)) mn (0 : Fin q → U3.G n)
  have cn (t) : ∑ y, c t y = 1 := (sp t).1
  have c1 (t y) : c t y ≤ 1 :=
    (single_le_sum (fun _ _ => zero_le) (mem_univ y)).trans (cn t).le
  have a1 (z) : a z ≤ 1 := (le_tsum (f := a) z).trans an.le
  have af : (∑' z, (a z) ^ (1 / 2 : ℝ)) ≠ ∞ :=
    by
    have h :=
      grouped_renyi (thermalGrid R n u T) (nativeDescriptor q n d) wn (s := 1 / 2)
        (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact ne_top_of_le_ne_top (thermal_grid_law R n u T hT).2 h
  have pn : ∑' y, P y = 1 := image_normalized _ (thermal_grid_law R (k * n) u T hT).1 _
  have pf (y) : P y ≠ ∞ := ne_top_of_tsum_ne_top (pn.trans_ne ENNReal.one_ne_top) y
  have conv {v : ℝ} (hn : 0 ≤ v) : (∑ y, (P y).toReal ^ v) = (∑ y, (P y) ^ v).toReal :=
    by
    rw [ENNReal.toReal_sum (fun i _ => ENNReal.rpow_ne_top_of_nonneg hn (pf i))]
    simp only [ENNReal.toReal_rpow]
  have br := native_power_bracket q k n d (thermalGrid R n u T) wn hs (by linarith : s < 1)
  change
    (∑ y, (globalLaw R q n k u T d y) ^ (1 - s)) ≤ (∑' t, ∑ z, (a (t, z)) ^ (1 - s)) ^ k ∧
      (∑ y, (globalLaw R q n k u T d y) ^ (1 + s)) ≤
        (∑' t, m t * ∑ y, (c t y) ^ (1 + s)) ^ k at br
  rw [global_eq_direct] at br
  have le (z) : a z ^ (1 - s) ≤ a z ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_ge (a1 z) (by linarith)
  have aa : (∑' z, (a z) ^ (1 - s)) < ∞ :=
    (tsum_le_tsum le).trans_lt (lt_top_iff_ne_top.mpr af)
  have eq : (∑' z, (a z) ^ (1 - s)) = ∑' t, ∑ y, (a (t, y)) ^ (1 - s) := by
    rw [tsum_prod']
    simp only [tsum_fintype]
  let C := fun z : (Fin q → Carry) × (Fin q → G n) => m z.1 * (c z.1 z.2) ^ (1 + s)
  have cc : (∑' z, C z) = ∑' t, m t * ∑ y, (c t y) ^ (1 + s) := by
    rw [tsum_prod']
    simp only [C, tsum_fintype, Finset.mul_sum]
  have fin : (∑' z, C z) ≤ 1 := by
    rw [cc, ← mn]; apply tsum_le_tsum; intro t
    apply mul_le_of_le_one_right'
    rw [← cn t]; apply sum_le_sum; intro y _
    exact ENNReal.rpow_le_self_of_le_one (c1 t y) (by linarith)
  have lo := br.1
  have hi := br.2
  rw [← eq] at lo; rw [← cc] at hi
  change _ ≤ (lowMoment a s) ^ k ∧ _ ≤ (highMoment a _ s) ^ k
  constructor
  · rw [conv (by linarith : 0 ≤ 1 - s)]
    have b := ENNReal.toReal_mono (ENNReal.pow_ne_top aa.ne) lo
    rw [ENNReal.toReal_pow, ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top aa.ne)] at b
    simpa only [lowMoment, ENNReal.toReal_rpow] using b
  · rw [conv (by linarith : 0 ≤ 1 + s)]
    have b := ENNReal.toReal_mono (ENNReal.pow_ne_top (fin.trans_lt ENNReal.one_lt_top).ne) hi
    rw [ENNReal.toReal_pow,
      ENNReal.tsum_toReal_eq
        (ne_top_of_tsum_ne_top (fin.trans_lt ENNReal.one_lt_top).ne)] at b
    simpa only [highMoment, m, c, C, ENNReal.toReal_mul, ENNReal.toReal_rpow] using b

end
end C200.Coding
