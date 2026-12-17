/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200EntropyOrder
public import LeanPool.ConservedThermalRegister.C200SpatialLimit

/-! # The finite-block Shannon brackets for the actual unbounded native charge -/

@[expose] public section

namespace C200.Coding
open Real Filter Set Finset C200.Physical EntropySlopes C200.Entropy.Pulse
open scoped Topology ENNReal
noncomputable section

/-- The native long-block charge distribution in unbounded product-Gibbs coordinates. -/
def globalLaw (R q n k : ℕ) (u T : Fin R → ℝ) (d : Fin q → (Fin R → ℤ) → ℤ) :
    (Fin q → U3.G (k * n)) → ℝ≥0∞ :=
  Physical.epush (fun x : Fin k → Fin n → Fin R → ℤ => ∏ i, thermalGrid R n u T (x i))
    (fun x j => U3.Q (d j ∘ (blockEquiv (Fin R → ℤ) k n).symm x))

/-- The normalized joint law of the true signed boundary and local grouped charge. -/
def nativePair (R q n : ℕ) (u T : Fin R → ℝ) (d : Fin q → (Fin R → ℤ) → ℤ) :
    (Fin q → Carry) × (Fin q → U3.G n) → ℝ≥0∞ :=
  Physical.epush (thermalGrid R n u T) (nativeDescriptor q n d)

/-- Every block of k*n genuine thermal sites has its original entropy between k
times the conditional and the joint short-block entropies of actual signed carries.
No independence among the q native rows, cutoff on carries or limit-rate
hypothesis; all normalizations and moment finiteness are discharged here. -/
theorem thermal_shannon_bracket (R q n k : ℕ) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (d : Fin q → (Fin R → ℤ) → ℤ) :
    let p := globalLaw R q n k u T d
    let a := nativePair R q n u T d
    let m := fun t => ∑ y, a (t, y)
    let c := phaseGiven (fun t y => a (t, y)) (0 : Fin q → U3.G n)
    let e := ∑ y, (p y).toReal * (-Real.log (p y).toReal)
    let j := ∑' z, (a z).toReal * (-Real.log (a z).toReal)
    let l :=
      ∑' z : (Fin q → Carry) × (Fin q → U3.G n),
        (m z.1).toReal * (c z.1 z.2).toReal * (-Real.log (c z.1 z.2).toReal)
    (k : ℝ) * l ≤ e ∧ e ≤ (k : ℝ) * j :=
  by
  let p := globalLaw R q n k u T d
  let a := nativePair R q n u T d
  let m := fun t => ∑ y, a (t, y)
  let c := phaseGiven (fun t y => a (t, y)) (0 : Fin q → U3.G n)
  have wn := (thermal_grid_law R n u T hT).1
  have pn : ∑' y, p y = 1 :=
    image_normalized _ (by rw [raw_grid_factor k (fun _ => thermalGrid R n u T), wn]; simp) _
  have an : ∑' z, a z = 1 := image_normalized _ wn (nativeDescriptor q n d)
  have mn : ∑' t, m t = 1 := by rw [tsum_prod'] at an; simpa [m, tsum_fintype] using an
  have split := split_descriptor (fun t y => a (t, y)) mn (0 : Fin q → U3.G n)
  have cn (t) : ∑ y, c t y = 1 := (split t).1
  have c1 (t y) : c t y ≤ 1 :=
    (single_le_sum (fun _ _ => zero_le) (mem_univ y)).trans (cn t).le
  have creal (t y) : (c t y).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (c1 t y)
  have a1 (z) : a z ≤ 1 := (le_tsum (f := a) z).trans an.le
  have ah := thermal_image_half R n u T hT (nativeDescriptor q n d)
  have af : (∑' z, (a z) ^ (1 / 2 : ℝ)) ≠ ∞ :=
    by
    have h :=
      grouped_renyi (thermalGrid R n u T) (nativeDescriptor q n d) wn (s := 1 / 2)
        (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact ne_top_of_le_ne_top (thermal_grid_law R n u T hT).2 h
  have cf (t y) : c t y ≠ ∞ := ((c1 t y).trans_lt ENNReal.one_lt_top).ne
  have mf (t) : m t ≠ ∞ := ne_top_of_tsum_ne_top (mn.trans_ne ENNReal.one_ne_top) t
  have jn :
    HasSum (fun z : (Fin q → Carry) × (Fin q → U3.G n) => (m z.1).toReal * (c z.1 z.2).toReal)
      1 :=
    by
    have h : (∑' z : (Fin q → Carry) × (Fin q → U3.G n), m z.1 * c z.1 z.2) = 1 := by
      rw [tsum_prod']; simp_rw [tsum_fintype, ← Finset.mul_sum, cn, mul_one]; exact mn
    simpa only [ENNReal.toReal_mul] using normalized_real _ h
  let I := nhdsWithin (0 : ℝ) (Ioi 0)
  have pos : ∀ᶠ s in I, 0 < s := self_mem_nhdsWithin
  have small : ∀ᶠ s in I, s < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have nat (s : ℝ) (h : 0 < s) (h' : s < 1 / 2) :=
    native_power_bracket q k n d (thermalGrid R n u T) wn h (by linarith : s < 1)
  change _ * _ ≤ _ ∧ _ ≤ _ * _
  constructor
  · rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    apply
      conditional_entropy_lower (X := (Fin q → Carry) × (Fin q → U3.G n)) (Y :=
        Fin q → U3.G (k * n)) (fun y => (p y).toReal) (fun z => (m z.1).toReal)
        (fun z => (c z.1 z.2).toReal) (fun _ => ENNReal.toReal_nonneg) (atom_real_le_one p pn)
        (normalized_real p pn) Summable.of_finite (fun _ => ENNReal.toReal_nonneg)
        (fun _ => ENNReal.toReal_nonneg) (fun z => creal z.1 z.2) jn
        (conditional_half m mn c cn) k
    filter_upwards [pos, small] with s hp hs
    have hb := (nat s hp hs).2
    change (∑ y, p y ^ (1 + s)) ≤ (∑' t, m t * ∑ y, (c t y) ^ (1 + s)) ^ k at hb
    let C := fun z : (Fin q → Carry) × (Fin q → U3.G n) => m z.1 * (c z.1 z.2) ^ (1 + s)
    have cc : (∑' z, C z) = ∑' t, m t * ∑ y, (c t y) ^ (1 + s) := by
      rw [tsum_prod']
      simp only [C, tsum_fintype, Finset.mul_sum]
    have fin : (∑' z, C z) ≤ 1 := by
      rw [cc, ← mn]; apply tsum_le_tsum; intro t
      apply mul_le_of_le_one_right'
      rw [← cn t]; apply sum_le_sum; intro y _
      exact ENNReal.rpow_le_self_of_le_one (c1 t y) (by linarith)
    rw [← cc, ← tsum_fintype (L := SummationFilter.unconditional _)] at hb
    have hb' :=
      ENNReal.toReal_mono (ENNReal.pow_ne_top (fin.trans_lt ENNReal.one_lt_top).ne) hb
    rw [ENNReal.toReal_pow, ←
      high_tilt_eq (fun z : (Fin q → Carry) × (Fin q → U3.G n) => m z.1) (fun z => c z.1 z.2)
        (fun z => mf z.1) (fun z => cf z.1 z.2) hp.le] at hb'
    rw [low_tilt_eq p pn (by linarith : -s < 1), sub_neg_eq_add]
    exact hb'
  · rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    apply
      joint_entropy_upper (fun y => (p y).toReal) (fun z => (a z).toReal)
        (fun _ => ENNReal.toReal_nonneg) (atom_real_le_one p pn) (normalized_real p pn)
        Summable.of_finite (fun _ => ENNReal.toReal_nonneg) (atom_real_le_one a an)
        (normalized_real a an) ah k
    filter_upwards [pos, small] with s hp hs
    have hb := (nat s hp hs).1
    change (∑ y, p y ^ (1 - s)) ≤ (∑' t, ∑ z, (a (t, z)) ^ (1 - s)) ^ k at hb
    have e : (∑' z, (a z) ^ (1 - s)) = ∑' t, ∑ z, (a (t, z)) ^ (1 - s) := by
      rw [tsum_prod']
      simp only [tsum_fintype]
    rw [← e, ← tsum_fintype (L := SummationFilter.unconditional _)] at hb
    have bd : (∑' z, (a z) ^ (1 - s)) ≤ (∑' z, (a z) ^ (1 / 2 : ℝ)) :=
      tsum_le_tsum fun z => ENNReal.rpow_le_rpow_of_exponent_ge (a1 z) (by linarith)
    rw [low_tilt_eq p pn (by linarith), low_tilt_eq a an (by linarith)]
    simpa only [ENNReal.toReal_pow] using
      (ENNReal.toReal_mono (ENNReal.pow_ne_top (ne_top_of_le_ne_top af bd)) hb)

/-- The direct charge experiment, without an artificial block partition. -/
def directLaw (R q n : ℕ) (u T : Fin R → ℝ) (d : Fin q → (Fin R → ℤ) → ℤ) :
    (Fin q → U3.G n) → ℝ≥0∞ :=
  Physical.epush (thermalGrid R n u T) (fun x j => U3.Q (d j ∘ x))

/-- Choosing a block factorization of a given depth never changes its native charge
law. This permits comparison at the common multiple of any two block lengths. -/
theorem global_eq_direct (R q n k : ℕ) (u T : Fin R → ℝ) (d : Fin q → (Fin R → ℤ) → ℤ) :
    globalLaw R q n k u T d = directLaw R q (k * n) u T d := by
  classical
  funext y
  rw [globalLaw, directLaw, Physical.epush, Physical.epush]
  let e := blockEquiv (Fin R → ℤ) k n
  rw [← e.tsum_eq]
  apply tsum_congr; intro x
  simp only [e, Equiv.symm_apply_apply]
  split
  · unfold thermalGrid
    rw [←
      Equiv.prod_comp (finProdFinEquiv (m := k) (n := n))
        (fun i => ∏ j, thermalSite (u j) (T j) (x i j)),
      Fintype.prod_prod_type]
    rfl
  · rfl

end
end C200.Coding
