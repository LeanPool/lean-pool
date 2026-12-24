/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200NativeRenyi
public import LeanPool.ConservedThermalRegister.C200EntropySlopes
public import LeanPool.ConservedThermalRegister.ThermalOrigin

/-! # Thermal half moments for actual unbounded native descriptor laws -/

@[expose] public section

namespace C200.Coding
open Finset Real Filter Set C200.Physical
open scoped ENNReal
noncomputable section

/-- The actual offset lattice Gaussian has a finite half moment at every positive
temperature, without any truncation: its unnormalized square root is the
same Boltzmann weight at doubled temperature. -/
theorem thermal_half (u : ℝ) {T : ℝ} (hT : 0 < T) :
    (∑' z, (thermalSite u T z) ^ (1 / 2 : ℝ)) ≠ ∞ :=
  by
  let Z := ∑' z, boltzmann u T z
  have zpos : 0 < Z := partition_pos u hT
  have s : Summable (fun n => boltzmann u (2 * T) n / Real.sqrt Z) :=
    (boltzmann_summable u (by linarith : 0 < 2 * T)).div_const _
  have e (n : ℤ) :
    (thermalSite u T n) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (boltzmann u (2 * T) n / Real.sqrt Z) :=
    by
    change (ENNReal.ofReal (boltzmann u T n / Z)) ^ (_ : ℝ) = _
    rw [ENNReal.ofReal_rpow_of_nonneg (x := boltzmann u T n / Z)
        (div_nonneg (Real.exp_pos _).le zpos.le) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (x := boltzmann u T n) (Real.exp_pos _).le]
    congr 2
    unfold boltzmann
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; ring
  simp_rw [e]
  rw [←
    ENNReal.ofReal_tsum_of_nonneg (f := fun n => boltzmann u (2 * T) n / Real.sqrt Z)
      (fun n => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) s]
  exact ENNReal.ofReal_ne_top

/-- Independence on a finite raw grid preserves finiteness of its half moment. -/
theorem grid_half {X : Type*} (n : ℕ) (w : Fin n → X → ℝ≥0∞)
    (hf : ∀ j, (∑' a, (w j a) ^ (1 / 2 : ℝ)) ≠ ∞) :
    (∑' x : Fin n → X, (∏ j, w j (x j)) ^ (1 / 2 : ℝ)) ≠ ∞ :=
  by
  simp_rw [← ENNReal.prod_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [raw_grid_factor n (fun j a => (w j a) ^ (1 / 2 : ℝ))]
  exact ENNReal.prod_ne_top (fun j _ => hf j)

/-- The actual untruncated thermal raw sample with R independent coordinates
per site and n independent sites, including blank and all fixed readouts. -/
def thermalGrid (R n : ℕ) (u T : Fin R → ℝ) (x : Fin n → Fin R → ℤ) : ℝ≥0∞ :=
  ∏ i, ∏ j, thermalSite (u j) (T j) (x i j)

/-- Both true normalization and the half moment hold after arbitrary finite products. -/
theorem thermal_grid_law (R n : ℕ) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j) :
    (∑' x, thermalGrid R n u T x) = 1 ∧ (∑' x, (thermalGrid R n u T x) ^ (1 / 2 : ℝ)) ≠ ∞ :=
  by
  constructor
  · change (∑' x : Fin n → Fin R → ℤ, ∏ i, ∏ j, thermalSite (u j) (T j) (x i j)) = 1
    rw [raw_grid_factor n (fun _ (y : Fin R → ℤ) => ∏ j, thermalSite (u j) (T j) (y j))]
    simp [raw_grid_factor R (fun j => thermalSite (u j) (T j)),
      fun j => thermalSite_norm (u j) (hT j)]
  · exact
      grid_half n (fun _ (x : Fin R → ℤ) => ∏ j, thermalSite (u j) (T j) (x j))
        (fun _ =>
          grid_half R (fun j => thermalSite (u j) (T j)) (fun j => thermal_half (u j) (hT j)))

/-- Passing any finite raw thermal grid through a countable descriptor decreases the
half Rényi sum. This discharges the countable entropy derivative's integrability
condition for the actual unbounded native terminal/phase pair. -/
theorem thermal_image_half {Y : Type*} (R n : ℕ) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (b : (Fin n → Fin R → ℤ) → Y) :
    Summable (fun y => Real.sqrt ((Physical.epush (thermalGrid R n u T) b y).toReal)) :=
  by
  obtain ⟨pn, ph⟩ := thermal_grid_law R n u T hT
  have gr := grouped_renyi (thermalGrid R n u T) b pn (s := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at gr
  have f := ENNReal.summable_toReal (ne_top_of_le_ne_top ph gr)
  simpa only [Real.sqrt_eq_rpow, ENNReal.toReal_rpow] using f

/-- The probability mass of the whole countable image is exactly one. -/
theorem image_normalized {X Y : Type*} (p : X → ℝ≥0∞) (pn : ∑' x, p x = 1) (f : X → Y) :
    (∑' y, Physical.epush p f y) = 1 := by
  simpa only [mul_one, pn] using Physical.epush_eval p f (fun _ => 1)

/-- A normalized ENNReal law, represented as real atom probabilities, still has total one. -/
theorem normalized_real {X : Type*} (p : X → ℝ≥0∞) (pn : ∑' x, p x = 1) :
    HasSum (fun x => (p x).toReal) 1 :=
  by
  have fin : (∑' x, p x) ≠ ∞ := pn.trans_ne ENNReal.one_ne_top
  have h := ENNReal.hasSum_toReal fin
  rwa [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top fin), pn, ENNReal.toReal_one] at h

/-- Each atom of a countable probability law is at most one. -/
theorem atom_real_le_one {X : Type*} (p : X → ℝ≥0∞) (pn : ∑' x, p x = 1) (x : X) :
    (p x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((le_tsum (f := p) x).trans pn.le)

/-- Finite phase alphabets make the conditional half moment integrable,
even with countably many signed terminals of arbitrary size. -/
theorem conditional_half {T A : Type*} [Fintype A] (m : T → ℝ≥0∞) (mn : ∑' t, m t = 1)
    (c : T → A → ℝ≥0∞) (cn : ∀ t, ∑ a, c t a = 1) :
    Summable (fun z : T × A => (m z.1).toReal * Real.sqrt ((c z.1 z.2).toReal)) :=
  by
  have finite : (∑' z : T × A, m z.1) ≠ ∞ :=
    by
    rw [tsum_prod']; simp only [tsum_fintype, sum_const, nsmul_eq_mul]
    rw [ENNReal.tsum_mul_left, mn, mul_one]; exact ENNReal.natCast_ne_top _
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (ENNReal.summable_toReal finite)
  intro z
  have le := atom_real_le_one (c z.1) (by simpa [tsum_fintype] using cn z.1) z.2
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.sqrt_le_one.mpr le)

/-- The actual joint thermal descriptor has finite joint Shannon slope and pays only
its true joint entropy, not the larger raw thermal entropy. -/
theorem joint_thermal_gain {Y : Type*} (R n : ℕ) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (b : (Fin n → Fin R → ℤ) → Y) (B : ℝ) :
    let p := fun y => (Physical.epush (thermalGrid R n u T) b y).toReal
    (∑' y, p y * (-Real.log (p y))) < B →
      ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0), (∑' y, (p y) ^ (1 - s)) < Real.exp (s * B) :=
  by
  let Q := Physical.epush (thermalGrid R n u T) b
  have qn : ∑' y, Q y = 1 := image_normalized _ (thermal_grid_law R n u T hT).1 b
  dsimp only
  intro e
  have h :=
    EntropySlopes.log_upper_eventually (fun _ : Y => (1 : ℝ)) (fun y => (Q y).toReal)
      (fun _ => zero_le_one) (fun _ => ENNReal.toReal_nonneg) (atom_real_le_one _ qn)
      (by simpa using normalized_real Q qn)
      (by simpa [Q] using thermal_image_half R n u T hT b) (B := B) (by simpa [Q] using e)
  filter_upwards [h,
    (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0)
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with
    s hs hlt
  have h' := Real.lt_exp_of_log_lt hs
  rw [EntropySlopes.tilt_eq_power _ _ (fun _ => ENNReal.toReal_nonneg) hlt] at h'
  simpa [Q] using h'

/-- At every sufficiently small positive exponent the *same genuine conditional
law* has a strict large-atom tail gain below its Shannon entropy. No lower
bound on any positive atom is needed. -/
theorem conditional_gain {T A : Type*} [Fintype A] (m : T → ℝ≥0∞) (mn : ∑' t, m t = 1)
    (c : T → A → ℝ≥0∞) (cn : ∀ t, ∑ a, c t a = 1) (B : ℝ)
    (e :
      B <
        ∑' z : T × A, (m z.1).toReal * (c z.1 z.2).toReal * (-Real.log (c z.1 z.2).toReal)) :
    ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0),
      (∑' z : T × A, (m z.1).toReal * ((c z.1 z.2).toReal) ^ (1 + s)) < Real.exp (-s * B) :=
  by
  have jp : (∑' z : T × A, m z.1 * c z.1 z.2) = 1 := by
    rw [tsum_prod']
    simp_rw [tsum_fintype, ← Finset.mul_sum, cn, mul_one]; exact mn
  have jn : HasSum (fun z : T × A => (m z.1).toReal * (c z.1 z.2).toReal) 1 := by
    simpa only [ENNReal.toReal_mul] using normalized_real _ jp
  have h :=
    EntropySlopes.log_lower_eventually (fun z : T × A => (m z.1).toReal)
      (fun z => (c z.1 z.2).toReal) (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg)
      (fun z => atom_real_le_one _ (by simpa [tsum_fintype] using cn z.1) z.2) jn
      (conditional_half m mn c cn) e
  filter_upwards [h, self_mem_nhdsWithin] with s hs hs0
  have h' := Real.lt_exp_of_log_lt hs
  have sp : 0 < s := hs0
  rw [EntropySlopes.tilt_eq_power _ _ (fun _ => ENNReal.toReal_nonneg) (by linarith : -s < 1),
    sub_neg_eq_add] at h'
  exact h'

/-- Instantiate the conditional gain on the original signed thermal side
descriptor, including the true signed carry terminal (not a surrogate marginal). -/
theorem thermal_side_gain (R q n : ℕ) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (digit : Fin q → (Fin R → ℤ) → ℤ) (B : ℝ) :
    let b := nativeDescriptor q n digit
    let V := descriptorLaw (thermalGrid R n u T) b
    let m := fun t => ∑ a, V t a
    let c := phaseGiven V (0 : Fin q → U3.G n)
    (B <
        ∑' z : (Fin q → Entropy.Pulse.Carry) × (Fin q → U3.G n),
          (m z.1).toReal * (c z.1 z.2).toReal * (-Real.log (c z.1 z.2).toReal)) →
      ∀ᶠ s in nhdsWithin 0 (Ioi 0),
        (∑' z : (Fin q → Entropy.Pulse.Carry) × (Fin q → U3.G n),
            (m z.1).toReal * ((c z.1 z.2).toReal) ^ (1 + s)) <
          Real.exp (-s * B) :=
  by
  let b := nativeDescriptor q n digit
  let V := descriptorLaw (thermalGrid R n u T) b
  let m := fun t => ∑ a, V t a
  have mn : ∑' t, m t = 1 :=
    by
    have eq := image_normalized _ (thermal_grid_law R n u T hT).1 b
    rw [tsum_prod'] at eq; simpa [m, V, descriptorLaw, tsum_fintype] using eq
  exact
    conditional_gain m mn (phaseGiven V (0 : Fin q → U3.G n))
      (fun t => (split_descriptor V mn (0 : Fin q → U3.G n) t).1) B

end
end C200.Coding
