/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200GaussianCost
public import LeanPool.ConservedThermalRegister.C200SpatialLimit

/-! # True spatial-rate existence and finite-block slack for shared signed Gaussian rows -/

@[expose] public section

namespace C200.Coding
open Real Filter Set Finset C200.Physical C200.Entropy.Pulse
open scoped Topology ENNReal
noncomputable section

/-- True terminal marginal of a phase/terminal descriptor, without an ambient cutoff. -/
def terminalM {T A : Type*} [Fintype A] (a : T × A → ℝ≥0∞) (t : T) :=
  ∑ y, a (t, y)

/-- Countable Shannon entropy in nats. Used only with proved summability. -/
def shannon {Y : Type*} (P : Y → ℝ≥0∞) :=
  ∑' y, (P y).toReal * (-Real.log (P y).toReal)

/-- Terminal-conditioned average native phase entropy for a finite phase alphabet. -/
def entropyGiven {T A : Type*} [Fintype A] [DecidableEq A] (a : T × A → ℝ≥0∞) (a₀ : A) :=
  let m := terminalM a
  let c := phaseGiven (fun t y => a (t, y)) a₀
  ∑' z : T × A, (m z.1).toReal * (c z.1 z.2).toReal * (-Real.log (c z.1 z.2).toReal)

/-- The finite marginal defined by summing phases is exactly the countable
raw pushforward of the terminal map. -/
theorem terminalM_image {X T A : Type*} [Fintype A] (P : X → ℝ≥0∞) (b : X → T × A) :
    terminalM (Physical.epush P b) = Physical.epush P (fun x => (b x).1) := by
  classical
  have eq := Physical.epush_comp P b Prod.fst
  change _ = Physical.epush P (Prod.fst ∘ b)
  rw [← eq]
  funext t
  rw [Physical.epush, tsum_prod']; simp only [tsum_fintype]
  change
    (∑ a, Physical.epush P b (t, a)) =
      ∑' u, ∑ a, if u = t then Physical.epush P b (u, a) else 0
  simp only [← Finset.ite_sum_zero, tsum_ite_eq]

/-- The width of the actual upper/lower short-block spatial entropy bounds equals
exactly the entropy of the two-integer-per-row terminal. -/
theorem joint_minus_given {A T : Type*} [Fintype A] [DecidableEq A] (u : T × A → ℝ≥0∞)
    (un : ∑' z, u z = 1) (a₀ : A) (half : Summable fun z => sqrt (u z).toReal) :
    shannon u - entropyGiven u a₀ = shannon (terminalM u) :=
  by
  let m := terminalM u
  let c := phaseGiven (fun t y => u (t, y)) a₀
  have mn : ∑' t, m t = 1 := by
    rw [tsum_prod'] at un
    simpa [m, terminalM, tsum_fintype] using un
  have f := split_descriptor (fun t y => u (t, y)) mn a₀
  have cn (t) : ∑ a, c t a = 1 := (f t).1
  have c1 (t y) : (c t y).toReal ≤ 1 := by
    apply (atom_real_le_one _ (by simpa only [tsum_fintype] using cn t) y)
  have rn (t) : ∑ a, (c t a).toReal = 1 :=
    by
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    exact (normalized_real (c t) (by simpa [tsum_fintype] using cn t)).tsum_eq
  apply
    entropy_chain (fun z => (u z).toReal) (fun t => (m t).toReal) (fun t y => (c t y).toReal)
      (fun _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg) rn
  · intro z; rw [← ENNReal.toReal_mul]; exact congrArg ENNReal.toReal ((f z.1).2 z.2)
  · have k :=
      entropy_summable (fun _ => (1 : ℝ)) (fun z => (u z).toReal) (fun _ => zero_le_one)
        (fun _ => ENNReal.toReal_nonneg) (atom_real_le_one u un) (by simpa using half)
    simpa only [one_mul] using k
  · exact
      entropy_summable (fun z : T × A => (m z.1).toReal) (fun z => (c z.1 z.2).toReal)
        (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
        (fun z => c1 z.1 z.2) (conditional_half m mn c cn)

/-- Common column cost (finite, by the untruncated Gaussian first-moment bound). -/
def columnMean (R q : ℕ) (u T : Fin R → ℝ) (l r : Fin q → Fin R) :=
  ∑' x : Fin R → ℤ,
    (∏ i, thermalSite (u i) (T i) (x i)) * ENNReal.ofReal (rawCost q (signedRow l r) x)

/-- The actual signed terminal-entropy overhead is at most a logarithm plus a
fixed constant in block length. This is uniform in length and requires no
nuisance independence; offsets and positive temperatures may differ by coordinate. -/
theorem signed_width (R q n : ℕ) (u T : Fin R → ℝ) (hT : ∀ i, 0 < T i) (l r : Fin q → Fin R)
    (hn : 0 < n) :
    let a := nativePair R q n u T (signedRow l r)
    let Δ := shannon a - entropyGiven a (0 : Fin q → U3.G n)
    0 ≤ Δ ∧
      Δ ≤
        (q : ℝ) * (2 * Real.log 2 + 4 * Real.log n + 8) +
          8 * (columnMean R q u T l r).toReal :=
  by
  let d := signedRow l r
  let b := nativeDescriptor q n d
  let a := nativePair R q n u T d
  let m := terminalM a
  let w := fun x : Fin R → ℤ => ∏ i, thermalSite (u i) (T i) (x i)
  let M := columnMean R q u T l r
  have Mfin : M ≠ ∞ := thermal_signed_moment R q u T hT l r
  have wn : ∑' x, w x = 1 := by
    simpa only [w, fun i => thermalSite_norm (u i) (hT i), prod_const_one] using
      (raw_grid_factor R (fun i => thermalSite (u i) (T i)))
  have gn := (thermal_grid_law R n u T hT).1
  have an : ∑' z, a z = 1 := image_normalized _ gn b
  have mn : ∑' t, m t = 1 := by
    rw [tsum_prod'] at an
    simpa [m, terminalM, tsum_fintype] using an
  have me : m = Physical.epush (thermalGrid R n u T) (fun x => (b x).1) := terminalM_image _ b
  have mh : Summable (fun t => sqrt (m t).toReal) := by
    rw [me]
    exact thermal_image_half _ _ _ _ hT _
  have ms : Summable (fun t => (m t).toReal * (-Real.log (m t).toReal)) := by
    simpa only [one_mul] using
      entropy_summable (fun _ => (1 : ℝ)) (fun t => (m t).toReal) (fun _ => zero_le_one)
        (fun _ => ENNReal.toReal_nonneg) (atom_real_le_one m mn) (by simpa using mh)
  have ma := native_terminal_first q n d w wn
  change (∑' t, m t * ENNReal.ofReal (sizeT q t)) ≤ 4 * n * M at ma
  let B := ∑' t, m t * ENNReal.ofReal (sizeT q t)
  have bf : B ≠ ∞ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n)) Mfin)
      ma
  have MM :=
    ofReal_expectation m (sizeT q) (fun t => sum_nonneg (fun _ _ => by positivity)) bf
  have ha : 0 < (n : ℝ) := by exact_mod_cast hn
  have upper :=
    terminal_entropy_le q (fun t => (m t).toReal) (fun _ => ENNReal.toReal_nonneg)
      (normalized_real m mn) ms B.toReal MM (b := (n : ℝ)) ha
  have br : B.toReal ≤ 4 * (n : ℝ) * M.toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n))
          Mfin)
        ma
  have j := joint_minus_given a an (0 : Fin q → U3.G n) (thermal_image_half R n u T hT b)
  change 0 ≤ shannon a - entropyGiven a _ ∧ shannon a - entropyGiven a _ ≤ _
  rw [j]
  constructor
  · exact
      tsum_nonneg
        (fun t =>
          mul_nonneg ENNReal.toReal_nonneg
            (neg_nonneg.mpr
              (Real.log_nonpos ENNReal.toReal_nonneg (atom_real_le_one m mn t))))
  · apply upper.trans
    have nn : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have c8 : 8 / (n : ℝ) ≤ 8 := (div_le_iff₀ ha).mpr (by linarith)
    have u8 : (2 / (n : ℝ)) * B.toReal ≤ 8 * M.toReal := by
      calc
        _ ≤ (2 / (n : ℝ)) * (4 * (n : ℝ) * M.toReal) :=
          mul_le_mul_of_nonneg_left br (by positivity)
        _ = _ := by field_simp; ring
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q)) u8

/-- A fixed logarithmic overhead per block vanishes per spatial site. -/
theorem log_overhead_zero (a b : ℝ) :
    Tendsto (fun n : ℕ => (a + b * Real.log n) / (n : ℝ)) atTop (𝓝 0) :=
  by
  have nat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lo : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp nat
  have inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp nat
  simpa [div_eq_mul_inv, add_mul, mul_assoc] using (inv.const_mul a).add (lo.const_mul b)

/-- The native signed fixed-profile Shannon rate in nats per spatial site.
All e, L, U are formed from the original joint thermal law and actual global
charge. Finite carry arguments prove the three limits equal for **all** n,
including lengths not divisible by a chosen base block. -/
theorem signed_spatial_rate (R q : ℕ) (u T : Fin R → ℝ) (hT : ∀ i, 0 < T i)
    (l r : Fin q → Fin R) :
    let d := signedRow l r
    let A := fun n => nativePair R q n u T d
    let E := fun n => shannon (directLaw R q n u T d) / n
    let L := fun n => entropyGiven (A n) (0 : Fin q → U3.G n) / n
    let U := fun n => shannon (A n) / n
    ∃ h : ℝ,
      (∀ n : ℕ, 0 < n → L n ≤ h ∧ h ≤ U n) ∧
        Tendsto E atTop (𝓝 h) ∧ Tendsto L atTop (𝓝 h) ∧ Tendsto U atTop (𝓝 h) :=
  by
  let d := signedRow l r
  let A := fun n => nativePair R q n u T d
  let E := fun n => shannon (directLaw R q n u T d) / (n : ℝ)
  let L := fun n => entropyGiven (A n) (0 : Fin q → U3.G n) / (n : ℝ)
  let U := fun n => shannon (A n) / (n : ℝ)
  change ∃ h : ℝ, _ ∧ Tendsto E _ _ ∧ Tendsto L _ _ ∧ Tendsto U _ _
  apply spatial_squeeze L E U
  · intro n k hn hk
    have sh := thermal_shannon_bracket R q n k u T hT d
    rw [global_eq_direct] at sh
    change
      (k : ℝ) * entropyGiven (A n) (0 : Fin q → U3.G n) ≤ _ ∧
        _ ≤ (k : ℝ) * shannon (A n) at sh
    let P := directLaw R q (k * n) u T d
    have sh' :
      (k : ℝ) * entropyGiven (A n) (0 : Fin q → U3.G n) ≤ shannon P ∧
        shannon P ≤ (k : ℝ) * shannon (A n) :=
      by simpa only [P, shannon, tsum_fintype] using sh
    have np : 0 < (n : ℝ) := by exact_mod_cast hn
    have kp : 0 < (k : ℝ) := by exact_mod_cast hk
    unfold L E U
    rw [Nat.cast_mul]
    constructor
    · rw [div_le_div_iff₀ np (mul_pos kp np)]
      exact
        (by nlinarith [mul_le_mul_of_nonneg_right sh'.1 np.le] :
          entropyGiven (A n) (0 : Fin q → U3.G n) * ((k : ℝ) * n) ≤ shannon P * n)
    · rw [div_le_div_iff₀ (mul_pos kp np) np]
      exact
        (by nlinarith [mul_le_mul_of_nonneg_right sh'.2 np.le] :
          shannon P * n ≤ shannon (A n) * ((k : ℝ) * n))
  · let C := (q : ℝ) * (2 * Real.log 2 + 8) + 8 * (columnMean R q u T l r).toReal
    have pos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
    apply
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (log_overhead_zero C (q * 4))
    · filter_upwards [pos] with n hn
      have h := (signed_width R q n u T hT l r hn).1
      unfold U L; rw [← sub_div]; exact div_nonneg h (Nat.cast_nonneg _)
    · filter_upwards [pos] with n hn
      have h := (signed_width R q n u T hT l r hn).2
      unfold U L; rw [← sub_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      change
        _ ≤
          (q : ℝ) * (2 * Real.log 2 + 8) + 8 * (columnMean R q u T l r).toReal +
            ↑q * 4 * Real.log ↑n
      apply h.trans; ring_nf; rfl

end
end C200.Coding
