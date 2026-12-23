/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import LeanPool.SolaUnique.Library.Common.Potential.LevelEnergy

/-!
# John–Nirenberg on coordinate cubes

We prove the John–Nirenberg inequality on the open coordinate cube
`Q₀ = openBox (z - s) (z + s)`: if `f` is integrable on `Q₀` and has mean oscillation at most one
on every open subcube, then `exp (c₁ |f - f_{Q₀}|)` is integrable on `Q₀` with average at most
`c₂`, where `c₁ = log (3/2) / 2^(n+2)` and `c₂ = 6`
`PLaplace.Positive.exists_johnNirenberg_cube`.

The proof works on half-open cubes `∏ᵢ [aᵢ, aᵢ + h)` (`Z2_cube`), which differ from the open
cubes by null sets. For such a cube `C` with `c = f_C`, the Calderón–Zygmund stopping cubes are
the maximal dyadic subcubes on which the average of `|f - c|` exceeds `2` (`Z2_S`). They are
pairwise disjoint (`Z2_disjoint`), their total measure is at most `|C| / 2` (`Z2_sum_le`), the
average of `f` on each differs from `c` by at most `2^(n+1)` (`Z2_parent`), and `|f - c| ≤ 2`
a.e. off their union, by Lebesgue differentiation along the dyadic cubes containing a point
(`Z2_lebesgue`, via `IsUnifLocDoublingMeasure.ae_tendsto_average` for closed sup-norm balls).
Induction on `k` over all subcubes gives
`|{x ∈ C: k 2^(n+2) ≤ |f x - f_C|}| ≤ 2^{-k} |C|` (`Z2_core`), and summing over the level sets
gives the exponential bound (`Z2_exp_bound`).
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

section Z2Helpers

open Set Filter Topology Metric
open scoped ENNReal

/-- The half-open coordinate cube `∏ᵢ [aᵢ, aᵢ + h)`. -/
def Z2_cube {n : ℕ} (a : Fin n → ℝ) (h : ℝ) : Set (Fin n → ℝ) :=
  univ.pi fun i => Ico (a i) (a i + h)

/-- The open coordinate cube `∏ᵢ (aᵢ, aᵢ + h)`. -/
def Z2_ocube {n : ℕ} (a : Fin n → ℝ) (h : ℝ) : Set (Fin n → ℝ) :=
  univ.pi fun i => Ioo (a i) (a i + h)

/-- Lower corner of the dyadic subcube of `Z2_cube a h` of generation `m` and index `κ`. -/
noncomputable def Z2_dcorner {n : ℕ} (a : Fin n → ℝ) (h : ℝ) (m : ℕ) (κ : Fin n → ℕ) : Fin n → ℝ :=
  fun i => a i + κ i * (h / 2 ^ m)

/-- Index of the dyadic subcube of `Z2_cube a h` of generation `m` containing `x`. -/
noncomputable def Z2_idx {n : ℕ} (a : Fin n → ℝ) (h : ℝ) (m : ℕ) (x : Fin n → ℝ) : Fin n → ℕ :=
  fun i => ⌊(x i - a i) / (h / 2 ^ m)⌋₊

theorem Z2_mem_cube {n : ℕ} {a : Fin n → ℝ} {h : ℝ} {x : Fin n → ℝ} :
    x ∈ Z2_cube a h ↔ ∀ i, a i ≤ x i ∧ x i < a i + h := by
  simp [Z2_cube]

theorem Z2_measurableSet_cube {n : ℕ} (a : Fin n → ℝ) (h : ℝ) :
    MeasurableSet (Z2_cube a h) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem Z2_volume_cube {n : ℕ} (a : Fin n → ℝ) (h : ℝ) :
    volume (Z2_cube a h) = ENNReal.ofReal h ^ n := by
  rw [Z2_cube, Real.volume_pi_Ico (a := a) (b := fun i => a i + h)]
  simp

theorem Z2_volume_cube_ne_top {n : ℕ} (a : Fin n → ℝ) (h : ℝ) :
    volume (Z2_cube a h) ≠ ⊤ := by
  rw [Z2_volume_cube]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem Z2_volume_cube_ne_zero {n : ℕ} (a : Fin n → ℝ) {h : ℝ} (hh : 0 < h) :
    volume (Z2_cube a h) ≠ 0 := by
  rw [Z2_volume_cube]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.2 hh).ne'

theorem Z2_real_volume_cube {n : ℕ} (a : Fin n → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    volume.real (Z2_cube a h) = h ^ n := by
  rw [measureReal_def, Z2_volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh]

theorem Z2_ocube_ae {n : ℕ} (a : Fin n → ℝ) (h : ℝ) :
    Z2_ocube a h =ᵐ[volume] Z2_cube a h :=
  (Measure.univ_pi_Ioo_ae_eq_Icc (f := a) (g := fun i => a i + h)).trans
    (Measure.univ_pi_Ico_ae_eq_Icc (f := a) (g := fun i => a i + h)).symm

theorem Z2_cube_ae_Icc {n : ℕ} (a : Fin n → ℝ) (h : ℝ) :
    Z2_cube a h =ᵐ[volume] univ.pi fun i => Icc (a i) (a i + h) :=
  Measure.pi_Ico_ae_eq_pi_Icc (f := a) (g := fun i => a i + h)

theorem Z2_cube_subset {n : ℕ} {a a' : Fin n → ℝ} {h h' : ℝ}
    (H : ∀ i, a i ≤ a' i ∧ a' i + h' ≤ a i + h) : Z2_cube a' h' ⊆ Z2_cube a h :=
  Set.pi_mono fun i _ => Ico_subset_Ico (H i).1 (H i).2

theorem Z2_ocube_subset {n : ℕ} {a a' : Fin n → ℝ} {h h' : ℝ}
    (H : ∀ i, a i ≤ a' i ∧ a' i + h' ≤ a i + h) : Z2_ocube a' h' ⊆ Z2_ocube a h :=
  Set.pi_mono fun i _ => Ioo_subset_Ioo (H i).1 (H i).2

theorem Z2_dcorner_le {n : ℕ} (a : Fin n → ℝ) {h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    {κ : Fin n → ℕ} (hκ : ∀ i, κ i < 2 ^ m) (i : Fin n) :
    a i ≤ Z2_dcorner a h m κ i ∧ Z2_dcorner a h m κ i + h / 2 ^ m ≤ a i + h := by
  have hm : (0 : ℝ) ≤ h / 2 ^ m := by positivity
  have hk : (κ i : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.succ_le_of_lt (hκ i)
  have h2 : (2 : ℝ) ^ m * (h / 2 ^ m) = h := by field_simp
  have h3 := mul_le_mul_of_nonneg_right hk hm
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (κ i)) hm
  simp only [Z2_dcorner]
  constructor <;> nlinarith

theorem Z2_dcorner_anc {n : ℕ} (a : Fin n → ℝ) {h : ℝ} (hh : 0 ≤ h) {j m : ℕ}
    (hjm : j ≤ m) (κ : Fin n → ℕ) (i : Fin n) :
    Z2_dcorner a h j (fun i => κ i / 2 ^ (m - j)) i ≤ Z2_dcorner a h m κ i ∧
      Z2_dcorner a h m κ i + h / 2 ^ m ≤
        Z2_dcorner a h j (fun i => κ i / 2 ^ (m - j)) i + h / 2 ^ j := by
  obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hm : (0 : ℝ) ≤ h / 2 ^ (j + d) := by positivity
  have hj : h / 2 ^ j = 2 ^ d * (h / 2 ^ (j + d)) := by rw [pow_add]; field_simp
  have h1 : ((κ i / 2 ^ d : ℕ) : ℝ) * 2 ^ d ≤ κ i := by
    exact_mod_cast Nat.div_mul_le_self (κ i) (2 ^ d)
  have h2 : (κ i : ℝ) + 1 ≤ ((κ i / 2 ^ d : ℕ) : ℝ) * 2 ^ d + 2 ^ d := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_div_mul_add (a := κ i) (by positivity))
  have h3 := mul_le_mul_of_nonneg_right h1 hm
  have h4 := mul_le_mul_of_nonneg_right h2 hm
  simp only [Z2_dcorner, hj]
  constructor <;> nlinarith

theorem Z2_anc_lt {n : ℕ} {κ : Fin n → ℕ} {j m : ℕ} (hκ : ∀ i, κ i < 2 ^ m) (hjm : j ≤ m)
    (i : Fin n) : κ i / 2 ^ (m - j) < 2 ^ j := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hjm]
  exact hκ i

theorem Z2_mem_dcube_idx {n : ℕ} {a : Fin n → ℝ} {h : ℝ} (hh : 0 < h) (m : ℕ)
    {x : Fin n → ℝ} (hx : x ∈ Z2_cube a h) :
    x ∈ Z2_cube (Z2_dcorner a h m (Z2_idx a h m x)) (h / 2 ^ m) ∧
      ∀ i, Z2_idx a h m x i < 2 ^ m := by
  have hm : 0 < h / 2 ^ m := by positivity
  have h2 : (2 : ℝ) ^ m * (h / 2 ^ m) = h := by field_simp
  have key : ∀ i, 0 ≤ (x i - a i) / (h / 2 ^ m) ∧ (x i - a i) / (h / 2 ^ m) < 2 ^ m := by
    intro i
    have hxi := Z2_mem_cube.1 hx i
    refine ⟨div_nonneg (by linarith) hm.le, ?_⟩
    rw [div_lt_iff₀ hm]
    linarith
  refine ⟨Z2_mem_cube.2 fun i => ?_, fun i => ?_⟩
  · have hfl := Nat.floor_le (key i).1
    have hlt := Nat.lt_floor_add_one ((x i - a i) / (h / 2 ^ m))
    rw [le_div_iff₀ hm] at hfl
    rw [div_lt_iff₀ hm] at hlt
    simp only [Z2_dcorner, Z2_idx]
    constructor <;> linarith
  · exact (Nat.floor_lt (key i).1).2 (by exact_mod_cast (key i).2)

theorem Z2_idx_eq {n : ℕ} {a : Fin n → ℝ} {h : ℝ} (hh : 0 < h) {m : ℕ} {κ : Fin n → ℕ}
    {x : Fin n → ℝ} (hx : x ∈ Z2_cube (Z2_dcorner a h m κ) (h / 2 ^ m)) :
    Z2_idx a h m x = κ := by
  have hm : 0 < h / 2 ^ m := by positivity
  funext i
  have hxi := Z2_mem_cube.1 hx i
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (κ i)) hm.le
  simp only [Z2_dcorner] at hxi
  simp only [Z2_idx]
  rw [Nat.floor_eq_iff (div_nonneg (by linarith) hm.le)]
  constructor
  · rw [le_div_iff₀ hm]; linarith
  · rw [div_lt_iff₀ hm]; linarith

theorem Z2_mem_anc {n : ℕ} {a : Fin n → ℝ} {h : ℝ} (hh : 0 ≤ h) {j m : ℕ} (hjm : j ≤ m)
    {κ : Fin n → ℕ} :
    Z2_cube (Z2_dcorner a h m κ) (h / 2 ^ m) ⊆
      Z2_cube (Z2_dcorner a h j (fun i => κ i / 2 ^ (m - j))) (h / 2 ^ j) :=
  Z2_cube_subset (Z2_dcorner_anc a hh hjm κ)

theorem Z2_dcube_subset {n : ℕ} (a : Fin n → ℝ) {h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    {κ : Fin n → ℕ} (hκ : ∀ i, κ i < 2 ^ m) :
    Z2_cube (Z2_dcorner a h m κ) (h / 2 ^ m) ⊆ Z2_cube a h :=
  Z2_cube_subset (Z2_dcorner_le a hh hκ)

theorem Z2_dcube_osubset {n : ℕ} (a : Fin n → ℝ) {h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    {κ : Fin n → ℕ} (hκ : ∀ i, κ i < 2 ^ m) :
    Z2_ocube (Z2_dcorner a h m κ) (h / 2 ^ m) ⊆ Z2_ocube a h :=
  Z2_ocube_subset (Z2_dcorner_le a hh hκ)

theorem Z2_dcube_zero {n : ℕ} (a : Fin n → ℝ) (h : ℝ) {κ : Fin n → ℕ}
    (hκ : ∀ i, κ i < 2 ^ 0) :
    Z2_cube (Z2_dcorner a h 0 κ) (h / 2 ^ 0) = Z2_cube a h := by
  have hk : κ = 0 := funext fun i => by have := hκ i; simpa using this
  subst hk
  have e : Z2_dcorner a h 0 0 = a := funext fun i => by simp [Z2_dcorner]
  rw [e, pow_zero, div_one]

theorem Z2_closedBall_eq {n : ℕ} (b : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    closedBall (fun i => b i + r / 2) (r / 2) = univ.pi fun i => Icc (b i) (b i + r) := by
  rw [closedBall_pi _ (by positivity)]
  refine Set.pi_congr rfl fun i _ => ?_
  rw [Real.closedBall_eq_Icc]
  congr 1 <;> ring

theorem Z2_openBox_eq {n : ℕ} (z : Fin n → ℝ) (s : ℝ) :
    (openBox (fun i => z i - s) (fun i => z i + s) : Set (Fin n → ℝ)) =
      Z2_ocube (fun i => z i - s) (2 * s) := by
  have e : ∀ i, z i - s + 2 * s = z i + s := fun i => by ring
  ext x
  simp only [openBox, TopologicalSpace.Opens.coe_mk, Z2_ocube, e]

/-! ### Averages -/

theorem Z2_integrableOn_abs_sub {n : ℕ} {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hf : IntegrableOn f s) (hs : volume s ≠ ⊤) (c : ℝ) :
    IntegrableOn (fun y => |f y - c|) s :=
  Integrable.abs (Integrable.sub hf (integrableOn_const hs))

theorem Z2_integral_le_of_average_le {n : ℕ} {s : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hs : volume s ≠ ⊤) {c : ℝ} (hc : ⨍ y in s, g y ≤ c) :
    ∫ y in s, g y ≤ volume.real s * c := by
  rw [← measure_smul_setAverage g hs, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hc measureReal_nonneg

theorem Z2_lt_integral_of_lt_average {n : ℕ} {s : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hs0 : volume s ≠ 0) (hs : volume s ≠ ⊤) {c : ℝ} (hc : c < ⨍ y in s, g y) :
    volume.real s * c < ∫ y in s, g y := by
  rw [← measure_smul_setAverage g hs, smul_eq_mul]
  exact mul_lt_mul_of_pos_left hc (ENNReal.toReal_pos hs0 hs)

theorem Z2_two_mul_le_lintegral {n : ℕ} {s : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg : IntegrableOn g s) (hg0 : ∀ y, 0 ≤ g y) (hs : volume s ≠ ⊤)
    (h2 : 2 < ⨍ y in s, g y) : 2 * volume s ≤ ∫⁻ y in s, ENNReal.ofReal (g y) := by
  by_cases hs0 : volume s = 0
  · simp [hs0]
  rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0)]
  have := Z2_lt_integral_of_lt_average hs0 hs h2
  calc 2 * volume s = ENNReal.ofReal (2 * volume.real s) := by
        rw [ENNReal.ofReal_mul (by norm_num), measureReal_def, ENNReal.ofReal_toReal hs]
        norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

theorem Z2_lintegral_le_of_average_le {n : ℕ} {s : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg : IntegrableOn g s) (hg0 : ∀ y, 0 ≤ g y) (hs : volume s ≠ ⊤)
    (h1 : ⨍ y in s, g y ≤ 1) : ∫⁻ y in s, ENNReal.ofReal (g y) ≤ volume s := by
  rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0)]
  have := Z2_integral_le_of_average_le hs h1
  calc ENNReal.ofReal (∫ y in s, g y) ≤ ENNReal.ofReal (volume.real s) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = volume s := by rw [measureReal_def, ENNReal.ofReal_toReal hs]

/-! ### The Calderón–Zygmund stopping cubes -/

/-- Average of `|f - c|` over the dyadic subcube `(m, κ)` of `Z2_cube a h`. -/
noncomputable def Z2_G {n : ℕ} (f : (Fin n → ℝ) → ℝ) (c : ℝ) (a : Fin n → ℝ) (h : ℝ) (m : ℕ)
    (κ : Fin n → ℕ) : ℝ :=
  ⨍ y in Z2_cube (Z2_dcorner a h m κ) (h / 2 ^ m), |f y - c|

/-- The dyadic subcube `(m, κ)` is a maximal one with average of `|f - c|` above `2`. -/
def Z2_sel {n : ℕ} (f : (Fin n → ℝ) → ℝ) (c : ℝ) (a : Fin n → ℝ) (h : ℝ) (m : ℕ)
    (κ : Fin n → ℕ) : Prop :=
  (∀ i, κ i < 2 ^ m) ∧ 2 < Z2_G f c a h m κ ∧
    ∀ j < m, Z2_G f c a h j (fun i => κ i / 2 ^ (m - j)) ≤ 2

/-- The stopping cube indexed by `p`, or the empty set if `p` is not selected. -/
def Z2_S {n : ℕ} (f : (Fin n → ℝ) → ℝ) (c : ℝ) (a : Fin n → ℝ) (h : ℝ)
    (p : ℕ × (Fin n → ℕ)) : Set (Fin n → ℝ) :=
  {x | Z2_sel f c a h p.1 p.2 ∧ x ∈ Z2_cube (Z2_dcorner a h p.1 p.2) (h / 2 ^ p.1)}

theorem Z2_sel_pos {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c : ℝ} {a : Fin n → ℝ} {h : ℝ}
    (hC1 : ⨍ y in Z2_cube a h, |f y - c| ≤ 1) {m : ℕ} {κ : Fin n → ℕ}
    (hs : Z2_sel f c a h m κ) : 1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 := hs.2.1
    rw [Z2_G, Z2_dcube_zero a h hs.1] at h0
    linarith
  · exact hm

theorem Z2_sel_nested {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c : ℝ} {a : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) {m m' : ℕ} {κ κ' : Fin n → ℕ}
    (hs : Z2_sel f c a h m κ) (hs' : Z2_sel f c a h m' κ') (hlt : m < m') {x : Fin n → ℝ}
    (hx : x ∈ Z2_cube (Z2_dcorner a h m κ) (h / 2 ^ m))
    (hx' : x ∈ Z2_cube (Z2_dcorner a h m' κ') (h / 2 ^ m')) : False := by
  have h1 := Z2_idx_eq hh hx
  have h2 := Z2_idx_eq hh (Z2_mem_anc hh.le hlt.le hx')
  have := hs'.2.2 m hlt
  rw [← h2, h1] at this
  exact absurd hs.2.1 (not_lt.2 this)

theorem Z2_disjoint {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c : ℝ} {a : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) : Pairwise (Function.onFun Disjoint (Z2_S f c a h)) := by
  rintro ⟨m, κ⟩ ⟨m', κ'⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨hs, hx⟩ ⟨hs', hx'⟩
  rcases lt_trichotomy m m' with hlt | rfl | hgt
  · exact Z2_sel_nested hh hs hs' hlt hx hx'
  · have := (Z2_idx_eq hh hx).symm.trans (Z2_idx_eq hh hx')
    exact hne (Prod.ext rfl this)
  · exact Z2_sel_nested hh hs' hs hgt hx' hx

theorem Z2_measurableSet_S {n : ℕ} (f : (Fin n → ℝ) → ℝ) (c : ℝ) (a : Fin n → ℝ) (h : ℝ)
    (p : ℕ × (Fin n → ℕ)) : MeasurableSet (Z2_S f c a h p) := by
  by_cases hp : Z2_sel f c a h p.1 p.2
  · have : Z2_S f c a h p = Z2_cube (Z2_dcorner a h p.1 p.2) (h / 2 ^ p.1) :=
      Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨hp, hx⟩⟩
    rw [this]
    exact Z2_measurableSet_cube _ _
  · have : Z2_S f c a h p = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hp hx.1
    rw [this]
    exact MeasurableSet.empty

theorem Z2_S_subset {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c : ℝ} {a : Fin n → ℝ} {h : ℝ}
    (hh : 0 ≤ h) (p : ℕ × (Fin n → ℕ)) : Z2_S f c a h p ⊆ Z2_cube a h :=
  fun _ hx => Z2_dcube_subset a hh hx.1.1 hx.2

theorem Z2_sum_le {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c : ℝ} {a : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) (hf : IntegrableOn f (Z2_cube a h))
    (hC1 : ⨍ y in Z2_cube a h, |f y - c| ≤ 1) :
    ∑' p, volume (Z2_S f c a h p) ≤ 2⁻¹ * volume (Z2_cube a h) := by
  have hg : IntegrableOn (fun y => |f y - c|) (Z2_cube a h) :=
    Z2_integrableOn_abs_sub hf (Z2_volume_cube_ne_top _ _) c
  have key : ∀ p, 2 * volume (Z2_S f c a h p) ≤
      ∫⁻ y in Z2_S f c a h p, ENNReal.ofReal |f y - c| := by
    intro p
    by_cases hp : Z2_sel f c a h p.1 p.2
    · have hS : Z2_S f c a h p = Z2_cube (Z2_dcorner a h p.1 p.2) (h / 2 ^ p.1) :=
        Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨hp, hx⟩⟩
      rw [hS]
      exact Z2_two_mul_le_lintegral (hg.mono_set (Z2_dcube_subset a hh.le hp.1))
        (fun y => abs_nonneg _) (Z2_volume_cube_ne_top _ _) hp.2.1
    · have hS : Z2_S f c a h p = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hp hx.1
      simp [hS]
  calc ∑' p, volume (Z2_S f c a h p) = 2⁻¹ * ∑' p, 2 * volume (Z2_S f c a h p) := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2⁻¹ * ∑' p, ∫⁻ y in Z2_S f c a h p, ENNReal.ofReal |f y - c| :=
        mul_le_mul_right (tsum_le_tsum key) _
    _ = 2⁻¹ * ∫⁻ y in ⋃ p, Z2_S f c a h p, ENNReal.ofReal |f y - c| := by
        rw [lintegral_iUnion (Z2_measurableSet_S f c a h) (Z2_disjoint hh)]
    _ ≤ 2⁻¹ * ∫⁻ y in Z2_cube a h, ENNReal.ofReal |f y - c| :=
        mul_le_mul_right (lintegral_mono_set (iUnion_subset fun p => Z2_S_subset hh.le p)) _
    _ ≤ 2⁻¹ * volume (Z2_cube a h) :=
        mul_le_mul_right (Z2_lintegral_le_of_average_le hg (fun y => abs_nonneg _)
          (Z2_volume_cube_ne_top _ _) hC1) _

theorem Z2_parent {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c : ℝ} {a : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) (hf : IntegrableOn f (Z2_cube a h))
    (hC1 : ⨍ y in Z2_cube a h, |f y - c| ≤ 1) {m : ℕ} {κ : Fin n → ℕ}
    (hs : Z2_sel f c a h m κ) :
    |(⨍ y in Z2_cube (Z2_dcorner a h m κ) (h / 2 ^ m), f y) - c| ≤ 2 ^ (n + 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := Z2_sel_pos hC1 hs; omega⟩
  have hDC := Z2_dcube_subset a hh.le hs.1
  have hDP : Z2_cube (Z2_dcorner a h (m' + 1) κ) (h / 2 ^ (m' + 1)) ⊆
      Z2_cube (Z2_dcorner a h m' (fun i => κ i / 2 ^ (m' + 1 - m'))) (h / 2 ^ m') :=
    Z2_mem_anc hh.le (Nat.le_succ m')
  have hPC := Z2_dcube_subset a hh.le (Z2_anc_lt hs.1 (Nat.le_succ m'))
  have hG := hs.2.2 m' (Nat.lt_succ_self m')
  rw [Z2_G] at hG
  have hg := Z2_integrableOn_abs_sub hf (Z2_volume_cube_ne_top a h) c
  have h1 : ∫ y in Z2_cube (Z2_dcorner a h (m' + 1) κ) (h / 2 ^ (m' + 1)), |f y - c| ≤
      ∫ y in Z2_cube (Z2_dcorner a h m' (fun i => κ i / 2 ^ (m' + 1 - m'))) (h / 2 ^ m'),
        |f y - c| :=
    setIntegral_mono_set (hg.mono_set hPC) (ae_of_all _ fun y => abs_nonneg _)
      (ae_of_all _ fun x hx => hDP hx)
  have h2 := Z2_integral_le_of_average_le (Z2_volume_cube_ne_top _ _) hG
  rw [Z2_real_volume_cube _ (by positivity)] at h2
  have hD := PLaplace.abs_average_sub_le (hf.mono_set hDC) (Z2_volume_cube_ne_top _ _)
    (Z2_volume_cube_ne_zero _ (by positivity)) c
  refine hD.trans ?_
  rw [setAverage_eq, smul_eq_mul, Z2_real_volume_cube _ (by positivity)]
  have hP : (h / 2 ^ m') ^ n = 2 ^ n * (h / 2 ^ (m' + 1)) ^ n := by
    rw [← mul_pow]
    congr 1
    rw [pow_succ]
    field_simp
  rw [hP] at h2
  have hpos : 0 < (h / 2 ^ (m' + 1)) ^ n := by positivity
  rw [inv_mul_le_iff₀ hpos]
  calc _ ≤ _ := h1.trans h2
    _ = _ := by ring

theorem Z2_lebesgue {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c : ℝ} {a : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) (hf : IntegrableOn f (Z2_cube a h)) :
    ∀ᵐ x, x ∈ Z2_cube a h → (∃ p, x ∈ Z2_S f c a h p) ∨ |f x - c| ≤ 2 := by
  have hg : IntegrableOn (fun y => |f y - c|) (Z2_cube a h) :=
    Z2_integrableOn_abs_sub hf (Z2_volume_cube_ne_top _ _) c
  have hF : Integrable ((Z2_cube a h).indicator fun y => |f y - c|) :=
    hg.integrable_indicator (Z2_measurableSet_cube a h)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hF.locallyIntegrable 1]
    with x hx hxC
  by_cases hS : ∃ p, x ∈ Z2_S f c a h p
  · exact Or.inl hS
  right
  simp only [not_exists] at hS
  have hle : ∀ m, Z2_G f c a h m (Z2_idx a h m x) ≤ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      by_contra hgt
      replace hgt := lt_of_not_ge hgt
      obtain ⟨hxm, hidx⟩ := Z2_mem_dcube_idx hh m hxC
      refine hS (m, Z2_idx a h m x) ⟨⟨hidx, hgt, fun j hj => ?_⟩, hxm⟩
      have e : (fun i => Z2_idx a h m x i / 2 ^ (m - j)) = Z2_idx a h j x :=
        (Z2_idx_eq hh (Z2_mem_anc hh.le hj.le hxm)).symm
      rw [e]
      exact ihm j hj
  have hδ : Tendsto (fun m : ℕ => h / 2 ^ m / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
    · have e : (fun m : ℕ => h / 2 ^ m / 2) = fun m : ℕ => (h / 2) * (1 / 2) ^ m := by
        funext m
        rw [one_div, inv_pow]
        ring
      rw [e]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (h / 2)
    · exact Set.mem_Ioi.2 (by positivity)
  have hmem : ∀ m : ℕ, x ∈ closedBall
      (fun i => Z2_dcorner a h m (Z2_idx a h m x) i + h / 2 ^ m / 2) (1 * (h / 2 ^ m / 2)) := by
    intro m
    rw [one_mul, Z2_closedBall_eq _ (by positivity)]
    have := (Z2_mem_dcube_idx hh m hxC).1
    rw [Z2_cube] at this
    exact Set.pi_mono (fun i _ => Ico_subset_Icc_self) this
  have hlim := hx (fun m => fun i => Z2_dcorner a h m (Z2_idx a h m x) i + h / 2 ^ m / 2)
    (fun m => h / 2 ^ m / 2) hδ (Eventually.of_forall hmem)
  have heq : ∀ m : ℕ, ⨍ y in closedBall
      (fun i => Z2_dcorner a h m (Z2_idx a h m x) i + h / 2 ^ m / 2) (h / 2 ^ m / 2),
        (Z2_cube a h).indicator (fun y => |f y - c|) y = Z2_G f c a h m (Z2_idx a h m x) := by
    intro m
    rw [Z2_closedBall_eq _ (by positivity),
      ← Measure.restrict_congr_set (Z2_cube_ae_Icc (Z2_dcorner a h m (Z2_idx a h m x))
        (h / 2 ^ m)), Z2_G]
    refine setAverage_congr_fun (Z2_measurableSet_cube _ _) (ae_of_all _ fun y hy => ?_)
    exact indicator_of_mem (Z2_dcube_subset a hh.le (Z2_mem_dcube_idx hh m hxC).2 hy) _
  simp only [heq, indicator_of_mem hxC] at hlim
  exact le_of_tendsto' hlim hle

theorem Z2_step {n : ℕ} {Ω : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hfi : ∀ a h, 0 < h → Z2_ocube a h ⊆ Ω → IntegrableOn f (Z2_cube a h))
    (hosc : ∀ a h, 0 < h → Z2_ocube a h ⊆ Ω →
      ⨍ y in Z2_cube a h, |f y - ⨍ w in Z2_cube a h, f w| ≤ 1) {k : ℕ}
    (ih : ∀ a h, 0 < h → Z2_ocube a h ⊆ Ω →
      volume {x | x ∈ Z2_cube a h ∧ (k : ℝ) * 2 ^ (n + 2) ≤ |f x - ⨍ w in Z2_cube a h, f w|}
        ≤ (2⁻¹ : ℝ≥0∞) ^ k * volume (Z2_cube a h))
    (a : Fin n → ℝ) (h : ℝ) (hh : 0 < h) (hΩ : Z2_ocube a h ⊆ Ω) :
    volume {x | x ∈ Z2_cube a h ∧
        ((k + 1 : ℕ) : ℝ) * 2 ^ (n + 2) ≤ |f x - ⨍ w in Z2_cube a h, f w|}
      ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) * volume (Z2_cube a h) := by
  have hf := hfi a h hh hΩ
  have hC1 := hosc a h hh hΩ
  generalize (⨍ w in Z2_cube a h, f w) = c at hC1 ⊢
  have hA4 : (4 : ℝ) ≤ 2 ^ (n + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hA : (2 : ℝ) ^ (n + 1) ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) * 2 ^ (n + 2) := by positivity
  have hsub : {x | x ∈ Z2_cube a h ∧ ((k + 1 : ℕ) : ℝ) * 2 ^ (n + 2) ≤ |f x - c|} ⊆
      {x | ¬ (x ∈ Z2_cube a h → (∃ p, x ∈ Z2_S f c a h p) ∨ |f x - c| ≤ 2)} ∪
        ⋃ p : ℕ × (Fin n → ℕ), {x | x ∈ Z2_S f c a h p ∧ (k : ℝ) * 2 ^ (n + 2) ≤
          |f x - ⨍ w in Z2_cube (Z2_dcorner a h p.1 p.2) (h / 2 ^ p.1), f w|} := by
    rintro x ⟨hxC, hxk⟩
    push_cast at hxk
    by_cases hgood : x ∈ Z2_cube a h → (∃ p, x ∈ Z2_S f c a h p) ∨ |f x - c| ≤ 2
    · right
      rcases hgood hxC with ⟨p, hp⟩ | h2
      · refine mem_iUnion.2 ⟨p, hp, ?_⟩
        have hpar := Z2_parent hh hf hC1 hp.1
        have tri := abs_sub_le (f x)
          (⨍ w in Z2_cube (Z2_dcorner a h p.1 p.2) (h / 2 ^ p.1), f w) c
        linarith
      · exfalso
        linarith
    · exact Or.inl hgood
  have hnull : volume {x | ¬ (x ∈ Z2_cube a h → (∃ p, x ∈ Z2_S f c a h p) ∨ |f x - c| ≤ 2)}
      = 0 := ae_iff.1 (Z2_lebesgue hh hf)
  have hterm : ∀ p : ℕ × (Fin n → ℕ), volume {x | x ∈ Z2_S f c a h p ∧
      (k : ℝ) * 2 ^ (n + 2) ≤
        |f x - ⨍ w in Z2_cube (Z2_dcorner a h p.1 p.2) (h / 2 ^ p.1), f w|} ≤
      (2⁻¹ : ℝ≥0∞) ^ k * volume (Z2_S f c a h p) := by
    intro p
    by_cases hp : Z2_sel f c a h p.1 p.2
    · have hS : Z2_S f c a h p = Z2_cube (Z2_dcorner a h p.1 p.2) (h / 2 ^ p.1) :=
        Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨hp, hx⟩⟩
      rw [hS]
      exact ih _ _ (by positivity) ((Z2_dcube_osubset a hh.le hp.1).trans hΩ)
    · have hS : {x | x ∈ Z2_S f c a h p ∧ (k : ℝ) * 2 ^ (n + 2) ≤
          |f x - ⨍ w in Z2_cube (Z2_dcorner a h p.1 p.2) (h / 2 ^ p.1), f w|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => hp hx.1.1
      simp [hS]
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  rw [hnull, zero_add]
  refine (measure_iUnion_le _).trans ?_
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, pow_succ, mul_assoc]
  exact mul_le_mul_right (Z2_sum_le hh hf hC1) _

theorem Z2_core {n : ℕ} {Ω : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hfi : ∀ a h, 0 < h → Z2_ocube a h ⊆ Ω → IntegrableOn f (Z2_cube a h))
    (hosc : ∀ a h, 0 < h → Z2_ocube a h ⊆ Ω →
      ⨍ y in Z2_cube a h, |f y - ⨍ w in Z2_cube a h, f w| ≤ 1) (k : ℕ) :
    ∀ a h, 0 < h → Z2_ocube a h ⊆ Ω →
      volume {x | x ∈ Z2_cube a h ∧ (k : ℝ) * 2 ^ (n + 2) ≤ |f x - ⨍ w in Z2_cube a h, f w|}
        ≤ (2⁻¹ : ℝ≥0∞) ^ k * volume (Z2_cube a h) := by
  induction k with
  | zero =>
    intro a h _ _
    rw [pow_zero, one_mul]
    exact measure_mono fun x hx => hx.1
  | succ k ih => exact Z2_step hfi hosc ih

/-! ### The exponential bound -/

theorem Z2_inv_two_pow (k : ℕ) : (2⁻¹ : ℝ≥0∞) ^ k = ENNReal.ofReal ((1 / 2) ^ k) := by
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]

theorem Z2_tsum_eq :
    ∑' k : ℕ, ENNReal.ofReal ((3 / 2) ^ (k + 1)) * (2⁻¹ : ℝ≥0∞) ^ k = 6 := by
  have e : ∀ k : ℕ, ENNReal.ofReal ((3 / 2) ^ (k + 1)) * (2⁻¹ : ℝ≥0∞) ^ k =
      ENNReal.ofReal (3 / 2 * (3 / 4) ^ k) := by
    intro k
    rw [Z2_inv_two_pow, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (3 / 4 : ℝ) = 3 / 2 * (1 / 2) by norm_num, mul_pow, pow_succ]
    ring
  simp_rw [e]
  have hsum : Summable fun k : ℕ => (3 / 2 : ℝ) * (3 / 4) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem Z2_exp_bound {n : ℕ} {C : Set (Fin n → ℝ)} (hC : MeasurableSet C)
    (hC0 : volume C ≠ 0) (hCt : volume C ≠ ⊤) {g : (Fin n → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict C)) (hg0 : ∀ y, 0 ≤ g y)
    {A : ℝ} (hA : 0 < A)
    (hdec : ∀ k : ℕ, volume {x | x ∈ C ∧ (k : ℝ) * A ≤ g x} ≤ (2⁻¹ : ℝ≥0∞) ^ k * volume C) :
    IntegrableOn (fun y => Real.exp (Real.log (3 / 2) / A * g y)) C ∧
      ⨍ y in C, Real.exp (Real.log (3 / 2) / A * g y) ≤ 6 := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hpt : ∀ x, ENNReal.ofReal (Real.exp (Real.log (3 / 2) / A * g x)) ≤
      ∑' k : ℕ, ENNReal.ofReal ((3 / 2) ^ (k + 1)) *
        {y | (k : ℝ) * A ≤ g y}.indicator 1 x := by
    intro x
    have hK1 : (⌊g x / A⌋₊ : ℝ) * A ≤ g x := by
      have := Nat.floor_le (div_nonneg (hg0 x) hA.le)
      rwa [le_div_iff₀ hA] at this
    have hK2 : g x / A < ⌊g x / A⌋₊ + 1 := Nat.lt_floor_add_one _
    refine le_trans ?_ (le_tsum _ ⌊g x / A⌋₊)
    rw [indicator_of_mem (show x ∈ {y | (⌊g x / A⌋₊ : ℝ) * A ≤ g y} from hK1), Pi.one_apply,
      mul_one]
    apply ENNReal.ofReal_le_ofReal
    calc Real.exp (Real.log (3 / 2) / A * g x)
        ≤ Real.exp (((⌊g x / A⌋₊ + 1 : ℕ) : ℝ) * Real.log (3 / 2)) := by
          apply Real.exp_le_exp.2
          have e : Real.log (3 / 2) / A * g x = Real.log (3 / 2) * (g x / A) := by ring
          rw [e]
          push_cast
          have := mul_lt_mul_of_pos_left hK2 hlog
          linarith
      _ = (3 / 2) ^ (⌊g x / A⌋₊ + 1) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hmeas : ∀ k : ℕ, NullMeasurableSet {y | (k : ℝ) * A ≤ g y} (volume.restrict C) :=
    fun k => hg.aemeasurable.nullMeasurable measurableSet_Ici
  have hlin : ∫⁻ y in C, ENNReal.ofReal (Real.exp (Real.log (3 / 2) / A * g y)) ≤
      6 * volume C := by
    calc ∫⁻ y in C, ENNReal.ofReal (Real.exp (Real.log (3 / 2) / A * g y))
        ≤ ∫⁻ y in C, ∑' k : ℕ, ENNReal.ofReal ((3 / 2) ^ (k + 1)) *
            {y | (k : ℝ) * A ≤ g y}.indicator 1 y := lintegral_mono hpt
      _ = ∑' k : ℕ, ENNReal.ofReal ((3 / 2) ^ (k + 1)) *
            volume.restrict C {y | (k : ℝ) * A ≤ g y} := by
          rw [lintegral_tsum fun k =>
            (measurable_one.aemeasurable.indicator₀ (hmeas k)).const_mul _]
          congr 1
          funext k
          rw [lintegral_const_mul'' _ (measurable_one.aemeasurable.indicator₀ (hmeas k)),
            lintegral_indicator_one₀ (hmeas k)]
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((3 / 2) ^ (k + 1)) * ((2⁻¹ : ℝ≥0∞) ^ k * volume C) := by
          refine tsum_le_tsum fun k => mul_le_mul_right ?_ _
          rw [Measure.restrict_apply' hC]
          refine (measure_mono ?_).trans (hdec k)
          exact fun x hx => ⟨hx.2, hx.1⟩
      _ = 6 * volume C := by
          simp_rw [← mul_assoc]
          rw [ENNReal.tsum_mul_right, Z2_tsum_eq]
  have hF0 : ∀ y, 0 ≤ Real.exp (Real.log (3 / 2) / A * g y) := fun y => (Real.exp_pos _).le
  have hFm : AEStronglyMeasurable (fun y => Real.exp (Real.log (3 / 2) / A * g y))
      (volume.restrict C) :=
    Real.continuous_exp.comp_aestronglyMeasurable (hg.const_mul _)
  have hint : IntegrableOn (fun y => Real.exp (Real.log (3 / 2) / A * g y)) C :=
    ⟨hFm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)).2
      (hlin.trans_lt (ENNReal.mul_lt_top (by simp) hCt.lt_top))⟩
  refine ⟨hint, ?_⟩
  rw [setAverage_eq, smul_eq_mul, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFm]
  have hv : 0 < volume.real C := ENNReal.toReal_pos hC0 hCt
  have h6 : (∫⁻ y in C, ENNReal.ofReal (Real.exp (Real.log (3 / 2) / A * g y))).toReal ≤
      6 * volume.real C := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hCt) hlin
    rw [ENNReal.toReal_mul] at this
    simpa [measureReal_def] using this
  calc (volume.real C)⁻¹ *
        (∫⁻ y in C, ENNReal.ofReal (Real.exp (Real.log (3 / 2) / A * g y))).toReal
      ≤ (volume.real C)⁻¹ * (6 * volume.real C) :=
        mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hv.le)
    _ = 6 := by field_simp

/-- The oscillation hypothesis on open boxes, transferred to half-open cubes. -/
theorem Z2_osc_cube {n : ℕ} {Ω : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hosc : ∀ (z' : Fin n → ℝ) (s' : ℝ), 0 < s' →
      (openBox (fun i => z' i - s') (fun i => z' i + s') : Set (Fin n → ℝ)) ⊆ Ω →
      ⨍ y in (openBox (fun i => z' i - s') (fun i => z' i + s') : Set (Fin n → ℝ)),
        |f y - ⨍ w in (openBox (fun i => z' i - s') (fun i => z' i + s') :
          Set (Fin n → ℝ)), f w| ≤ 1)
    (a : Fin n → ℝ) (h : ℝ) (hh : 0 < h) (hΩ : Z2_ocube a h ⊆ Ω) :
    ⨍ y in Z2_cube a h, |f y - ⨍ w in Z2_cube a h, f w| ≤ 1 := by
  have e : (openBox (fun i => a i + h / 2 - h / 2) (fun i => a i + h / 2 + h / 2) :
      Set (Fin n → ℝ)) = Z2_ocube a h := by
    have e1 : ∀ i, a i + h / 2 - h / 2 = a i := fun i => by ring
    have e2 : ∀ i, a i + h / 2 + h / 2 = a i + h := fun i => by ring
    simp only [e1, e2]
    rfl
  have key := hosc (fun i => a i + h / 2) (h / 2) (by positivity)
  beta_reduce at key
  rw [e] at key
  rw [← Measure.restrict_congr_set (Z2_ocube_ae a h)]
  exact key hΩ

end Z2Helpers

/-- John–Nirenberg on coordinate cubes (generic analysis; EllipticRegularityLean
`PDE.exists_johnNirenberg_constant`): there are `c₁, c₂ > 0` depending on `n` such that if `f` is
integrable on the cube `z + (-s, s)ⁿ` and its mean oscillation on every subcube `z' + (-s', s')ⁿ`
is at most one, then `exp (c₁ |f - f_cube|)` is integrable on the cube with average at most `c₂`. -/
theorem exists_johnNirenberg_cube (n : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (z : Fin n → ℝ) (s : ℝ), 0 < s →
      ∀ f : (Fin n → ℝ) → ℝ,
        IntegrableOn f (openBox (fun i => z i - s) (fun i => z i + s) : Set (Fin n → ℝ)) →
        (∀ (z' : Fin n → ℝ) (s' : ℝ), 0 < s' →
          (openBox (fun i => z' i - s') (fun i => z' i + s') : Set (Fin n → ℝ)) ⊆
            openBox (fun i => z i - s) (fun i => z i + s) →
          ⨍ y in (openBox (fun i => z' i - s') (fun i => z' i + s') : Set (Fin n → ℝ)),
            |f y - ⨍ w in (openBox (fun i => z' i - s') (fun i => z' i + s') :
              Set (Fin n → ℝ)), f w| ≤ 1) →
        IntegrableOn (fun y => Real.exp (c₁ * |f y - ⨍ w in (openBox (fun i => z i - s)
            (fun i => z i + s) : Set (Fin n → ℝ)), f w|))
          (openBox (fun i => z i - s) (fun i => z i + s) : Set (Fin n → ℝ)) ∧
        ⨍ y in (openBox (fun i => z i - s) (fun i => z i + s) : Set (Fin n → ℝ)),
          Real.exp (c₁ * |f y - ⨍ w in (openBox (fun i => z i - s) (fun i => z i + s) :
            Set (Fin n → ℝ)), f w|) ≤ c₂ := by
  refine ⟨Real.log (3 / 2) / 2 ^ (n + 2), 6,
    div_pos (Real.log_pos (by norm_num)) (by positivity), by norm_num, ?_⟩
  intro z s hs f hf hosc
  rw [Z2_openBox_eq z s] at hf hosc ⊢
  have hΩ0 : ∀ a' h', 0 < h' → Z2_ocube a' h' ⊆ Z2_ocube (fun i => z i - s) (2 * s) →
      IntegrableOn f (Z2_cube a' h') :=
    fun a' h' _ hsub => (hf.mono_set hsub).congr_set_ae (Z2_ocube_ae a' h').symm
  have hosc' := Z2_osc_cube hosc
  have hdec := fun k => Z2_core hΩ0 hosc' k (fun i => z i - s) (2 * s) (by positivity)
    subset_rfl
  have hfC := hΩ0 _ _ (by positivity : (0 : ℝ) < 2 * s) subset_rfl
  rw [Measure.restrict_congr_set (Z2_ocube_ae (fun i => z i - s) (2 * s))]
  have := Z2_exp_bound (Z2_measurableSet_cube _ _) (Z2_volume_cube_ne_zero _ (by positivity))
    (Z2_volume_cube_ne_top _ _)
    (Integrable.aestronglyMeasurable
      (Z2_integrableOn_abs_sub hfC (Z2_volume_cube_ne_top _ _)
        (⨍ w in Z2_cube (fun i => z i - s) (2 * s), f w)))
    (fun y => abs_nonneg _) (by positivity : (0 : ℝ) < 2 ^ (n + 2)) hdec
  exact ⟨this.1.congr_set_ae (Z2_ocube_ae _ _), this.2⟩

end PLaplace.Positive

end
