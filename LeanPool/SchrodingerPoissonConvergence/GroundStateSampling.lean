/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.SlowSpatialBudget

/-! # Radial estimates on a dilated cubic lattice -/

@[expose] public section

namespace C19SchrodingerPoisson

open Finset Filter Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- Sum of the absolute integer coordinates of a lattice site. -/
def latticeTaxicab (i : CubicSite) : ℝ := ∑ j : Fin 3, ((i j).natAbs : ℝ)

/-- Continuum position of an integer site at the given mesh spacing. -/
def samplePoint (mesh : ℝ) (i : CubicSite) : Fin 3 → ℝ := fun j => mesh * (i j : ℝ)

theorem latticeTaxicab_nonneg (i : CubicSite) : 0 ≤ latticeTaxicab i :=
  sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem coord_le_latticeTaxicab (i : CubicSite) (j : Fin 3) :
    ((i j).natAbs : ℝ) ≤ latticeTaxicab i := by
  unfold latticeTaxicab
  exact single_le_sum (f := fun k : Fin 3 => ((i k).natAbs : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (mem_univ j)

theorem samplePoint_taxicab (mesh : ℝ) (hm : 0 ≤ mesh) (i : CubicSite) :
    (∑ j, |samplePoint mesh i j|) = mesh * latticeTaxicab i := by
  unfold samplePoint latticeTaxicab
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [abs_mul, abs_of_nonneg hm]
  congr 1
  calc
    |(i j : ℝ)| = ((|i j|:ℤ) : ℝ) := Int.cast_abs.symm
    _ = ((i j).natAbs : ℝ) := by rw [Int.abs_eq_natAbs]; exact Int.cast_natCast _

theorem latticeTaxicab_tendsto : Tendsto latticeTaxicab cofinite atTop := by
  refine tendsto_atTop.2 (fun R => ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge R
  classical
  let box : Finset CubicSite := Fintype.piFinset (fun _ : Fin 3 => Icc (-(N : ℤ)) (N : ℤ))
  have hb : ∀ᶠ i : CubicSite in cofinite, i ∉ box := by
    apply eventually_cofinite.2
    refine box.finite_toSet.subset (fun i hi => Finset.mem_coe.mpr ?_)
    exact not_not.mp hi
  filter_upwards [hb] with i hi
  by_contra! h
  apply hi
  apply Fintype.mem_piFinset.2
  intro j
  apply mem_Icc.2
  have hj : ((i j).natAbs : ℝ) ≤ N := ((coord_le_latticeTaxicab i j).trans h.le).trans hN
  have hj' : (↑(i j).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hj
  rw [← Int.abs_eq_natAbs] at hj'
  exact abs_le.mp hj'

/-- Polynomial spatial decay is enough to obtain the quiet far field on
    the infinite lattice. The mesh stays fixed while sites go to infinity. -/
theorem tendsto_of_radial_sample_decay (mesh C : ℝ) (hm : 0 < mesh) (hC : 0 ≤ C)
    (q : ℕ) (hq : 1 ≤ q) (f : Profile CubicSite)
    (hf : ∀ i, ‖f i‖ ≤ C / (1 + mesh * latticeTaxicab i) ^ q) :
    Tendsto f cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.2 (fun a ha => ?_)
  have htail : ∀ᶠ i : CubicSite in cofinite, (C / a + 1) / mesh ≤ latticeTaxicab i :=
    tendsto_atTop.1 latticeTaxicab_tendsto _
  filter_upwards [htail] with i hi
  have hb : 1 ≤ 1 + mesh * latticeTaxicab i := by
    linarith only [mul_nonneg hm.le (latticeTaxicab_nonneg i)]
  have hp : 1 + mesh * latticeTaxicab i ≤ (1 + mesh * latticeTaxicab i) ^ q := by
    simpa only [pow_one] using pow_le_pow_right₀ hb hq
  have hd : C / a + 1 ≤ mesh * latticeTaxicab i := by
    rw [mul_comm]
    exact (div_le_iff₀ hm).mp hi
  have h2 : C < a * (1 + mesh * latticeTaxicab i) := by
    have h := mul_le_mul_of_nonneg_right hd ha.le
    rw [add_mul, div_mul_cancel₀ _ ha.ne'] at h
    nlinarith only [h, ha]
  rw [dist_zero_right]
  exact (hf i).trans_lt (((div_le_div_of_nonneg_left hC (zero_lt_one.trans_le hb) hp)).trans_lt
    ((div_lt_iff₀ (zero_lt_one.trans_le hb)).mpr h2))

/-- Cubic radial decay dominates the square root of the finite-volume
    error envelope appearing in both stationary stencil defects. -/
theorem radial_cube_le_slow_envelope (mesh : ℝ) (hm : 0 ≤ mesh) (hm₁ : mesh ≤ 1)
    (i : CubicSite) :
    1 / (1 + mesh * latticeTaxicab i) ^ 3 ≤ 8 * Real.sqrt (slowSquaredEnvelope mesh i) := by
  have hR := mul_nonneg hm (latticeTaxicab_nonneg i)
  have hb : 0 < 1 + mesh * latticeTaxicab i := by linarith only [hR]
  have h := slow_squared_envelope_radial mesh _ hm hm₁ hR i
    (fun j => mul_le_mul_of_nonneg_left (coord_le_latticeTaxicab i j) hm)
  have hs : (1 / (1 + mesh * latticeTaxicab i) ^ 3) ^ 2 ≤
      (8 * Real.sqrt (slowSquaredEnvelope mesh i)) ^ 2 := by
    rw [div_pow, ← pow_mul, one_pow, mul_pow, Real.sq_sqrt (slow_squared_envelope_nonneg mesh hm i)]
    norm_num
    simpa only [one_div] using h
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hs

/-- A sample bounded by `C (1+t² |i|₁)⁻ᑫ` has a native `ℓᵖ` budget
    of `24 C/tᵏ` when `p q = p k = 6`. In particular this handles the
    Coulomb profile in `ℓ⁶`, and its first differences in `ℓ³`. -/
theorem spatial_bound_of_radial_sample (t C : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (hC : 0 ≤ C)
    (p q k : ℕ) (hp : 2 ≤ p) (hqp : q * p = 6) (hkp : k * p = 6) (f : Profile CubicSite)
    (hf : ∀ i, ‖f i‖ ≤ C / (1 + t ^ 2 * latticeTaxicab i) ^ q) :
    SpatialBound p f (24 * C / t ^ k) := by
  have ht₂ : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.le ht₁ 2
  have hw (i : CubicSite) : 1 / (1 + t ^ 2 * latticeTaxicab i) ^ 6 ≤ 64 * slowSquaredEnvelope (t ^
    2) i :=
    slow_squared_envelope_radial (t ^ 2) _ (sq_nonneg t) ht₂
      (mul_nonneg (sq_nonneg t) (latticeTaxicab_nonneg i)) i
      (fun j => mul_le_mul_of_nonneg_left (coord_le_latticeTaxicab i j) (sq_nonneg t))
  have hpw (i : CubicSite) : ‖f i‖ ^ p ≤ 64 * C ^ p * slowSquaredEnvelope (t ^ 2) i := by
    calc
      _ ≤ (C / (1 + t ^ 2 * latticeTaxicab i) ^ q) ^ p := pow_le_pow_left₀ (norm_nonneg _) (hf i) p
      _ = C ^ p * (1 / (1 + t ^ 2 * latticeTaxicab i) ^ 6) := by rw [div_pow, ← pow_mul, hqp]; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (hw i) (pow_nonneg hC p)]
  refine ⟨by positivity, fun s => ?_⟩
  calc
    _ ≤ ∑ i ∈ s, 64 * C ^ p * slowSquaredEnvelope (t ^ 2) i := sum_le_sum (fun i _ => hpw i)
    _ = 64 * C ^ p * (∑ i ∈ s, slowSquaredEnvelope (t ^ 2) i) := by rw [mul_sum]
    _ ≤ 64 * C ^ p * (2 / t ^ 2) ^ 3 := mul_le_mul_of_nonneg_left
      (slow_squared_envelope_sum (t ^ 2) (sq_pos_of_pos ht) s) (by positivity)
    _ = 512 * C ^ p / t ^ 6 := by field_simp [ht.ne']; ring
    _ ≤ (24 * C / t ^ k) ^ p := by
      rw [div_pow, mul_pow, ← pow_mul, hkp]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : (512 : ℝ) ≤ 24 ^ p := (by norm_num : (512 : ℝ) ≤ 24 ^ 2).trans
        (pow_le_pow_right₀ (by norm_num) hp)
      exact mul_le_mul_of_nonneg_right h (pow_nonneg hC p)

/-- The matter amplitudes of a fixed dilated profile have both spatial
    norms required by the live stability theorem. The product `b*t`
    fixes the profile's spatial scale relative to the native mesh. -/
theorem standing_matter_sample_budgets (t b K : ℝ) (ht : 0 < t) (hb : 0 < b)
    (hm : b * t ≤ 1) (hK : 0 ≤ K) (p : Profile CubicSite)
    (hp : ∀ i, ‖p i‖ ≤ (K * (b * t) ^ 4) / (1 + (b * t) ^ 2 * latticeTaxicab i) ^ 3) :
    SpatialBound 3 p (24 * K * b ^ 2 * t ^ 2) ∧ SpatialBound 2 p (24 * K * b * t) := by
  have hbt := mul_pos hb ht
  constructor
  · have hp' (i : CubicSite) : ‖p i‖ ≤ K * (b * t) ^ 4 / (1 + (b * t) ^ 2 * latticeTaxicab i) ^ 2
    := by
      have hbase : 1 ≤ 1 + (b * t) ^ 2 * latticeTaxicab i := by
        linarith only [mul_nonneg (sq_nonneg (b * t)) (latticeTaxicab_nonneg i)]
      exact (hp i).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hbase (by decide)))
    have h := spatial_bound_of_radial_sample (b * t) (K * (b * t) ^ 4) hbt hm (by positivity)
      3 2 2 (by decide) (by decide) (by decide) p hp'
    convert h using 1
    field_simp [hb.ne', ht.ne']
  · have h := spatial_bound_of_radial_sample (b * t) (K * (b * t) ^ 4) hbt hm (by positivity)
      2 3 3 (by decide) (by decide) (by decide) p hp
    convert h using 1
    field_simp [hb.ne', ht.ne']

/-- The unscreened regulator profile requires only Coulomb decay to meet
    the sixth-power spatial norm. -/
theorem standing_regulator_sample_budget (t b K : ℝ) (ht : 0 < t) (hb : 0 < b)
    (hm : b * t ≤ 1) (hK : 0 ≤ K) (p : Profile CubicSite)
    (hp : ∀ i, ‖p i‖ ≤ (K * (b * t) ^ 4) / (1 + (b * t) ^ 2 * latticeTaxicab i)) :
    SpatialBound 6 p (24 * K * b ^ 3 * t ^ 3) := by
  have h := spatial_bound_of_radial_sample (b * t) (K * (b * t) ^ 4) (mul_pos hb ht) hm (by
    positivity)
    6 1 1 (by decide) (by decide) (by decide) p (by simpa only [pow_one] using hp)
  convert h using 1
  field_simp [hb.ne', ht.ne']

/-- One strictly positive dilation scale, chosen once from the radial
    envelope constant, makes the stationary sample amplitudes fit the
    norm and pointwise thresholds of the live convergence theorem. -/
theorem exists_fixed_dilation_for_sample_norms (K : ℝ) (hK : 0 ≤ K) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ p c : Profile CubicSite,
      (∀ i, ‖p i‖ ≤ K * (b * t) ^ 4 / (1 + (b * t) ^ 2 * latticeTaxicab i) ^ 3) →
      (∀ i, ‖c i - 19‖ ≤ K * (b * t) ^ 4 / (1 + (b * t) ^ 2 * latticeTaxicab i)) →
      SpatialBound 3 p (t ^ 2 / 4864) ∧ SpatialBound 2 p 1 ∧
        SpatialBound 6 (fun i => c i - 19) 1 ∧ ∀ i, ‖p i‖ ≤ t ^ 4 ∧ ‖c i - 19‖ ≤ t ^ 4 / 1216 := by
  let b := 1 / (1 + 116736 * K)
  have hden : 0 < 1 + 116736 * K := by positivity
  have hb : 0 < b := one_div_pos.mpr hden
  have hb₁ : b ≤ 1 := (div_le_iff₀ hden).mpr (by linarith only [hK])
  have hcB : K * b ≤ 1 / 116736 := by
    dsimp only [b]
    rw [mul_one_div]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hbP (k : ℕ) (hk : 1 ≤ k) : b ^ k ≤ b := by
    simpa only [pow_one] using pow_le_pow_of_le_one hb.le hb₁ hk
  refine ⟨b, hb, hb₁, fun t ht ht₁ p c hp hc => ?_⟩
  have hbt : b * t ≤ 1 := (mul_le_of_le_one_right hb.le ht₁).trans hb₁
  have hpn := standing_matter_sample_budgets t b K ht hb hbt hK p hp
  have hcn := standing_regulator_sample_budget t b K ht hb hbt hK (fun i => c i - 19) hc
  have hkb (k : ℕ) (hk : 1 ≤ k) : K * b ^ k ≤ 1 / 116736 :=
    (mul_le_mul_of_nonneg_left (hbP k hk) hK).trans hcB
  have cap₃ : 24 * K * b ^ 2 * t ^ 2 ≤ t ^ 2 / 4864 := by
    have hh := mul_le_mul_of_nonneg_right (hkb 2 (by decide)) (sq_nonneg t)
    linarith only [hh]
  have cap₂ : 24 * K * b * t ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hcB ht.le
    linarith only [ht₁, hh]
  have cap₆ : 24 * K * b ^ 3 * t ^ 3 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (hkb 3 (by decide)) (pow_nonneg ht.le 3)
    have ht₃ := pow_le_one₀ (n := 3) ht.le ht₁
    linarith only [ht₃, hh]
  have hpoint : K * (b * t) ^ 4 ≤ t ^ 4 / 1216 := by
    rw [mul_pow, ← mul_assoc]
    have hcap : K * b ^ 4 ≤ 1 / 1216 := (hkb 4 (by decide)).trans (by norm_num)
    calc
      _ ≤ (1 / 1216 : ℝ) * t ^ 4 := mul_le_mul_of_nonneg_right hcap (pow_nonneg ht.le 4)
      _ = _ := by ring
  have hpoint' : K * (b * t) ^ 4 ≤ t ^ 4 := hpoint.trans (div_le_self (by positivity) (by norm_num))
  refine ⟨hpn.1.mono cap₃, hpn.2.mono cap₂, hcn.mono cap₆, fun i => ?_⟩
  have hsp : 1 ≤ 1 + (b * t) ^ 2 * latticeTaxicab i := by
    linarith only [mul_nonneg (sq_nonneg (b * t)) (latticeTaxicab_nonneg i)]
  have hsp₃ : 1 ≤ (1 + (b * t) ^ 2 * latticeTaxicab i) ^ 3 := one_le_pow₀ hsp
  exact ⟨(hp i).trans ((div_le_self (by positivity) hsp₃).trans hpoint'),
    (hc i).trans ((div_le_self (by positivity) hsp).trans hpoint)⟩

end
end C19SchrodingerPoisson
