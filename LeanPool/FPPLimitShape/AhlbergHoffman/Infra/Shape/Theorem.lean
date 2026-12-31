/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Lattice
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm

/-!
# The shape theorem under A1

Let `μ` be the norm of `Shape/Norm`, with `T(0, n z) / n → μ(z)` almost surely for each `z ∈ ℤ²`,
and fix a rate `κ` at which row-goodness fails with probability at most `2⁻¹²` and
column-goodness has positive probability (`exists_rate`). Almost surely:

1. the radial limits hold for every `z ∈ ℤ²`;
2. along every ray `n ↦ n z`, the column-good vertices have positive density (Birkhoff), so for
   large `t` there is a column-good `n z` with `(1 - δ) t ≤ n ≤ t`;
3. the local cost at `x` is `o(|x|)` (Borel–Cantelli, `Shape/Lattice`).

For a column-good `g` and any `x`, the path up the column of `x` to the first row-good vertex
`w`, along the row of `w` and along the column of `g` gives
`T(g, x) ≤ κ |x - g|₁ + localCost(θ_x ω)` (`passageTime_le_of_colGood_of_localCost`).
Given a large `x`, round `M x / |x|` to a lattice point `z₀` and take a column-good `g = n z₀`
with `n ≈ |x| / M`; then `|T(0, x) - μ(x)| ≤ T(g, x) + |T(0, g) - μ(g)| + A |x - g|` is small
compared with `|x|` (`tendsto_of_good`). This proves `IsShapeNorm P μ` (`exists_isShapeNorm`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Shape

/-! ### Deterministic estimates -/

/-- **From a column-good vertex to any vertex.** -/
theorem passageTime_le_of_colGood_of_localCost {κ : ℝ≥0} (hκ : 0 < κ) {ω : Config}
    {y x : ℤ × ℤ} (hy : shift y ω ∈ ColGood κ) (hx : localCost κ (shift x ω) < ∞) :
    (passageTime ω y x : ℝ) ≤
      κ * (|(x.1 : ℝ) - y.1| + |(x.2 : ℝ) - y.2|) + (localCost κ (shift x ω)).toReal := by
  obtain ⟨h, hgood, hcost⟩ := exists_rowGood_of_localCost_lt_top hκ hx
  rw [shift_shift] at hgood
  rw [vSum_shift, add_zero] at hcost
  set w : ℤ × ℤ := x + (0, (h : ℤ)) with hw
  set c : ℤ × ℤ := (y.1, w.2) with hc
  have h1 : (passageTime ω y c : ℝ) ≤ κ * |((w.2 - y.2 : ℤ) : ℝ)| := by
    have := passageTime_le_of_colGood hy (w.2 - y.2)
    have hcy : y + (0, w.2 - y.2) = c := by ext <;> simp [hc]
    rwa [hcy] at this
  have h2 : (passageTime ω c w : ℝ) ≤ κ * |((y.1 - x.1 : ℤ) : ℝ)| := by
    have := passageTime_le_of_rowGood hgood (y.1 - x.1)
    have hcw : w + (y.1 - x.1, 0) = c := by ext <;> simp [hc, hw]
    rw [hcw] at this
    rwa [passageTime_symm]
  have h3 : (passageTime ω w x : ℝ) ≤ vSum ω x h := by
    rw [passageTime_symm]
    exact_mod_cast passageTime_le_vSum ω x h
  have hcost' : (vSum ω x h : ℝ) + κ * h ≤ (localCost κ (shift x ω)).toReal := by
    have := ENNReal.toReal_mono hx.ne hcost
    rwa [ENNReal.toReal_add ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top h)), ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.toReal_natCast] at this
  have htri : (passageTime ω y x : ℝ) ≤
      passageTime ω y c + passageTime ω c w + passageTime ω w x := by
    have a : (passageTime ω y x : ℝ) ≤ passageTime ω y c + passageTime ω c x := by
      exact_mod_cast passageTime_triangle ω y c x
    have b : (passageTime ω c x : ℝ) ≤ passageTime ω c w + passageTime ω w x := by
      exact_mod_cast passageTime_triangle ω c w x
    linarith
  have hw2 : |((w.2 - y.2 : ℤ) : ℝ)| ≤ |(x.2 : ℝ) - y.2| + h := by
    have : ((w.2 - y.2 : ℤ) : ℝ) = ((x.2 : ℝ) - y.2) + h := by
      simp only [hw, Prod.snd_add]
      push_cast
      ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (h : ℝ) from Nat.cast_nonneg h)]
  have hy1 : |((y.1 - x.1 : ℤ) : ℝ)| = |(x.1 : ℝ) - y.1| := by
    push_cast
    exact abs_sub_comm _ _
  have hκ0 : (0 : ℝ) ≤ κ := κ.coe_nonneg
  have := mul_le_mul_of_nonneg_left hw2 hκ0
  rw [hy1] at h2
  nlinarith

/-- **Comparison with a nearby vertex.** -/
theorem abs_passageTime_sub_le (μ : Seminorm ℝ Plane) {A : ℝ} (hA : ∀ v, μ v ≤ A * ‖v‖)
    (ω : Config) (g x : ℤ × ℤ) :
    |(passageTime ω 0 x : ℝ) - μ (toPlane x)| ≤
      passageTime ω g x + |(passageTime ω 0 g : ℝ) - μ (toPlane g)| +
        A * ‖toPlane x - toPlane g‖ := by
  have t1 : (passageTime ω 0 x : ℝ) ≤ passageTime ω 0 g + passageTime ω g x := by
    exact_mod_cast passageTime_triangle ω 0 g x
  have t2 : (passageTime ω 0 g : ℝ) ≤ passageTime ω 0 x + passageTime ω g x := by
    have := passageTime_triangle ω 0 x g
    rw [passageTime_symm ω x g] at this
    exact_mod_cast this
  have m1 := abs_sub_map_le_sub μ (toPlane x) (toPlane g)
  have m2 := hA (toPlane x - toPlane g)
  rw [abs_le] at m1
  have c1 := le_abs_self ((passageTime ω 0 g : ℝ) - μ (toPlane g))
  have c2 := neg_abs_le ((passageTime ω 0 g : ℝ) - μ (toPlane g))
  rw [abs_le]
  constructor <;> linarith [m1.1, m1.2]

theorem toPlane_sub_apply_zero (x g : ℤ × ℤ) : (toPlane x - toPlane g) 0 = (x.1 : ℝ) - g.1 := by
  simp [toPlane_apply_zero]

theorem toPlane_sub_apply_one (x g : ℤ × ℤ) : (toPlane x - toPlane g) 1 = (x.2 : ℝ) - g.2 := by
  simp [toPlane_apply_one]

theorem natAbs_round_le {M : ℕ} {R : ℝ} (hR : 0 < R) {a : ℤ} (ha : |(a : ℝ)| ≤ R) :
    (round ((M : ℝ) * (a : ℝ) / R)).natAbs ≤ M + 1 := by
  set r : ℝ := (M : ℝ) * (a : ℝ) / R
  have h1 := abs_sub_round r
  have h2 : |r| ≤ M := by
    simp only [r]
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg M), abs_of_pos hR, div_le_iff₀ hR]
    exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg M)
  have h3 := abs_sub_abs_le_abs_sub ((round r : ℤ) : ℝ) r
  rw [abs_sub_comm] at h1
  have h4 : ((round r).natAbs : ℝ) ≤ M + 1 := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith
  exact_mod_cast h4

/-- **Rounding a direction to the lattice.** -/
theorem exists_round (M : ℕ) {x : ℤ × ℤ} (hR : 0 < ‖toPlane x‖) :
    ∃ z₀ : ℤ × ℤ, supNorm z₀ ≤ M + 1 ∧
      ‖toPlane z₀ - ((M : ℝ) / ‖toPlane x‖) • toPlane x‖ ≤ 1 := by
  set R := ‖toPlane x‖ with hRdef
  set r₁ : ℝ := (M : ℝ) * (x.1 : ℝ) / R
  set r₂ : ℝ := (M : ℝ) * (x.2 : ℝ) / R
  refine ⟨(round r₁, round r₂), ?_, ?_⟩
  · simp only [supNorm, max_le_iff]
    exact ⟨natAbs_round_le hR (abs_fst_le_norm_toPlane x),
      natAbs_round_le hR (abs_snd_le_norm_toPlane x)⟩
  · have h1 := abs_sub_round r₁
    have h2 := abs_sub_round r₂
    set v := toPlane (round r₁, round r₂) - ((M : ℝ) / R) • toPlane x
    have hv0 : v 0 = (round r₁ : ℝ) - r₁ := by
      simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toPlane_apply_zero, r₁]
      ring
    have hv1 : v 1 = (round r₂ : ℝ) - r₂ := by
      simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toPlane_apply_one, r₂]
      ring
    have hsq : ‖v‖ ^ 2 ≤ 1 := by
      rw [Convex.norm_sq_eq, hv0, hv1]
      rw [abs_sub_comm] at h1 h2
      have e1 : ((round r₁ : ℝ) - r₁) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((round r₁ : ℝ) - r₁)]
      have e2 : ((round r₂ : ℝ) - r₂) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((round r₂ : ℝ) - r₂)]
      linarith
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq

/-- **The distance to a multiple of the rounded direction.** -/
theorem norm_sub_nsmul_le {x z₀ : ℤ × ℤ} {M : ℕ} (hM : 1 ≤ M) (hR : 0 < ‖toPlane x‖)
    (hz : ‖toPlane z₀ - ((M : ℝ) / ‖toPlane x‖) • toPlane x‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ}
    (hn1 : (1 - δ) * (‖toPlane x‖ / M) ≤ n) (hn2 : (n : ℝ) ≤ ‖toPlane x‖ / M) :
    ‖toPlane x - toPlane (n • z₀)‖ ≤ ‖toPlane x‖ / M + 2 * δ * ‖toPlane x‖ := by
  set R := ‖toPlane x‖ with hRdef
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  set t := R / M with ht
  have htpos : 0 < t := div_pos hR hMpos
  have hz₀ : ‖toPlane z₀‖ ≤ M + 1 := by
    have h1 : ‖((M : ℝ) / R) • toPlane x‖ = M := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hMpos.le hR.le), div_mul_cancel₀ _ hR.ne']
    have := norm_le_insert' (toPlane z₀) (((M : ℝ) / R) • toPlane x)
    linarith
  have hsplit : toPlane x - toPlane (n • z₀) =
      t • (((M : ℝ) / R) • toPlane x - toPlane z₀) + (t - n) • toPlane z₀ := by
    rw [toPlane_nsmul, smul_sub, smul_smul, sub_smul]
    have : t * ((M : ℝ) / R) = 1 := by rw [ht]; field_simp
    rw [this, one_smul]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg htpos.le, norm_sub_rev,
    Real.norm_of_nonneg (by linarith)]
  have h1 : t * ‖toPlane z₀ - ((M : ℝ) / R) • toPlane x‖ ≤ t := by
    nlinarith [norm_nonneg (toPlane z₀ - ((M : ℝ) / R) • toPlane x)]
  have h2 : (t - n) * ‖toPlane z₀‖ ≤ δ * t * (M + 1) := by
    have : t - n ≤ δ * t := by linarith
    exact mul_le_mul this hz₀ (norm_nonneg _) (by positivity)
  have h3 : δ * t * (M + 1) ≤ 2 * δ * R := by
    rw [ht, mul_assoc δ, div_mul_eq_mul_div, mul_div_assoc]
    have : ((M : ℝ) + 1) / M ≤ 2 := by
      rw [div_le_iff₀ hMpos]
      linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hδ hR.le)
    linarith
  linarith

theorem tendsto_norm_toPlane_cofinite : Tendsto (fun x : ℤ × ℤ ↦ ‖toPlane x‖) cofinite atTop := by
  rw [tendsto_atTop]
  intro R
  rw [eventually_cofinite]
  refine (box ⌈R⌉₊).finite_toSet.subset fun x hx ↦ mem_box ?_
  simp only [Set.mem_ofPred_eq, not_le] at hx
  have h := (supNorm_le_norm_toPlane x).trans (hx.le.trans (Nat.le_ceil R))
  exact_mod_cast h

/-- **The deterministic shape theorem.** If a configuration satisfies the radial limits, has dense
column-good times along every ray, and has local costs `o(|x|)`, then
`|T(0, x) - μ(x)| / |x| → 0`. -/
theorem tendsto_of_good (μ : Seminorm ℝ Plane) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ v, μ v ≤ A * ‖v‖)
    {κ : ℝ≥0} (hκ : 0 < κ) (ω : Config)
    (hrad : ∀ z : ℤ × ℤ, Tendsto (fun n : ℕ ↦ (passageTime ω 0 (n • z) : ℝ) / n) atTop
      (𝓝 (μ (toPlane z))))
    (hdens : ∀ z : ℤ × ℤ, z ≠ 0 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ᶠ t : ℝ in atTop,
      ∃ k : ℕ, shift (k • z) ω ∈ ColGood κ ∧ (1 - δ) * t ≤ k ∧ (k : ℝ) ≤ t)
    (hloc : ∀ m : ℕ, ∀ᶠ x in cofinite,
      ((m : ℝ≥0∞) + 1) * localCost κ (shift x ω) ≤ supNorm x) :
    Tendsto (fun z : ℤ × ℤ ↦ |(passageTime ω 0 z : ℝ) - μ (toPlane z)| / ‖toPlane z‖) cofinite
      (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun z ↦ lt_of_lt_of_le ha (by positivity),
    fun ε hε ↦ ?_⟩
  -- parameters
  set K : ℝ := 2 * κ + A with hK
  have hK0 : 0 ≤ K := by positivity
  set δ : ℝ := min (1 / 2) (ε / (16 * (K + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδK : 2 * K * δ ≤ ε / 8 := by
    have h1 : δ ≤ ε / (16 * (K + 1)) := min_le_right _ _
    have h2 : 2 * K * δ ≤ 2 * K * (ε / (16 * (K + 1))) := by gcongr
    have h3 : 2 * K * (ε / (16 * (K + 1))) ≤ ε / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hε]
    linarith only [h2, h3]
  set M : ℕ := ⌈8 * (K + 1) / ε⌉₊ + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hKM : K / M ≤ ε / 8 := by
    have h1 : 8 * (K + 1) / ε ≤ M := by
      rw [hM]
      push_cast
      linarith [Nat.le_ceil (8 * (K + 1) / ε)]
    rw [div_le_iff₀ hε] at h1
    rw [div_le_div_iff₀ hMpos (by norm_num)]
    nlinarith only [h1]
  set m : ℕ := ⌈8 / ε⌉₊ with hm
  have hm8 : 1 / ((m : ℝ) + 1) ≤ ε / 8 := by
    have h1 : 8 / ε ≤ m := Nat.le_ceil _
    rw [div_le_iff₀ hε] at h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [h1, hε]
  set η : ℝ := ε / 8 with hη
  have hη0 : 0 < η := by positivity
  set B := box (M + 1) with hB
  -- dense good times, uniformly over the finite set of directions
  have hE1 : ∀ᶠ t : ℝ in atTop, ∀ z ∈ B, z ≠ 0 →
      ∃ k : ℕ, shift (k • z) ω ∈ ColGood κ ∧ (1 - δ) * t ≤ k ∧ (k : ℝ) ≤ t := by
    rw [eventually_all_finset]
    intro z _
    by_cases hz : z = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hz h
    · filter_upwards [hdens z hz δ hδ0 hδ1] with t ht _ using ht
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hE1
  -- radial limits, uniformly over the finite set of directions
  have hE2 : ∀ᶠ n : ℕ in atTop, ∀ z ∈ B,
      dist ((passageTime ω 0 (n • z) : ℝ) / n) (μ (toPlane z)) ≤ η := by
    rw [eventually_all_finset]
    intro z _
    exact (hrad z).eventually (Metric.closedBall_mem_nhds _ hη0)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hE2
  set R₀ : ℝ := M * (|T₁| + 2 * (N₂ + 1)) + 1 with hR₀
  filter_upwards [hloc m, tendsto_atTop.1 tendsto_norm_toPlane_cofinite R₀] with x hx3 hx4
  set R := ‖toPlane x‖ with hR
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hx4
  set L := localCost κ (shift x ω) with hL
  have hLfin : L < ∞ := by
    have : L ≤ ((m : ℝ≥0∞) + 1) * L := le_mul_of_one_le_left zero_le le_add_self
    exact lt_of_le_of_lt (this.trans hx3) (by simp)
  have hLR : L.toReal ≤ R / (m + 1) := by
    have h1 := ENNReal.toReal_mono (by simp) hx3
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast,
      ENNReal.toReal_one, ENNReal.toReal_natCast] at h1
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h1.trans (supNorm_le_norm_toPlane x)
  -- the rounded direction and a column-good multiple of it
  obtain ⟨z₀, hz₀B, hz₀⟩ := exists_round M hRpos
  have hz₀ne : z₀ ≠ 0 := by
    rintro rfl
    rw [toPlane_zero, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg hMpos.le hRpos.le), div_mul_cancel₀ _ hRpos.ne'] at hz₀
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    linarith
  set t := R / M with ht
  have htT : T₁ ≤ t := by
    rw [ht, le_div_iff₀ hMpos]
    have hpart : 0 ≤ (M : ℝ) * (2 * (N₂ + 1)) := by positivity
    have hb : M * |T₁| ≤ R := by nlinarith only [hx4, hR₀, hpart]
    exact (mul_le_mul_of_nonneg_right (le_abs_self T₁) hMpos.le).trans
      (by simpa only [mul_comm] using hb)
  obtain ⟨n, hngood, hn1, hn2⟩ := hT₁ t htT z₀ (mem_box hz₀B) hz₀ne
  have htN : (2 * (N₂ + 1) : ℝ) ≤ t := by
    rw [ht, le_div_iff₀ hMpos]
    have hpart : 0 ≤ (M : ℝ) * |T₁| := by positivity
    nlinarith only [hx4, hR₀, hpart]
  have hmid : t / 2 ≤ (1 - δ) * t := by
    have ht0 : 0 ≤ t := div_nonneg hRpos.le hMpos.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hδ1) ht0]
  have hnN' : (N₂ : ℝ) + 1 ≤ n := by linarith only [htN, hmid, hn1]
  have hnN : N₂ ≤ n := by
    have : (N₂ : ℝ) ≤ n := by linarith only [hnN']
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnN'
  set g := n • z₀ with hg
  -- the three error terms
  have hD : ‖toPlane x - toPlane g‖ ≤ R / M + 2 * δ * R :=
    norm_sub_nsmul_le (by omega) hRpos hz₀ hδ0.le hn1 hn2
  have hrad' : |(passageTime ω 0 g : ℝ) - μ (toPlane g)| ≤ R * η / M := by
    have h := hN₂ n hnN z₀ (mem_box hz₀B)
    rw [Real.dist_eq] at h
    have e : (passageTime ω 0 g : ℝ) - μ (toPlane g) =
        n * ((passageTime ω 0 (n • z₀) : ℝ) / n - μ (toPlane z₀)) := by
      rw [hg, toPlane_nsmul, map_smul_eq_mul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
      field_simp
    rw [e, abs_mul, abs_of_pos hnpos]
    calc (n : ℝ) * |(passageTime ω 0 (n • z₀) : ℝ) / n - μ (toPlane z₀)| ≤ t * η :=
          mul_le_mul hn2 h (abs_nonneg _) (by positivity)
      _ = R * η / M := by rw [ht]; ring
  have hcol : (passageTime ω g x : ℝ) ≤ 2 * κ * ‖toPlane x - toPlane g‖ + L.toReal := by
    have h := passageTime_le_of_colGood_of_localCost hκ (y := g) (x := x)
      (by rwa [hg]) hLfin
    have a1 : |(x.1 : ℝ) - g.1| ≤ ‖toPlane x - toPlane g‖ := by
      rw [← toPlane_sub_apply_zero]
      exact Convex.abs_apply_le_norm _ 0
    have a2 : |(x.2 : ℝ) - g.2| ≤ ‖toPlane x - toPlane g‖ := by
      rw [← toPlane_sub_apply_one]
      exact Convex.abs_apply_le_norm _ 1
    have hκ0 : (0 : ℝ) ≤ κ := κ.coe_nonneg
    have bound := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hκ0
    linarith only [h, bound]
  have hmain := abs_passageTime_sub_le μ hA ω g x
  -- conclusion
  have hfinal : |(passageTime ω 0 x : ℝ) - μ (toPlane x)| ≤ R * (ε / 2) := by
    have hDK : K * ‖toPlane x - toPlane g‖ ≤ K * (R / M + 2 * δ * R) :=
      mul_le_mul_of_nonneg_left hD hK0
    have eK : K * ‖toPlane x - toPlane g‖ =
        2 * κ * ‖toPlane x - toPlane g‖ + A * ‖toPlane x - toPlane g‖ := by
      rw [hK]
      ring
    have e1 : K * (R / M + 2 * δ * R) = R * (K / M) + R * (2 * K * δ) := by ring
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have e3 : R * η / M ≤ R * η := by
      rw [div_le_iff₀ hMpos]
      exact le_mul_of_one_le_right (by positivity) hM1
    have b1 : R * (K / M) ≤ R * (ε / 8) := mul_le_mul_of_nonneg_left hKM hRpos.le
    have b2 : R * (2 * K * δ) ≤ R * (ε / 8) := mul_le_mul_of_nonneg_left hδK hRpos.le
    have b3 : R / (m + 1) ≤ R * (ε / 8) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hm8 hRpos.le
    have b4 : R * η = R * (ε / 8) := by rw [hη]
    have e4 : R * (ε / 2) = R * (ε / 8) + R * (ε / 8) + R * (ε / 8) + R * (ε / 8) := by ring
    linarith only [hmain, hcol, hrad', hDK, eK, e1, e3, hLR, b1, b2, b3, b4, e4]
  calc |(passageTime ω 0 x : ℝ) - μ (toPlane x)| / R ≤ R * (ε / 2) / R :=
        div_le_div_of_nonneg_right hfinal hRpos.le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-! ### The shape theorem -/

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- Along every ray, the column-good vertices have positive density, almost surely. -/
theorem ae_tendsto_density_colGood [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (κ : ℝ≥0) {z : ℤ × ℤ} (hz : z ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, (ColGood κ).indicator (fun _ ↦ (1 : ℝ)) (shift (k • z) ω)) atTop
        (𝓝 (P.real (ColGood κ))) := by
  have herg : Ergodic (⇑(shift z)) P := Bridge.ergodic_edgeShift hz hP
  have hint : Integrable ((ColGood κ).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_colGood κ)
  filter_upwards [ae_tendsto_birkhoffAverage_integral_of_ergodic herg hint] with ω hω
  rw [integral_indicator_const _ (measurableSet_colGood κ), smul_eq_mul, mul_one] at hω
  refine hω.congr fun n ↦ ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, iterate_shift_eq]

/-- The uniform shape theorem for i.i.d. weights whose mass at zero is subcritical. -/
theorem exists_isShapeNorm_of_subcritical [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F)
    (h0 : F {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1))
    (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ := by
  obtain ⟨μ, hμ⟩ := exists_planeNorm_ae_tendsto_of_subcritical hP h0 hA
  obtain ⟨κ, hκ1, hθ, hcol⟩ := exists_rate hP hA
  have hκ : (0 : ℝ≥0) < κ := by exact_mod_cast hκ1
  obtain ⟨A, hA0, hAμ⟩ := Convex.exists_le_mul_norm μ.val
  have hq : 0 < P.real (ColGood κ) :=
    ENNReal.toReal_pos hcol.ne' (measure_ne_top _ _)
  have h1 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, Tendsto (fun n : ℕ ↦ (passageTime ω 0 (n • z) : ℝ) / n)
      atTop (𝓝 (μ.val (toPlane z))) := ae_all_iff.2 hμ
  have h2 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, z ≠ 0 → Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, (ColGood κ).indicator (fun _ ↦ (1 : ℝ)) (shift (k • z) ω)) atTop
        (𝓝 (P.real (ColGood κ))) := by
    refine ae_all_iff.2 fun z ↦ ?_
    by_cases hz : z = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hz h
    · filter_upwards [ae_tendsto_density_colGood hP κ hz] with ω hω _ using hω
  have h3 := ae_eventually_le_of_lintegral_sq hP (measurable_localCost κ)
    (lintegral_sq_localCost_lt_top hP hA hθ)
  refine ⟨μ, ?_⟩
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  refine tendsto_of_good μ.val hA0 hAμ hκ ω hω1 (fun z hz δ hδ hδ1 ↦ ?_) hω3
  filter_upwards [eventually_exists_near (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    hq (hω2 z hz) hδ hδ1] with t ⟨k, hk, hk1, hk2⟩
  refine ⟨k, ?_, hk1, hk2⟩
  by_contra hk'
  rw [Set.indicator_of_notMem hk'] at hk
  exact lt_irrefl _ hk

/-- The uniform shape theorem for i.i.d. atomless weights. -/
theorem exists_isShapeNorm_of_iid [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (hF : ∀ x, F {x} = 0)
    (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ :=
  exists_isShapeNorm_of_subcritical hP
    (Bridge.singleton_lt_bondCriticalProb_of_forall_eq_zero F hF) hA

/-- **The shape theorem under A1.** -/
theorem exists_isShapeNorm (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) : ∃ μ : PlaneNorm, IsShapeNorm P μ := by
  obtain ⟨F, hF1, hiid, hatom, hmom⟩ := hP
  exact exists_isShapeNorm_of_iid hiid hatom hmom

end AhlbergHoffman.Shape
