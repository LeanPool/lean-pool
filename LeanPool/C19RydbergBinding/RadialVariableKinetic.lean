/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.RadialTaylor

/-! # The variable-regulator correction to the kinetic row -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein Filter
open scoped BigOperators Topology
noncomputable section

/-- Residual from the spatially varying regulator multipliers in the kinetic term. -/
def variableRadialCorrection (s k b : ℝ) (i : CubicSite) : ℝ :=
  (2 / 361) * dentRadius s i * radialKineticDifference (fun j => dentRadius s j * radialShape k b
    s j) i-
    2 * radialKineticDifference (radialShape k b s) i

/-- The exact χ-weighted kinetic term differs from the bare kinetic
term by a source spike and a decaying two-difference term. -/
theorem variable_radial_correction_bound (k b : ℝ) (hk : 0 < k) :
    ∃ C ≥ 0, ∀ (s : ℝ) (_bg : PacketSource s), k * s ≤ 1 / 2 → ∀ i : CubicSite,
      |variableRadialCorrection s k b i| ≤
        C * s ^ 2 * Real.exp (-k * (s * latticeRadius i) / 2) / (1 + latticeRadius i) +
          s * (if i = 0 then 1 else 0) := by
  obtain ⟨M, hM, green⟩ := c19_slice_kernel_inverse_distance_bound
  let B := radialBondEnvelope k b
  have hB : 0 ≤ B := by
    dsimp [B, radialBondEnvelope, radialEnvelope, radialTaylorConstant]
    positivity
  refine ⟨(2 / 361) * 38 * M * (24 * B) + (2 / 361) * 19 * (24 * (4 * M * B)), by positivity,
    fun s bg mesh i => ?_⟩
  let r := dentRadius s
  let f := radialShape k b s
  let w := 1 + latticeRadius i
  let e := Real.exp (-k * (s * latticeRadius i) / 2)
  have hw : 0 < w := by dsimp [w]; linarith [lattice_radius_nonnegative i]
  have e0 : 0 ≤ e := (Real.exp_pos _).le
  have hs := bg.strength.1.le
  have r0 : 0 ≤ r i := by linarith [(bg.radius i).1]
  have r19 : r i ≤ 19 := (bg.radius i).2
  have radius : |r i ^ 2 - 361| ≤ 38 * s * (M / w) := by
    have d : 361 - r i ^ 2 = s * c19SliceKernel i * (19 + r i) := by unfold r dentRadius; ring
    have p : 0 ≤ 361 - r i ^ 2 := by rw [d]; positivity [green_nonnegative i]
    rw [abs_sub_comm, abs_of_nonneg p, d]
    have cg := (le_abs_self _).trans (green i)
    have all := mul_le_mul (mul_le_mul_of_nonneg_left cg hs)
      (show 19 + r i ≤ 38 by linarith) (by linarith) (by positivity : 0 ≤ s * (M / w))
    exact all.trans_eq (by ring)
  have bare : |radialKineticDifference f i| ≤ 24 * (B * s * e) := by
    unfold radialKineticDifference
    apply weighted_error_sum
    intro d
    rw [abs_sub_comm]
    exact radial_shape_bond_difference s k b hs hk mesh bg.strength.2 i d
  let cross (d : C19Neighbor) := (r i - r (infiniteGeometry.neighbor i d))*
    (f i - f (infiniteGeometry.neighbor i d))
  have bondBound (d : C19Neighbor) : |cross d| ≤ (4 * M * B) * s ^ 2 * e / w := by
    let j := infiniteGeometry.neighbor i d
    have diff := radial_increment_abs_le_two i d
    change |latticeRadius j - latticeRadius i| ≤ 2 at diff
    have radiusOrder : w ≤ 3 * (1 + latticeRadius j) := by
      dsimp [w]
      linarith only [(abs_le.1 diff).1, lattice_radius_nonnegative j]
    have near : c19SliceKernel j ≤ 3 * M / w := (le_abs_self _).trans ((green j).trans (by
      have hj : 0 < 1 + latticeRadius j := by linarith [lattice_radius_nonnegative j]
      rw [div_le_div_iff₀ hj hw]
      nlinarith only [mul_le_mul_of_nonneg_left radiusOrder hM]))
    have here : c19SliceKernel i ≤ M / w := (le_abs_self _).trans (green i)
    have χ : |r i - r j| ≤ 4 * M * s / w := by
      rw [show r i - r j = s * (c19SliceKernel j - c19SliceKernel i) by unfold r dentRadius; ring,
        abs_mul, abs_of_nonneg hs]
      have δ : |c19SliceKernel j - c19SliceKernel i| ≤ 4 * M / w := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (green_nonnegative j), abs_of_nonneg (green_nonnegative i)]
        exact (add_le_add near here).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left δ hs).trans_eq (by ring)
    have ψ : |f i - f j| ≤ B * s * e := by
      rw [abs_sub_comm]
      exact radial_shape_bond_difference s k b hs hk mesh bg.strength.2 i d
    change |(r i - r j) * (f i - f j)| ≤ _
    rw [abs_mul]
    exact (mul_le_mul χ ψ (abs_nonneg _) (by positivity : 0 ≤ 4 * M * s / w)).trans_eq (by ring)
  have comm := weighted_error_sum cross _ bondBound
  have spike : |(2 / 361) * r i * f i * (-6 * s * (if i = 0 then 1 else 0))| ≤ s * (if i = 0 then
    1 else 0) := by
    by_cases hi : i = 0
    · subst i
      have zeroRadius : latticeRadius 0 = 0 := by
        have h : (fun j : Fin 3 => ((0 : CubicSite) j : ℝ)) = 0 := by funext j; simp
        unfold latticeRadius
        rw [h]
        simp
      have fi : f 0 = 1 := by simp [f, radialShape, zeroRadius]
      simp only [fi, mul_one, abs_mul, abs_neg]
      rw [abs_of_nonneg r0, abs_of_nonneg hs]
      norm_num
      nlinarith only [mul_le_mul_of_nonneg_right r19 hs, hs]
    · simp [hi]
  have first := mul_le_mul (mul_le_mul_of_nonneg_left radius (by norm_num : (0 : ℝ) ≤ 2 / 361))
    bare (abs_nonneg _) (by positivity)
  have third := mul_le_mul (mul_le_mul_of_nonneg_left r19 (by norm_num : (0 : ℝ) ≤ 2 / 361))
    comm (abs_nonneg _) (by norm_num)
  rw [variableRadialCorrection, native_radial_kinetic_split]
  have sums :
      (∑ d : C19Neighbor, c19Weight d * (r i - r (infiniteGeometry.neighbor i d))*
        (f i - f (infiniteGeometry.neighbor i d))) = ∑ d, c19Weight d * cross d := by
    simp only [cross, mul_assoc]
  rw [show (∑ d : C19Neighbor, c19Weight d * (dentRadius s i - dentRadius s
    (infiniteGeometry.neighbor i d))*
      (radialShape k b s i - radialShape k b s (infiniteGeometry.neighbor i d))) =
        ∑ d, c19Weight d * cross d from sums]
  change |(2 / 361) * (r i ^ 2 - 361) * radialKineticDifference f i +
    (2 / 361) * r i * f i * (-6 * s * (if i = 0 then 1 else 0)) -
    (2 / 361) * r i * (∑ d : C19Neighbor, c19Weight d * cross d)| ≤ _
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul, abs_of_nonneg (show 0 ≤ (2 / 361 : ℝ) by norm_num),
    abs_of_nonneg r0] at spike ⊢
  exact (add_le_add (add_le_add first spike) third).trans_eq (by ring)

/-- The complete variable-χ kinetic correction vanishes in the
whole-packet square sum at the binding scale. -/
theorem variable_radial_correction_limit (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n))
    (mesh : Tendsto s atTop (𝓝 0)) (k b : ℝ) (hk : 0 < k) (fine : ∀ n, k * s n ≤ 1 / 2) :
    (∀ n, Summable (fun i : CubicSite => (variableRadialCorrection (s n) k b i) ^ 2 / (s n))) ∧
      Tendsto (fun n => ∑' i : CubicSite, (variableRadialCorrection (s n) k b i) ^ 2 / (s n))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, pointwise⟩ := variable_radial_correction_bound k b hk
  have upper : Tendsto (fun n => 52 * C ^ 2 * ((s n) ^ 3 + (s n) ^ 2 / k) + 2 * s n) atTop (𝓝 0)
    := by
    have h := (((mesh.pow 3).add ((mesh.pow 2).div_const k)).const_mul (52 * C ^ 2)).add
      (mesh.const_mul (2 : ℝ))
    simpa using h
  suffices h : ∀ n, Summable (fun i : CubicSite => (variableRadialCorrection (s n) k b i) ^ 2 /
    (s n)) ∧
      (∑' i : CubicSite, (variableRadialCorrection (s n) k b i) ^ 2 / (s n)) ≤
        52 * C ^ 2 * ((s n) ^ 3 + (s n) ^ 2 / k) + 2 * s n from
    ⟨fun n => (h n).1, squeeze_zero
      (fun n => tsum_nonneg (fun i => div_nonneg (sq_nonneg _) (bg n).strength.1.le))
      (fun n => (h n).2) upper⟩
  intro n
  let t := s n
  have ht := (bg n).strength.1
  let V (i : CubicSite) := radialDecay (k * t) i / (1 + latticeRadius i) ^ 2
  let spike (i : CubicSite) := if i = 0 then (1 : ℝ) else 0
  have spikeSum : Summable spike := summable_of_ne_finset_zero
    (s := {0}) (fun i hi => by simp [spike, Finset.notMem_singleton.mp hi])
  have one : ∑' i, spike i = 1 := by simp [spike, tsum_ite_eq]
  obtain ⟨vs, vcap⟩ := radial_decay_inverse_square_sum (k * t) (mul_pos hk ht)
  have each (i : CubicSite) : (variableRadialCorrection t k b i) ^ 2 / t ≤
      (2 * C ^ 2 * t ^ 3) * V i + 2 * t * spike i := by
    let L := C * t ^ 2 * Real.exp (-k * (t * latticeRadius i) / 2) / (1 + latticeRadius i)
    let S := t * spike i
    have point : |variableRadialCorrection t k b i| ≤ L + S := pointwise t (bg n) (fine n) i
    have sq := pow_le_pow_left₀ (abs_nonneg _) point 2
    rw [sq_abs] at sq
    have sqBounds : (L + S) ^ 2 ≤ 2 * L ^ 2 + 2 * S ^ 2 := by nlinarith only [sq_nonneg (L - S)]
    have expSq : (Real.exp (-k * (t * latticeRadius i) / 2)) ^ 2 = radialDecay (k * t) i := by
      rw [pow_two, ← Real.exp_add]
      unfold radialDecay
      congr 1
      ring
    have spikeSq : (spike i) ^ 2 = spike i := by unfold spike; split <;> norm_num
    refine (div_le_div_of_nonneg_right (sq.trans sqBounds) ht.le).trans_eq ?_
    simp only [L, S, mul_pow, div_pow, expSq, spikeSq, V]
    simp only [t]
    field_simp [ht.ne']
  have majorant := (vs.mul_left (2 * C ^ 2 * t ^ 3)).add (spikeSum.mul_left (2 * t))
  have actual := majorant.of_nonneg_of_le
    (fun i => div_nonneg (sq_nonneg _) ht.le) each
  refine ⟨actual, (actual.tsum_le_tsum each majorant).trans ?_⟩
  rw [(vs.mul_left (2 * C ^ 2 * t ^ 3)).tsum_add (spikeSum.mul_left (2 * t)), vs.tsum_mul_left,
    spikeSum.tsum_mul_left, one, mul_one]
  refine (add_le_add (mul_le_mul_of_nonneg_left vcap (by positivity)) le_rfl).trans_eq ?_
  change (2 * C ^ 2 * t ^ 3) * (26 * (1 + 1 / (k * t))) + 2 * t = 52 * C ^ 2 * (t ^ 3 + t ^ 2 /
    k) + 2 * t
  simp only [t]
  field_simp [hk.ne', ht.ne']
  ring

end
end Rydberg.Quiet
