/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.RadialTails

/-! # Global onsite remainder and Green kernel replacement -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein Filter
open scoped BigOperators Topology
noncomputable section

/-- A vanishing weighted defect at large lattice radius stays
negligible when sampled over the entire expanding binding packet. -/
theorem weighted_radial_vanishing (f : CubicSite → ℝ) (hf : ∀ i, 0 ≤ f i)
    (small : Tendsto (fun i => (1 + latticeRadius i) ^ 2 * f i) cofinite (𝓝 0))
    (a : ℝ) (ha : 0 < a) (s : ℕ → ℝ) (mesh : Tendsto s atTop (𝓝 0))
    (hs : ∀ n, 0 < s n) (hsmall : ∀ n, s n ≤ 1) :
    Tendsto (fun n => s n * (∑' i, radialDecay (a * s n) i * f i)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (mul_nonneg (hs n).le
      (tsum_nonneg fun i => mul_nonneg (Real.exp_pos _).le (hf i)))
  intro b hb
  let C := 26 * (1 + 1 / a)
  let ε := b / (2 * C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  let bad : Set CubicSite := {i | (1 + latticeRadius i) ^ 2 * f i < ε}ᶜ
  have close : ∀ᶠ i in cofinite, (1 + latticeRadius i) ^ 2 * f i < ε :=
    small.eventually_lt_const hε
  have finite : bad.Finite := mem_cofinite.mp close
  let core (i : CubicSite) := if i ∈ bad then f i else 0
  have coreSummable : Summable core := summable_of_ne_finset_zero
    (s := finite.toFinset) (fun i hi => by
      have no : i ∉ bad := fun h => hi (finite.mem_toFinset.2 h)
      simp [core, no])
  let mass := ∑' i, core i
  have hcore : Tendsto (fun n => s n * mass) atTop (𝓝 0) := by simpa using mesh.mul_const mass
  filter_upwards [hcore.eventually_lt_const (show 0 < b / 2 by positivity)] with n hn
  let t := s n
  have ht : 0 < t := hs n
  obtain ⟨series, cap⟩ := radial_decay_inverse_square_sum (a * t) (mul_pos ha ht)
  have each (i : CubicSite) : radialDecay (a * t) i * f i ≤
      core i + ε * (radialDecay (a * t) i / (1 + latticeRadius i) ^ 2) := by
    have positive : 0 ≤ ε * (radialDecay (a * t) i / (1 + latticeRadius i) ^ 2) := by
      unfold radialDecay
      positivity
    by_cases hi : i ∈ bad
    · have damp : radialDecay (a * t) i ≤ 1 := Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg ha.le ht.le))
          (lattice_radius_nonnegative i))
      dsimp only [core]
      rw [ite_eq_left hi]
      exact (mul_le_of_le_one_left (hf i) damp).trans (le_add_of_nonneg_right positive)
    · have all : (1 + latticeRadius i) ^ 2 * f i ≤ ε := by
        have yes : i ∉ bad := hi
        simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at yes
        exact yes.le
      have p : 0 < (1 + latticeRadius i) ^ 2 := by positivity [lattice_radius_nonnegative i]
      have point : f i ≤ ε / (1 + latticeRadius i) ^ 2 := (le_div_iff₀ p).2 (by linarith only [all])
      dsimp only [core]
      rw [ite_eq_right hi, zero_add]
      exact (mul_le_mul_of_nonneg_left point (Real.exp_pos _).le).trans_eq
        (by unfold radialDecay; ring)
  have majorant := coreSummable.add (series.mul_left ε)
  have actual := majorant.of_nonneg_of_le
    (fun i => mul_nonneg (Real.exp_pos _).le (hf i)) each
  have estimate := (actual.tsum_le_tsum each majorant).trans_eq
    (by rw [coreSummable.tsum_add (series.mul_left ε), series.tsum_mul_left])
  have capScaled : t * (∑' i, radialDecay (a * t) i / (1 + latticeRadius i) ^ 2) ≤ C := by
    refine (mul_le_mul_of_nonneg_left cap ht.le).trans ?_
    have eq : t * (26 * (1 + 1 / (a * t))) = 26 * (t + 1 / a) := by field_simp [ht.ne', ha.ne']
    rw [eq]
    dsimp [C]
    linarith only [hsmall n]
  have result := mul_le_mul_of_nonneg_left estimate ht.le
  have far := mul_le_mul_of_nonneg_left capScaled hε.le
  change t * mass < b / 2 at hn
  change t * (∑' i, radialDecay (a * t) i * f i) < b
  have eq : ε * C = b / 2 := by dsimp [ε]; field_simp [hC.ne']
  nlinarith only [result, far, hn, eq]

/-- The measured C19 Green kernel and its continuum inverse-distance
coefficient differ by a vanishing relative error on the far lattice. -/
def radialGreenMismatch (i : CubicSite) : ℝ :=
  c19SliceKernel i - 1 / (4 * Real.pi * latticeRadius i)

theorem radial_green_mismatch_weighted :
    Tendsto (fun i : CubicSite => (1 + latticeRadius i) ^ 2 * (radialGreenMismatch i) ^ 2)
      cofinite (𝓝 0) := by
  let c := 1 / (4 * Real.pi)
  have rG : Tendsto (fun i => latticeRadius i * c19SliceKernel i - c) cofinite (𝓝 0) := by
    simpa [c, sub_self] using c19_slice_kernel_asymptotic.sub_const c
  have ir : Tendsto (fun i => (latticeRadius i)⁻¹) cofinite (𝓝 0) :=
    tendsto_inv_atTop_zero.comp lattice_radius_tendsto
  have total := ((ir.const_add 1).mul rG).pow 2
  simp only [add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0)] at total
  refine total.congr' ?_
  filter_upwards [lattice_radius_tendsto.eventually_gt_atTop (0 : ℝ)] with i hi
  unfold radialGreenMismatch
  dsimp [c]
  field_simp [hi.ne', Real.pi_ne_zero]
  ring

/-- For either radial coefficient solution, the whole-lattice
square sum of the inverse-distance onsite replacement tends to zero
at the squared binding scale. -/
theorem radial_green_replacement_error_limit (s : ℕ → ℝ) (mesh : Tendsto s atTop (𝓝 0))
    (hs : ∀ n, 0 < s n) (hsmall : ∀ n, s n ≤ 1) (k b : ℝ) (hk : 0 < k)
    (source : ∀ n, k * s n ≤ 1) :
    (∀ n, Summable (fun i : CubicSite =>
      (radialGreenMismatch i) ^ 2 * Complex.normSq (radialSampleValue (s n) k b i))) ∧
      Tendsto (fun n =>
      (∑' i : CubicSite, (radialGreenMismatch i) ^ 2 * Complex.normSq (radialSampleValue (s n) k
        b i)) /
        (s n) ^ 2) atTop (𝓝 0) := by
  let f (i : CubicSite) := (radialGreenMismatch i) ^ 2
  let A := (radialEnvelope k b) ^ 2
  have vanish := weighted_radial_vanishing f (fun i => sq_nonneg _) radial_green_mismatch_weighted
    k hk s mesh hs hsmall
  have upper : Tendsto (fun n => A * (s n * (∑' i, radialDecay (k * s n) i * f i))) atTop (𝓝 0)
    := by
    simpa using vanish.const_mul A
  suffices h : ∀ n, Summable (fun i : CubicSite =>
      (radialGreenMismatch i) ^ 2 * Complex.normSq (radialSampleValue (s n) k b i)) ∧
      (∑' i : CubicSite, (radialGreenMismatch i) ^ 2 * Complex.normSq (radialSampleValue (s n) k
        b i)) /
        (s n) ^ 2 ≤ A * (s n * (∑' i, radialDecay (k * s n) i * f i)) from
    ⟨fun n => (h n).1, squeeze_zero (fun n => div_nonneg (tsum_nonneg fun i =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)) (sq_nonneg _))
      (fun n => (h n).2) upper⟩
  intro n
  let t := s n
  let g (i : CubicSite) := radialDecay (k * t) i * f i
  have gsum : Summable g := by
    let bound (i : CubicSite) := radialDecay (k * t) i
    have summableBound := (radial_decay_sum (k * t) (mul_pos hk (hs n)) (source n)).1
    have eventual : ∀ᶠ i in cofinite, (1 + latticeRadius i) ^ 2 * f i < 1 :=
      radial_green_mismatch_weighted.eventually_lt_const (by norm_num)
    let bad : Set CubicSite := {i | (1 + latticeRadius i) ^ 2 * f i < 1}ᶜ
    have finite : bad.Finite := mem_cofinite.mp eventual
    let core (i : CubicSite) := if i ∈ bad then g i else 0
    have coreSummable : Summable core := summable_of_ne_finset_zero
      (s := finite.toFinset) (fun i hi => by
        have no : i ∉ bad := fun h => hi (finite.mem_toFinset.2 h)
        simp [core, no])
    apply (coreSummable.add summableBound).of_nonneg_of_le
      (fun i => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    intro i
    change g i ≤ core i + radialDecay (k * t) i
    by_cases hi : i ∈ bad
    · simp only [core, ite_eq_left hi]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · have good : (1 + latticeRadius i) ^ 2 * f i < 1 := by simpa [bad] using hi
      have scale : 1 ≤ (1 + latticeRadius i) ^ 2 := by nlinarith [lattice_radius_nonnegative i]
      have f1 : f i ≤ 1 := by
        nlinarith only [good, mul_le_mul_of_nonneg_right scale (sq_nonneg (radialGreenMismatch i))]
      simp only [core, ite_eq_right hi, zero_add, g]
      exact mul_le_of_le_one_right (Real.exp_pos _).le f1
  have point (i : CubicSite) :
      f i * Complex.normSq (radialSampleValue t k b i) ≤ (t ^ 3 * A) * g i := by
    have h := mul_le_mul_of_nonneg_left (radial_sample_value_sq_le t k b (hs n).le hk i)
      (sq_nonneg (radialGreenMismatch i))
    dsimp [f, A, g]
    simpa only [mul_left_comm, mul_assoc, mul_comm] using h
  have top := gsum.mul_left (t ^ 3 * A)
  have lhs := top.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
    point
  have sum := (lhs.tsum_le_tsum point top).trans_eq (gsum.tsum_mul_left _)
  refine ⟨lhs, (div_le_div_of_nonneg_right sum (sq_nonneg t)).trans_eq ?_⟩
  change t ^ 3 * A * (∑' i, g i) / t ^ 2 = A * (t * (∑' i, g i))
  field_simp [(hs n).ne']

/-- Higher-order onsite remainder after extracting the linear Green coefficient. -/
def radialOnsiteRemainder (s k b : ℝ) (i : CubicSite) : ℝ :=
  (s ^ 2 * c19SliceKernel i ^ 2 + pointPopulation s i) * radialShape k b s i

/-- The remainder of the actual V3.7 onsite coefficient after its
Green term is removed is either localized at the source or bounded
by an inverse-square spatial envelope. -/
theorem radial_onsite_remainder_bound (k b : ℝ) (hk : 0 < k) :
    ∃ C ≥ 0, ∃ D ≥ 0, ∀ s (_bg : PacketSource s) (i : CubicSite),
      |radialOnsiteRemainder s k b i| ≤ C * s ^ 2 / (1 + latticeRadius i) ^ 2 + s * D * (if i = 0
        then 1 else 0) := by
  obtain ⟨M, hM, green⟩ := c19_slice_kernel_inverse_distance_bound
  let A := radialEnvelope k b
  let C := M ^ 2 + 3 * 38 ^ 5 * M ^ 5 / 19 ^ 8
  let D := populationEnvelope 0
  have A0 : 0 ≤ A := by dsimp [A, radialEnvelope]; positivity
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have D0 : 0 ≤ D := population_envelope_nonnegative 0
  refine ⟨A * C, by positivity, A * D, by positivity, fun s bg i => ?_⟩
  let R := 1 + latticeRadius i
  let G := c19SliceKernel i
  have R1 : 1 ≤ R := by dsimp [R]; linarith [lattice_radius_nonnegative i]
  have R0 : 0 < R := zero_lt_one.trans_le R1
  have hs := bg.strength.1.le
  have r0 : 0 ≤ dentRadius s i := by linarith [(bg.radius i).1]
  have G0 : 0 ≤ G := green_nonnegative i
  have Gbound : G ≤ M / R := (le_abs_self _).trans (green i)
  have GM : G ≤ M := Gbound.trans (div_le_self hM R1)
  have Gsq := pow_le_pow_left₀ G0 Gbound 2
  rw [div_pow] at Gsq
  have Gpow : G ^ 5 ≤ M ^ 5 / R ^ 2 := by
    have h := mul_le_mul Gsq (pow_le_pow_left₀ G0 GM 3) (pow_nonneg G0 _)
      (div_nonneg (sq_nonneg M) (sq_nonneg R))
    convert h using 1 <;> ring
  have p : pointPopulation s i ≤ (3 * 38 ^ 5 * M ^ 5 / 19 ^ 8) * (s ^ 2 / R ^ 2)+
      s * D * (if i = 0 then 1 else 0) := by
    by_cases hi : i = 0
    · subst i
      have p := population_le_source_envelope s 0 ⟨hs, bg.strength.2⟩ (bg.radius 0)
      rw [ite_eq_left rfl, mul_one]
      have extra : 0 ≤ (3 * 38 ^ 5 * M ^ 5 / 19 ^ 8) * (s ^ 2 / R ^ 2) := by positivity
      exact p.trans (le_add_of_nonneg_left extra)
    · rw [ite_eq_right hi, mul_zero, add_zero]
      have h := exterior_population_bound s i hi hs r0
      have sPow : s ^ 5 ≤ s ^ 2 := by
        have p := pow_le_one₀ hs bg.strength.2 (n := 3)
        have q := mul_le_mul_of_nonneg_left p (sq_nonneg s)
        nlinarith only [q]
      have m := mul_le_mul sPow Gpow (pow_nonneg G0 _) (sq_nonneg s)
      have j := mul_le_mul_of_nonneg_left m (show 0 ≤ (3 * 38 ^ 5 / 19 ^ 8 : ℝ) by norm_num)
      exact h.trans (by convert j using 1 <;> ring)
  have hshape : |radialShape k b s i| ≤ A := by
    refine (radial_shape_decay k b s hk hs i).trans ?_
    exact mul_le_of_le_one_right A0 (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hk.le) (mul_nonneg hs
          (lattice_radius_nonnegative i)))
        (by norm_num)))
  have onsite : s ^ 2 * G ^ 2 + pointPopulation s i ≤ C * (s ^ 2 / R ^ 2) + s * D * (if i = 0
    then 1 else 0) := by
    have g := mul_le_mul_of_nonneg_left Gsq (sq_nonneg s)
    change s ^ 2 * G ^ 2 ≤ s ^ 2 * (M ^ 2 / R ^ 2) at g
    exact (add_le_add g p).trans_eq (by dsimp [C]; ring)
  unfold radialOnsiteRemainder
  rw [abs_mul, abs_of_nonneg (add_nonneg (by positivity) (bg.population i).1)]
  exact (mul_le_mul onsite hshape (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Keeping the exact V3.7 radial well and point population contributes
a vanishing square sum at the binding scale. -/
theorem radial_onsite_remainder_limit (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n))
    (mesh : Tendsto s atTop (𝓝 0)) (k b : ℝ) (hk : 0 < k) :
    (∀ n, Summable (fun i => (radialOnsiteRemainder (s n) k b i) ^ 2 / (s n))) ∧
      Tendsto (fun n => ∑' i, (radialOnsiteRemainder (s n) k b i) ^ 2 / (s n)) atTop (𝓝 0) := by
  obtain ⟨C, hC, D, hD, estimate⟩ := radial_onsite_remainder_bound k b hk
  let W (i : CubicSite) := 1 / (1 + latticeRadius i) ^ 4
  let M := ∑' i, W i
  let spike (i : CubicSite) := if i = 0 then (1 : ℝ) else 0
  have hW : Summable W := radial_inverse_fourth_summable
  have hS : Summable spike := summable_of_ne_finset_zero
    (s := {0}) (fun i hi => by simp [spike, Finset.notMem_singleton.mp hi])
  have hOne : ∑' i, spike i = 1 := by simp [spike, tsum_ite_eq]
  have limit : Tendsto (fun n => (2 * C ^ 2) * (s n) ^ 3 * M + (2 * D ^ 2) * (s n)) atTop (𝓝 0)
    := by
    simpa using ((((mesh.pow 3).const_mul (2 * C ^ 2)).mul_const M).add (mesh.const_mul (2 * D ^
      2)))
  suffices h : ∀ n, Summable (fun i => (radialOnsiteRemainder (s n) k b i) ^ 2 / (s n)) ∧
      (∑' i, (radialOnsiteRemainder (s n) k b i) ^ 2 / (s n)) ≤ (2 * C ^ 2) * (s n) ^ 3 * M + (2
        * D ^ 2) * (s n) from
    ⟨fun n => (h n).1, squeeze_zero (fun n => tsum_nonneg (fun i =>
      div_nonneg (sq_nonneg _) (bg n).strength.1.le)) (fun n => (h n).2) limit⟩
  intro n
  let t := s n
  have ht := (bg n).strength.1
  have point (i : CubicSite) :
      (radialOnsiteRemainder t k b i) ^ 2 / t ≤ (2 * C ^ 2 * t ^ 3) * W i + (2 * D ^ 2 * t) *
        spike i := by
    let L := C * t ^ 2 / (1 + latticeRadius i) ^ 2
    let H := t * D * spike i
    have bound : |radialOnsiteRemainder t k b i| ≤ L + H := estimate t (bg n) i
    have p := pow_le_pow_left₀ (abs_nonneg _) bound 2
    rw [sq_abs] at p
    have q : (L + H) ^ 2 ≤ 2 * L ^ 2 + 2 * H ^ 2 := by nlinarith only [sq_nonneg (L - H)]
    refine (div_le_div_of_nonneg_right (p.trans q) ht.le).trans_eq ?_
    have id : (spike i) ^ 2 = spike i := by unfold spike; split <;> norm_num
    simp only [L, H, mul_pow, div_pow, id, W]
    field_simp [ht.ne']
    ring
  have majorant := (hW.mul_left (2 * C ^ 2 * t ^ 3)).add (hS.mul_left (2 * D ^ 2 * t))
  have actual := majorant.of_nonneg_of_le (fun i => div_nonneg (sq_nonneg _) ht.le) point
  refine ⟨actual, (actual.tsum_le_tsum point majorant).trans_eq ?_⟩
  rw [(hW.mul_left (2 * C ^ 2 * t ^ 3)).tsum_add (hS.mul_left (2 * D ^ 2 * t)), hW.tsum_mul_left,
    hS.tsum_mul_left, hOne, mul_one]

end
end Rydberg.Quiet
