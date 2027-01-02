/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.Accumulation
public import LeanPool.SignalProcessingLib.Systems.Response
public import LeanPool.SignalProcessingLib.Signals.OneSided

/-!
# Discrete-time convolution

Convolution is specified as a convergence predicate `HasDTConvAt` using `HasSum`,
so divergent sums are never silently coerced to zero. Existence is proved for
finitely supported sequences, right-sided sequences without decay, and bounded
inputs paired with absolutely summable impulse responses.
-/

@[expose] public section

namespace SignalProcessingLib

section Definitions

variable {K : Type*} [Mul K] [AddCommMonoid K] [TopologicalSpace K]

/-- Existence and value of the discrete convolution `(x * h)[n]`. -/
def HasDTConvAt (x h : DTSignal K) (n : ℤ) (v : K) : Prop :=
  HasSum (fun k : ℤ => x k * h (n - k)) v

/-- Pointwise convergence of the discrete convolution across all indices. -/
def HasDTConv (x h y : DTSignal K) : Prop :=
  ∀ n, HasDTConvAt x h n (y n)

/-- Totalized discrete-time convolution, meaningful when `HasDTConv` holds. -/
noncomputable def dtConv (x h : DTSignal K) : DTSignal K :=
  fun n => ∑' k : ℤ, x k * h (n - k)

/-- The convolution operator associated with a fixed impulse response. -/
noncomputable def dtConvSystem (h : DTSignal K) : System ℤ K :=
  fun x => dtConv x h

variable {x h y z : DTSignal K} {n : ℤ} {v w : K}

theorem HasDTConvAt.unique [T2Space K] (ha : HasDTConvAt x h n v)
    (hb : HasDTConvAt x h n w) : v = w :=
  HasSum.unique ha hb

theorem HasDTConv.unique [T2Space K] (ha : HasDTConv x h y) (hb : HasDTConv x h z) :
    y = z :=
  funext fun n => (ha n).unique (hb n)

theorem HasDTConv.eq_dtConv [T2Space K] (ha : HasDTConv x h y) : dtConv x h = y :=
  funext fun n => (ha n).tsum_eq

theorem HasDTConv.shift_left (ha : HasDTConv x h y) (d : ℤ) :
    HasDTConv (shift d x) h (shift d y) := by
  intro n
  have he := ((Equiv.subRight d).hasSum_iff).mpr (ha (n - d))
  simpa only [HasDTConvAt, Function.comp_def, Equiv.subRight_apply, shift,
    sub_right_comm n _ d, sub_sub_sub_cancel_right] using he

theorem HasDTConv.shift_right (ha : HasDTConv x h y) (d : ℤ) :
    HasDTConv x (shift d h) (shift d y) := by
  intro n
  simpa only [HasDTConvAt, shift, sub_right_comm n _ d] using ha (n - d)

end Definitions

section Algebra

variable {K : Type*}

theorem hasDTConv_impulse_right [Semiring K] [TopologicalSpace K] (x : DTSignal K) :
    HasDTConv x dtImpulse x :=
  fun n => impulse_expansion x n

theorem hasDTConv_impulse_left [Semiring K] [TopologicalSpace K] (h : DTSignal K) :
    HasDTConv dtImpulse h h := by
  intro n
  have he : (fun k : ℤ => (dtImpulse k : K) * h (n - k)) =
      fun k => if k = 0 then h n else 0 := by
    funext k
    by_cases hk : k = 0 <;> simp [dtImpulse, hk]
  rw [HasDTConvAt, he]
  exact hasSum_ite_eq 0 (h n)

theorem hasDTConv_shifted_impulse_right [Semiring K] [TopologicalSpace K]
    (x : DTSignal K) (d : ℤ) :
    HasDTConv x (shift d dtImpulse) (shift d x) := by
  simpa only [shift_zero] using (hasDTConv_impulse_right x).shift_right d

theorem hasDTConv_shifted_impulse_left [Semiring K] [TopologicalSpace K]
    (h : DTSignal K) (d : ℤ) :
    HasDTConv (shift d dtImpulse) h (shift d h) :=
  (hasDTConv_impulse_left h).shift_left d

theorem dtConv_impulse_right [Semiring K] [TopologicalSpace K] [T2Space K]
    (x : DTSignal K) : dtConv x dtImpulse = x :=
  (hasDTConv_impulse_right x).eq_dtConv

theorem dtConv_impulse_left [Semiring K] [TopologicalSpace K] [T2Space K]
    (h : DTSignal K) : dtConv dtImpulse h = h :=
  (hasDTConv_impulse_left h).eq_dtConv

theorem HasDTConvAt.comm [CommSemiring K] [TopologicalSpace K]
    {x h : DTSignal K} {n : ℤ} {v : K} (ha : HasDTConvAt x h n v) :
    HasDTConvAt h x n v := by
  have he := ((Equiv.subLeft n).hasSum_iff).mpr ha
  simpa only [HasDTConvAt, Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel,
    mul_comm] using he

theorem HasDTConv.comm [CommSemiring K] [TopologicalSpace K]
    {x h y : DTSignal K} (ha : HasDTConv x h y) : HasDTConv h x y :=
  fun n => (ha n).comm

theorem dtConv_comm [CommSemiring K] [TopologicalSpace K]
    (x h : DTSignal K) : dtConv x h = dtConv h x := by
  funext n
  calc
    ∑' k : ℤ, x k * h (n - k)
      = ∑' k : ℤ, x (n - k) * h (n - (n - k)) :=
        ((Equiv.subLeft n).tsum_eq (fun k => x k * h (n - k))).symm
    _ = ∑' k : ℤ, h k * x (n - k) := by
        simp only [sub_sub_cancel, mul_comm]

theorem hasDTConv_zero_left [Semiring K] [TopologicalSpace K] (h : DTSignal K) :
    HasDTConv 0 h 0 := by
  intro n
  simpa only [HasDTConvAt, Pi.zero_apply, zero_mul] using hasSum_zero

theorem hasDTConv_zero_right [Semiring K] [TopologicalSpace K] (x : DTSignal K) :
    HasDTConv x 0 0 := by
  intro n
  simpa only [HasDTConvAt, Pi.zero_apply, mul_zero] using hasSum_zero

theorem HasDTConv.add_left [Semiring K] [TopologicalSpace K] [ContinuousAdd K]
    {x z h y w : DTSignal K} (hx : HasDTConv x h y) (hz : HasDTConv z h w) :
    HasDTConv (x + z) h (y + w) := by
  intro n
  simpa only [HasDTConvAt, Pi.add_apply, add_mul] using (hx n).add (hz n)

theorem HasDTConv.add_right [Semiring K] [TopologicalSpace K] [ContinuousAdd K]
    {x h g y w : DTSignal K} (hh : HasDTConv x h y) (hg : HasDTConv x g w) :
    HasDTConv x (h + g) (y + w) := by
  intro n
  simpa only [HasDTConvAt, Pi.add_apply, mul_add] using (hh n).add (hg n)

theorem HasDTConv.smul_left [Semiring K] [TopologicalSpace K] [ContinuousConstSMul K K]
    {x h y : DTSignal K} (hx : HasDTConv x h y) (a : K) :
    HasDTConv (a • x) h (a • y) := by
  intro n
  simpa only [HasDTConvAt, Pi.smul_apply, smul_eq_mul, mul_assoc] using (hx n).const_smul a

theorem HasDTConv.smul_right [CommSemiring K] [TopologicalSpace K] [ContinuousConstSMul K K]
    {x h y : DTSignal K} (hx : HasDTConv x h y) (a : K) :
    HasDTConv x (a • h) (a • y) := by
  intro n
  have he : (fun k : ℤ => x k * (a • h) (n - k)) = fun k => a • (x k * h (n - k)) := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [HasDTConvAt, he]
  exact (hx n).const_smul a

end Algebra

section Existence

theorem hasDTConv_of_finite_support_left {K : Type*} [Semiring K] [TopologicalSpace K]
    (x h : DTSignal K) (s : Finset ℤ) (hs : ∀ k ∉ s, x k = 0) :
    HasDTConv x h (fun n => ∑ k ∈ s, x k * h (n - k)) := by
  intro n
  exact hasSum_sum_of_ne_finset_zero fun k hk => by simp [hs k hk]

theorem hasDTConv_of_finite_support_right {K : Type*} [Semiring K] [TopologicalSpace K]
    (x h : DTSignal K) (s : Finset ℤ) (hs : ∀ m ∉ s, h m = 0) :
    HasDTConv x h (fun n => ∑ k ∈ s.image (fun m => n - m), x k * h (n - k)) := by
  intro n
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  have hm : n - k ∉ s := fun hmem => hk (Finset.mem_image.mpr ⟨n - k, hmem, sub_sub_cancel n k⟩)
  simp [hs (n - k) hm]

/-- Right-sided sequences always have a finite-sum convolution without decay bounds. -/
theorem hasDTConv_of_rightSided {K : Type*} [Semiring K] [TopologicalSpace K]
    {x h : DTSignal K} {a b : ℤ} (hx : ∀ k < a, x k = 0) (hh : ∀ k < b, h k = 0) :
    HasDTConv x h (fun n => ∑ k ∈ Finset.Icc a (n - b), x k * h (n - k)) := by
  intro n
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hk
  by_cases hka : k < a
  · simp [hx k hka]
  · have hnb : n - k < b := by omega
    simp [hh (n - k) hnb]

theorem rightSided_conv_zero_lt {K : Type*} [Semiring K]
    (x h : DTSignal K) {a b n : ℤ} (hn : n < a + b) :
    (∑ k ∈ Finset.Icc a (n - b), x k * h (n - k)) = 0 := by
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- An `ℓ¹` impulse response maps bounded inputs to bounded outputs via `dtConv`. -/
theorem hasDTConv_of_bounded_summable {K : Type*} [NormedRing K] [CompleteSpace K]
    {x h : DTSignal K} {B : ℝ} (hB : 0 ≤ B) (hx : ∀ k, ‖x k‖ ≤ B)
    (hh : Summable (fun k => ‖h k‖)) :
    HasDTConv x h (dtConv x h) ∧ ∀ n, ‖dtConv x h n‖ ≤ B * ∑' k, ‖h k‖ := by
  have hs (n : ℤ) : Summable (fun k => x k * h (n - k)) := by
    have hshift : Summable (fun k => B * ‖h (n - k)‖) :=
      ((Equiv.subLeft n).summable_iff.mpr hh).mul_left B
    refine Summable.of_norm_bounded hshift fun k => ?_
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hx k) (norm_nonneg _))
  refine ⟨fun n => (hs n).hasSum, fun n => ?_⟩
  have hsum : Summable (fun k : ℤ => B * ‖h (n - k)‖) :=
    ((Equiv.subLeft n).summable_iff.mpr hh).mul_left B
  have hsub : (∑' k : ℤ, ‖h (n - k)‖) = ∑' k, ‖h k‖ := by
    simpa only [Equiv.subLeft_apply] using (Equiv.subLeft n).tsum_eq (fun k => ‖h k‖)
  have hshift : (∑' k : ℤ, B * ‖h (n - k)‖) = B * ∑' k, ‖h k‖ := by
    rw [tsum_mul_left, hsub]
  rw [← hshift]
  refine le_of_tendsto ((hs n).hasSum.norm) ?_
  filter_upwards with s
  refine (norm_sum_le s _).trans ?_
  refine (Finset.sum_le_sum fun k _ =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hx k) (norm_nonneg _))).trans ?_
  exact hsum.sum_le_tsum s fun k _ => mul_nonneg hB (norm_nonneg _)

end Existence

section StepResponse

variable {K : Type*} [NormedRing K]

theorem hasDTConv_step_right_iff {x y : DTSignal K} :
    HasDTConv x dtStep y ↔ RunningSum x y := by
  refine forall_congr' fun n => ?_
  have he : (fun k : ℤ => x k * (dtStep (n - k) : K)) =
      fun k => if k ≤ n then x k else 0 := by
    funext k
    by_cases hk : k ≤ n <;> simp [dtStep, hk]
  rw [HasDTConvAt, he]

theorem hasDTConv_step_left_iff {h s : DTSignal K} :
    HasDTConv dtStep h s ↔ RunningSum h s := by
  unfold HasDTConv RunningSum
  refine forall_congr' fun n => ?_
  rw [HasDTConvAt]
  have he := (Equiv.subLeft n).hasSum_iff (f := fun k => (dtStep k : K) * h (n - k)) (a := s n)
  have hf : ((fun k => (dtStep k : K) * h (n - k)) ∘ Equiv.subLeft n) =
      fun m => if m ≤ n then h m else 0 := by
    funext m
    by_cases hm : m ≤ n <;> simp [dtStep, hm]
  rw [← he, hf]

theorem HasDTConv.firstDifference_step_response {h s : DTSignal K}
    (hs : HasDTConv dtStep h s) : firstDifference s = h :=
  (hasDTConv_step_left_iff.mp hs).difference

end StepResponse

section Examples

open Real

/-- Convolving a causal geometric sequence with a unit step gives a finite geometric sum. -/
theorem hasDTConv_rightGeometric_step {r : ℝ} (hr : r ≠ 1) :
    HasDTConv (rightGeometric r) dtStep
      (fun n => if 0 ≤ n then (1 - r ^ (n.toNat + 1)) / (1 - r) else 0) := by
  have hconv := hasDTConv_of_rightSided
    (x := rightGeometric r) (h := (dtStep : DTSignal ℝ)) (a := 0) (b := 0)
    (fun k hk => by simp [rightGeometric, not_le.mpr hk])
    (fun k hk => by simp [dtStep, not_le.mpr hk])
  intro n
  have hn := hconv n
  dsimp only at hn
  rw [sub_zero] at hn
  convert hn using 1
  dsimp only
  split_ifs with h0
  · let m := n.toNat
    have hm : (m : ℤ) = n := Int.toNat_of_nonneg h0
    have hsum : (∑ k ∈ Finset.Icc (0 : ℤ) n,
        rightGeometric r k * (dtStep (n - k) : ℝ)) =
        ∑ k ∈ Finset.range (m + 1), r ^ k := by
      have hbij : Finset.Icc (0 : ℤ) n = (Finset.range (m + 1)).map Nat.castEmbedding := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
        constructor
        · rintro ⟨hk0, hkn⟩
          exact ⟨k.toNat, by omega, Int.toNat_of_nonneg hk0⟩
        · rintro ⟨j, hj, rfl⟩
          omega
      rw [hbij, Finset.sum_map]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp [rightGeometric, dtStep, show (k : ℤ) ≤ n by omega]
    rw [hsum, geom_sum_eq hr (m + 1)]
    have hneg : (1 - r ^ (m + 1)) / (1 - r) = (r ^ (m + 1) - 1) / (r - 1) := by
      field_simp [sub_ne_zero.mpr hr, sub_ne_zero.mpr hr.symm]
      ring
    exact hneg
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Self-convolution of a causal geometric sequence yields a linearly weighted exponential. -/
theorem hasDTConv_rightGeometric_self (r : ℝ) :
    HasDTConv (rightGeometric r) (rightGeometric r)
      (fun n => if 0 ≤ n then (n + 1 : ℝ) * r ^ n.toNat else 0) := by
  have hconv := hasDTConv_of_rightSided
    (x := rightGeometric r) (h := rightGeometric r) (a := 0) (b := 0)
    (fun k hk => by simp [rightGeometric, not_le.mpr hk])
    (fun k hk => by simp [rightGeometric, not_le.mpr hk])
  intro n
  have hn := hconv n
  dsimp only at hn
  rw [sub_zero] at hn
  convert hn using 1
  dsimp only
  split_ifs with h0
  · have hcongr : (∑ k ∈ Finset.Icc (0 : ℤ) n,
        rightGeometric r k * rightGeometric r (n - k)) =
        ∑ _k ∈ Finset.Icc (0 : ℤ) n, r ^ n.toNat := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hmem := Finset.mem_Icc.mp hk
      have hsub : 0 ≤ n - k := by omega
      simp only [rightGeometric, hmem.1, hsub, ↓reduceIte, ← pow_add]
      congr 1
      omega
    have hcast : ((n + 1).toNat : ℝ) = n + 1 := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ n + 1)
    rw [hcongr, Finset.sum_const, Int.card_Icc, sub_zero, nsmul_eq_mul, hcast]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private theorem geom_diff_sum (a b : ℝ) (m : ℕ) :
    (a - b) * ∑ k ∈ Finset.range (m + 1), a ^ k * b ^ (m - k) = a ^ (m + 1) - b ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hshift : ∑ k ∈ Finset.range (m + 1), a ^ k * b ^ (m + 1 - k) =
        b * ∑ k ∈ Finset.range (m + 1), a ^ k * b ^ (m - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
      ring
    rw [hshift, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ih, Nat.sub_self, pow_zero, mul_one]
    ring

/-- Convolution of two causal geometric sequences with distinct bases. -/
theorem hasDTConv_rightGeometric_distinct {a b : ℝ} (hab : a ≠ b) :
    HasDTConv (rightGeometric a) (rightGeometric b)
      (fun n => if 0 ≤ n then (a ^ (n.toNat + 1) - b ^ (n.toNat + 1)) / (a - b) else 0) := by
  have hconv := hasDTConv_of_rightSided
    (x := rightGeometric a) (h := rightGeometric b) (a := 0) (b := 0)
    (fun k hk => by simp [rightGeometric, not_le.mpr hk])
    (fun k hk => by simp [rightGeometric, not_le.mpr hk])
  intro n
  have hn := hconv n
  dsimp only at hn
  rw [sub_zero] at hn
  convert hn using 1
  dsimp only
  split_ifs with h0
  · let m := n.toNat
    have hm : (m : ℤ) = n := Int.toNat_of_nonneg h0
    have hsum : (∑ k ∈ Finset.Icc (0 : ℤ) n,
        rightGeometric a k * rightGeometric b (n - k)) =
        ∑ k ∈ Finset.range (m + 1), a ^ k * b ^ (m - k) := by
      have hbij : Finset.Icc (0 : ℤ) n = (Finset.range (m + 1)).map Nat.castEmbedding := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
        constructor
        · rintro ⟨hk0, hkn⟩
          exact ⟨k.toNat, by omega, Int.toNat_of_nonneg hk0⟩
        · rintro ⟨j, hj, rfl⟩
          omega
      rw [hbij, Finset.sum_map]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hsub : 0 ≤ n - (k : ℤ) := by omega
      have htoNat : (n - (k : ℤ)).toNat = m - k := by omega
      simp only [rightGeometric, Nat.castEmbedding_apply, Int.natCast_nonneg, hsub,
        ↓reduceIte, Int.toNat_natCast, htoNat]
    rw [hsum, div_eq_iff (sub_ne_zero.mpr hab), mul_comm, geom_diff_sum]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Self-convolution of a length-`m` rectangular pulse gives a discrete triangle. -/
theorem hasDTConv_dtPulse_self (m : ℕ) :
    HasDTConv (dtPulse m) (dtPulse m)
      (fun n => if 0 ≤ n ∧ n < m then (n + 1 : ℝ)
        else if (m : ℤ) ≤ n ∧ n < 2 * (m : ℤ) - 1 then (2 * (m : ℝ) - 1 - n) else 0) := by
  have hconv := hasDTConv_of_rightSided
    (x := dtPulse m) (h := dtPulse m) (a := 0) (b := 0)
    (fun k hk => by simp [dtPulse, not_le.mpr hk])
    (fun k hk => by simp [dtPulse, not_le.mpr hk])
  intro n
  have hn := hconv n
  dsimp only at hn
  rw [sub_zero] at hn
  convert hn using 1
  have hsum : (∑ k ∈ Finset.Icc (0 : ℤ) n, dtPulse m k * dtPulse m (n - k)) =
      ∑ k ∈ (Finset.Icc (0 : ℤ) n).filter (fun k => k < (m : ℤ) ∧ n - (m : ℤ) < k), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hmem := Finset.mem_Icc.mp hk
    simp only [dtPulse, Finset.mem_Ico]
    by_cases hk1 : k < (m : ℤ) <;> by_cases hk2 : n - (m : ℤ) < k
    · simp [hmem.1, hmem.2, hk1, hk2, show n - k < m by omega]
    · simp [hk1, hk2, show ¬ n - k < m by omega]
    · simp [hk1, hk2]
    · simp [hk1, hk2]
  rw [hsum]
  have hflt : (Finset.Icc (0 : ℤ) n).filter (fun k => k < (m : ℤ) ∧ n - (m : ℤ) < k) =
      Finset.Icc (max 0 (n - m + 1)) (min n (m - 1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hflt, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  dsimp only
  split_ifs with h1 h2
  · have hcast : ((n + 1).toNat : ℝ) = n + 1 := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ n + 1)
    rw [show min n (m - 1) + 1 - max 0 (n - m + 1) = n + 1 by omega, hcast]
  · have hcast : ((2 * (m : ℤ) - 1 - n).toNat : ℝ) = 2 * (m : ℝ) - 1 - n := by
      have h' : ((2 * (m : ℤ) - 1 - n).toNat : ℤ) = 2 * (m : ℤ) - 1 - n :=
        Int.toNat_of_nonneg (by omega)
      exact_mod_cast h'
    rw [show min n (m - 1) + 1 - max 0 (n - m + 1) = 2 * (m : ℤ) - 1 - n by omega, hcast]
  · have hempty : min n (m - 1) + 1 - max 0 (n - m + 1) ≤ 0 := by omega
    rw [Int.toNat_of_nonpos hempty, Nat.cast_zero]

end Examples

end SignalProcessingLib
