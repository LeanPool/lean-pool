/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.KleinGordonDerivation.Localization.C19NonlinearTail
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Summable rotating profiles and certified spatial truncation

A pointwise estimate alone does not quantify the combined contribution of
infinitely many omitted sites. Dominate the profile by translated products
of three geometric series, then spend the second amplitude factor on the
distance to the omitted region. The truncation concerns a given infinite
profile, without asserting that a finite-domain evolution reproduces it.
-/

@[expose] public section

namespace KleinGordonFormal.Localization.Rotating

noncomputable section

open Filter Topology

private def steps (x z : Site) : ℕ :=
  max (x.1 - z.1).natAbs
    (max (x.2.1 - z.2.1).natAbs (x.2.2 - z.2.2).natAbs)

private theorem real_steps (x z : Site) :
    (steps x z : ℝ) = cellRadius x z := by
  have cast (a b : ℤ) : ((a - b).natAbs : ℝ) = |(a : ℝ) - b| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
  simp only [steps, cellRadius, Nat.cast_max, cast]

private theorem nearest (S : Finset Site) (hS : S.Nonempty) (x : Site) :
    ∃ z ∈ S, distanceTo S hS x = (steps x z : ℝ) := by
  obtain ⟨z, hz, heq⟩ := Finset.exists_mem_eq_inf' hS (cellRadius x)
  exact ⟨z, hz, heq.trans (real_steps x z).symm⟩

private def axisWeight (a i : ℤ) : ℝ := (9 / 10 : ℝ) ^ (i - a).natAbs

private theorem axis_nonneg (a i : ℤ) : 0 ≤ axisWeight a i := by
  unfold axisWeight
  positivity

private theorem axis_sum (a : ℤ) : HasSum (axisWeight a) 19 := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
    (by norm_num)
  have h₁ : HasSum (fun n : ℕ => axisWeight 0 n) 10 := by
    simpa [axisWeight] using (show HasSum (fun n : ℕ => (9 / 10 : ℝ) ^ n) 10 by
      convert hg using 1
      norm_num)
  have h₂ : HasSum (fun n : ℕ => axisWeight 0 (-(↑n + 1))) 9 := by
    have e (n : ℕ) : axisWeight 0 (-(↑n + 1)) = (9 / 10 : ℝ) ^ n * (9 / 10) := by
      unfold axisWeight
      rw [sub_zero, Int.natAbs_neg, ← Int.natCast_succ, Int.natAbs_natCast, pow_succ]
    simp_rw [e]
    convert hg.mul_right (9 / 10) using 1
    norm_num
  have h : HasSum (axisWeight 0) 19 := by
    rw [show (19 : ℝ) = 10 + 9 by norm_num]
    exact HasSum.of_nat_of_neg_add_one h₁ h₂
  change HasSum (fun x => (9 / 10 : ℝ) ^ (x - a).natAbs) 19
  simpa [Function.comp_def, axisWeight] using (Equiv.subRight a).hasSum_iff.mpr h

private def kernel (z x : Site) : ℝ :=
  axisWeight z.1 x.1 * (axisWeight z.2.1 x.2.1 * axisWeight z.2.2 x.2.2)

private theorem kernel_nonneg (z x : Site) : 0 ≤ kernel z x :=
  mul_nonneg (axis_nonneg _ _) (mul_nonneg (axis_nonneg _ _) (axis_nonneg _ _))

private theorem kernel_sum (z : Site) : HasSum (kernel z) 6859 := by
  have prod {α β : Type} {f : α → ℝ} {g : β → ℝ} {s t : ℝ}
      (hf : HasSum f s) (hg : HasSum g t) (pf : 0 ≤ f) (pg : 0 ≤ g) :
      HasSum (fun x : α × β => f x.1 * g x.2) (s * t) :=
    hf.mul hg (hf.summable.mul_of_nonneg hg.summable pf pg)
  have yz := prod (axis_sum z.2.1) (axis_sum z.2.2) (axis_nonneg _) (axis_nonneg _)
  rw [show (6859 : ℝ) = 19 * (19 * 19) by norm_num]
  exact prod (axis_sum z.1) yz (axis_nonneg _)
    (fun _ => mul_nonneg (axis_nonneg _ _) (axis_nonneg _ _))

private theorem decay_le_kernel (x z : Site) :
    (12 / 17 : ℝ) ^ steps x z ≤ kernel z x := by
  have hd : (x.1 - z.1).natAbs + ((x.2.1 - z.2.1).natAbs + (x.2.2 - z.2.2).natAbs)
      ≤ 3 * steps x z := by
    unfold steps
    omega
  unfold kernel axisWeight
  rw [← pow_add, ← pow_add]
  calc
    _ ≤ ((9 / 10 : ℝ) ^ 3) ^ steps x z :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (9 / 10 : ℝ) ^ (3 * steps x z) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd

private theorem envelope_sum (S : Finset Site) (B : ℝ) :
    HasSum (fun x => B * ∑ z ∈ S, kernel z x) (B * (S.card * 6859)) := by
  have h := hasSum_sum (s := S) (f := kernel) (a := fun _ => (6859 : ℝ))
    (fun z _ => kernel_sum z)
  simpa using h.mul_left B

/-- Any nonnegative profile with the C19 decay estimate is absolutely summable.
Overlaps in the translated envelopes only increase the upper bound. -/
theorem summable_of_cell_decay (p : Profile) (S : Finset Site) (hS : S.Nonempty)
    {B : ℝ} (hB : 0 ≤ B) (hp : ∀ x, 0 ≤ p x)
    (decay : ∀ (n : ℕ) (x : Site), (n : ℝ) ≤ distanceTo S hS x →
      p x ≤ B * (12 / 17 : ℝ) ^ n) :
    Summable p ∧ ∑' x, p x ≤ B * (S.card * 6859) := by
  have major (x : Site) : p x ≤ B * ∑ z ∈ S, kernel z x := by
    obtain ⟨z, hz, heq⟩ := nearest S hS x
    refine (decay _ x heq.ge).trans (mul_le_mul_of_nonneg_left ?_ hB)
    exact (decay_le_kernel x z).trans
      (Finset.single_le_sum (f := fun w => kernel w x) (fun w _ => kernel_nonneg w x) hz)
  have h := envelope_sum S B
  have hs := Summable.of_nonneg_of_le hp major h.summable
  exact ⟨hs, (hs.tsum_le_tsum major h.summable).trans_eq h.tsum_eq⟩

/-- Union of the closed coordinate boxes about the core, with shared sites
counted only once. At radius zero this retains precisely the core. -/
def coreWindow (S : Finset Site) (n : ℕ) : Finset Site :=
  S.biUnion fun z =>
    Finset.Icc (z.1 - (n : ℤ)) (z.1 + (n : ℤ)) ×ˢ
      (Finset.Icc (z.2.1 - (n : ℤ)) (z.2.1 + (n : ℤ)) ×ˢ
       Finset.Icc (z.2.2 - (n : ℤ)) (z.2.2 + (n : ℤ)))

theorem mem_coreWindow (S : Finset Site) (n : ℕ) (x : Site) :
    x ∈ coreWindow S n ↔ ∃ z ∈ S, cellRadius x z ≤ (n : ℝ) := by
  simp only [coreWindow, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc,
    ← real_steps, Nat.cast_le, steps]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  omega

private theorem far_of_outside (S : Finset Site) (hS : S.Nonempty)
    (n : ℕ) (x : Site) (hx : x ∉ coreWindow S n) :
    ((n + 1 : ℕ) : ℝ) ≤ distanceTo S hS x := by
  obtain ⟨z, hz, heq⟩ := nearest S hS x
  rw [heq, Nat.cast_le]
  by_contra! h
  apply hx
  apply (mem_coreWindow S n x).mpr
  refine ⟨z, hz, ?_⟩
  rw [← real_steps, Nat.cast_le]
  omega

private theorem square_summable (p : Profile) (hs : Summable p)
    (hp : ∀ x, 0 ≤ p x) {B : ℝ} (hb : ∀ x, p x ≤ B) :
    Summable (fun x => p x ^ 2) := by
  refine Summable.of_nonneg_of_le (fun x => sq_nonneg (p x)) ?_ (hs.mul_left B)
  intro x
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hb x) (hp x)

/-- The error in the squared norm over any finite observation region is
bounded by the exterior supremum times the full absolute sum. -/
theorem squared_truncation_error (p : Profile) (hp : ∀ x, 0 ≤ p x)
    (hs : Summable p) (hsq : Summable (fun x => p x ^ 2))
    (F : Finset Site) {b : ℝ} (hb : 0 ≤ b) (hout : ∀ x ∉ F, p x ≤ b) :
    0 ≤ (∑' x, p x ^ 2) - ∑ x ∈ F, p x ^ 2 ∧
    (∑' x, p x ^ 2) - ∑ x ∈ F, p x ^ 2 ≤ b * ∑' x, p x := by
  let kept (x : Site) := if x ∈ F then p x ^ 2 else 0
  have hk : HasSum kept (∑ x ∈ F, p x ^ 2) := by
    have h : HasSum kept (∑ x ∈ F, kept x) :=
      hasSum_sum_of_ne_finset_zero (fun x hx => by simp [kept, hx])
    rwa [Finset.sum_congr (s₂ := F) (g := fun x => p x ^ 2)
      rfl (fun x hx => by simp [kept, hx])] at h
  have hd := hsq.hasSum.sub hk
  constructor
  · apply hd.nonneg
    intro x
    by_cases hx : x ∈ F
    · simp [kept, hx]
    · simpa [kept, hx] using sq_nonneg (p x)
  · have hmul := hs.hasSum.mul_left b
    rw [← hd.tsum_eq, ← hmul.tsum_eq]
    refine hd.summable.tsum_le_tsum ?_ hmul.summable
    intro x
    by_cases hx : x ∈ F
    · simpa [kept, hx] using mul_nonneg hb (hp x)
    · simpa [kept, hx, sq] using mul_le_mul_of_nonneg_right (hout x hx) (hp x)

/-- Quantitative convergence for a fixed infinite profile on a sequence of
finite windows. The exponent starts at one because the window includes its boundary. -/
theorem window_convergence_of_cell_decay (p : Profile) (S : Finset Site) (hS : S.Nonempty)
    {B : ℝ} (hB : 0 ≤ B) (hp : ∀ x, 0 ≤ p x)
    (decay : ∀ (n : ℕ) (x : Site), (n : ℝ) ≤ distanceTo S hS x →
      p x ≤ B * (12 / 17 : ℝ) ^ n) :
    Summable p ∧ Summable (fun x => p x ^ 2) ∧
    (∀ n : ℕ, 0 ≤ (∑' x, p x ^ 2) - ∑ x ∈ coreWindow S n, p x ^ 2 ∧
      (∑' x, p x ^ 2) - ∑ x ∈ coreWindow S n, p x ^ 2 ≤
        6859 * S.card * B ^ 2 * (12 / 17 : ℝ) ^ (n + 1)) ∧
    Tendsto (fun n => ∑ x ∈ coreWindow S n, p x ^ 2) atTop (𝓝 (∑' x, p x ^ 2)) := by
  obtain ⟨hs, hsum⟩ := summable_of_cell_decay p S hS hB hp decay
  have bound (x : Site) : p x ≤ B := by
    obtain ⟨z, _, heq⟩ := nearest S hS x
    have hx : ((0 : ℕ) : ℝ) ≤ distanceTo S hS x := by
      rw [heq, Nat.cast_le]
      exact Nat.zero_le _
    simpa using decay 0 x hx
  have hsq := square_summable p hs hp bound
  let C : ℝ := 6859 * S.card * B ^ 2
  let err (n : ℕ) := (∑' x, p x ^ 2) - ∑ x ∈ coreWindow S n, p x ^ 2
  have est (n : ℕ) : 0 ≤ err n ∧ err n ≤ C * (12 / 17 : ℝ) ^ (n + 1) := by
    have ht : 0 ≤ B * (12 / 17 : ℝ) ^ (n + 1) := by positivity
    have h := squared_truncation_error p hp hs hsq (coreWindow S n) ht
      (fun x hx => decay _ x (far_of_outside S hS n x hx))
    refine ⟨h.1, h.2.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hsum ht).trans_eq ?_
    unfold C
    ring
  refine ⟨hs, hsq, est, ?_⟩
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 12 / 17)
    (by norm_num)
  have hlim : Tendsto (fun n : ℕ => C * (12 / 17 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using (hpow.mul_const (12 / 17)).const_mul C
  have he : Tendsto err atTop (𝓝 0) :=
    squeeze_zero (fun n => (est n).1) (fun n => (est n).2) hlim
  have ht := he.const_sub (∑' x, p x ^ 2)
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold err
  ring

/-- Integrated localization for the native three-layer update. No finite
support or summability assumption is imposed on the matter profile. -/
theorem native_rotating_integrated_tail (p r : Profile) (S : Finset Site) (hS : S.Nonempty)
    {θ Ω M : ℝ} (hFreq : 722 * (1 - Real.cos Ω) ≤ 317)
    (hr : ∀ y, 9 ≤ r y) (hp : ∀ y, 0 ≤ p y)
    (hM : ∀ y, r y * p y ≤ M)
    (hRecovered : ∀ y ∉ S, 336 ≤ (r y) ^ 2)
    (live : nativeUpdate (1 / 19) (phaseField p r (Real.cos (θ - Ω), Real.sin (θ - Ω)))
      (phaseField p r (Real.cos θ, Real.sin θ))
      (phaseField p r (Real.cos (θ + Ω), Real.sin (θ + Ω)))) :
    Summable p ∧ Summable (fun x => p x ^ 2) ∧
    (∀ n : ℕ, 0 ≤ (∑' x, p x ^ 2) - ∑ x ∈ coreWindow S n, p x ^ 2 ∧
      (∑' x, p x ^ 2) - ∑ x ∈ coreWindow S n, p x ^ 2 ≤
        6859 * S.card * (M / 9) ^ 2 * (12 / 17 : ℝ) ^ (n + 1)) ∧
    Tendsto (fun n => ∑ x ∈ coreWindow S n, p x ^ 2) atTop (𝓝 (∑' x, p x ^ 2)) := by
  let z := hS.choose
  have hM0 : 0 ≤ M := (mul_nonneg (le_trans (by norm_num) (hr z)) (hp z)).trans (hM z)
  exact window_convergence_of_cell_decay p S hS (div_nonneg hM0 (by norm_num : (0 : ℝ) ≤ 9))
    hp (native_rotating_nonlinear_tail p r S hS hFreq hr hp hM hRecovered live)

end

end KleinGordonFormal.Localization.Rotating
