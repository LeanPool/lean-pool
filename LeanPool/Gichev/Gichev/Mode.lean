/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Coordinates

/-!
# The first nonzero angular mode
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division
open Real Angular.Cartesian
open Angular (Coeff mode wave radialPart harmonic q signed_path along base_endpoint)
variable {n : ℕ} {f : Form} {A : Fin n → Coeff} {j : Fin n}

/-- Signed geodesic distance and azimuth in a frame with its pole at the zero. -/
def polarPoint (s t : ℝ) : Triple ℝ := ![sin s * cos t, sin s * sin t, cos s]

theorem polar_eq (s t : ℝ) :
    polarPoint s t = point (cos s) (if 0 ≤ sin s then t else t + π) := by
  have hr : Angular.radius (cos s) = |sin s| := by
    rw [Angular.radius, ← eq_sub_iff_add_eq.mpr (sin_sq_add_cos_sq s), sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ sin s
  · simp [polarPoint, point, hr, hs, abs_of_nonneg hs]
  · simp [polarPoint, point, hr, hs, abs_of_neg (not_le.mp hs)]

theorem polar_eval (h : Represents n f A) (s t : ℝ) :
    eval (polarPoint s t) f = wave A 1 (radialPart 1 (sin s) (cos s)) t := by
  rw [polar_eq, h _ ⟨neg_one_le_cos s, cos_le_one s⟩]
  exact congrFun (signed_path A t) s

/-- At least one of the cosine and sine coefficients is nonzero. -/
def active (a : Coeff) := a.a ≠ 0 ∨ a.b ≠ 0
/-- The first active angular mode in order of increasing frequency. -/
def First (A : Fin n → Coeff) (j : Fin n) :=
  active (A j) ∧ ∀ i, active (A i) → j.val ≤ i.val

theorem inactive {a : Coeff} (h : ¬active a) (k : ℕ) (t : ℝ) : mode a k t = 0 := by
  unfold active at h
  push Not at h
  simp [mode, h]

theorem first_exists (hf : Harmonic n f) (hn : f ≠ 0) (h : Represents n f A) :
    ∃ j, First A j := by
  classical
  let S := univ.filter (fun i => active (A i))
  have hs : S.Nonempty := by
    by_contra he
    have hz (i) : ¬active (A i) := fun hi => he ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    apply hn
    apply ext_sphere hf.1 (isHomogeneous_zero _ _ _)
    intro z hZ t
    rw [h _ hZ, map_zero, Angular.harmonic, wave]
    exact sum_eq_zero fun i _ => by rw [inactive (hz i), mul_zero]
  obtain ⟨i, hi, hmin⟩ := exists_min_image S Fin.val hs
  exact ⟨i, (mem_filter.mp hi).2, fun j hj => hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩

/-- Angular expansion with the common radial power of the leading mode removed. -/
def profile (A : Fin n → Coeff) (j : Fin n) (s t : ℝ) :=
  ∑ i, sin s ^ (i.val - j.val) * (q i).eval (cos s) * mode (A i) (i.val + 1) t

theorem profile_eq (h : Represents n f A) (hj : First A j) (s t : ℝ) :
    eval (polarPoint s t) f = sin s ^ (j.val + 1) * profile A j s t := by
  rw [polar_eval h, profile, mul_sum, wave]
  apply sum_congr rfl
  intro i _
  by_cases hi : active (A i)
  · have hh : i.val + 1 = j.val + 1 + (i.val - j.val) := by have := hj.2 _ hi; omega
    unfold radialPart
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← hh]
  · simp [inactive hi, radialPart]

theorem profile_zero (hj : First A j) (t : ℝ) :
    profile A j 0 t = (q j).eval 1 * mode (A j) (j.val + 1) t := by
  rw [profile, sum_eq_single j]
  · simp
  · intro i _ hi
    by_cases h : active (A i)
    · have hlt : j.val < i.val := lt_of_le_of_ne (hj.2 _ h) (mt Fin.ext (Ne.symm hi))
      simp [zero_pow (Nat.sub_pos_of_lt hlt).ne']
    · simp [inactive h]
  · simp

theorem profile_cont (A : Fin n → Coeff) (j : Fin n) :
    Continuous (Function.uncurry (profile A j)) := by
  unfold Function.uncurry profile
  apply continuous_finsetSum
  intro i _
  exact (((continuous_sin.comp continuous_fst).pow _).mul
    ((q i).continuous.comp (continuous_cos.comp continuous_fst))).mul
    ((Angular.continuous_mode _ _).comp continuous_snd)

theorem mode_nonzero {a : Coeff} (h : active a) (k : ℕ) (hk : k ≠ 0) :
    ∃ t, mode a k t ≠ 0 := by
  rcases h with ha|hb
  · exact ⟨0, by simpa [mode] using ha⟩
  · exact ⟨π / 2 / k, by simpa [mode, mul_div_cancel₀ _ (show (k : ℝ) ≠ 0 by positivity)] using hb⟩

theorem angle_unit (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t, cos t = x ∧ sin t = y := by
  let c : ℂ := ⟨x, y⟩
  have hc : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change √(x * x + y * y) = 1
    rw [show x * x + y * y = 1 by nlinarith, sqrt_one]
  exact ⟨c.arg, by simpa only [hc, one_mul] using Complex.norm_mul_cos_arg c,
    by simpa only [hc, one_mul] using Complex.norm_mul_sin_arg c⟩

/-- The rescaled chart polynomial along a spherical ray, extended by its monomial formula. -/
def radialLimit (n : ℕ) (f : Form) (t s : ℝ) :=
  cos s ^ n * blow (translated 0 f) (orderAt 0 f) (sin s) (cos t / cos s) (sin t / cos s)

theorem radial_cont (n : ℕ) (f : Form) (t : ℝ) : ContinuousAt (radialLimit n f t) 0 :=
  (continuous_cos.continuousAt.pow _).mul
    (blow_cont _ _ continuous_sin.continuousAt
      (continuousAt_const.div continuous_cos.continuousAt (by simp))
      (continuousAt_const.div continuous_cos.continuousAt (by simp)))

theorem profile_rel (hf : Harmonic n f) (h : Represents n f A) (hj : First A j) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), sin s ≠ 0 ∧
      sin s ^ orderAt 0 f * radialLimit n f t s = sin s ^ (j.val + 1) * profile A j s t := by
  have hc : ∀ᶠ s in 𝓝 (0 : ℝ), cos s ≠ 0 := continuous_cos.continuousAt.eventually_ne (by simp)
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds pi_pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hs hπ hpos
  refine ⟨(sin_pos_of_pos_of_lt_pi hpos hπ).ne', ?_⟩
  have he : polarPoint s t = cos s • affine
      ((0 : Point).1 + sin s * (cos t / cos s), (0 : Point).2 + sin s * (sin t / cos s)) := by
    funext i; fin_cases i <;> simp [polarPoint, affine] <;> field_simp
  rw [← profile_eq h hj, he, hf.1.eval_smul, radialLimit, mul_left_comm, blow_eq (starts_at 0 f),
    at_translate]
  rfl

theorem order_first (hf : Harmonic n f) (hn : f ≠ 0) (h : Represents n f A) (hj : First A j) :
    orderAt 0 f = j.val + 1 := by
  have hc (t : ℝ) : ContinuousAt (fun s => profile A j s t) 0 :=
    ((profile_cont A j).comp (continuous_id.prodMk continuous_const)).continuousAt
  have cs : ContinuousAt sin 0 := continuous_sin.continuousAt
  apply le_antisymm
  · obtain ⟨t, ht⟩ := mode_nonzero hj.1 (j.val + 1) (by omega)
    apply powers_le (radial_cont n f t) (hc t) cs sin_zero (profile_rel hf h hj t)
    rw [profile_zero hj]
    exact mul_ne_zero (base_endpoint _ _) ht
  · obtain ⟨x, y, hxy, he⟩ := blow_not_zero (starts_at 0 f) (at_order hf.1 hn 0)
    obtain ⟨t, rfl, rfl⟩ := angle_unit x y hxy
    apply powers_le (hc t) (radial_cont n f t) cs sin_zero
      ((profile_rel hf h hj t).mono fun _ hh => ⟨hh.1, hh.2.symm⟩)
    simpa [radialLimit] using he

end ForgetDB.Harmonics.Signed.Gichev
