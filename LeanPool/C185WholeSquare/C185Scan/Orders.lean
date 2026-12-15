/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Scan.FiniteBound

/-! A finite four-degree certificate suffices for the original fixed collar.
The coefficients of that certificate are not postulated to be universal:
they are inputs from any verified finite cylinder expansion. -/

@[expose] public section

noncomputable section
open Filter C185Square MeasureTheory
open scoped Topology
namespace C185Scan

/-- Divide each mass `p n` by the scale `s n` to the power `d`. -/
def normAt (s p : ℕ → ℝ) (d : ℕ) : ℕ → ℝ := fun n => p n / (s n)^d

/-- A positive leading rate through order four, or a vanishing fourth-order rate. -/
structure FourOrder (s p : ℕ → ℝ) (d : ℕ) where
  lo : 1 ≤ d
  hi : d ≤ 5
  /-- The limiting coefficient at the normalization order `min d 4`. -/
  rate : ℝ
  leading : Tendsto (normAt s p (min d 4)) atTop (𝓝 rate)
  positive : d ≤ 4 → 0 < rate
  vanish : d = 5 → rate = 0

theorem norm_transfer {s p : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0)) {i j : ℕ} (hij : i < j) {b : ℝ}
    (h : Tendsto (normAt s p j) atTop (𝓝 b)) :
    Tendsto (normAt s p i) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => (s n)^(j-i)) atTop (𝓝 0) := by
    simpa [zero_pow (show j-i ≠ 0 by omega)] using h0.pow (j-i)
  have hh := h.mul hz
  rw [mul_zero] at hh
  convert hh using 1
  funext n
  unfold normAt
  have ep : (s n)^j = (s n)^i * (s n)^(j-i) := by rw [← pow_add]; congr 1; omega
  rw [ep]
  field_simp [pow_ne_zero _ (hs n).ne']

theorem FourOrder.lower_vanish {s p : ℕ → ℝ} {d i : ℕ} (O : FourOrder s p d)
    (hs : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0)) (hi : i < d) :
    Tendsto (normAt s p i) atTop (𝓝 0) := by
  have hdhi := O.hi
  have hle : i≤min d 4 := by omega
  rcases lt_or_eq_of_le hle with hlt|he
  · exact norm_transfer hs h0 hlt O.leading
  · have h5 : d=5 := by omega
    simpa [he,O.vanish h5] using O.leading

theorem order_antitone_scan {s p q : ℕ → ℝ} {i j : ℕ} (P : FourOrder s p i)
    (Q : FourOrder s q j) (hs : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (h : ∀ n, q n ≤ p n) : i≤j := by
  by_contra! hij
  have h4 : j≤4 := by have := P.hi; omega
  have hq : Tendsto (normAt s q j) atTop (𝓝 Q.rate) := by
    simpa [min_eq_left h4] using Q.leading
  have hp := P.lower_vanish hs h0 hij
  have hr : Q.rate ≤ 0 := le_of_tendsto_of_tendsto' hq hp
    (fun n => div_le_div_of_nonneg_right (h n) (pow_nonneg (hs n).le _))
  exact (Q.positive h4).not_ge hr

theorem equal_step_before_five (d : ℕ → ℕ) (hmono : Monotone d)
    (hlo : 1 ≤ d 0) (hhi : d 5 ≤ 5) : ∃ i ≤ 4, d i = d (i+1) := by
  by_contra! h
  have hh (i) (hi : i≤4) : d i < d (i+1) := lt_of_le_of_ne (hmono (by omega)) (h i hi)
  have e₀ := hh 0 (by decide)
  have e₁ := hh 1 (by decide)
  have e₂ := hh 2 (by decide)
  have e₃ := hh 3 (by decide)
  have e₄ := hh 4 (by decide)
  norm_num at e₀ e₁ e₂ e₃ e₄
  omega

/-- Consecutive common finite orders really propagate to every larger fixed
radius, since each added pair gains a factor of the width. -/
theorem radial_leading_persists {L : ℕ} (u : Cell L) (a m : ℕ) (hm : a + 1 ≤ m)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (T : C185Physical.LinearTail μ c r) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0)) {d : ℕ} {b b' : ℝ}
    (ha : Tendsto (normAt s (fun n => collaredMass u a a μ (s n)) d) atTop (𝓝 b))
    (ha' : Tendsto (normAt s (fun n => collaredMass u (a + 1) (a + 1) μ (s n)) d) atTop (𝓝 b')) :
    Tendsto (normAt s (fun n => collaredMass u m m μ (s n)) d) atTop (𝓝 b') := by
  let f (k : ℕ) := normAt s (fun n => collaredMass u k k μ (s n)) d
  have hh : Tendsto (fun n => (((m-(a+1) : ℕ) : ℝ)*4*c) * (s n * f a n)) atTop (𝓝 0) := by
    simpa using (h0.mul ha).const_mul (((m-(a+1) : ℕ) : ℝ)*4*c)
  have hdiff : Tendsto (fun n => f (a+1) n-f m n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact Eventually.of_forall fun n => sub_nonneg.mpr
        (div_le_div_of_nonneg_right (collared_antitone u μ (s n) hm hm) (pow_nonneg (hs n).le _))
    · filter_upwards [h0.eventually_lt_const T.radius] with n hn
      have z := radial_extra_gap u a m hm μ (s n)
      have hactive := active_mass_bound T (hs n).le hn.le
      have hA : 0≤collaredMass u a a μ (s n) := measureReal_nonneg
      have zz := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show 2*(oneBlock 1 μ).real (active (s n)) ≤ 4*(c*s n) by linarith) hA)
        (Nat.cast_nonneg (m-(a+1)))
      have z' := div_le_div_of_nonneg_right (z.trans zz) (pow_nonneg (hs n).le d)
      unfold f normAt
      rw [← sub_div]
      convert z' using 1
      ring
  have hlim := ha'.sub hdiff
  rw [sub_zero] at hlim
  convert hlim using 1
  funext n
  change f m n = f (a+1) n - (f (a+1) n-f m n)
  ring

/-- If the four-term cylinder classification is supplied and the radius-eight
cylinder is boundary-rare, then radius seven already has a finite fourth-order
rate. This is derived by finite monotonicity plus the actual screening inequality. -/
theorem seven_rate_of_eight {L : ℕ} (u : Cell L)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (T : C185Physical.LinearTail μ c r) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0)) (d : ℕ → ℕ)
    (O : ∀ k, FourOrder s (fun n => collaredMass u k k μ (s n)) (d k))
    {β : ℝ} (h8 : Tendsto (normAt s (fun n => collaredMass u 8 8 μ (s n)) 4) atTop (𝓝 β)) :
    ∃ α : ℝ, Tendsto (normAt s (fun n => collaredMass u 7 7 μ (s n)) 4) atTop (𝓝 α) := by
  have hm : Monotone d := by
    intro k l kl
    exact order_antitone_scan (O k) (O l) hs h0 (fun n => collared_antitone u μ (s n) kl kl)
  obtain ⟨a,ha,he⟩ := equal_step_before_five d hm (O 0).lo (O 5).hi
  by_cases hA : d a≤4
  · have hB : d (a+1)≤4 := he ▸ hA
    have hL : Tendsto (normAt s (fun n => collaredMass u a a μ (s n)) (d a)) atTop (𝓝 (O
      a).rate) := by
      simpa [min_eq_left hA] using (O a).leading
    have hR : Tendsto (normAt s (fun n => collaredMass u (a+1) (a+1) μ (s n)) (d a)) atTop (𝓝
      (O (a+1)).rate) := by
      rw [he]
      simpa [min_eq_left hB] using (O (a+1)).leading
    have hP := radial_leading_persists u a 8 (by omega) T hs h0 hL hR
    have hd : d a=4 := by
      by_contra! h
      have hh := norm_transfer hs h0 (show d a<4 by omega) h8
      exact (O (a+1)).positive hB |>.ne' (tendsto_nhds_unique hP hh)
    refine ⟨(O (a+1)).rate, ?_⟩
    rw [← hd]
    exact radial_leading_persists u a 7 (by omega) T hs h0 hL hR
  · have hh : d 7=5 := by have := hm (show a≤7 by omega); have := (O 7).hi; omega
    refine ⟨0,?_⟩
    simpa [hh,(O 7).vanish hh] using (O 7).leading

end C185Scan
