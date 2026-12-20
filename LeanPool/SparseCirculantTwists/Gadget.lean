/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Base101

/-! A finite certificate for the transmission of a negative Fourier mode.
Each ordinary jump pair is represented once by a positive integer. -/

@[expose] public section

noncomputable section
namespace Twist.Gadget

/-- Cosine of the phase associated with index `x` on a cycle of length `b`. -/
def wave (b x : ℕ) : ℝ := Real.cos (2 * Real.pi * x / b)

/-- Fourier energy score for twist `p` and mode `k` with jump set `J`. -/
def score (b : ℕ) (J : Finset ℕ) (p k : ℕ) : ℝ :=
  ∑ a ∈ J, wave b (a * p) * (1 - wave b (a * k))

/-- Sum of the squared jump lengths. -/
def moment (J : Finset ℕ) : ℝ := ∑ a ∈ J, (a : ℝ) ^ 2

/-- A pivot r, a common quadratic budget B, and a strict test on the b−1 digits.
One may reduce p modulo b and choose k and s in [0, b). -/
structure Robust (b r : ℕ) (B : ℝ) (J : Finset ℕ) : Prop where
  base : 1 < b
  budget : 0 < B
  unit : Nat.Coprime r b
  pivot : r ∈ J
  small : ∀ a ∈ J, 0 < a ∧ 2 * a < b
  room : 20 * moment J + B * (r : ℝ) ^ 2 ≤ B * (b : ℝ) ^ 2
  test : ∀ p : ℕ, ¬ b ∣ p → ∃ k s : ℕ, r * k ≡ s [MOD b] ∧
    score b J p k + B * ((s : ℝ) / b) ^ 2 < 0

variable {b c r u : ℕ} {B : ℝ} {J K : Finset ℕ}

theorem wave_cast (b : ℕ) [NeZero b] (w : ℕ) :
    Real.cos (angle (w : ZMod b)) = wave b w := by
  have hn : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hd : (↑(w % b) : ℝ) + (b : ℝ) * ↑(w / b) = (w : ℝ) := by exact_mod_cast Nat.mod_add_div w b
  unfold wave
  rw [← Real.cos_add_nat_mul_two_pi _ (w / b)]
  unfold angle
  rw [ZMod.val_natCast]
  congr 1
  rw [show (↑(w % b) : ℝ) = (w : ℝ) - b * ↑(w / b) by linarith only [hd]]
  field_simp
  ring

theorem wave_congr {x y : ℕ} (hb : 0 < b) (h : x ≡ y [MOD b]) :
    wave b x = wave b y := by
  let : NeZero b := ⟨hb.ne'⟩
  rw [← wave_cast, ← wave_cast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h]

theorem score_congr {p q k l : ℕ} (hb : 0 < b) (hp : p ≡ q [MOD b]) (hk : k ≡ l [MOD b]) :
    score b J p k = score b J q l := by
  apply Finset.sum_congr rfl
  intro a _
  rw [wave_congr hb (hp.mul_left a), wave_congr hb (hk.mul_left a)]

theorem score_le (b : ℕ) (J : Finset ℕ) (p k : ℕ) :
    score b J p k ≤ 20 * moment J * ((k : ℝ) / b) ^ 2 := by
  unfold score moment
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  refine le_trans (mul_le_of_le_one_left
    (sub_nonneg.mpr (Real.cos_le_one _)) (Real.cos_le_one _)) ?_
  unfold wave
  have ht := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ↑(a * k : ℕ) / b)
  refine le_trans (show 1 - Real.cos (2 * Real.pi * ↑(a * k : ℕ) / b) ≤
    (2 * Real.pi * ↑(a * k : ℕ) / b) ^ 2 / 2 by linarith only [ht]) ?_
  calc
    _ = Real.pi ^ 2 * (2 * (a : ℝ) ^ 2 * ((k : ℝ) / b) ^ 2) := by push_cast; ring
    _ ≤ 10 * (2 * (a : ℝ) ^ 2 * ((k : ℝ) / b) ^ 2) :=
      mul_le_mul_of_nonneg_right hpi (by positivity)
    _ = _ := by ring

/-- Combine two digit sets by scaling their jumps into a product of the two bases. -/
def join (b u : ℕ) (J K : Finset ℕ) : Finset ℕ :=
  J.image (· * u) ∪ K.image (· * b)

private theorem left_ne (h : Robust b r B J) (hu : Nat.Coprime u b) :
    Disjoint (J.image (· * u)) (K.image (· * b)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hy
  have he : b ∣ a * u := ⟨d, hd.symm.trans (Nat.mul_comm d b)⟩
  have hle := Nat.le_of_dvd (h.small a ha).1 (hu.symm.dvd_of_dvd_mul_right he)
  have := (h.small a ha).2
  omega

private theorem inj (hn : 0 < b) : Function.Injective (fun a : ℕ => a * b) :=
  fun _ _ he => Nat.eq_of_mul_eq_mul_right hn he

theorem card_join (h : Robust b r B J) (g : Robust c u B K) (hu : Nat.Coprime u b) :
    (join b u J K).card = J.card + K.card := by
  rw [join, Finset.card_union_of_disjoint (left_ne h hu),
    Finset.card_image_of_injective _ (inj (g.small u g.pivot).1),
    Finset.card_image_of_injective _ (inj (by have := h.base; omega))]

theorem moment_join (h : Robust b r B J) (g : Robust c u B K) (hu : Nat.Coprime u b) :
    moment (join b u J K) = moment J * (u : ℝ) ^ 2 + moment K * (b : ℝ) ^ 2 := by
  unfold moment
  rw [join, Finset.sum_union (left_ne h hu),
    Finset.sum_image (inj (g.small u g.pivot).1).injOn,
    Finset.sum_image (inj (by have := h.base; omega)).injOn, Finset.sum_mul, Finset.sum_mul]
  simp only [Nat.cast_mul, mul_pow]

private theorem wave_scale (hb : 0 < b) (hc : 0 < c) (a p : ℕ) :
    wave (b * c) (a * b * p) = wave c (a * p) := by
  have h1 : (b : ℝ) ≠ 0 := by positivity
  have h2 : (c : ℝ) ≠ 0 := by positivity
  unfold wave
  congr 1
  push_cast
  field_simp

theorem score_join (h : Robust b r B J) (g : Robust c u B K) (hu : Nat.Coprime u b) (p k : ℕ) :
    score (b * c) (join b u J K) p k = score (b * c) J (u * p) (u * k) + score c K p k := by
  have hb : 0 < b := Nat.lt_trans Nat.zero_lt_one h.base
  have hc : 0 < c := Nat.lt_trans Nat.zero_lt_one g.base
  unfold score
  rw [join, Finset.sum_union (left_ne h hu),
    Finset.sum_image (inj (g.small u g.pivot).1).injOn, Finset.sum_image (inj hb).injOn]
  congr 1
  · simp only [Nat.mul_assoc]
  · simp only [wave_scale hb hc]

private theorem restrict_score (hb : 0 < b) (hc : 0 < c) (p k : ℕ) :
    score (b * c) J (c * p) (c * k) = score b J p k := by
  rw [Nat.mul_comm b c]
  unfold score
  simp only [← Nat.mul_assoc, wave_scale hc hb]

private theorem preimage (hb : 0 < b) (hu : Nat.Coprime u b) (z : ℕ) :
    ∃ k : ℕ, u * k ≡ z [MOD b] := by
  let : NeZero b := ⟨hb.ne'⟩
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime u b).mpr hu
  refine ⟨((↑v⁻¹ : ZMod b) * ↑z).val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hv, ← mul_assoc, Units.mul_inv, one_mul]

private theorem lift_test (h : Robust b r B J) (g : Robust c u B K)
    (hu : Nat.Coprime u b) (p : ℕ) (hp : ¬ b * c ∣ p) :
    ∃ k s : ℕ, r * u * k ≡ s [MOD b * c] ∧
      score (b * c) (join b u J K) p k + B * ((s : ℝ)/↑(b * c : ℕ)) ^ 2 < 0 := by
  have hb : 0 < b := Nat.lt_trans Nat.zero_lt_one h.base
  have hc : 0 < c := Nat.lt_trans Nat.zero_lt_one g.base
  have hbc := Nat.mul_pos hb hc
  by_cases hd : c ∣ p
  · obtain ⟨v, rfl⟩ := hd
    have hv : ¬ b ∣ u * v := by
      intro he
      obtain ⟨w, hw⟩ := hu.symm.dvd_of_dvd_mul_left he
      exact hp ⟨w, by rw [hw]; ring⟩
    obtain ⟨q, s, hq, hn⟩ := h.test _ hv
    obtain ⟨l, hl⟩ := preimage hb hu q
    refine ⟨c * l, c * s, ?_, ?_⟩
    · rw [show r * u * (c * l) = c * (r * (u * l)) by ring, Nat.mul_comm b c]
      exact ((hl.mul_left r).trans hq).mul_left' c
    rw [score_join h g hu, Nat.mul_left_comm u c, Nat.mul_left_comm u c l,
      restrict_score hb hc, score_congr hb (Nat.ModEq.refl (u * v)) hl]
    have hz : score c K (c * v) (c * l) = 0 := by
      have hm : c * l ≡ 0 [MOD c] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      rw [score_congr hc (Nat.ModEq.refl (c * v)) hm]
      simp [score, wave]
    rw [hz, add_zero, Nat.cast_mul, Nat.cast_mul, show (c : ℝ) * s / (b * c) = s / (b : ℝ) by
      have : (c : ℝ) ≠ 0 := by positivity
      have : (b : ℝ) ≠ 0 := by positivity
      field_simp]
    exact hn
  · obtain ⟨q, s, hq, hn⟩ := g.test p hd
    obtain ⟨k, hk⟩ := preimage hbc (hu.mul_right g.unit) s
    have hk' : k ≡ q [MOD c] := by
      have he := (hk.of_dvd (dvd_mul_left c b)).trans hq.symm
      have ht := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
      rw [Nat.cast_mul, Nat.cast_mul] at ht
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
        (((ZMod.isUnit_iff_coprime u c).mpr g.unit).mul_left_cancel ht)
    refine ⟨k, r * s, by rw [Nat.mul_assoc]; exact hk.mul_left r, ?_⟩
    rw [score_join h g hu, score_congr hbc (Nat.ModEq.refl (u * p)) hk,
      score_congr hc (Nat.ModEq.refl p) hk']
    have bound := score_le (b * c) J (u * p) s
    have ht := mul_le_mul_of_nonneg_right h.room (sq_nonneg ((s : ℝ)/↑(b * c : ℕ)))
    have e1 : ((↑(r * s : ℕ): ℝ)/↑(b * c : ℕ)) ^ 2 =
        (r : ℝ) ^ 2 * ((s : ℝ)/↑(b * c : ℕ)) ^ 2 := by rw [Nat.cast_mul, mul_div_assoc, mul_pow]
    have e2 : B * (b : ℝ) ^ 2 * ((s : ℝ)/↑(b * c : ℕ)) ^ 2 = B * ((s : ℝ) / c) ^ 2 := by
      have eb : (b : ℝ) ≠ 0 := by positivity
      have ec : (c : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul]
      field_simp
    rw [e1]
    rw [e2] at ht
    linarith only [ht, hn, bound]

theorem compose (h : Robust b r B J) (g : Robust c u B K)
    (hu : Nat.Coprime u b) (hr : Nat.Coprime r c) :
    Robust (b * c) (r * u) B (join b u J K) := by
  have hb : 0 < b := Nat.lt_trans Nat.zero_lt_one h.base
  have hc : 0 < c := Nat.lt_trans Nat.zero_lt_one g.base
  have hup := (g.small u g.pivot).1
  refine ⟨by nlinarith [h.base, g.base], h.budget,
    ((h.unit.mul_right hr).symm.mul_right (hu.mul_right g.unit).symm).symm,
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ h.pivot), ?_, ?_, lift_test h g hu⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hh|hh
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hh
      refine ⟨Nat.mul_pos (h.small a ha).1 hup, ?_⟩
      rw [← Nat.mul_assoc]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (h.small a ha).2 hup)
        (Nat.mul_le_mul_left b (by have := (g.small u g.pivot).2; omega))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hh
      refine ⟨Nat.mul_pos (g.small a ha).1 hb, ?_⟩
      rw [← Nat.mul_assoc, Nat.mul_comm b c]
      exact Nat.mul_lt_mul_of_pos_right (g.small a ha).2 hb
  · rw [moment_join h g hu, Nat.cast_mul, Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right h.room (sq_nonneg (u : ℝ)),
      mul_le_mul_of_nonneg_right g.room (sq_nonneg (b : ℝ))]

end Twist.Gadget
