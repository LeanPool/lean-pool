/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Basic.Defs
public import LeanPool.YuHalfStability.QStab.Cert.NatRat
public import LeanPool.YuHalfStability.QStab.Cert.Bernstein
public import LeanPool.YuHalfStability.QStab.Cert.BulkCheck
public import LeanPool.YuHalfStability.QStab.Cert.BulkData
public import LeanPool.YuHalfStability.QStab.Stage1.LowInfluence

/-!
# The bulk certificate ((C) Proposition `small`, program `small_noise.py`; blueprint C-A5)

`G > 0` on the feasible domain `𝒟`, by a kernel-checked branch-and-bound over boxes `[a₀,a₁] ×
[W₀,W₁]`
covering `0 ≤ a ≤ 9/10`, faithful to `refs/check/programs/small_noise.py`: clipping by `W ≥ a²`, the
convex caps
`1 - a + a²`, `a² + √(3(1-a)³)`, the positive root of `c'W² + (1 - c'a²)W - 1` (`c' = 1435/10000`),
rational upper
roots on a `2^{-40}` grid, exclusion by the low-influence cap (Bernstein bounds of `K_β` on 64
subintervals, with
`Kpoly_mono_beta`), and the monotone lower bound for `G` on accepted boxes. Kernel evaluation by
`decide`
(no `native_decide`); see `CERTIFICATES.md`.
-/

@[expose] public section

namespace QStab.Cert.Bulk

open QStab QStab.Cert

/-- A point `(a, W)` belongs to the box `[a₀, a₁] × [w₀, w₁]`. -/
def Box.mem (b : Box) (p : ℝ × ℝ) : Prop :=
  b.a0.val ≤ p.1 ∧ p.1 ≤ b.a1.val ∧ b.w0.val ≤ p.2 ∧ p.2 ≤ b.w1.val

@[simp] lemma one_val : one.val = 1 := by simp [one]
@[simp] lemma cst_val : cst.val = 1435 / 10000 := by simp [cst]
@[simp] lemma inv2c_val : inv2c.val = 10000 / 2870 := by simp [inv2c]
@[simp] lemma gainC_val : gainC.val = 15 / 128 := by simp [gainC]
@[simp] lemma lossC2_val : lossC2.val = 5 / 2048 := by simp [lossC2]
@[simp] lemma lossC3_val : lossC3.val = 21 / 262144 := by simp [lossC3]
@[simp] lemma tauC_val : tauC.val = 8665839 / 20480000000 := by simp [tauC]

/-! ## Clipping and splitting soundness -/

lemma cap1Q_ge (x : NQ) : 1 - x.val + x.val ^ 2 ≤ (cap1Q x).val := by
  have h := NQ.le_val_tsub (NQ.add one (NQ.mul x x)) x
  simp only [cap1Q, NQ.val_add, NQ.val_mul, one_val] at h ⊢
  linarith [show x.val * x.val = x.val ^ 2 by ring]

lemma le_cap1 (a0 a1 : NQ) {a W : ℝ} (ha0 : a0.val ≤ a) (ha1 : a ≤ a1.val)
    (hW : W ≤ 1 - a + a ^ 2) : W ≤ Max.max (cap1Q a0).val (cap1Q a1).val := by
  have h0 := cap1Q_ge a0
  have h1 := cap1Q_ge a1
  rcases le_total (a + a0.val) 1 with h | h
  · refine le_trans ?_ (le_max_left _ _)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ha0) (sub_nonpos.2 h)]
  · refine le_trans ?_ (le_max_right _ _)
    have h' : 1 ≤ a + a1.val := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ha1) (sub_nonneg.2 h')]

lemma convCap_ge {x : NQ} (hx : x.val ≤ 1) :
    x.val ^ 2 + Real.sqrt (3 * (1 - x.val) ^ 3) ≤ (convCap x).val := by
  have h1 : (NQ.tsub one x).val = 1 - x.val := by
    have hx' : x.val ≤ one.val := by simpa using hx
    simpa using NQ.val_tsub_of_le hx'
  have h2 : 3 * (1 - x.val) ^ 3 ≤ (NQ.mul (NQ.ofNat 3) (NQ.pow (NQ.tsub one x) 3)).val := by
    simp [h1]
  have h3 := sqrt_le_ru _ h2
  simp only [convCap, NQ.val_add, NQ.val_mul]
  linarith [show x.val * x.val = x.val ^ 2 by ring]

lemma le_convCap (a0 a1 : NQ) {a W : ℝ} (ha0 : a0.val ≤ a) (ha1 : a ≤ a1.val)
    (hW1 : W ≤ 1) (hW : W ≤ a ^ 2 + Real.sqrt (3 * (1 - a) ^ 3)) :
    W ≤ Max.max (convCap a0).val (convCap a1).val := by
  rcases le_total 1 a1.val with h1 | h1
  · refine le_trans ?_ (le_max_right _ _)
    have hr := ru_nonneg 2 (NQ.mul (NQ.ofNat 3) (NQ.pow (NQ.tsub one a1) 3))
    simp only [convCap, NQ.val_add, NQ.val_mul]
    nlinarith
  · rcases le_or_gt a1.val a0.val with hle | hlt
    · have ha : a = a0.val := by linarith
      have ha01 : a0.val ≤ 1 := by linarith
      refine le_trans ?_ (le_max_left _ _)
      rw [ha] at hW
      exact hW.trans (convCap_ge ha01)
    · have ha01 : a0.val ≤ 1 := by linarith
      set t := (a - a0.val) / (a1.val - a0.val)
      have hd : 0 < a1.val - a0.val := sub_pos.2 hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 ha0) hd.le
      have ht1 : 0 ≤ 1 - t := by
        rw [sub_nonneg, div_le_one hd]
        linarith
      have hat : (1 - t) * a0.val + t * a1.val = a := by
        have := hd.ne'
        dsimp [t]
        field_simp
        ring
      set A := Real.sqrt (1 - a0.val)
      set B := Real.sqrt (1 - a1.val)
      have hA0 : 0 ≤ A := Real.sqrt_nonneg _
      have hB0 : 0 ≤ B := Real.sqrt_nonneg _
      have hA2 : A ^ 2 = 1 - a0.val := Real.sq_sqrt (sub_nonneg.2 ha01)
      have hB2 : B ^ 2 = 1 - a1.val := Real.sq_sqrt (sub_nonneg.2 h1)
      have h1a : 1 - a = (1 - t) * A ^ 2 + t * B ^ 2 := by rw [hA2, hB2]; linarith
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hA3 : Real.sqrt (3 * (1 - a0.val) ^ 3) = Real.sqrt 3 * A ^ 3 := by
        have hEq : 3 * (1 - a0.val) ^ 3 = (Real.sqrt 3 * A ^ 3) ^ 2 := by
          calc 3 * (1 - a0.val) ^ 3 = Real.sqrt 3 ^ 2 * (A ^ 2) ^ 3 := by rw [hs3, hA2]
            _ = (Real.sqrt 3 * A ^ 3) ^ 2 := by ring
        rw [hEq, Real.sqrt_sq (by positivity)]
      have hB3 : Real.sqrt (3 * (1 - a1.val) ^ 3) = Real.sqrt 3 * B ^ 3 := by
        have hEq : 3 * (1 - a1.val) ^ 3 = (Real.sqrt 3 * B ^ 3) ^ 2 := by
          calc 3 * (1 - a1.val) ^ 3 = Real.sqrt 3 ^ 2 * (B ^ 2) ^ 3 := by rw [hs3, hB2]
            _ = (Real.sqrt 3 * B ^ 3) ^ 2 := by ring
        rw [hEq, Real.sqrt_sq (by positivity)]
      have hsub : Real.sqrt (3 * (1 - a) ^ 3) ≤
          (1 - t) * (Real.sqrt 3 * A ^ 3) + t * (Real.sqrt 3 * B ^ 3) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hid : ((1 - t) * (Real.sqrt 3 * A ^ 3) + t * (Real.sqrt 3 * B ^ 3)) ^ 2 -
            3 * (1 - a) ^ 3 =
            Real.sqrt 3 ^ 2 * ((1 - t) * A ^ 3 + t * B ^ 3) ^ 2 -
            3 * ((1 - t) * A ^ 2 + t * B ^ 2) ^ 3 := by rw [h1a]; ring
        have hid2 : Real.sqrt 3 ^ 2 * ((1 - t) * A ^ 3 + t * B ^ 3) ^ 2 -
            3 * ((1 - t) * A ^ 2 + t * B ^ 2) ^ 3 =
            3 * t * (1 - t) * (A - B) ^ 2 *
              ((1 - t) * A ^ 3 * (A + 2 * B) + t * B ^ 3 * (B + 2 * A)) := by
          rw [hs3]
          calc 3 * ((1 - t) * A ^ 3 + t * B ^ 3) ^ 2 - 3 * ((1 - t) * A ^ 2 + t * B ^ 2) ^ 3
              = 3 * ((1 - t) * A ^ 3 + t * B ^ 3) ^ 2 * (1 - t + t) -
                3 * ((1 - t) * A ^ 2 + t * B ^ 2) ^ 3 := by ring
            _ = _ := by ring
        have hpos : 0 ≤ 3 * t * (1 - t) * (A - B) ^ 2 *
            ((1 - t) * A ^ 3 * (A + 2 * B) + t * B ^ 3 * (B + 2 * A)) := by positivity
        linarith
      have hsq : a ^ 2 ≤ (1 - t) * a0.val ^ 2 + t * a1.val ^ 2 := by
        have hid : (1 - t) * a0.val ^ 2 + t * a1.val ^ 2 - a ^ 2 =
            t * (1 - t) * (a1.val - a0.val) ^ 2 := by
          rw [← hat]
          calc (1 - t) * a0.val ^ 2 + t * a1.val ^ 2 - ((1 - t) * a0.val + t * a1.val) ^ 2
              = ((1 - t) * a0.val ^ 2 + t * a1.val ^ 2) * (1 - t + t) -
                ((1 - t) * a0.val + t * a1.val) ^ 2 := by ring
            _ = _ := by ring
        have hpos : 0 ≤ t * (1 - t) * (a1.val - a0.val) ^ 2 := by positivity
        linarith
      have hc0 := convCap_ge ha01
      have hc1 := convCap_ge h1
      rw [hA3] at hc0
      rw [hB3] at hc1
      set M := Max.max (convCap a0).val (convCap a1).val
      have hm0 : (convCap a0).val ≤ M := le_max_left _ _
      have hm1 : (convCap a1).val ≤ M := le_max_right _ _
      have hM0 : (1 - t) * (a0.val ^ 2 + Real.sqrt 3 * A ^ 3) ≤ (1 - t) * M :=
        mul_le_mul_of_nonneg_left (hc0.trans hm0) ht1
      have hM1 : t * (a1.val ^ 2 + Real.sqrt 3 * B ^ 3) ≤ t * M :=
        mul_le_mul_of_nonneg_left (hc1.trans hm1) ht0
      linarith

lemma le_rootCap (a1 : NQ) {a W : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ a1.val)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hFKN : (1435 / 10000 : ℝ) * W * (W - a ^ 2) ≤ 1 - W) :
    W ≤ (rootCap a1).val := by
  set B := (rootB a1).val
  have hB : B = Max.max 0 (1 - (1435 / 10000 : ℝ) * (a1.val * a1.val)) := by
    simp [B, rootB, NQ.val_tsub]
  have hquad : (1435 / 10000 : ℝ) * W ^ 2 + B * W ≤ 1 := by
    rw [hB]
    rcases le_total 0 (1 - (1435 / 10000 : ℝ) * (a1.val * a1.val)) with h | h
    · rw [max_eq_right h]
      have ha2 : a ^ 2 ≤ a1.val * a1.val := by nlinarith
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  set rad := NQ.add (NQ.mul (rootB a1) (rootB a1)) (NQ.mul (NQ.ofNat 4) cst)
  set R := (ru 2 rad).val
  have hR0 : 0 ≤ R := ru_nonneg 2 rad
  have hR2 : B * B + 4 * (1435 / 10000 : ℝ) < R ^ 2 := by
    have h := ru_spec 2 (by decide) rad
    simpa [rad, B] using h
  have hsq : (2 * (1435 / 10000 : ℝ) * W + B) ^ 2 < R ^ 2 := by nlinarith
  have hB0 : 0 ≤ B := NQ.val_nonneg _
  have hle : 2 * (1435 / 10000 : ℝ) * W + B ≤ R := by
    nlinarith [sq_nonneg (2 * (1435 / 10000 : ℝ) * W + B + R)]
  have hsub := NQ.le_val_tsub (ru 2 rad) (rootB a1)
  simp only [rootCap, NQ.val_mul, inv2c_val]
  linarith

lemma clip_sound (b : Box) (p : ℝ × ℝ) (hb : Box.mem b p) (hp : p ∈ Dbulk) :
    Box.mem (clip b) p := by
  rcases hb with ⟨ha0, ha1, hw0, hw1⟩
  rcases hp with ⟨hpa0, _, hpa2, hp1, hcap1, hconv, hFKN, _⟩
  have hp20 : 0 ≤ p.2 := by linarith [b.w0.val_nonneg]
  refine ⟨ha0, ha1, ?_, ?_⟩
  · simp only [clip, NQ.val_norm, NQ.val_max, NQ.val_mul, max_le_iff]
    refine ⟨hw0, ?_⟩
    have := b.a0.val_nonneg
    nlinarith
  · simp only [clip, capsQ, NQ.val_norm, NQ.val_min, NQ.val_max, one_val, le_min_iff]
    exact ⟨hw1, hp1, le_cap1 b.a0 b.a1 ha0 ha1 hcap1,
      le_convCap b.a0 b.a1 ha0 ha1 hp1 hconv,
      le_rootCap b.a1 hpa0 ha1 hp20 hp1 hFKN⟩

lemma splitBox_sound (b : Box) (p : ℝ × ℝ) (hb : Box.mem b p) :
    Box.mem (splitBox b).1 p ∨ Box.mem (splitBox b).2 p := by
  rcases hb with ⟨ha0, ha1, hw0, hw1⟩
  unfold splitBox
  cases NQ.ble (NQ.tsub b.w1 b.w0) (NQ.tsub b.a1 b.a0)
  · simp only [Bool.cond_false]
    rcases le_total p.2 (NQ.norm (NQ.half (NQ.add b.w0 b.w1))).val with h | h
    · exact Or.inl ⟨ha0, ha1, hw0, h⟩
    · exact Or.inr ⟨ha0, ha1, h, hw1⟩
  · simp only [Bool.cond_true]
    rcases le_total p.1 (NQ.norm (NQ.half (NQ.add b.a0 b.a1))).val with h | h
    · exact Or.inl ⟨ha0, h, hw0, hw1⟩
    · exact Or.inr ⟨h, ha1, hw0, hw1⟩

/-! ## `glowOK` soundness -/

lemma Pk2_eq (E ρ W : ℝ) : Pk 2 E ρ W =
    E + 4 * ρ ^ 2 * Real.sqrt (15 * W ^ 3 * (1 - W)) +
      (6 * ((E ^ ((1:ℝ)/4)) ^ 2 * (3 * ρ * Real.sqrt (1 - W)) ^ 2) +
        4 * ((E ^ ((1:ℝ)/4)) * (3 * ρ * Real.sqrt (1 - W)) ^ 3) +
        (3 * ρ * Real.sqrt (1 - W)) ^ 4) := by
  rw [Pk, show Finset.Icc 2 (2 * 2) = {2, 3, 4} by decide]
  simp [dfac, Finset.sum_insert, Nat.choose]
  norm_num
  ring

lemma Pk3_eq (E ρ W : ℝ) : Pk 3 E ρ W =
    E + 6 * ρ ^ 2 * Real.sqrt (945 * W ^ 5 * (1 - W)) +
      (15 * ((E ^ ((1:ℝ)/6)) ^ 4 * (5 * ρ * Real.sqrt (1 - W)) ^ 2) +
        20 * ((E ^ ((1:ℝ)/6)) ^ 3 * (5 * ρ * Real.sqrt (1 - W)) ^ 3) +
        15 * ((E ^ ((1:ℝ)/6)) ^ 2 * (5 * ρ * Real.sqrt (1 - W)) ^ 4) +
        6 * ((E ^ ((1:ℝ)/6)) * (5 * ρ * Real.sqrt (1 - W)) ^ 5) +
        (5 * ρ * Real.sqrt (1 - W)) ^ 6) := by
  rw [Pk, show Finset.Icc 2 (2 * 3) = {2, 3, 4, 5, 6} by decide]
  simp [dfac, Finset.sum_insert, Nat.choose]
  norm_num
  ring

lemma E2_nonneg {a W : ℝ} (ha2 : a ^ 2 ≤ W) : 0 ≤ E2 a W := by
  unfold E2
  have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
  nlinarith

lemma E2_le_E2Q (a0 w1 : NQ) {a W : ℝ} (ha0 : a0.val ≤ a) (ha2 : a ^ 2 ≤ W) (hw1 : W ≤ w1.val) :
    E2 a W ≤ (E2Q a0 w1).val := by
  have hu0 : 0 ≤ a0.val := a0.val_nonneg
  have hW0 : 0 ≤ W := (sq_nonneg a).trans ha2
  have ha4 : a0.val ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ hu0 ha0 4
  have hW2 : W ^ 2 ≤ w1.val ^ 2 := pow_le_pow_left₀ hW0 hw1 2
  have htsub := NQ.le_val_tsub (NQ.mul (NQ.ofNat 3) (NQ.pow w1 2)) (NQ.mul (NQ.ofNat 2) (NQ.pow a0
    4))
  simp only [E2Q, E2, NQ.val_mul, NQ.val_pow, NQ.val_ofNat, Nat.cast_ofNat] at htsub ⊢
  linarith

lemma E3_nonneg {a W : ℝ} (ha2 : a ^ 2 ≤ W) : 0 ≤ E3 a W := by
  have hW0 : 0 ≤ W := (sq_nonneg a).trans ha2
  have hWa : 0 ≤ W - a ^ 2 := sub_nonneg.2 ha2
  have hid : E3 a W =
      (W - a ^ 2) * (15 * W * (W - a ^ 2) + 30 * a ^ 2 * (W - a ^ 2) + 15 * a ^ 4) + a ^ 6 := by
    unfold E3; ring
  rw [hid]
  positivity

lemma E3_le_E3Q (a0 w1 : NQ) {a W : ℝ} (ha0 : a0.val ≤ a) (ha2 : a ^ 2 ≤ W) (hw1 : W ≤ w1.val) :
    E3 a W ≤ (E3Q a0 w1).val := by
  set u := a0.val
  set v := w1.val
  have hu0 : 0 ≤ u := a0.val_nonneg
  have hW0 : 0 ≤ W := (sq_nonneg a).trans ha2
  have hv0 : 0 ≤ v := w1.val_nonneg
  have hu2 : u ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hu0 ha0 2
  have hua : 0 ≤ a ^ 2 - u ^ 2 := sub_nonneg.2 hu2
  have hWa : 0 ≤ W - a ^ 2 := sub_nonneg.2 ha2
  have hvW : 0 ≤ v - W := sub_nonneg.2 hw1
  have hWu4 : 0 ≤ W ^ 2 - u ^ 4 := by
    have : u ^ 2 ≤ W := hu2.trans ha2
    have : (u ^ 2) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (sq_nonneg u) this 2
    linarith [show (u ^ 2) ^ 2 = u ^ 4 by ring]
  have hvu4 : 0 ≤ v ^ 2 - u ^ 4 := by
    have : W ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hW0 hw1 2
    linarith
  have hid : (15 * v ^ 3 + 16 * u ^ 6 - 30 * (v * u ^ 4)) - E3 a W =
      15 * (v - W) * ((v ^ 2 - u ^ 4) + (W ^ 2 - u ^ 4) + v * W) +
      (a ^ 2 - u ^ 2) * (30 * (W - a ^ 2) * (a ^ 2 + u ^ 2) +
        14 * (a ^ 2 - u ^ 2) * (a ^ 2 + u ^ 2) + 14 * u ^ 2 * (a ^ 2 - u ^ 2) + 12 * u ^ 4) := by
    unfold E3; ring
  have hpos : 0 ≤ (15 * v ^ 3 + 16 * u ^ 6 - 30 * (v * u ^ 4)) - E3 a W := by
    rw [hid]; positivity
  have htsub := NQ.le_val_tsub
    (NQ.add (NQ.mul (NQ.ofNat 15) (NQ.pow w1 3)) (NQ.mul (NQ.ofNat 16) (NQ.pow a0 6)))
    (NQ.mul (NQ.ofNat 30) (NQ.mul w1 (NQ.pow a0 4)))
  simp only [E3Q, NQ.val_add, NQ.val_mul, NQ.val_pow, NQ.val_ofNat, Nat.cast_ofNat] at htsub ⊢
  linarith

lemma sqrt_one_sub_le_sQ (w0 : NQ) {W : ℝ} (hw0 : w0.val ≤ W) :
    Real.sqrt (1 - W) ≤ (sQ w0).val := by
  have h := NQ.le_val_tsub one w0
  simp only [one_val] at h
  exact sqrt_le_ru (NQ.tsub one w0) (by linarith)

lemma sqrt_S2_le_S2Q (w0 w1 : NQ) {W : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hw0 : w0.val ≤ W) (hw1 : W ≤ w1.val) :
    Real.sqrt (15 * W ^ 3 * (1 - W)) ≤ (S2Q w0 w1).val := by
  have h1 : 1 - W ≤ (NQ.tsub one w0).val := by
    have h := NQ.le_val_tsub one w0
    simp only [one_val] at h
    linarith
  have h10 : 0 ≤ 1 - W := sub_nonneg.2 hW1
  have hw3 : W ^ 3 ≤ w1.val ^ 3 := pow_le_pow_left₀ hW0 hw1 3
  have hw10 : 0 ≤ w1.val := w1.val_nonneg
  refine sqrt_le_ru _ ?_
  simp only [NQ.val_mul, NQ.val_pow, NQ.val_ofNat, Nat.cast_ofNat]
  gcongr

lemma sqrt_S3_le_S3Q (w0 w1 : NQ) {W : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hw0 : w0.val ≤ W) (hw1 : W ≤ w1.val) :
    Real.sqrt (945 * W ^ 5 * (1 - W)) ≤ (S3Q w0 w1).val := by
  have h1 : 1 - W ≤ (NQ.tsub one w0).val := by
    have h := NQ.le_val_tsub one w0
    simp only [one_val] at h
    linarith
  have h10 : 0 ≤ 1 - W := sub_nonneg.2 hW1
  have hw5 : W ^ 5 ≤ w1.val ^ 5 := pow_le_pow_left₀ hW0 hw1 5
  have hw10 : 0 ≤ w1.val := w1.val_nonneg
  refine sqrt_le_ru _ ?_
  simp only [NQ.val_mul, NQ.val_pow, NQ.val_ofNat, Nat.cast_ofNat]
  gcongr

lemma term_mono {a b c d : ℝ} (ka kc : Nat) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a ^ ka * c ^ kc ≤ b ^ ka * d ^ kc :=
  mul_le_mul (pow_le_pow_left₀ ha hab ka) (pow_le_pow_left₀ hc hcd kc)
    (pow_nonneg hc kc) (pow_nonneg (ha.trans hab) ka)

lemma P2_le_P2Q (a0 w0 w1 : NQ) {a W : ℝ} (ha0 : a0.val ≤ a) (ha2 : a ^ 2 ≤ W)
    (hW1 : W ≤ 1) (hw0 : w0.val ≤ W) (hw1 : W ≤ w1.val) :
    Pk 2 (E2 a W) (1 / 4) W ≤ (P2Q a0 w0 w1).val := by
  have hW0 : 0 ≤ W := (sq_nonneg a).trans ha2
  have hE0 : 0 ≤ E2 a W := E2_nonneg ha2
  have hE : E2 a W ≤ (E2Q a0 w1).val := E2_le_E2Q a0 w1 ha0 ha2 hw1
  have hell : E2 a W ^ ((1 : ℝ) / 4) ≤ (ru 4 (E2Q a0 w1)).val := by
    simpa using rpow_le_ru 4 (by decide) (E2Q a0 w1) hE0 hE
  have hS : Real.sqrt (15 * W ^ 3 * (1 - W)) ≤ (S2Q w0 w1).val :=
    sqrt_S2_le_S2Q w0 w1 hW0 hW1 hw0 hw1
  have hs : Real.sqrt (1 - W) ≤ (sQ w0).val := sqrt_one_sub_le_sQ w0 hw0
  have hell0 : 0 ≤ E2 a W ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hE0 _
  have hr0 : 0 ≤ (3 / 4 : ℝ) * Real.sqrt (1 - W) := by positivity
  have hr : (3 / 4 : ℝ) * Real.sqrt (1 - W) ≤ (3 / 4 : ℝ) * (sQ w0).val := by linarith
  have t1 := term_mono 2 2 hell0 hr0 hell hr
  have t2 := term_mono 1 3 hell0 hr0 hell hr
  have t3 := pow_le_pow_left₀ hr0 hr 4
  rw [pow_one, pow_one] at t2
  have h4 : (4 : ℝ) * (1 / 4 : ℝ) ^ 2 = 1 / 4 := by norm_num
  have h3 : (3 : ℝ) * (1 / 4 : ℝ) = 3 / 4 := by norm_num
  rw [Pk2_eq, h4, h3]
  simp only [P2Q, sum4Q, NQ.val_add, NQ.val_mul, NQ.val_pow, NQ.val_ofNat, NQ.val_mk,
    Nat.cast_ofNat]
  linarith

lemma P3_le_P3Q (a0 w0 w1 : NQ) {a W : ℝ} (ha0 : a0.val ≤ a) (ha2 : a ^ 2 ≤ W)
    (hW1 : W ≤ 1) (hw0 : w0.val ≤ W) (hw1 : W ≤ w1.val) :
    Pk 3 (E3 a W) (1 / 4) W ≤ (P3Q a0 w0 w1).val := by
  have hW0 : 0 ≤ W := (sq_nonneg a).trans ha2
  have hE0 : 0 ≤ E3 a W := E3_nonneg ha2
  have hE : E3 a W ≤ (E3Q a0 w1).val := E3_le_E3Q a0 w1 ha0 ha2 hw1
  have hell : E3 a W ^ ((1 : ℝ) / 6) ≤ (ru 6 (E3Q a0 w1)).val := by
    simpa using rpow_le_ru 6 (by decide) (E3Q a0 w1) hE0 hE
  have hS : Real.sqrt (945 * W ^ 5 * (1 - W)) ≤ (S3Q w0 w1).val :=
    sqrt_S3_le_S3Q w0 w1 hW0 hW1 hw0 hw1
  have hs : Real.sqrt (1 - W) ≤ (sQ w0).val := sqrt_one_sub_le_sQ w0 hw0
  have hell0 : 0 ≤ E3 a W ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hE0 _
  have hr0 : 0 ≤ (5 / 4 : ℝ) * Real.sqrt (1 - W) := by positivity
  have hr : (5 / 4 : ℝ) * Real.sqrt (1 - W) ≤ (5 / 4 : ℝ) * (sQ w0).val := by linarith
  have t1 := term_mono 4 2 hell0 hr0 hell hr
  have t2 := term_mono 3 3 hell0 hr0 hell hr
  have t3 := term_mono 2 4 hell0 hr0 hell hr
  have t4 := term_mono 1 5 hell0 hr0 hell hr
  have t5 := pow_le_pow_left₀ hr0 hr 6
  rw [pow_one, pow_one] at t4
  have h6 : (6 : ℝ) * (1 / 4 : ℝ) ^ 2 = 3 / 8 := by norm_num
  have h5 : (5 : ℝ) * (1 / 4 : ℝ) = 5 / 4 := by norm_num
  rw [Pk3_eq, h6, h5]
  simp only [P3Q, sum6Q, NQ.val_add, NQ.val_mul, NQ.val_pow, NQ.val_ofNat, NQ.val_mk,
    Nat.cast_ofNat]
  linarith

lemma glowOK_sound (b : Box) (h : glowOK b = true) (p : ℝ × ℝ) (hb : Box.mem b p)
    (hp : p ∈ Dbulk) : 0 < Gbulk p.1 p.2 := by
  rcases hb with ⟨ha0, _, hw0, hw1⟩
  rcases hp with ⟨_, _, ha2, hW1, _, _, _, _⟩
  have hlt : (lossQ b).val < (gainQ b).val := (NQ.blt_iff _ _).1 h
  simp only [lossQ, gainQ, NQ.val_add, NQ.val_mul, gainC_val, lossC2_val, lossC3_val,
    tauC_val] at hlt
  have hP2 := P2_le_P2Q b.a0 b.w0 b.w1 ha0 ha2 hW1 hw0 hw1
  have hP3 := P3_le_P3Q b.a0 b.w0 b.w1 ha0 ha2 hW1 hw0 hw1
  have h1w : (NQ.tsub one b.w1).val ≤ 1 - p.2 := by
    rw [NQ.val_tsub, one_val]
    exact max_le (sub_nonneg.2 hW1) (by linarith)
  have hm2 : -(NQ.tsub (P2Q b.a0 b.w0 b.w1) one).val ≤
      Min.min 0 (1 - Pk 2 (E2 p.1 p.2) (1 / 4) p.2) := by
    refine le_min (by linarith [NQ.val_nonneg (NQ.tsub (P2Q b.a0 b.w0 b.w1) one)]) ?_
    have ht := NQ.le_val_tsub (P2Q b.a0 b.w0 b.w1) one
    simp only [one_val] at ht
    linarith
  have hm3 : -(NQ.tsub (P3Q b.a0 b.w0 b.w1) one).val ≤
      Min.min 0 (1 - Pk 3 (E3 p.1 p.2) (1 / 4) p.2) := by
    refine le_min (by linarith [NQ.val_nonneg (NQ.tsub (P3Q b.a0 b.w0 b.w1) one)]) ?_
    have ht := NQ.le_val_tsub (P3Q b.a0 b.w0 b.w1) one
    simp only [one_val] at ht
    linarith
  have hG : Gbulk p.1 p.2 =
      (15 / 128 : ℝ) * (1 - p.2) +
      (5 / 2048 : ℝ) * Min.min 0 (1 - Pk 2 (E2 p.1 p.2) (1 / 4) p.2) +
      (21 / 262144 : ℝ) * Min.min 0 (1 - Pk 3 (E3 p.1 p.2) (1 / 4) p.2) -
      (8665839 / 20480000000 : ℝ) * Pk 3 (E3 p.1 p.2) (1 / 4) p.2 := by
    unfold Gbulk
    simp only [c1, c2, c3, tauU]
    push_cast
    ring
  rw [hG]
  linarith

/-! ## `exclOK` soundness -/

lemma kupAt_sound {k0 k1 k2 k3 : ZP} {T g : Nat} (h : kupAt k0 k1 k2 k3 T g = true) :
    3 * cubic k0.val k1.val k2.val k3.val g ≤ T ∧
    (g ≠ 64 → 3 * cubic k0.val k1.val k2.val k3.val g + cubicDeriv k1.val k2.val k3.val g ≤ T) ∧
    (g ≠ 0 → 3 * cubic k0.val k1.val k2.val k3.val g - cubicDeriv k1.val k2.val k3.val g ≤ T) := by
  simp only [kupAt, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, ZP.leNat_iff,
    ZP.val_add, ZP.val_mulNat, ZP.val_neg] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  have eF : (((k3.val * (g : ℝ) + k2.val) * (g : ℝ) + k1.val) * (g : ℝ) + k0.val) * (3 : ℕ) =
      3 * cubic k0.val k1.val k2.val k3.val g := by unfold cubic; push_cast; ring
  have eF' : ((k3.val * (3 : ℕ) * (g : ℝ) + k2.val * (2 : ℕ)) * (g : ℝ) + k1.val) =
      cubicDeriv k1.val k2.val k3.val g := by unfold cubicDeriv; push_cast; ring
  refine ⟨by linarith, fun hg => ?_, fun hg => ?_⟩
  · rcases h2 with rfl | h2
    · exact absurd rfl hg
    · linarith
  · rcases h3 with rfl | h3
    · exact absurd rfl hg
    · linarith

lemma kupLoop_at {k0 k1 k2 k3 : ZP} {T n g : Nat}
    (h : kupLoop k0 k1 k2 k3 T n = true) (hg : g ≤ n) :
    kupAt k0 k1 k2 k3 T g = true := by
  induction n with
  | zero =>
    have h0 : g = 0 := Nat.le_zero.1 hg
    subst h0
    exact h
  | succ m ih =>
    simp only [kupLoop, Bool.and_eq_true] at h
    rcases Nat.of_le_succ hg with hle | rfl
    · exact ih h.2 hle
    · exact h.1

lemma kupLoop_cubic_le {k0 k1 k2 k3 : ZP} {T g : Nat}
    (h : kupLoop k0 k1 k2 k3 T 64 = true) (hg : g ≤ 64) {x : ℝ} (hx0 : 0 ≤ x) (hxg : x ≤ g) :
    3 * cubic k0.val k1.val k2.val k3.val x ≤ T := by
  induction g with
  | zero =>
    have hx : x = ((0 : Nat) : ℝ) := by push_cast at hxg ⊢; linarith
    rw [hx]
    exact (kupAt_sound (kupLoop_at h (Nat.zero_le 64))).1
  | succ j ih =>
    rcases le_total x (j : ℝ) with hle | hge
    · exact ih (by omega) hle
    · set s := x - (j : ℝ)
      have hs0 : 0 ≤ s := sub_nonneg.2 hge
      have hs1 : s ≤ 1 := by
        have : x ≤ (j : ℝ) + 1 := by exact_mod_cast hxg
        linarith
      have hxj : x = (j : ℝ) + s := by ring
      have hj : kupAt k0 k1 k2 k3 T j = true := kupLoop_at h (by omega)
      have hj1 : kupAt k0 k1 k2 k3 T (j + 1) = true := kupLoop_at h hg
      have ⟨ha0, ha1, _⟩ := kupAt_sound hj
      have ⟨hb0, _, hb2⟩ := kupAt_sound hj1
      have hcast : ((j + 1 : Nat) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at hb0 hb2
      rw [hxj]
      exact cubic_bernstein_le k0.val k1.val k2.val k3.val j s T hs0 hs1
        ha0 (ha1 (by omega)) (hb2 (by omega)) hb0

lemma kup_cubic_eq (p q : Nat) (hq : (q : ℝ) ≠ 0) (x : ℝ) :
    cubic (kupK0 q).val (kupK1 p q).val (kupK2 p q).val (kupK3 p q).val x =
      262144 * (q : ℝ) ^ 4 * Kpoly ((p : ℝ) / q) ((p : ℝ) * x / (64 * q)) := by
  have hK (β t : ℝ) : Kpoly β t =
      3487476486 + (-214438410) * t + 1507452800 * t ^ 2 +
      β * t * (1459014320 + (-4285317120) * t) +
      ((-2928765440) + 5060755456 * β) * t ^ 3 := by
    simp [Kpoly, ecoef]
  rw [hK]
  unfold cubic kupK0 kupK1 kupK2 kupK3
  simp only [ZP.val_mulNat, ZP.val_mk, Nat.mul_eq, Nat.pow_eq,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero]
  field_simp
  ring

lemma kupPQ_spec (a1 w0 : NQ) (hw0 : 0 < w0.n) :
    0 < (kupPQ a1 w0).2 ∧
    ((kupPQ a1 w0).1 : ℝ) / (kupPQ a1 w0).2 = a1.val ^ 2 / w0.val := by
  set p0 := a1.n * a1.n * w0.d
  set q0 := a1.d * a1.d * w0.n
  set g := Nat.gcd p0 q0
  have hq0 : 0 < q0 := Nat.mul_pos (Nat.mul_pos a1.hd a1.hd) hw0
  have hg : 0 < g := Nat.gcd_pos_of_pos_right p0 hq0
  have hqpos : 0 < q0 / g := Nat.div_pos (Nat.le_of_dvd hq0 (Nat.gcd_dvd_right p0 q0)) hg
  refine ⟨hqpos, ?_⟩
  have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hd1 := a1.d_ne
  have hdw := w0.d_ne
  have hnw : (w0.n : ℝ) ≠ 0 := by exact_mod_cast hw0.ne'
  change ((p0 / g : ℕ) : ℝ) / ((q0 / g : ℕ) : ℝ) = a1.val ^ 2 / w0.val
  rw [Nat.cast_div (Nat.gcd_dvd_left p0 q0) hg', Nat.cast_div (Nat.gcd_dvd_right p0 q0) hg',
    div_div_div_cancel_right₀ hg']
  simp only [NQ.val, p0, q0, Nat.cast_mul]
  field_simp

lemma kupTestT_sound {p q : Nat} {w0 : NQ} {T : Nat} (hq : 0 < q) (hw0 : 0 < w0.val)
    (h : kupTestT p q w0 T = true) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (p : ℝ) / q) :
    Kpoly ((p : ℝ) / q) t / NH < Real.sqrt w0.val := by
  simp only [kupTestT, Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq] at h
  rcases h with ⟨hT, hloop⟩
  set D : ℝ := 262144 * (q : ℝ) ^ 4
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hD0 : 0 < D := by positivity
  have hNH : (NH : ℝ) = 4042912500 := by simp [NH]
  have hNH0 : (0 : ℝ) < NH := by rw [hNH]; norm_num
  have hTlt : (T : ℝ) < 3 * D * (NH : ℝ) * Real.sqrt w0.val := by
    have hX : ((kupX q w0 : ℕ) : ℝ) = (3 * D * (NH : ℝ)) ^ 2 * w0.n := by
      simp [kupX, D, hNH, Nat.mul_eq, Nat.pow_eq]
    have hT2 : (T : ℝ) * T * w0.d < (3 * D * (NH : ℝ)) ^ 2 * w0.n := by
      rw [← hX]; exact_mod_cast hT
    have hdv : (T : ℝ) ^ 2 < (3 * D * (NH : ℝ) * Real.sqrt w0.val) ^ 2 := by
      have hsq : Real.sqrt w0.val ^ 2 = (w0.n : ℝ) / w0.d := Real.sq_sqrt hw0.le
      calc (T : ℝ) ^ 2 = (T : ℝ) * T * w0.d / w0.d := by
            have := w0.d_ne; field_simp
        _ < (3 * D * (NH : ℝ)) ^ 2 * w0.n / w0.d := div_lt_div_of_pos_right hT2 w0.d_pos
        _ = (3 * D * (NH : ℝ)) ^ 2 * ((w0.n : ℝ) / w0.d) := by ring
        _ = (3 * D * (NH : ℝ) * Real.sqrt w0.val) ^ 2 := by rw [← hsq]; ring
    have hpos : 0 < 3 * D * (NH : ℝ) * Real.sqrt w0.val := by
      have := Real.sqrt_pos.2 hw0
      positivity
    nlinarith [sq_nonneg ((T : ℝ) + 3 * D * (NH : ℝ) * Real.sqrt w0.val)]
  have hex : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 64 ∧ (p : ℝ) * x / (64 * q) = t := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · refine ⟨0, le_rfl, by norm_num, ?_⟩
      simp at ht1 ⊢; linarith
    · have hpR : (0 : ℝ) < p := by exact_mod_cast hp
      refine ⟨64 * (q : ℝ) * t / p, by positivity, ?_, ?_⟩
      · rw [div_le_iff₀ hpR]
        have := (le_div_iff₀ hqR).1 ht1
        linarith
      · have := hpR.ne'; have := hqR.ne'; field_simp
  rcases hex with ⟨x, hx0, hx64, hxt⟩
  have hcub := kupLoop_cubic_le hloop (le_refl 64) hx0 (by exact_mod_cast hx64)
  rw [kup_cubic_eq p q hqR.ne' x, hxt] at hcub
  change 3 * (D * Kpoly ((p : ℝ) / q) t) ≤ T at hcub
  rw [div_lt_iff₀ hNH0]
  have h3D : 0 < 3 * D := by positivity
  nlinarith

lemma exclOK_sound (b : Box) (h : exclOK b = true) (pt : ℝ × ℝ) (hb : Box.mem b pt)
    (hpt : pt ∈ Dbulk) : False := by
  rcases hb with ⟨ha0, ha1, hw0, _⟩
  rcases hpt with ⟨hpa0, _, _, _, _, _, _, hlow⟩
  simp only [exclOK, Bool.and_eq_true, Nat.blt_eq, NQ.ble_iff, NQ.val_mul, NQ.val_ofNat,
    Nat.cast_ofNat, kupOK, kupTest] at h
  rcases h with ⟨⟨hw0n, h3a1⟩, hkup⟩
  have hw0pos : 0 < b.w0.val := div_pos (by exact_mod_cast hw0n) b.w0.d_pos
  have hWpos : 0 < pt.2 := hw0pos.trans_le hw0
  have ha1sq : pt.1 ^ 2 ≤ b.a1.val * b.a1.val := by nlinarith
  have h3a : 3 * pt.1 ^ 2 ≤ pt.2 := by linarith
  rcases hlow hWpos h3a with ⟨t, ⟨ht0, htβ⟩, hKt⟩
  have hβle : pt.1 ^ 2 / pt.2 ≤ b.a1.val ^ 2 / b.w0.val := by
    have : pt.1 ^ 2 ≤ b.a1.val ^ 2 := by linarith
    exact div_le_div₀ (sq_nonneg _) this hw0pos hw0
  have hKmono : Kpoly (pt.1 ^ 2 / pt.2) t ≤ Kpoly (b.a1.val ^ 2 / b.w0.val) t :=
    Kpoly_mono_beta ht0 hβle
  have ⟨hq, hpq⟩ := kupPQ_spec b.a1 b.w0 hw0n
  have ht1 : t ≤ ((kupPQ b.a1 b.w0).1 : ℝ) / (kupPQ b.a1 b.w0).2 := by
    rw [hpq]; exact htβ.trans hβle
  have hlt := kupTestT_sound hq hw0pos hkup ht0 ht1
  rw [hpq] at hlt
  have hNH0 : (0 : ℝ) < NH := by simp [NH]
  have hKdiv : Kpoly (pt.1 ^ 2 / pt.2) t / NH ≤ Kpoly (b.a1.val ^ 2 / b.w0.val) t / NH :=
    div_le_div_of_nonneg_right hKmono hNH0.le
  have hsqrt : Real.sqrt b.w0.val ≤ Real.sqrt pt.2 := Real.sqrt_le_sqrt hw0
  linarith

/-! ## Putting everything together -/

lemma leafOK_sound (b : Box) (h : leafOK b = true) (p : ℝ × ℝ) (hb : Box.mem b p)
    (hp : p ∈ Dbulk) : 0 < Gbulk p.1 p.2 := by
  simp only [leafOK, Bool.or_eq_true] at h
  rcases h with (hempty | hglow) | hexcl
  · have hlt := (NQ.blt_iff _ _).1 hempty
    linarith [hb.2.2.1, hb.2.2.2]
  · exact glowOK_sound b hglow p hb hp
  · exact False.elim (exclOK_sound b hexcl p hb hp)

lemma rootBox_mem (p : ℝ × ℝ) (hp : p ∈ Dbulk) : Box.mem rootBox p := by
  rcases hp with ⟨ha0, ha1, ha2, hW1, _, _, _, _⟩
  have hW0 : 0 ≤ p.2 := (sq_nonneg p.1).trans ha2
  refine ⟨by simpa [rootBox] using ha0, by simpa [rootBox] using ha1,
    by simpa [rootBox] using hW0, by simpa [rootBox] using hW1⟩

theorem bulkCheck_sound (t : BTree) (h : bulkCheck t = true) {p : ℝ × ℝ} (hp : p ∈ Dbulk) :
    0 < Gbulk p.1 p.2 :=
  BTree.check_sound clip splitBox leafOK Box.mem (fun p => p ∈ Dbulk) (fun p => 0 < Gbulk p.1 p.2)
    clip_sound splitBox_sound leafOK_sound t rootBox h p (rootBox_mem p hp) hp

end QStab.Cert.Bulk

namespace QStab

/-- The bulk certificate: `G(a, W) > 0` for every `(a, W) ∈ 𝒟`. -/
theorem Gbulk_pos {p : ℝ × ℝ} (hp : p ∈ Dbulk) : 0 < Gbulk p.1 p.2 :=
  Cert.Bulk.bulkCheck_sound Cert.Bulk.bulkTree Cert.Bulk.bulk_cert hp

end QStab
