/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Horizon

/-!
# Deterministic bounds for the last-passage values of the stationary horizon

For the dynamic-programming last-passage values `lppValue n f` of Dauvergne–Zhang §2.3
(`f[n → x]`, levels indexed from `0`):

* `LppBdd n f`: every real supremum in the recursion is over a set bounded above (so the real
  suprema are genuine suprema, not Mathlib's junk value `0`);
* `le_lppValue`: the trivial path gives `f n x ≤ f[n → x]`;
* `lppBdd_of_growth`: inputs `f j` with sublinear deviation from strictly increasing slopes
  `a j` have bounded suprema, and `f[n → x] ≤ C + a n x + ε |x|`;
* `lppValue_add_le`: adding `φ` with all differences `φ j - φ i` (`i < j`) nondecreasing gives
  `(f + φ)[n → x] ≤ f[n → x] + φ n x`;
* `lppValue_add_le_decouple`: if moreover the differences increase with slope at least `S` on a
  window, then for `S` large the last-passage value is within `η` of the trivial path
  `f n x + φ n x` (DZ §3.4: the tilt localizes the horizon).
-/

public section

open Set

namespace KPZIdentification.DZ.Tilt

open KPZIdentification.DZ

/-- Every supremum in the recursion for `lppValue n f` is over a set bounded above. -/
@[expose] def LppBdd : ℕ → (ℕ → C(ℝ, ℝ)) → Prop
  | 0, _ => True
  | n + 1, f => LppBdd n (fun j => f (j + 1)) ∧
      ∀ x : ℝ, BddAbove (range fun y : Iic x => lppValue n (fun j => f (j + 1)) (y : ℝ) - f 0 (y :
        ℝ))

theorem lppBdd_zero (f : ℕ → C(ℝ, ℝ)) : LppBdd 0 f := by
  simp only [LppBdd]

theorem lppBdd_succ_iff (n : ℕ) (f : ℕ → C(ℝ, ℝ)) :
    LppBdd (n + 1) f ↔ LppBdd n (fun j => f (j + 1)) ∧
      ∀ x : ℝ, BddAbove (range fun y : Iic x => lppValue n (fun j => f (j + 1)) (y : ℝ) - f 0 (y :
        ℝ)) := by
  simp only [LppBdd]

/-- The trivial path: `f n x ≤ f[n → x]`. -/
theorem le_lppValue : ∀ (n : ℕ) (f : ℕ → C(ℝ, ℝ)), LppBdd n f → ∀ x, f n x ≤ lppValue n f x
  | 0, _, _, _ => le_rfl
  | n + 1, f, hf, x => by
    obtain ⟨hb, hbdd⟩ := (lppBdd_succ_iff n f).1 hf
    rw [lppValue_succ_apply]
    have h1 := le_lppValue n (fun j => f (j + 1)) hb x
    have h2 : lppValue n (fun j => f (j + 1)) x - f 0 x ≤
        ⨆ y : Iic x, (lppValue n (fun j => f (j + 1)) y - f 0 y) :=
      le_ciSup (f := fun y : Iic x => lppValue n (fun j => f (j + 1)) y - f 0 y) (hbdd x)
        ⟨x, le_rfl⟩
    linarith

private theorem slope_mono {c ε x y : ℝ} (hε : 0 ≤ ε) (hεc : 2 * ε ≤ c) (hyx : y ≤ x) :
    c * y + 2 * ε * |y| ≤ c * x + 2 * ε * |x| := by
  have h1 : |y| - |x| ≤ x - y := by
    have := abs_sub_abs_le_abs_sub y x
    rwa [abs_of_nonpos (by linarith : y - x ≤ 0), neg_sub] at this
  have h2 : 2 * ε * (|y| - |x|) ≤ 2 * ε * (x - y) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : 0 ≤ (c - 2 * ε) * (x - y) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Growth of the last-passage values.** Inputs with sublinear deviation from strictly
increasing slopes give bounded suprema and `f[n → x] ≤ C + a n x + ε |x|`. -/
theorem lppBdd_of_growth : ∀ (n : ℕ) (f : ℕ → C(ℝ, ℝ)) (a : ℕ → ℝ),
    (∀ i j, i < j → j ≤ n → a i < a j) →
    (∀ j ≤ n, ∀ ε > 0, ∃ C, ∀ x, |f j x - a j * x| ≤ C + ε * |x|) →
    LppBdd n f ∧ ∀ ε > 0, ∃ C, ∀ x, lppValue n f x ≤ C + a n * x + ε * |x|
  | 0, f, a, _, hf => by
    refine ⟨lppBdd_zero f, fun ε hε => ?_⟩
    obtain ⟨C, hC⟩ := hf 0 le_rfl ε hε
    refine ⟨C, fun x => ?_⟩
    have := (abs_le.mp (hC x)).2
    rw [lppValue_zero]
    linarith
  | n + 1, f, a, ha, hf => by
    obtain ⟨hb, hg⟩ := lppBdd_of_growth n (fun j => f (j + 1)) (fun j => a (j + 1))
      (fun i j hij hj => ha _ _ (by omega) (by omega)) (fun j hj => hf (j + 1) (by omega))
    have hc : 0 < a (n + 1) - a 0 := sub_pos.mpr (ha 0 (n + 1) (by omega) le_rfl)
    have key : ∀ ε > 0, 2 * ε ≤ a (n + 1) - a 0 → ∃ C, ∀ x y, y ≤ x →
        lppValue n (fun j => f (j + 1)) y - f 0 y ≤
          C + (a (n + 1) - a 0) * x + 2 * ε * |x| := by
      intro ε hε hεc
      obtain ⟨C₁, hC₁⟩ := hg ε hε
      obtain ⟨C₀, hC₀⟩ := hf 0 (by omega) ε hε
      refine ⟨C₁ + C₀, fun x y hyx => ?_⟩
      have h1 := hC₁ y
      have h0 := (abs_le.mp (hC₀ y)).1
      have hm := slope_mono hε.le hεc hyx
      have hy : (a (n + 1) - a 0) * y = a (n + 1) * y - a 0 * y := by ring
      linarith
    refine ⟨(lppBdd_succ_iff n f).2 ⟨hb, fun x => ?_⟩, ?_⟩
    · obtain ⟨C, hC⟩ := key ((a (n + 1) - a 0) / 4) (by positivity) (by linarith)
      exact ⟨_, by rintro _ ⟨y, rfl⟩; exact hC x y y.2⟩
    · intro ε hε
      set ε₁ := min (ε / 3) ((a (n + 1) - a 0) / 4)
      have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
      have hε₁c : 2 * ε₁ ≤ a (n + 1) - a 0 := by
        have := min_le_right (ε / 3) ((a (n + 1) - a 0) / 4); linarith
      have hε₁ε : ε₁ ≤ ε / 3 := min_le_left _ _
      obtain ⟨C, hC⟩ := key ε₁ hε₁ hε₁c
      obtain ⟨C₀, hC₀⟩ := hf 0 (by omega) ε₁ hε₁
      refine ⟨C + C₀, fun x => ?_⟩
      rw [lppValue_succ_apply]
      have hsup : (⨆ y : Iic x, (lppValue n (fun j => f (j + 1)) y - f 0 y)) ≤
          C + (a (n + 1) - a 0) * x + 2 * ε₁ * |x| := ciSup_le fun y => hC x y y.2
      have h0 := (abs_le.mp (hC₀ x)).2
      have hx : (a (n + 1) - a 0) * x = a (n + 1) * x - a 0 * x := by ring
      have habs : ε₁ * |x| ≤ ε / 3 * |x| := mul_le_mul_of_nonneg_right hε₁ε (abs_nonneg x)
      have habs' : 0 ≤ ε * |x| := mul_nonneg hε.le (abs_nonneg x)
      linarith

/-- Adding `φ` with nondecreasing differences `φ j - φ i` (`i < j ≤ n`) keeps the suprema
bounded, and the trivial-path tilt bounds the result: `(f + φ)[n → x] ≤ f[n → x] + φ n x`. -/
theorem lppValue_add_le : ∀ (n : ℕ) (f φ : ℕ → C(ℝ, ℝ)), LppBdd n f →
    (∀ i j, i < j → j ≤ n → Monotone (⇑(φ j) - ⇑(φ i))) →
    LppBdd n (f + φ) ∧ ∀ x, lppValue n (f + φ) x ≤ lppValue n f x + φ n x
  | 0, f, φ, _, _ => ⟨lppBdd_zero _, fun x => by simp [lppValue_zero]⟩
  | n + 1, f, φ, hf, hφ => by
    obtain ⟨hb, hbdd⟩ := (lppBdd_succ_iff n f).1 hf
    obtain ⟨hb', hle⟩ := lppValue_add_le n (fun j => f (j + 1)) (fun j => φ (j + 1)) hb
      (fun i j hij hj => hφ _ _ (by omega) (by omega))
    have hterm : ∀ x y, y ≤ x →
        lppValue n (fun j => (f + φ) (j + 1)) y - (f + φ) 0 y ≤
          (⨆ z : Iic x, (lppValue n (fun j => f (j + 1)) z - f 0 z)) +
            (φ (n + 1) x - φ 0 x) := by
      intro x y hyx
      have h1 : lppValue n (fun j => (f + φ) (j + 1)) y ≤
          lppValue n (fun j => f (j + 1)) y + φ (n + 1) y := hle y
      have h2 : lppValue n (fun j => f (j + 1)) y - f 0 y ≤
          ⨆ z : Iic x, (lppValue n (fun j => f (j + 1)) z - f 0 z) :=
        le_ciSup (f := fun z : Iic x => lppValue n (fun j => f (j + 1)) z - f 0 z) (hbdd x)
          ⟨y, hyx⟩
      have h3 : (⇑(φ (n + 1)) - ⇑(φ 0)) y ≤ (⇑(φ (n + 1)) - ⇑(φ 0)) x :=
        hφ 0 (n + 1) (by omega) le_rfl hyx
      simp only [Pi.sub_apply] at h3
      simp only [Pi.add_apply, ContinuousMap.add_apply] at h1 ⊢
      linarith
    refine ⟨(lppBdd_succ_iff n (f + φ)).2
      ⟨hb', fun x => ⟨_, by rintro _ ⟨y, rfl⟩; exact hterm x y y.2⟩⟩, fun x => ?_⟩
    rw [lppValue_succ_apply, lppValue_succ_apply]
    have hsup := ciSup_le fun y : Iic x => hterm x y y.2
    simp only [Pi.add_apply, ContinuousMap.add_apply] at hsup ⊢
    linarith

/-- **Decoupling.** If the differences `φ j - φ i` (`i < j ≤ n`) are nondecreasing and increase
with slope at least `S` on `[u - n, v]`, then for `S` large (depending on `f`, `n`, `u`, `v`, `η`
only) the last-passage value of `f + φ` on `[u, v]` is within `η` of the trivial path. -/
theorem lppValue_add_le_decouple : ∀ (n : ℕ) (f : ℕ → C(ℝ, ℝ)), LppBdd n f →
    ∀ (u v η : ℝ), 0 < η → ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∀ φ : ℕ → C(ℝ, ℝ),
      (∀ i j, i < j → j ≤ n → Monotone (⇑(φ j) - ⇑(φ i))) →
      (∀ i j, i < j → j ≤ n → ∀ y z, u - n ≤ y → y ≤ z → z ≤ v →
        S * (z - y) ≤ (φ j z - φ i z) - (φ j y - φ i y)) →
      ∀ z, u ≤ z → z ≤ v → lppValue n (f + φ) z ≤ f n z + φ n z + η
  | 0, f, _, u, v, η, hη => ⟨0, fun S _ φ _ _ z _ _ => by
      simp only [lppValue_zero, Pi.add_apply, ContinuousMap.add_apply]; linarith⟩
  | n + 1, f, hf, u, v, η, hη => by
    obtain ⟨hb, hbdd⟩ := (lppBdd_succ_iff n f).1 hf
    obtain ⟨S₁, hS₁⟩ := lppValue_add_le_decouple n (fun j => f (j + 1)) hb (u - 1) v (η / 2)
      (by positivity)
    set D : C(ℝ, ℝ) := f (n + 1) - f 0 with hDdef
    obtain ⟨d₀, hd₀, hD⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := u - 1) (b := v)).uniformContinuousOn_of_continuous
        D.continuous.continuousOn) (η / 2) (by positivity)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := u - 1) (b := v)).exists_bound_of_continuousOn
      D.continuous.continuousOn
    set Λ : ℝ → ℝ := runSup (⇑(lppValue n (fun j => f (j + 1))) - ⇑(f 0)) with hΛdef
    have hΛc : Continuous Λ :=
      continuous_runSup ((lppValue n (fun j => f (j + 1))).continuous.sub (f 0).continuous)
    obtain ⟨M', hM'⟩ := (isCompact_Icc (a := u) (b := v)).exists_bound_of_continuousOn
      (hΛc.sub D.continuous).continuousOn
    have hd₁ : 0 < min d₀ 1 := lt_min hd₀ one_pos
    refine ⟨max S₁ (max (2 * max M 0 / min d₀ 1) M'), fun S hS φ hmono hsteep z hzu hzv => ?_⟩
    have hS₁S : S₁ ≤ S := (le_max_left _ _).trans hS
    have hSB : 2 * max M 0 / min d₀ 1 ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hS
    have hSΛ : M' ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hS
    have hS0 : 0 ≤ S := (div_nonneg (by positivity) hd₁.le).trans hSB
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hcast : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
    obtain ⟨-, hle⟩ := lppValue_add_le n (fun j => f (j + 1)) (fun j => φ (j + 1)) hb
      (fun i j hij hj => hmono _ _ (by omega) (by omega))
    have hterm : ∀ y : ℝ, y ≤ z →
        lppValue n (fun j => (f + φ) (j + 1)) y - (f + φ) 0 y ≤
          D z + (φ (n + 1) z - φ 0 z) + η := by
      intro y hyz
      simp only [Pi.add_apply, ContinuousMap.add_apply]
      have hDz : D z = f (n + 1) z - f 0 z := rfl
      have hDy : D y = f (n + 1) y - f 0 y := rfl
      rcases le_or_gt (z - 1) y with hy1 | hy1
      · have hIH : lppValue n ((fun j => f (j + 1)) + fun j => φ (j + 1)) y ≤
            f (n + 1) y + φ (n + 1) y + η / 2 :=
          hS₁ S hS₁S (fun j => φ (j + 1)) (fun i j hij hj => hmono _ _ (by omega) (by omega))
            (fun i j hij hj y' z' hy' hyz' hz' => hsteep _ _ (by omega) (by omega) y' z'
              (by rw [hcast]; linarith) hyz' hz') y (by linarith) (by linarith)
        have hst := hsteep 0 (n + 1) (by omega) le_rfl y z (by rw [hcast]; linarith) hyz hzv
        have hDyz : D y - D z ≤ η / 2 + S * (z - y) := by
          rcases lt_or_ge (z - y) (min d₀ 1) with hsm | hbig
          · have hdist : dist y z < d₀ := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
              exact hsm.trans_le (min_le_left _ _)
            have := hD y ⟨by linarith, by linarith⟩ z ⟨by linarith, hzv⟩ hdist
            rw [Real.dist_eq] at this
            have h' := (abs_lt.mp this).2
            have : 0 ≤ S * (z - y) := mul_nonneg hS0 (by linarith)
            linarith
          · have hMy := hM y ⟨by linarith, by linarith⟩
            have hMz := hM z ⟨by linarith, hzv⟩
            rw [Real.norm_eq_abs] at hMy hMz
            have h1 : D y - D z ≤ 2 * max M 0 := by
              have := (abs_le.mp hMy).2; have := (abs_le.mp hMz).1
              have := le_max_left M 0; linarith
            have h2 : 2 * max M 0 ≤ S * min d₀ 1 := (div_le_iff₀ hd₁).mp hSB
            have h3 : S * min d₀ 1 ≤ S * (z - y) := mul_le_mul_of_nonneg_left hbig hS0
            linarith
        change lppValue n ((fun j => f (j + 1)) + fun j => φ (j + 1)) y - (f 0 y + φ 0 y) ≤ _
        linarith
      · have hcmp : lppValue n ((fun j => f (j + 1)) + fun j => φ (j + 1)) y ≤
            lppValue n (fun j => f (j + 1)) y + φ (n + 1) y := hle y
        have hsup : lppValue n (fun j => f (j + 1)) y - f 0 y ≤ Λ z :=
          le_ciSup (f := fun w : Iic z => lppValue n (fun j => f (j + 1)) w - f 0 w) (hbdd z)
            ⟨y, hyz⟩
        have hmon : (⇑(φ (n + 1)) - ⇑(φ 0)) y ≤ (⇑(φ (n + 1)) - ⇑(φ 0)) (z - 1) :=
          hmono 0 (n + 1) (by omega) le_rfl hy1.le
        simp only [Pi.sub_apply] at hmon
        have hst := hsteep 0 (n + 1) (by omega) le_rfl (z - 1) z (by rw [hcast]; linarith)
          (by linarith) hzv
        have hΛz := hM' z ⟨hzu, hzv⟩
        rw [Real.norm_eq_abs] at hΛz
        have hΛD := (abs_le.mp hΛz).2
        simp only [Pi.sub_apply] at hΛD
        rw [show z - (z - 1) = 1 by ring, mul_one] at hst
        change lppValue n ((fun j => f (j + 1)) + fun j => φ (j + 1)) y - (f 0 y + φ 0 y) ≤ _
        linarith
    rw [lppValue_succ_apply]
    have hsup := ciSup_le fun y : Iic z => hterm y y.2
    have hDz : D z = f (n + 1) z - f 0 z := rfl
    simp only [Pi.add_apply, ContinuousMap.add_apply] at hsup ⊢
    linarith

end KPZIdentification.DZ.Tilt

end
