/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldAt
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldColumn
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepErr

import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Profiles
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepCrude
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Compactness.Compact

/-!
# The good events of DZ Lemma 3.10

With `E d u = tailStepErr d u` and a constant `ρ`:
* `TailStepLGood ρ L`: the shape bound `|L(x,a;w,b) + (x-w)²/(b-a)| ≤ ρ E (b-a) (|x|+|w|)` on
  `[0, 1]`-times, and metric composition;
* `TailStepColGood ρ u y C`: the shape bound for a column `C = M(·, u; y, 1)`;
* `TailStepPairGood ρ s t y b b₂ (A, g)`: two column bounds and a two-sided comparison of
  `A = M(·, s; y, 1)` with `g = M(·, t; y, 1)` through the parabola `-(z-w)²/(t-s)`.

The pair event is closed in `C(ℝ) × C(ℝ)` (`isClosed_tailStepPairGood`), so its probability depends
only on the joint law of the two columns; and it holds for the columns of any field with
`TailStepLGood` (`tailStepPairGood_of_lGood`).
-/

public section

open Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape

/-- The shape bound with constant `ρ` on `[0, 1]`-times, and metric composition. -/
@[expose] def TailStepLGood (ρ : ℝ) (L : Field) : Prop :=
  (∀ (a b : ℝ) (hab : a < b), 0 ≤ a → b ≤ 1 → ∀ x w : ℝ,
    |fieldAt L a b hab x w + (x - w) ^ 2 / (b - a)| ≤ ρ * tailStepErr (b - a) (|x| + |w|)) ∧
  ∀ (s u t x y : ℝ) (hsu : s < u) (hut : u < t),
    IsLUB (range fun z => fieldAt L s u hsu x z + fieldAt L u t hut z y)
      (fieldAt L s t (hsu.trans hut) x y)

/-- The shape bound for the column `C = M(·, u; y, 1)`. -/
@[expose] def TailStepColGood (ρ u y : ℝ) (C : C(ℝ, ℝ)) : Prop :=
  ∀ z : ℝ, |C z + (z - y) ^ 2 / (1 - u)| ≤ ρ * tailStepErr (1 - u) (|z| + |y|)

/-- The comparison of the columns `A = M(·, s; y, 1)` and `g = M(·, t; y, 1)`. -/
@[expose] def TailStepPairGood (ρ s t y b b₂ : ℝ) (p : C(ℝ, ℝ) × C(ℝ, ℝ)) : Prop :=
  TailStepColGood ρ s y p.1 ∧ TailStepColGood ρ t y p.2 ∧
  (∀ z w : ℝ, p.2 w - (z - w) ^ 2 / (t - s) - ρ * tailStepErr (t - s) (|z| + |w|) ≤ p.1 z) ∧
  ∀ z : ℝ, |z| ≤ b → ∃ w ∈ Icc (-b₂) b₂,
    p.1 z ≤ p.2 w - (z - w) ^ 2 / (t - s) + 2 * (ρ * tailStepErr (t - s) (|z| + |w|))

/-- The radius of the box containing near-maximizers of `w ↦ M(z,s;w,t) + M(w,t;y,1)`, `|z| ≤ b`. -/
@[expose] def tailStepRadius₂ (ρ y b : ℝ) : ℝ :=
  b + |y| + 1 + ρ * (441 + 64 * (b + |y|))

theorem continuous_tailStepErr_comp (d z : ℝ) :
    Continuous fun w : ℝ => tailStepErr d (|z| + |w|) := by
  unfold tailStepErr
  refine continuous_const.mul (((Continuous.log (by fun_prop) fun w => ?_).sub
    continuous_const).pow 2)
  positivity

theorem isClosed_tailStepColGood (ρ u y : ℝ) : IsClosed {C | TailStepColGood ρ u y C} := by
  simp only [TailStepColGood, ofPred_forall]
  exact isClosed_iInter fun z => isClosed_le
    (((continuous_eval_const z).add continuous_const).abs) continuous_const

theorem isClosed_tailStepPairGood (ρ s t y b b₂ : ℝ) :
    IsClosed {p | TailStepPairGood ρ s t y b b₂ p} := by
  have h1 : IsClosed {p : C(ℝ, ℝ) × C(ℝ, ℝ) | TailStepColGood ρ s y p.1} :=
    (isClosed_tailStepColGood ρ s y).preimage continuous_fst
  have h2 : IsClosed {p : C(ℝ, ℝ) × C(ℝ, ℝ) | TailStepColGood ρ t y p.2} :=
    (isClosed_tailStepColGood ρ t y).preimage continuous_snd
  have h3 : IsClosed {p : C(ℝ, ℝ) × C(ℝ, ℝ) | ∀ z w : ℝ, p.2 w - (z - w) ^ 2 / (t - s) -
      ρ * tailStepErr (t - s) (|z| + |w|) ≤ p.1 z} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun w => isClosed_le
      ((((continuous_eval_const w).comp continuous_snd).sub continuous_const).sub continuous_const)
      ((continuous_eval_const z).comp continuous_fst)
  have h4 : IsClosed {p : C(ℝ, ℝ) × C(ℝ, ℝ) | ∀ z : ℝ, |z| ≤ b → ∃ w ∈ Icc (-b₂) b₂,
      p.1 z ≤ p.2 w - (z - w) ^ 2 / (t - s) + 2 * (ρ * tailStepErr (t - s) (|z| + |w|))} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun z => isClosed_iInter fun _ => ?_
    set S : Set ((C(ℝ, ℝ) × C(ℝ, ℝ)) × Icc (-b₂) b₂) := {q | q.1.1 z ≤ q.1.2 q.2 -
      (z - q.2) ^ 2 / (t - s) + 2 * (ρ * tailStepErr (t - s) (|z| + |(q.2 : ℝ)|))}
    have hS : IsClosed S := by
      have hw : Continuous fun q : (C(ℝ, ℝ) × C(ℝ, ℝ)) × Icc (-b₂) b₂ => (q.2 : ℝ) :=
        continuous_subtypeVal.comp continuous_snd
      have hg : Continuous fun q : (C(ℝ, ℝ) × C(ℝ, ℝ)) × Icc (-b₂) b₂ => q.1.2 (q.2 : ℝ) :=
        (continuous_snd.comp continuous_fst).eval hw
      have hA : Continuous fun q : (C(ℝ, ℝ) × C(ℝ, ℝ)) × Icc (-b₂) b₂ => q.1.1 z :=
        (continuous_eval_const z).comp (continuous_fst.comp continuous_fst)
      exact isClosed_le hA ((hg.sub (((continuous_const.sub hw).pow 2).div_const _)).add
        (continuous_const.mul (continuous_const.mul ((continuous_tailStepErr_comp _ z).comp hw))))
    have e : {p : C(ℝ, ℝ) × C(ℝ, ℝ) | ∃ w ∈ Icc (-b₂) b₂, p.1 z ≤ p.2 w - (z - w) ^ 2 / (t - s) +
        2 * (ρ * tailStepErr (t - s) (|z| + |w|))} = Prod.fst '' S := by
      ext p
      constructor
      · rintro ⟨w, hw, h⟩
        exact ⟨(p, ⟨w, hw⟩), h, rfl⟩
      · rintro ⟨⟨_, w⟩, h, rfl⟩
        exact ⟨w, w.property, h⟩
    rw [e]
    exact isClosedMap_fst_of_compactSpace S hS
  exact h1.inter (h2.inter (h3.inter h4))

/-- The crude upper shape bound: durations at most `1` only strengthen the parabola. -/
theorem tailStep_upper_of_abs_le {v q d ρ u : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hu : 0 ≤ u)
    (hρ : 0 ≤ ρ) (h : |v + q ^ 2 / d| ≤ ρ * tailStepErr d u) :
    v ≤ -q ^ 2 + ρ * (136 + 16 * u) := by
  have h1 := (abs_le.mp h).2
  have h2 : q ^ 2 ≤ q ^ 2 / d := by
    rw [le_div_iff₀ hd]; nlinarith [sq_nonneg q]
  have h3 := mul_le_mul_of_nonneg_left (tailStepErr_le_lin hd hd1 hu) hρ
  linarith

/-- `d^{1/3} ≤ tailStepErr d u`, since `log 8 ≥ 1`. -/
theorem tailStep_rpow_le_err {d u : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hu : 0 ≤ u) :
    d ^ ((1 : ℝ) / 3) ≤ tailStepErr d u := by
  have h1 : 1 ≤ Real.log (8 + 2 * u) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h2 : Real.log d ≤ 0 := Real.log_nonpos hd.le hd1
  have h3 : 1 ≤ (Real.log (8 + 2 * u) - Real.log d) ^ 2 := one_le_pow₀ (by linarith)
  exact le_mul_of_one_le_right (Real.rpow_nonneg hd.le _) h3

theorem tailStepColGood_of_lGood {ρ : ℝ} {K : Field} (hK : TailStepLGood ρ K) {s : ℝ}
    (hs : 0 ≤ s) (hs1 : s < 1) (y : ℝ) : TailStepColGood ρ s y (fieldColumn s 1 hs1 y K) :=
  fun z => hK.1 s 1 hs1 hs le_rfl z y

/-- On the good event the columns of the field satisfy the pair comparison. -/
theorem tailStepPairGood_of_lGood {ρ : ℝ} (hρ : 0 < ρ) {K : Field} (hK : TailStepLGood ρ K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) (y b : ℝ) :
    TailStepPairGood ρ s t y b (tailStepRadius₂ ρ y b)
      (fieldColumn s 1 (hst.trans ht) y K, fieldColumn t 1 ht y K) := by
  refine ⟨tailStepColGood_of_lGood hK hs _ y, tailStepColGood_of_lGood hK (hs.trans hst.le) ht y,
    fun z w => ?_, fun z hz => ?_⟩
  · have h1 := (abs_le.mp (hK.1 s t hst hs ht.le z w)).1
    have h2 := (hK.2 s t 1 z y hst ht).1 ⟨w, rfl⟩
    change fieldAt K t 1 ht w y - _ - _ ≤ fieldAt K s 1 _ z y
    dsimp only at h2
    linarith
  · have hd : 0 < t - s := sub_pos.mpr hst
    have hd1 : t - s ≤ 1 := by linarith
    have he : 0 < 1 - t := sub_pos.mpr ht
    set c := (t - s) ^ ((1 : ℝ) / 3)
    have hc0 : 0 < c := Real.rpow_pos_of_pos hd _
    have hc1 : c ≤ 1 := Real.rpow_le_one hd.le hd1 (by norm_num)
    have hρc : 0 < ρ * c := mul_pos hρ hc0
    obtain ⟨_, ⟨w, rfl⟩, hw, -⟩ :=
      (hK.2 s t 1 z y hst ht).exists_between (sub_lt_self _ hρc)
    have u1 := hK.1 s t hst hs ht.le z w
    have u2 := hK.1 t 1 ht (hs.trans hst.le) le_rfl w y
    have u3 := (abs_le.mp (hK.1 s 1 (hst.trans ht) hs le_rfl z y)).1
    have hzw : 0 ≤ |z| + |w| := by positivity
    have hwy : 0 ≤ |w| + |y| := by positivity
    have hzy : 0 ≤ |z| + |y| := by positivity
    refine ⟨w, ?_, ?_⟩
    · rw [mem_Icc, ← abs_le]
      have k1 := mul_le_mul_of_nonneg_left (tailStepErr_le_lin hd hd1 hzw) hρ.le
      have k2 := mul_le_mul_of_nonneg_left (tailStepErr_le_lin he (by linarith) hwy) hρ.le
      have k3 := mul_le_mul_of_nonneg_left
        (tailStepErr_le_lin (by linarith : 0 < 1 - s) (by linarith) hzy) hρ.le
      have hquad := tailStep_quad_split hd he z w y
      rw [show t - s + (1 - t) = 1 - s by ring] at hquad
      set w₀ := z + (y - z) * (t - s) / (1 - s)
      have hw₀ : |w₀| ≤ |z| + |y| := by
        have := tailStep_abs_interp_le (θ := (t - s) / (1 - s))
          (div_nonneg hd.le (by linarith))
          ((div_le_one (by linarith)).mpr (by linarith)) z y
        rwa [← mul_div_assoc] at this
      have hfac : 1 ≤ (1 - s) / ((t - s) * (1 - t)) := by
        rw [le_div_iff₀ (mul_pos hd he)]
        nlinarith
      have hD2 : (w - w₀) ^ 2 ≤ (w - w₀) ^ 2 * ((1 - s) / ((t - s) * (1 - t))) :=
        le_mul_of_one_le_right (sq_nonneg _) hfac
      have hwD : |w| ≤ |z| + |y| + |w - w₀| := by
        have := abs_add_le (w - w₀) w₀
        rw [sub_add_cancel] at this
        linarith
      have hρw := mul_le_mul_of_nonneg_left hwD hρ.le
      have hρ1 : ρ * c ≤ ρ := mul_le_of_le_one_right hρ.le hc1
      have u1' := (abs_le.mp u1).2
      have u2' := (abs_le.mp u2).2
      have hsq : |w - w₀| ^ 2 ≤ ρ * (409 + 64 * (|z| + |y|)) + 32 * ρ * |w - w₀| := by
        rw [sq_abs]
        linarith
      have hD := tailStep_le_of_sq_le (abs_nonneg _) (by positivity) (by positivity) hsq
      have hρz := mul_le_mul_of_nonneg_left hz hρ.le
      unfold tailStepRadius₂
      linarith
    · have hslack := mul_le_mul_of_nonneg_left (tailStep_rpow_le_err hd hd1 hzw) hρ.le
      have u1' := (abs_le.mp u1).2
      change fieldAt K s 1 _ z y ≤ fieldAt K t 1 ht w y - _ + _
      linarith

end KPZIdentification.DZ

end
