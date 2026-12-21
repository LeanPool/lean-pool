/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.FutureSup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The queueing maps `D` and `R` of Seppäläinen–Sorensen

For continuous paths `Z` (arrivals) and `B` (service), Seppäläinen–Sorensen (Prob. Math. Phys. 4
(2023), arXiv:2112.10729v5, (3.8)–(3.9)) define

* `D(Z, B)(t) = B(t) + sup_{0 ≤ s} (B - Z)(s) - sup_{t ≤ s} (B - Z)(s)` (departures),
* `R(Z, B)(t) = Z(t) + sup_{t ≤ s} (B - Z)(s) - sup_{0 ≤ s} (B - Z)(s)` (dual service).

We use the future supremum `fsup` (junk value off its decay class). The file records asymptotic
slopes (SS23b Lemma 7.3), the shift and scaling equivariances, and measurability. -/

public section

open Set Filter
open scoped Topology

namespace KPZIdentification.StationaryHorizon

/-- The departure map `D(Z, B)` of SS23b (3.8). -/
@[expose] noncomputable def queueD (Z B : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  B + ContinuousMap.const ℝ (fsup (B - Z) 0) - fsup (B - Z)

/-- The dual service map `R(Z, B)` of SS23b (3.9). -/
@[expose] noncomputable def queueR (Z B : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  Z - ContinuousMap.const ℝ (fsup (B - Z) 0) + fsup (B - Z)

theorem queueD_apply (Z B : C(ℝ, ℝ)) (t : ℝ) :
    queueD Z B t = B t + fsup (B - Z) 0 - fsup (B - Z) t := rfl

theorem queueR_apply (Z B : C(ℝ, ℝ)) (t : ℝ) :
    queueR Z B t = Z t - fsup (B - Z) 0 + fsup (B - Z) t := rfl

theorem queueD_add_queueR (Z B : C(ℝ, ℝ)) : queueD Z B + queueR Z B = Z + B := by
  ext t
  simp only [ContinuousMap.add_apply, queueD_apply, queueR_apply]
  ring

theorem queueD_zero (Z B : C(ℝ, ℝ)) : queueD Z B 0 = B 0 := by
  rw [queueD_apply]; ring

theorem queueR_zero (Z B : C(ℝ, ℝ)) : queueR Z B 0 = Z 0 := by
  rw [queueR_apply]; ring

/-! ### Equivariances -/

/-- A common additive path leaves `B - Z` unchanged. -/
theorem queueD_add_add (Z B ℓ : C(ℝ, ℝ)) : queueD (Z + ℓ) (B + ℓ) = queueD Z B + ℓ := by
  have h : B + ℓ - (Z + ℓ) = B - Z := by abel
  ext t
  simp only [queueD_apply, h, ContinuousMap.add_apply]
  ring

theorem queueR_add_add (Z B ℓ : C(ℝ, ℝ)) : queueR (Z + ℓ) (B + ℓ) = queueR Z B + ℓ := by
  have h : B + ℓ - (Z + ℓ) = B - Z := by abel
  ext t
  simp only [queueR_apply, h, ContinuousMap.add_apply]
  ring

/-- Shifting the arrivals by a constant does not change the departures. -/
theorem queueD_add_const_left (Z B : C(ℝ, ℝ)) (c : ℝ) (h : FutureDecay (B - Z)) :
    queueD (Z + ContinuousMap.const ℝ c) B = queueD Z B := by
  have he : B - (Z + ContinuousMap.const ℝ c) = (B - Z) + ContinuousMap.const ℝ (-c) := by
    ext t; simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.const_apply]; ring
  ext t
  simp only [queueD_apply, he, fsup_add_const h, ContinuousMap.add_apply,
    ContinuousMap.const_apply]
  ring

/-- Shifting the service by a constant shifts the departures by it. -/
theorem queueD_add_const_right (Z B : C(ℝ, ℝ)) (c : ℝ) (h : FutureDecay (B - Z)) :
    queueD Z (B + ContinuousMap.const ℝ c) = queueD Z B + ContinuousMap.const ℝ c := by
  have he : B + ContinuousMap.const ℝ c - Z = (B - Z) + ContinuousMap.const ℝ c := by abel
  ext t
  simp only [queueD_apply, he, fsup_add_const h, ContinuousMap.add_apply,
    ContinuousMap.const_apply]
  ring

theorem queueD_smul (Z B : C(ℝ, ℝ)) {c : ℝ} (hc : 0 < c) (h : FutureDecay (B - Z)) :
    queueD (c • Z) (c • B) = c • queueD Z B := by
  have he : c • B - c • Z = c • (B - Z) := (smul_sub c B Z).symm
  ext t
  simp only [queueD_apply, he, fsup_smul h hc, ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem queueR_smul (Z B : C(ℝ, ℝ)) {c : ℝ} (hc : 0 < c) (h : FutureDecay (B - Z)) :
    queueR (c • Z) (c • B) = c • queueR Z B := by
  have he : c • B - c • Z = c • (B - Z) := (smul_sub c B Z).symm
  ext t
  simp only [queueR_apply, he, fsup_smul h hc, ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-! ### Asymptotic slopes -/

/-- The path `f` has asymptotic slope `a` at `+∞`. -/
@[expose] def HasSlope (f : C(ℝ, ℝ)) (a : ℝ) : Prop := Tendsto (fun t => f t / t) atTop (𝓝 a)

theorem HasSlope.add {f g : C(ℝ, ℝ)} {a b : ℝ} (hf : HasSlope f a) (hg : HasSlope g b) :
    HasSlope (f + g) (a + b) := by
  unfold HasSlope at *
  simpa only [ContinuousMap.add_apply, add_div] using hf.add hg

theorem HasSlope.sub {f g : C(ℝ, ℝ)} {a b : ℝ} (hf : HasSlope f a) (hg : HasSlope g b) :
    HasSlope (f - g) (a - b) := by
  unfold HasSlope at *
  simpa only [ContinuousMap.sub_apply, sub_div] using hf.sub hg

theorem HasSlope.smul {f : C(ℝ, ℝ)} {a : ℝ} (hf : HasSlope f a) (c : ℝ) :
    HasSlope (c • f) (c * a) := by
  unfold HasSlope at *
  simpa only [ContinuousMap.smul_apply, smul_eq_mul, mul_div_assoc] using hf.const_mul c

theorem hasSlope_const (c : ℝ) : HasSlope (ContinuousMap.const ℝ c) 0 := by
  unfold HasSlope
  have h : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa only [ContinuousMap.const_apply] using h

theorem HasSlope.add_const {f : C(ℝ, ℝ)} {a : ℝ} (hf : HasSlope f a) (c : ℝ) :
    HasSlope (f + ContinuousMap.const ℝ c) a := by
  simpa only [add_zero] using hf.add (hasSlope_const c)

theorem HasSlope.sub_const {f : C(ℝ, ℝ)} {a : ℝ} (hf : HasSlope f a) (c : ℝ) :
    HasSlope (f - ContinuousMap.const ℝ c) a := by
  simpa only [sub_zero] using hf.sub (hasSlope_const c)

theorem HasSlope.futureDecay {g : C(ℝ, ℝ)} {a : ℝ} (hg : HasSlope g a) (ha : a < 0) :
    FutureDecay g := by
  have hev : ∀ᶠ t in atTop, g t / t < a / 2 := hg.eventually (gt_mem_nhds (by linarith))
  have hlin : Tendsto (fun t : ℝ => a / 2 * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  unfold FutureDecay
  refine tendsto_atBot_mono' atTop ?_ hlin
  filter_upwards [hev, eventually_gt_atTop 0] with t ht ht0
  exact ((div_lt_iff₀ ht0).1 ht).le

/-- The future supremum keeps a negative asymptotic slope. -/
theorem hasSlope_fsup {g : C(ℝ, ℝ)} {a : ℝ} (hg : HasSlope g a) (ha : a < 0) :
    HasSlope (fsup g) a := by
  have hd := hg.futureDecay ha
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hg.eventually (lt_mem_nhds hb), eventually_gt_atTop 0] with t ht ht0
    exact ht.trans_le (div_le_div_of_nonneg_right (self_le_fsup hd t) ht0.le)
  · set c := (a + min b 0) / 2 with hc
    have hac : a < c := by
      have : a < min b 0 := lt_min hb ha
      linarith
    have hcb : c < b := by
      have : min b 0 ≤ b := min_le_left _ _
      linarith
    have hc0 : c < 0 := by
      have : min b 0 ≤ 0 := min_le_right _ _
      linarith
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hg.eventually (gt_mem_nhds hac)).and (eventually_gt_atTop 0))
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0] with t ht ht0
    have hle : fsup g t ≤ c * t := fsup_le hd fun x hx => by
      obtain ⟨h1, h2⟩ := hT x (ht.trans hx)
      have := (div_lt_iff₀ h2).1 h1
      nlinarith
    exact lt_of_le_of_lt ((div_le_iff₀ ht0).2 hle) hcb

/-- SS23b Lemma 7.3: if `Z` has slope `b`, `B` has slope `a < b`, then `D(Z, B)` has slope `b`
and `R(Z, B)` has slope `a`. -/
theorem hasSlope_queueD {Z B : C(ℝ, ℝ)} {a b : ℝ} (hZ : HasSlope Z b) (hB : HasSlope B a)
    (hab : a < b) : HasSlope (queueD Z B) b := by
  have h := hasSlope_fsup (hB.sub hZ) (by linarith)
  have := (hB.add_const (fsup (B - Z) 0)).sub h
  unfold queueD
  convert this using 1
  ring

theorem hasSlope_queueR {Z B : C(ℝ, ℝ)} {a b : ℝ} (hZ : HasSlope Z b) (hB : HasSlope B a)
    (hab : a < b) : HasSlope (queueR Z B) a := by
  have h := hasSlope_fsup (hB.sub hZ) (by linarith)
  have := (hZ.sub_const (fsup (B - Z) 0)).add h
  unfold queueR
  convert this using 1
  ring

theorem HasSlope.futureDecay_sub {Z B : C(ℝ, ℝ)} {a b : ℝ} (hZ : HasSlope Z b)
    (hB : HasSlope B a) (hab : a < b) : FutureDecay (B - Z) :=
  (hB.sub hZ).futureDecay (by linarith)

/-! ### Measurability -/

theorem measurable_queueD : Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => queueD p.1 p.2) := by
  have hsub : Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => p.2 - p.1) :=
    ContinuousMap.measurable_iff_eval.2 fun t =>
      ((ContinuousMap.measurable_eval t).comp measurable_snd).sub
        ((ContinuousMap.measurable_eval t).comp measurable_fst)
  have hf := measurable_fsup.comp hsub
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  change Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) =>
    p.2 t + fsup (p.2 - p.1) 0 - fsup (p.2 - p.1) t)
  exact (((ContinuousMap.measurable_eval t).comp measurable_snd).add
    ((ContinuousMap.measurable_eval 0).comp hf)).sub ((ContinuousMap.measurable_eval t).comp hf)

theorem measurable_queueR : Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => queueR p.1 p.2) := by
  have hsub : Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => p.2 - p.1) :=
    ContinuousMap.measurable_iff_eval.2 fun t =>
      ((ContinuousMap.measurable_eval t).comp measurable_snd).sub
        ((ContinuousMap.measurable_eval t).comp measurable_fst)
  have hf := measurable_fsup.comp hsub
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  change Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) =>
    p.1 t - fsup (p.2 - p.1) 0 + fsup (p.2 - p.1) t)
  exact (((ContinuousMap.measurable_eval t).comp measurable_fst).sub
    ((ContinuousMap.measurable_eval 0).comp hf)).add ((ContinuousMap.measurable_eval t).comp hf)

end KPZIdentification.StationaryHorizon
