/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Field.GeomSum

/-! A frequency bound for dyadic exceedances (pl:3654–3660). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace FPPCurvature

private noncomputable def freqCount (R : Finset ℕ) (Z lam s l v : ℝ) : ℕ :=
  (R.filter fun j => Z * chiRatio s ((2 : ℝ) ^ j * l) ^ lam < v).card

private theorem freqCount_le (R : Finset ℕ) (Z lam s l v : ℝ) :
    freqCount R Z lam s l v ≤ R.card := Finset.card_filter_le _ _

private theorem measurable_freqCount (R : Finset ℕ) (Z lam s l : ℝ) :
    Measurable (freqCount R Z lam s l) := by
  have heq : freqCount R Z lam s l = fun v =>
      ∑ j ∈ R, if Z * chiRatio s ((2 : ℝ) ^ j * l) ^ lam < v then (1 : ℕ) else 0 := by
    funext v
    rw [freqCount, ← Finset.sum_filter]
    simp
  rw [heq]
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const

-- The two extreme bad radii already force a large value on the interval.
private theorem freqCount_threshold (R : Finset ℕ) {Z lam s l v : ℝ}
    (hZ : 0 < Z) (hlam : 0 < lam) (hs : 0 < s) (hl : 0 < l)
    {m : ℕ} (hm : m < freqCount R Z lam s l v) :
    Z * Real.exp ((lam * Real.log 2 / 2) * m) < v := by
  let T := R.filter fun j => Z * chiRatio s ((2 : ℝ) ^ j * l) ^ lam < v
  have hT : T.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hm)
  let lo := T.min' hT
  let hi := T.max' hT
  have hlo := Finset.min'_mem T hT
  have hhi := Finset.max'_mem T hT
  have hsub : T ⊆ Finset.Icc lo hi := fun j hj =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hj, Finset.le_max' _ _ hj⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  change m < T.card at hm
  have hspan : (m : ℝ) + (lo : ℝ) ≤ (hi : ℝ) := by
    exact_mod_cast (show m + lo ≤ hi by omega)
  let x := (2 : ℝ) ^ lo * l
  let y := (2 : ℝ) ^ hi * l
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hvlo : Z * (s / x) ^ lam < v :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (le_max_left _ _) hlam.le) hZ.le).trans_lt
      (Finset.mem_filter.mp hlo).2
  have hvhi : Z * (y / s) ^ lam < v :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hlam.le) hZ.le).trans_lt
      (Finset.mem_filter.mp hhi).2
  have hv : 0 < v := (by positivity : 0 < Z * (s / x) ^ lam).trans hvlo
  have hloglo := Real.strictMonoOn_log (show 0 < Z * (s / x) ^ lam by positivity) hv hvlo
  have hloghi := Real.strictMonoOn_log (show 0 < Z * (y / s) ^ lam by positivity) hv hvhi
  rw [Real.log_mul hZ.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_div hs.ne' hx.ne'] at hloglo
  rw [Real.log_mul hZ.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_div hy.ne' hs.ne'] at hloghi
  have hlogs : Real.log y - Real.log x = ((hi : ℝ) - (lo : ℝ)) * Real.log 2 := by
    dsimp [x, y]
    rw [Real.log_mul (by positivity) hl.ne', Real.log_mul (by positivity) hl.ne',
      Real.log_pow, Real.log_pow]
    ring
  have hgap : (m : ℝ) * Real.log 2 ≤ Real.log y - Real.log x := by
    rw [hlogs]
    exact mul_le_mul_of_nonneg_right (by linarith only [hspan]) (Real.log_nonneg (by norm_num))
  apply Real.strictMonoOn_log.lt_iff_lt (show 0 < Z * Real.exp ((lam * Real.log 2 / 2) * m) by
    positivity) hv |>.mp
  rw [Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
  nlinarith only [hloglo, hloghi, mul_le_mul_of_nonneg_left hgap hlam.le]

private theorem freqChooseThreshold {C c κ b a : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hκ : 0 < κ) (hb : 0 < b) (ha : 0 < a) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ m : ℕ,
      C * Real.exp (-c * (Z * Real.exp (b * m)) ^ κ) ≤
        Real.exp (-(a + 1) * (m + 1)) := by
  let B := a + 1 + max 0 (Real.log C) + (a + 1) / (b * κ)
  have hB : 0 < B := by dsimp [B]; positivity
  let Z := (1 + B / c) ^ (1 / κ)
  have hbase : 1 ≤ 1 + B / c := by linarith only [div_pos hB hc]
  have hZ : 1 ≤ Z := Real.one_le_rpow hbase (by positivity)
  have hZpow : Z ^ κ = 1 + B / c := by
    dsimp [Z]
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hκ.ne', Real.rpow_one]
  have hlarge : B ≤ c * Z ^ κ := by
    rw [hZpow, mul_add, mul_one, mul_div_cancel₀ _ hc.ne']
    linarith
  have hlog : a + 1 + Real.log C ≤ c * Z ^ κ := by
    apply le_trans _ hlarge
    dsimp [B]
    linarith only [le_max_right 0 (Real.log C), div_pos (show 0 < a + 1 by positivity)
      (mul_pos hb hκ)]
  have hslope : a + 1 ≤ c * Z ^ κ * (b * κ) := by
    apply (div_le_iff₀ (mul_pos hb hκ)).mp
    apply le_trans _ hlarge
    dsimp [B]
    linarith only [le_max_left 0 (Real.log C), ha]
  refine ⟨Z, hZ, fun m => ?_⟩
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    ← Real.exp_log hC, ← Real.exp_add, Real.exp_le_exp]
  have hlin := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b * (m : ℝ) * κ))
    (show 0 ≤ c * Z ^ κ by positivity)
  have hm := mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg m)
  nlinarith only [hlin, hlog, hm]

private theorem freqCount_moment {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {a : ℝ} {N : Ω → ℕ} (hN : Measurable N)
    (M : ℕ) (hM : ∀ ω, N ω ≤ M)
    (htail : ∀ m : ℕ, Q {ω | m < N ω} ≤ ENNReal.ofReal (Real.exp (-(a + 1) * (m + 1)))) :
    Integrable (fun ω => Real.exp (a * N ω)) Q ∧ mgf (fun ω => (N ω : ℝ)) Q a ≤ 2 := by
  let E (m : ℕ) := {ω | m < N ω}
  let f (m : ℕ) (ω : Ω) := (E m).indicator (fun _ => Real.exp (a * (m + 1))) ω
  have hE (m : ℕ) : MeasurableSet (E m) := measurableSet_lt measurable_const hN
  have hf (m : ℕ) : Integrable (f m) Q := (integrable_const _).indicator (hE m)
  have hg : Integrable (fun ω => 1 + ∑ m ∈ Finset.range M, f m ω) Q :=
    (integrable_const _).add (integrable_finsetSum _ fun m _ => hf m)
  have hpoint (ω : Ω) : Real.exp (a * N ω) ≤ 1 + ∑ m ∈ Finset.range M, f m ω := by
    have hnon (m : ℕ) : 0 ≤ f m ω :=
      Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    rcases Nat.eq_zero_or_pos (N ω) with h | h
    · simpa only [h, Nat.cast_zero, mul_zero, Real.exp_zero, le_add_iff_nonneg_right] using
        Finset.sum_nonneg (fun m _ => hnon m)
    · have hmem : N ω - 1 ∈ Finset.range M := Finset.mem_range.mpr (by have := hM ω; omega)
      have hEvent : ω ∈ E (N ω - 1) := by change N ω - 1 < N ω; omega
      have hterm : f (N ω - 1) ω = Real.exp (a * N ω) := by
        dsimp [f]
        rw [Set.indicator_of_mem hEvent]
        norm_cast
        rw [Nat.sub_add_cancel h]
      rw [← hterm]
      exact (Finset.single_le_sum (fun m _ => hnon m) hmem).trans (by linarith)
  have hInt : Integrable (fun ω => Real.exp (a * N ω)) Q := by
    have hmeas : Measurable (fun ω => Real.exp (a * N ω)) :=
      (measurable_const.mul (((measurable_of_countable _ : Measurable (fun n : ℕ => (n : ℝ)))).comp
        hN)).exp
    refine hg.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [] with ω
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hpoint ω
  refine ⟨hInt, ?_⟩
  have hterm (m : ℕ) : ∫ ω, f m ω ∂Q ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail m)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
    dsimp [f]
    rw [integral_indicator_const _ (hE m), smul_eq_mul]
    calc
      _ ≤ Real.exp (-(a + 1) * (m + 1)) * Real.exp (a * (m + 1)) :=
        mul_le_mul_of_nonneg_right hreal (Real.exp_pos _).le
      _ = Real.exp (-1) ^ (m + 1) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        push_cast
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        have h := Real.add_one_le_exp (1 : ℝ)
        linarith) _
  have hgeom : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
    simp_rw [pow_succ, ← Finset.sum_mul]
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    norm_num
    have h : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
    linarith
  calc
    _ ≤ ∫ ω, (1 + ∑ m ∈ Finset.range M, f m ω) ∂Q := integral_mono hInt hg hpoint
    _ = 1 + ∑ m ∈ Finset.range M, ∫ ω, f m ω ∂Q := by
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun m _ => hf m),
        integral_finsetSum _ (fun m _ => hf m)]
      simp
    _ ≤ 2 := by
      have h := (Finset.sum_le_sum fun m (_ : m ∈ Finset.range M) => hterm m).trans hgeom
      linarith

/-- **Lemma l:freq, generic form** (pl:3654–3660; used by o:resample pl:4165–4169 and x:freq
pl:4966–4970): independent variables indexed by intervals with uniform stretched exponential
tails exceed `Z χ(h_I, r)^{λ}` at a fraction `> δ₀` of the dyadic radii only with probability
`O(n^{−D})`. -/
theorem measure_frac_exceed_le {Ω : Type*} [MeasurableSpace Ω]
    (C c κ lam A a' : ℝ) (hC : 0 < C) (hc : 0 < c) (hκ : 0 < κ) (hlam : 0 < lam) (hA : 0 < A)
    (ha' : 0 < a') (δ₀ D : ℝ) (hδ₀ : 0 < δ₀) (hD : 0 < D) : open scoped Classical in
    ∃ Z C' : ℝ, 1 ≤ Z ∧ 0 < C' ∧ ∀ n : ℕ, 2 ≤ n → ∀ L : ℕ, 1 ≤ L →
      ∀ {ι : Type*} (S : Finset ι) (hI : ι → ℝ) (R : Finset ℕ),
        (S.card : ℝ) ≤ A * Real.log n → a' * Real.log n ≤ R.card → (∀ I ∈ S, 0 < hI I) →
        ∀ (Q : Measure Ω) [IsProbabilityMeasure Q] (V : ι → Ω → ℝ),
          (∀ I, Measurable (V I)) → iIndepFun V Q →
          (∀ I ∈ S, ∀ s : ℝ, 0 ≤ s → Q {ω | s < V I ω} ≤ ENNReal.ofReal (C * Real.exp (-c * s ^ κ)))
          →
          Q {ω | δ₀ * R.card < ((R.filter fun j => ∃ I ∈ S,
              Z * chiRatio (hI I) ((2 : ℝ) ^ j * L) ^ lam < V I ω).card : ℝ)} ≤
            ENNReal.ofReal (C' * (n : ℝ) ^ (-D)) := by
  classical
  let a := (D + A * Real.log 2) / (δ₀ * a')
  have ha : 0 < a := div_pos (add_pos_of_pos_of_nonneg hD
    (mul_nonneg hA.le (Real.log_nonneg (by norm_num)))) (mul_pos hδ₀ ha')
  have hb : 0 < lam * Real.log 2 / 2 := by
    exact div_pos (mul_pos hlam (Real.log_pos (by norm_num))) (by norm_num)
  obtain ⟨Z, hZ, hthreshold⟩ := freqChooseThreshold hC hc hκ hb ha
  refine ⟨Z, 1, hZ, zero_lt_one, ?_⟩
  intro n hn L hL ι S hI R hS hR hpos Q _ V hV hInd htail
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  let N (I : ι) (ω : Ω) := freqCount R Z lam (hI I) L (V I ω)
  let X (I : ι) (ω : Ω) := (N I ω : ℝ)
  have hN (I : ι) : Measurable (N I) := (measurable_freqCount ..).comp (hV I)
  have hX (I : ι) : Measurable (X I) := ((measurable_of_countable _ : Measurable (fun n : ℕ => (n :
  ℝ)))).comp (hN I)
  have hIndX : iIndepFun X Q := hInd.comp
    (fun I v => (freqCount R Z lam (hI I) L v : ℝ))
    (fun _ => ((measurable_of_countable _ : Measurable (fun n : ℕ => (n : ℝ)))).comp
    (measurable_freqCount ..))
  have hmoment (I : ι) (hIS : I ∈ S) :
      Integrable (fun ω => Real.exp (a * X I ω)) Q ∧ mgf (X I) Q a ≤ 2 := by
    apply freqCount_moment Q (hN I) R.card (fun _ => freqCount_le ..)
    intro m
    let s := Z * Real.exp ((lam * Real.log 2 / 2) * m)
    have hs : 0 ≤ s := by dsimp [s]; positivity
    exact (measure_mono (fun _ h => freqCount_threshold (l := L) R
      (zero_lt_one.trans_le hZ) hlam (hpos I hIS) hLpos h)).trans
      ((htail I hIS s hs).trans (ENNReal.ofReal_le_ofReal (hthreshold m)))
  let Y : Ω → ℝ := ∑ I ∈ S, X I
  have hbound : mgf Y Q a ≤ (2 : ℝ) ^ S.card := by
    rw [show Y = ∑ I ∈ S, X I from rfl, hIndX.mgf_sum hX, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun I hIS => (hmoment I hIS).2
  have hcount (ω : Ω) :
      ((R.filter fun j => ∃ I ∈ S, Z * chiRatio (hI I) ((2 : ℝ) ^ j * L) ^ lam < V I ω).card : ℝ)
        ≤ Y ω := by
    let T (I : ι) := R.filter fun j => Z * chiRatio (hI I) ((2 : ℝ) ^ j * L) ^ lam < V I ω
    have heq : (R.filter fun j => ∃ I ∈ S,
        Z * chiRatio (hI I) ((2 : ℝ) ^ j * L) ^ lam < V I ω) = S.biUnion T := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_biUnion, T]
      exact ⟨fun ⟨hj, I, hIS, h⟩ => ⟨I, hIS, hj, h⟩,
        fun ⟨I, hIS, hj, h⟩ => ⟨hj, I, hIS, h⟩⟩
    rw [heq]
    convert (show ((S.biUnion T).card : ℝ) ≤ ((∑ I ∈ S, (T I).card : ℕ) : ℝ) by
      exact_mod_cast Finset.card_biUnion_le) using 1
    push_cast
    simp [Y, X, N, T, freqCount, Finset.sum_apply]
  have htailY := measure_ge_le_exp_mul_mgf (X := Y) (μ := Q) (t := a)
    (δ₀ * R.card) ha.le (hIndX.integrable_exp_mul_sum hX fun I hIS => (hmoment I hIS).1)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine (measure_mono (t := {ω | δ₀ * R.card ≤ Y ω}) ?_).trans ?_
  · intro ω hω
    exact (lt_of_lt_of_le hω (hcount ω)).le
  change Q {ω | δ₀ * R.card ≤ Y ω} ≤ _
  rw [← MeasureTheory.ofReal_measureReal (measure_ne_top Q {ω | δ₀ * R.card ≤ Y ω})]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-a * (δ₀ * R.card)) * (2 : ℝ) ^ S.card :=
      htailY.trans (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le)
    _ = Real.exp (-a * (δ₀ * R.card) + (S.card : ℝ) * Real.log 2) := by
      rw [Real.exp_add, mul_comm (S.card : ℝ), Real.exp_mul (Real.log 2),
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    _ ≤ Real.exp (-D * Real.log n) := by
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hδ₀.le) ha.le
      have h₂ := mul_le_mul_of_nonneg_right hS (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      have heq : a * (δ₀ * a') = D + A * Real.log 2 := by
        exact div_mul_cancel₀ _ (mul_pos hδ₀ ha').ne'
      calc
        _ ≤ -(a * (δ₀ * (a' * Real.log n))) + (A * Real.log n) * Real.log 2 := by
          linarith only [h₁, h₂]
        _ = -D * Real.log n := by
          rw [show a * (δ₀ * (a' * Real.log n)) = (a * (δ₀ * a')) * Real.log n by ring, heq]
          ring
    _ = _ := by rw [one_mul, Real.rpow_def_of_pos hnpos]; congr 1; ring

end FPPCurvature
