/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import LeanPool.KPZDirectedLandscape.FieldProbability.Boxes.Cover
import LeanPool.KPZDirectedLandscape.FieldProbability.Holder.Moment
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! # Continuous Brownian modifications -/

public section

namespace KPZDirectedLandscape.Brownian

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ## Piecewise affine interpolation of the actual coordinates on finite uniform meshes. -/

private abbrev ModWindow (S : ℝ≥0) := Icc (0 : ℝ≥0) S

private noncomputable def meshTime (d : ℝ≥0) (k : ℕ) : ℝ≥0 := (k : ℝ≥0) * d

private theorem coe_meshTime (d : ℝ≥0) (k : ℕ) :
    (meshTime d k : ℝ) = (k : ℝ) * (d : ℝ) := by
  simp [meshTime]

private theorem meshTime_mono (d : ℝ≥0) : Monotone (meshTime d) :=
  fun _ _ h => mul_le_mul' (by exact_mod_cast h) le_rfl

private theorem meshTime_succ (d : ℝ≥0) (k : ℕ) :
    (meshTime d (k + 1) : ℝ) = (meshTime d k : ℝ) + (d : ℝ) := by
  simp only [coe_meshTime, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem meshTime_zero (d : ℝ≥0) : meshTime d 0 = 0 := by simp [meshTime]

private noncomputable def affinePiece (a : ℕ → ℝ) (d : ℝ≥0) (k : ℕ) (u : ℝ) :
    ℝ := a k + ((u - (meshTime d k : ℝ)) / (d : ℝ)) * (a (k + 1) - a k)

private theorem affinePiece_left (a : ℕ → ℝ) (d : ℝ≥0) (k : ℕ) :
    affinePiece a d k (meshTime d k) = a k := by simp [affinePiece]

private theorem affinePiece_right (a : ℕ → ℝ) {d : ℝ≥0} (hd : 0 < d) (k : ℕ) :
    affinePiece a d k (meshTime d (k + 1)) = a (k + 1) := by
  have hd' : (d : ℝ) ≠ 0 := ne_of_gt (show 0 < (d : ℝ) from hd)
  rw [affinePiece, meshTime_succ, add_sub_cancel_left, div_self hd', one_mul]
  ring

private noncomputable def affineMesh (a : ℕ → ℝ) (d : ℝ≥0) : ℕ → ℝ → ℝ
  | 0 => fun _ => a 0
  | k + 1 => fun u =>
    if u ≤ (meshTime d k : ℝ) then affineMesh a d k u else affinePiece a d k u

private theorem affineMesh_right (a : ℕ → ℝ) {d : ℝ≥0} (hd : 0 < d) (n : ℕ) :
    affineMesh a d n (meshTime d n) = a n := by
  cases n with
  | zero => rfl
  | succ k =>
    have hd' : 0 < (d : ℝ) := hd
    have h : ¬ (meshTime d (k + 1) : ℝ) ≤ meshTime d k := by
      rw [meshTime_succ]
      linarith
    simp only [affineMesh, ite_eq_right h, affinePiece_right a hd]

private theorem continuous_affineMesh (a : ℕ → ℝ) {d : ℝ≥0} (hd : 0 < d)
    (n : ℕ) : Continuous (affineMesh a d n) := by
  induction n with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [affineMesh]
    have hpiece : Continuous (affinePiece a d k) := by
      unfold affinePiece
      fun_prop
    refine ih.if_le hpiece continuous_id continuous_const fun u hu => ?_
    change u = (meshTime d k : ℝ) at hu
    subst u
    rw [affineMesh_right a hd, affinePiece_left]

private theorem measurable_affineMesh {Ω : Type*} [MeasurableSpace Ω]
    (a : ℕ → Ω → ℝ) (ha : ∀ k, Measurable (a k)) (d : ℝ≥0) (n : ℕ) (u : ℝ) :
    Measurable fun ω => affineMesh (fun k => a k ω) d n u := by
  induction n with
  | zero => exact ha 0
  | succ k ih =>
    simp only [affineMesh]
    split_ifs
    · exact ih
    · exact (ha k).add (measurable_const.mul ((ha (k + 1)).sub (ha k)))

private theorem affineMesh_on_cell (a : ℕ → ℝ) {d : ℝ≥0} (hd : 0 < d)
    {n k : ℕ} (hk : k < n) {u : ℝ} (hlo : (meshTime d k : ℝ) ≤ u)
    (hhi : u ≤ (meshTime d (k + 1) : ℝ)) :
    affineMesh a d n u = affinePiece a d k u := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [affineMesh]
    by_cases hkn : k = n
    · subst k
      rcases hlo.eq_or_lt with heq | hlt
      · rw [← heq, ite_eq_left le_rfl, affineMesh_right a hd, affinePiece_left]
      · rw [ite_eq_right hlt.not_ge]
    · have hlt : k < n := by omega
      have hle : (meshTime d (k + 1) : ℝ) ≤ meshTime d n :=
        meshTime_mono d hlt
      rw [ite_eq_left (hhi.trans hle), ih hlt]

private theorem exists_mesh_cell (d : ℝ≥0) {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ (meshTime d n : ℝ)) :
    ∃ k < n, (meshTime d k : ℝ) ≤ u ∧ u ≤ (meshTime d (k + 1) : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : u ≤ (meshTime d n : ℝ)
    · by_cases hn' : 0 < n
      · obtain ⟨k, hk, hlo, hhi⟩ := ih hn' h
        exact ⟨k, hk.trans n.lt_succ_self, hlo, hhi⟩
      · have : n = 0 := by omega
        subst n
        exact ⟨0, Nat.zero_lt_succ _, by simpa [meshTime_zero] using hu, hu'⟩
    · exact ⟨n, n.lt_succ_self, le_of_not_ge h, hu'⟩

private noncomputable def modInterpolant {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (d : ℝ≥0) (hd : 0 < d) (n : ℕ) (ω : Ω) : C(ModWindow (meshTime d n), ℝ) :=
  ⟨fun t => affineMesh (fun k => X (meshTime d k) ω) d n (t.val : ℝ),
    (continuous_affineMesh _ hd n).comp (NNReal.continuous_coe.comp continuous_subtype_val)⟩

private theorem measurable_modInterpolant {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (d : ℝ≥0) (hd : 0 < d) (n : ℕ) : Measurable (modInterpolant X d hd n) :=
  ContinuousMap.measurable_iff_eval.2 fun t => measurable_affineMesh _ (fun k => hX (meshTime d k))
    d n t

private noncomputable def meshNode (d : ℝ≥0) (n k : ℕ) (hk : k ≤ n) : ModWindow (meshTime d n) :=
  ⟨meshTime d k, zero_le, meshTime_mono d hk⟩

private theorem modInterpolant_node {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    {d : ℝ≥0} (hd : 0 < d) {n k : ℕ} (hk : k ≤ n) (ω : Ω) :
    modInterpolant X d hd n ω (meshNode d n k hk) = X (meshTime d k) ω := by
  change affineMesh (fun j => X (meshTime d j) ω) d n (meshTime d k) = _
  rcases hk.eq_or_lt with rfl | hlt
  · exact affineMesh_right _ hd _
  · rw [affineMesh_on_cell _ hd hlt le_rfl (meshTime_mono d (Nat.le_succ k)),
      affinePiece_left]

private noncomputable abbrev modFourth {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y Z : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (|Z ω - Y ω| ^ 4) ∂P

private theorem modFourth_comm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y Z : Ω → ℝ) : modFourth P Y Z = modFourth P Z Y := by
  simp only [modFourth, abs_sub_comm (Z _) (Y _)]

private theorem modFourth_cell {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (A : ℝ≥0)
    (hA : ∀ s t, modFourth P (X s) (X t) ≤ ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - s) ^ 2))
    {d : ℝ≥0} (hd : 0 < d) {n k : ℕ} (hk : k < n)
    (s t : ModWindow (meshTime d n)) (hst : s ≤ t)
    (hs : (meshTime d k : ℝ) ≤ s.val) (ht : (t.val : ℝ) ≤ meshTime d (k + 1)) :
    modFourth P (fun ω => modInterpolant X d hd n ω s)
      (fun ω => modInterpolant X d hd n ω t) ≤
        ENNReal.ofReal ((A : ℝ) * ((t.val : ℝ) - s.val) ^ 2) := by
  let δ : ℝ := (t.val : ℝ) - s.val
  have hst' : (s.val : ℝ) ≤ (t.val : ℝ) := hst
  have hδ : 0 ≤ δ := sub_nonneg.mpr hst'
  have hd' : 0 < (d : ℝ) := hd
  have hδd : δ ≤ d := by
    rw [meshTime_succ] at ht
    dsimp [δ]
    linarith
  have hratio : δ / (d : ℝ) ≤ 1 := (div_le_iff₀ hd').2 (by simpa using hδd)
  have hr₂ : (δ / (d : ℝ)) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (div_nonneg hδ hd'.le) hratio 2
  have hscale : (δ / (d : ℝ)) ^ 4 * (d : ℝ) ^ 2 ≤ δ ^ 2 := by
    calc
      _ = (δ / (d : ℝ)) ^ 2 * δ ^ 2 := by field_simp
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right hr₂ (sq_nonneg _)
      _ = _ := one_mul _
  have half : ∀ ω, modInterpolant X d hd n ω t - modInterpolant X d hd n ω s =
      (δ / (d : ℝ)) * (X (meshTime d (k + 1)) ω - X (meshTime d k) ω) := by
    intro ω
    change affineMesh _ d n (t.val : ℝ) - affineMesh _ d n (s.val : ℝ) = _
    rw [affineMesh_on_cell _ hd hk (hs.trans hst') ht,
      affineMesh_on_cell _ hd hk hs (hst'.trans ht)]
    unfold affinePiece δ
    ring
  have hinc := hA (meshTime d k) (meshTime d (k + 1))
  rw [meshTime_succ, add_sub_cancel_left] at hinc
  have hm : Measurable fun ω =>
      ENNReal.ofReal (|X (meshTime d (k + 1)) ω - X (meshTime d k) ω| ^ 4) :=
    ((continuous_abs.measurable.comp ((hX _).sub (hX _))).pow_const 4).ennreal_ofReal
  simp only [modFourth, half, abs_mul, abs_of_nonneg (div_nonneg hδ hd'.le), mul_pow,
    ENNReal.ofReal_mul (pow_nonneg (div_nonneg hδ hd'.le) _), lintegral_const_mul _ hm]
  calc
    _ ≤ ENNReal.ofReal ((δ / (d : ℝ)) ^ 4) * ENNReal.ofReal ((A : ℝ) * (d : ℝ) ^ 2) :=
      by gcongr
    _ = ENNReal.ofReal ((A : ℝ) * ((δ / (d : ℝ)) ^ 4 * (d : ℝ) ^ 2)) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hδ hd'.le) _)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hscale A.coe_nonneg)

private theorem fourth_add_three (a b c : ℝ) :
    |a + b + c| ^ 4 ≤ 27 * (|a| ^ 4 + |b| ^ 4 + |c| ^ 4) := by
  have hsquare (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  simp only [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]
  calc
    _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (hsquare a b c) _
    _ = 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by ring
    _ ≤ 9 * (3 * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hsquare _ _ _) (by norm_num)
    _ = _ := by ring

private theorem modFourth_three {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W X Y Z : Ω → ℝ) (hW : Measurable W) (hX : Measurable X)
    (hY : Measurable Y) (hZ : Measurable Z) :
    modFourth P W Z ≤ 27 * (modFourth P W X + modFourth P X Y + modFourth P Y Z) := by
  have h₁ : Measurable fun ω => ENNReal.ofReal (|X ω - W ω| ^ 4) :=
    ((continuous_abs.measurable.comp (hX.sub hW)).pow_const 4).ennreal_ofReal
  have h₂ : Measurable fun ω => ENNReal.ofReal (|Y ω - X ω| ^ 4) :=
    ((continuous_abs.measurable.comp (hY.sub hX)).pow_const 4).ennreal_ofReal
  have h₃ : Measurable fun ω => ENNReal.ofReal (|Z ω - Y ω| ^ 4) :=
    ((continuous_abs.measurable.comp (hZ.sub hY)).pow_const 4).ennreal_ofReal
  let a (ω : Ω) := ENNReal.ofReal (|X ω - W ω| ^ 4)
  let b (ω : Ω) := ENNReal.ofReal (|Y ω - X ω| ^ 4)
  let c (ω : Ω) := ENNReal.ofReal (|Z ω - Y ω| ^ 4)
  have hadd :
      (∫⁻ ω, (a + b + c) ω ∂P) = modFourth P W X + modFourth P X Y + modFourth P Y Z := by
    calc
      _ = (∫⁻ ω, (a + b) ω ∂P) + ∫⁻ ω, c ω ∂P :=
        lintegral_add_left (show Measurable (a + b) from h₁.add h₂) c
      _ = _ := congrArg (· + modFourth P Y Z)
        (lintegral_add_left (show Measurable a from h₁) b)
  rw [← hadd, ← show ENNReal.ofReal 27 = 27 by norm_num,
    ← lintegral_const_mul _ ((h₁.add h₂).add h₃)]
  refine lintegral_mono fun ω => ?_
  change ENNReal.ofReal (|Z ω - W ω| ^ 4) ≤ ENNReal.ofReal 27 * (a ω + b ω + c ω)
  dsimp only [a, b, c]
  rw [← ENNReal.ofReal_add (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _),
    ← ENNReal.ofReal_add (add_nonneg (pow_nonneg (abs_nonneg _) _)
      (pow_nonneg (abs_nonneg _) _)) (pow_nonneg (abs_nonneg _) _),
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [show Z ω - W ω = (X ω - W ω) + (Y ω - X ω) + (Z ω - Y ω) by ring]
  exact fourth_add_three _ _ _

private theorem modFourth_interpolant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (A : ℝ≥0)
    (hA : ∀ s t, modFourth P (X s) (X t) ≤ ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - s) ^ 2))
    {d : ℝ≥0} (hd : 0 < d) {n : ℕ} (hn : 0 < n) (s t : ModWindow (meshTime d n)) :
    modFourth P (fun ω => modInterpolant X d hd n ω s)
      (fun ω => modInterpolant X d hd n ω t) ≤
        ENNReal.ofReal ((27 * (A : ℝ)) * ((t.val : ℝ) - s.val) ^ 2) := by
  wlog hst : s ≤ t generalizing s t
  · rw [modFourth_comm, show ((t.val : ℝ) - s.val) ^ 2 = ((s.val : ℝ) - t.val) ^ 2 by ring]
    exact this t s (le_of_not_ge hst)
  rcases hst.eq_or_lt with rfl | hst
  · simp [modFourth]
  have hst' : (s.val : ℝ) < t.val := hst
  obtain ⟨i, hi, hsi, hsi'⟩ := exists_mesh_cell d hn s.val.coe_nonneg s.property.2
  obtain ⟨j, hj, htj, htj'⟩ := exists_mesh_cell d hn t.val.coe_nonneg t.property.2
  have h₀ : i ≤ j := by
    by_contra! h
    exact hst'.not_ge (htj'.trans ((meshTime_mono d h).trans hsi))
  rcases h₀.eq_or_lt with rfl | hij
  · exact (modFourth_cell P X hX A hA hd hi s t hst.le hsi htj').trans
      (ENNReal.ofReal_le_ofReal (by gcongr; linarith [A.coe_nonneg]))
  let u := meshNode d n (i + 1) hi
  let v := meshNode d n j hj.le
  have hsu : s ≤ u := hsi'
  have huv : u ≤ v := meshTime_mono d hij
  have hvt : v ≤ t := htj
  have h₁ := modFourth_cell P X hX A hA hd hi s u hsu hsi le_rfl
  have h₂ := hA u.val v.val
  have h₃ := modFourth_cell P X hX A hA hd hj v t hvt le_rfl htj'
  have heval (a : ModWindow (meshTime d n)) :
      Measurable fun ω => modInterpolant X d hd n ω a :=
    ContinuousMap.measurable_iff_eval.1 (measurable_modInterpolant X hX d hd n) a
  calc
    _ ≤ 27 * (modFourth P (fun ω => modInterpolant X d hd n ω s)
          (fun ω => modInterpolant X d hd n ω u) +
        modFourth P (fun ω => modInterpolant X d hd n ω u)
          (fun ω => modInterpolant X d hd n ω v) +
        modFourth P (fun ω => modInterpolant X d hd n ω v)
          (fun ω => modInterpolant X d hd n ω t)) :=
      modFourth_three P _ _ _ _ (heval s) (heval u) (heval v) (heval t)
    _ ≤ 27 * (ENNReal.ofReal ((A : ℝ) * ((u.val : ℝ) - s.val) ^ 2) +
        ENNReal.ofReal ((A : ℝ) * ((v.val : ℝ) - u.val) ^ 2) +
        ENNReal.ofReal ((A : ℝ) * ((t.val : ℝ) - v.val) ^ 2)) := by
      gcongr
      rw [funext (modInterpolant_node X hd hi), funext (modInterpolant_node X hd hj.le)]
      exact h₂
    _ ≤ _ := by
      have ha (r : ℝ) : 0 ≤ (A : ℝ) * r ^ 2 := mul_nonneg A.coe_nonneg (sq_nonneg _)
      rw [← ENNReal.ofReal_add (ha _) (ha _),
        ← ENNReal.ofReal_add (add_nonneg (ha _) (ha _)) (ha _),
        ← show ENNReal.ofReal 27 = 27 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hsu' : 0 ≤ (u.val : ℝ) - s.val := sub_nonneg.mpr hsu
      have huv' : 0 ≤ (v.val : ℝ) - u.val := sub_nonneg.mpr huv
      have hvt' : 0 ≤ (t.val : ℝ) - v.val := sub_nonneg.mpr hvt
      have hsq : ((u.val : ℝ) - s.val) ^ 2 + ((v.val : ℝ) - u.val) ^ 2 +
          ((t.val : ℝ) - v.val) ^ 2 ≤ ((t.val : ℝ) - s.val) ^ 2 := by
        nlinarith only [mul_nonneg hsu' huv', mul_nonneg hsu' hvt', mul_nonneg huv' hvt']
      calc
        _ = (27 * (A : ℝ)) * (((u.val : ℝ) - s.val) ^ 2 +
          ((v.val : ℝ) - u.val) ^ 2 + ((t.val : ℝ) - v.val) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-! ## The Hölder bound for interpolant laws controls one countable dyadic seminorm. -/

private abbrev dyadicSize (n : ℕ) : ℕ := 2 ^ n

private noncomputable def dyadicStep (S : ℝ≥0) (n : ℕ) : ℝ≥0 := S / (2 ^ n)

private theorem dyadicStep_pos {S : ℝ≥0} (hS : 0 < S) (n : ℕ) :
    0 < dyadicStep S n := div_pos hS (by positivity)

private theorem dyadicStep_coe (S : ℝ≥0) (n : ℕ) :
    (dyadicStep S n : ℝ) = (S : ℝ) * ((1 / 2 : ℝ) ^ n) := by
  simp [dyadicStep, div_eq_mul_inv]

private theorem dyadicStep_end (S : ℝ≥0) (n : ℕ) :
    meshTime (dyadicStep S n) (dyadicSize n) = S := by
  simp [meshTime, dyadicSize, dyadicStep, mul_div_cancel₀]

private noncomputable def dyadicNode (S : ℝ≥0) (n : ℕ) (i : Fin (dyadicSize n + 1)) :
    ModWindow S :=
  ⟨meshTime (dyadicStep S n) i, zero_le,
    (meshTime_mono _ (Nat.le_of_lt_succ i.isLt)).trans (dyadicStep_end S n).le⟩

private def dyadicRefine (n : ℕ) (i : Fin (dyadicSize n + 1)) :
    Fin (dyadicSize (n + 1) + 1) :=
  ⟨(i : ℕ) * 2, by
    have hi := i.isLt
    change (i : ℕ) * 2 < 2 ^ (n + 1) + 1
    rw [pow_succ]
    change (i : ℕ) < 2 ^ n + 1 at hi
    omega⟩

private theorem dyadicNode_refine (S : ℝ≥0) (n : ℕ) (i : Fin (dyadicSize n + 1)) :
    dyadicNode S (n + 1) (dyadicRefine n i) = dyadicNode S n i := by
  apply Subtype.ext
  apply NNReal.coe_injective
  change (meshTime (dyadicStep S (n + 1)) (i.val * 2) : ℝ) =
    (meshTime (dyadicStep S n) i.val : ℝ)
  rw [coe_meshTime, coe_meshTime, dyadicStep_coe, dyadicStep_coe, pow_succ, Nat.cast_mul]
  push_cast
  ring

private noncomputable def dyadicInterpolant {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    {S : ℝ≥0} (hS : 0 < S) (n : ℕ) (ω : Ω) : C(ModWindow S, ℝ) :=
  (modInterpolant X (dyadicStep S n) (dyadicStep_pos hS n) (dyadicSize n) ω).comp
    ⟨fun t => ⟨t, t.property.1, t.property.2.trans (dyadicStep_end S n).ge⟩,
      continuous_subtype_val.subtype_mk _⟩

private theorem measurable_dyadicInterpolant {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    {S : ℝ≥0} (hS : 0 < S) (n : ℕ) : Measurable (dyadicInterpolant X hS n) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    ContinuousMap.measurable_iff_eval.1 (measurable_modInterpolant X hX _ (dyadicStep_pos hS n) _)
      ⟨t, t.property.1, t.property.2.trans (dyadicStep_end S n).ge⟩

private theorem dyadicInterpolant_node {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    {S : ℝ≥0} (hS : 0 < S) (n : ℕ) (i : Fin (dyadicSize n + 1)) (ω : Ω) :
    dyadicInterpolant X hS n ω (dyadicNode S n i) = X (dyadicNode S n i) ω :=
  modInterpolant_node X (dyadicStep_pos hS n) (Nat.le_of_lt_succ i.isLt) ω

private theorem modWindow_cover (S : ℝ≥0) (r : ℝ≥0) (hr : 0 < r)
    (hrD : (r : ℝ) ≤ Metric.diam (univ : Set (ModWindow S))) :
    ∃ s : Finset (ModWindow S), (s.card : ℝ) ≤
      (4 * ((S : ℝ) + 1)) * (r : ℝ) ^ (- (1 : ℝ)) ∧
        ∀ x : ModWindow S, ∃ y ∈ s, dist x y ≤ r := by
  let e (x : ModWindow S) : Fin 1 → ℝ := fun _ => x.val
  have he : Isometry e := by
    intro x y
    simp [e, edist_pi_def, Finset.univ_unique]
    rfl
  have hbox (x : ModWindow S) (i : Fin 1) : |e x i| ≤ (S : ℝ) + 1 := by
    have hx : (x.val : ℝ) ≤ S := x.property.2
    simpa [e, abs_of_nonneg x.val.coe_nonneg] using hx.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨s, hs, hcov⟩ := FieldProbability.exists_finset_cover_of_isometry_pi e he
    ((S : ℝ) + 1) (by positivity) hbox r hr hrD
  exact ⟨s, by simpa using hs, hcov⟩

private noncomputable def dyadicPair {Ω : Type*} {S : ℝ≥0} (X : ℝ≥0 → Ω → ℝ)
    (x y : ModWindow S) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (dist (X x ω) (X y ω) ^ 4 / dist x y ^ (1 / 2 : ℝ))

private theorem measurable_dyadicPair {Ω : Type*} [MeasurableSpace Ω] {S : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (x y : ModWindow S) :
    Measurable (dyadicPair X x y) :=
  (((hX x).dist (hX y)).pow_const 4 |>.div_const _).ennreal_ofReal

private noncomputable def dyadicStage {Ω : Type*} {S : ℝ≥0} (X : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ i : Fin (dyadicSize n + 1), ⨆ j : Fin (dyadicSize n + 1),
    dyadicPair X (dyadicNode S n i) (dyadicNode S n j) ω

private theorem monotone_dyadicStage {Ω : Type*} {S : ℝ≥0} (X : ℝ≥0 → Ω → ℝ) :
    Monotone (dyadicStage (S := S) X) := by
  apply monotone_nat_of_le_succ
  intro n ω
  refine iSup_le fun i => iSup_le fun j => ?_
  have h : dyadicPair X (dyadicNode S (n + 1) (dyadicRefine n i))
      (dyadicNode S (n + 1) (dyadicRefine n j)) ω ≤ dyadicStage X (n + 1) ω :=
    le_iSup_of_le (dyadicRefine n i) (le_iSup_of_le (dyadicRefine n j) le_rfl)
  simpa only [dyadicNode_refine] using h

private theorem measurable_dyadicStage {Ω : Type*} [MeasurableSpace Ω] {S : ℝ≥0}
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (n : ℕ) :
    Measurable (dyadicStage (S := S) X n) :=
  Measurable.iSup fun _ => Measurable.iSup fun _ => measurable_dyadicPair hX _ _

private noncomputable def dyadicSeminorm {Ω : Type*} {S : ℝ≥0} (X : ℝ≥0 → Ω → ℝ)
    (ω : Ω) : ℝ≥0∞ := ⨆ n, dyadicStage (S := S) X n ω

private theorem measurable_dyadicSeminorm {Ω : Type*} [MeasurableSpace Ω] {S : ℝ≥0}
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t)) :
    Measurable (dyadicSeminorm (S := S) X) :=
  Measurable.iSup (measurable_dyadicStage X hX)

private theorem dyadicStage_le_holderSeminormPow {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    {S : ℝ≥0} (hS : 0 < S) (n : ℕ) (ω : Ω) :
    dyadicStage (S := S) X n ω ≤
      FieldProbability.holderSeminormPow 4 (1 / 8) (dyadicInterpolant X hS n ω) := by
  refine iSup_le fun i => iSup_le fun j => ?_
  let x := dyadicNode S n i
  let y := dyadicNode S n j
  change dyadicPair X x y ω ≤ _
  by_cases h : x = y
  · simp [dyadicPair, h]
  · unfold FieldProbability.holderSeminormPow
    refine le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le h ?_))
    change dyadicPair X x y ω ≤ ENNReal.ofReal
      (dist (dyadicInterpolant X hS n ω x) (dyadicInterpolant X hS n ω y) ^
        ((4 : ℝ≥0) : ℝ) / dist x y ^ (((1 / 8 : ℝ≥0) : ℝ) * ((4 : ℝ≥0) : ℝ)))
    dsimp only [dyadicPair, x, y]
    rw [dyadicInterpolant_node, dyadicInterpolant_node]
    norm_num [Real.rpow_natCast]

private theorem ae_dyadicSeminorm_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (A : ℝ≥0)
    (hA : ∀ s t, modFourth P (X s) (X t) ≤ ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - s) ^ 2))
    {S : ℝ≥0} (hS : 0 < S) :
    ∀ᵐ ω ∂P, dyadicSeminorm (S := S) X ω < ⊤ := by
  let K := ModWindow S
  let C₀ := 4 * ((S : ℝ) + 1)
  have hβ : ((1 / 8 : ℝ≥0) : ℝ) ∈ Ioo (0 : ℝ) ((2 - 1) / ((4 : ℝ≥0) : ℝ)) := by
    norm_num [mem_Ioo]
  obtain ⟨B, hB⟩ := FieldProbability.exists_holderSeminormPow_moment_le
    C₀ 1 4 2 (1 / 8) (by dsimp [C₀]; positivity) (by norm_num) (by norm_num) (by norm_num) hβ
  let M : ℝ≥0 := (27 * A) * B (Metric.diam (univ : Set K))
  refine ae_lt_top (measurable_dyadicSeminorm X hX) ?_
  have hstage (n : ℕ) : (∫⁻ ω, dyadicStage (S := S) X n ω ∂P) ≤ (M : ℝ≥0∞) := by
    let F := dyadicInterpolant X hS n
    have hF : Measurable F := measurable_dyadicInterpolant X hX hS n
    let μ : ProbabilityMeasure C(K, ℝ) := ⟨P.map F, inferInstance⟩
    have hμ : ∀ x y : K, ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ ((4 : ℝ≥0) : ℝ))
        ∂(μ : Measure C(K, ℝ)) ≤ ENNReal.ofReal (((27 * A : ℝ≥0) : ℝ) * dist x y ^ (2 : ℝ)) := by
      intro x y
      change ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ ((4 : ℝ≥0) : ℝ))
        ∂(P.map F) ≤ _
      have hm : Measurable fun f : C(K, ℝ) => ENNReal.ofReal
          (dist (f x) (f y) ^ ((4 : ℝ≥0) : ℝ)) := by
        exact (((continuous_eval_const x).dist (continuous_eval_const y)).rpow_const
          (fun _ => Or.inr (by positivity))).measurable.ennreal_ofReal
      rw [lintegral_map hm hF]
      let x' : ModWindow (meshTime (dyadicStep S n) (dyadicSize n)) :=
        ⟨x, x.property.1, x.property.2.trans (dyadicStep_end S n).ge⟩
      let y' : ModWindow (meshTime (dyadicStep S n) (dyadicSize n)) :=
        ⟨y, y.property.1, y.property.2.trans (dyadicStep_end S n).ge⟩
      have hd : dist x y ^ (2 : ℝ) = ((x.val : ℝ) - y.val) ^ 2 := by
        rw [Real.rpow_two, Subtype.dist_eq, NNReal.dist_eq, sq_abs]
      rw [hd]
      simp only [NNReal.coe_ofNat, NNReal.coe_mul, Real.rpow_ofNat]
      change (∫⁻ ω, ENNReal.ofReal (dist (modInterpolant X _ (dyadicStep_pos hS n) _ ω x')
        (modInterpolant X _ (dyadicStep_pos hS n) _ ω y') ^ 4) ∂P) ≤ _
      simp only [Real.dist_eq]
      exact modFourth_interpolant P X hX A hA (dyadicStep_pos hS n)
        (show 0 < dyadicSize n by positivity) y' x'
    have hbound := hB K (modWindow_cover S) (27 * A) μ hμ
    have hm := (FieldProbability.lowerSemicontinuous_holderSeminormPow (K := K) 4 (1 /
      8)).measurable
    calc
      _ ≤ ∫⁻ ω, FieldProbability.holderSeminormPow 4 (1 / 8) (F ω) ∂P :=
        lintegral_mono (dyadicStage_le_holderSeminormPow X hS n)
      _ = ∫⁻ f, FieldProbability.holderSeminormPow 4 (1 / 8) f ∂(μ : Measure C(K, ℝ)) :=
        (lintegral_map hm hF).symm
      _ ≤ _ := by simpa only [M, ENNReal.coe_mul] using hbound
  have hbound : (∫⁻ ω, dyadicSeminorm (S := S) X ω ∂P) ≤ (M : ℝ≥0∞) := by
    change (∫⁻ ω, ⨆ n, dyadicStage (S := S) X n ω ∂P) ≤ _
    rw [lintegral_iSup (measurable_dyadicStage X hX) (monotone_dyadicStage X)]
    exact iSup_le hstage
  exact ne_of_lt (hbound.trans_lt ENNReal.coe_lt_top)

/-! ## Extend the uniformly continuous dyadic sample paths on a measurable conull event. -/

private noncomputable def dyadicWindowSet (S : ℝ≥0) : Set (ModWindow S) :=
  ⋃ n : ℕ, range (dyadicNode S n)

private theorem monotone_dyadicWindow_ranges (S : ℝ≥0) :
    Monotone fun n => range (dyadicNode S n) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨i, rfl⟩
  exact ⟨dyadicRefine n i, dyadicNode_refine S n i⟩

private theorem dyadicPair_le_seminorm {Ω : Type*} {S : ℝ≥0} (X : ℝ≥0 → Ω → ℝ)
    (x y : dyadicWindowSet S) (ω : Ω) :
    dyadicPair X x.val y.val ω ≤ dyadicSeminorm (S := S) X ω := by
  obtain ⟨m, hm⟩ := mem_iUnion.mp x.property
  obtain ⟨n, hn⟩ := mem_iUnion.mp y.property
  obtain ⟨i, hi⟩ := monotone_dyadicWindow_ranges S (le_max_left m n) hm
  obtain ⟨j, hj⟩ := monotone_dyadicWindow_ranges S (le_max_right m n) hn
  rw [← hi, ← hj]
  exact le_iSup_of_le (max m n) (le_iSup_of_le i (le_iSup_of_le j le_rfl))

private theorem exists_close_dyadicNode {S : ℝ≥0} (n : ℕ) (t : ModWindow S) :
    ∃ i : Fin (dyadicSize n + 1), dist (dyadicNode S n i) t ≤ dyadicStep S n := by
  have ht : (t.val : ℝ) ≤ meshTime (dyadicStep S n) (dyadicSize n) := by
    rw [dyadicStep_end]
    exact t.property.2
  obtain ⟨i, hi, hlo, hhi⟩ := exists_mesh_cell (dyadicStep S n)
    (show 0 < dyadicSize n by positivity) t.val.coe_nonneg ht
  refine ⟨⟨i, by omega⟩, ?_⟩
  rw [Subtype.dist_eq, NNReal.dist_eq]
  change |(meshTime (dyadicStep S n) i : ℝ) - t.val| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr hlo), meshTime_succ] at *
  linarith only [hhi]

private noncomputable def dyadicApproximant {S : ℝ≥0} (t : ModWindow S) (n : ℕ) :
    dyadicWindowSet S :=
  ⟨dyadicNode S n (exists_close_dyadicNode n t).choose,
    mem_iUnion.mpr ⟨n, mem_range_self _⟩⟩

private theorem dyadicApproximant_dist {S : ℝ≥0} (t : ModWindow S) (n : ℕ) :
    dist (dyadicApproximant t n : ModWindow S) t ≤ (S : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [← dyadicStep_coe]
  exact (exists_close_dyadicNode n t).choose_spec

private theorem tendsto_dyadicApproximant {S : ℝ≥0} (t : ModWindow S) :
    Tendsto (fun n => (dyadicApproximant t n : ModWindow S)) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (S : ℝ)
  rw [mul_zero] at h
  exact tendsto_const_nhds.squeeze h (fun _ => dist_nonneg) (dyadicApproximant_dist t)

private theorem dense_dyadicWindowSet (S : ℝ≥0) : Dense (dyadicWindowSet S) := by
  rw [Metric.dense_iff]
  intro t r hr
  obtain ⟨n, hn⟩ := (tendsto_dyadicApproximant t).eventually (Metric.ball_mem_nhds t hr) |>.exists
  exact ⟨dyadicApproximant t n, hn, (dyadicApproximant t n).property⟩

private theorem uniformContinuous_dyadicCoordinates {Ω : Type*} {S : ℝ≥0}
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (hω : dyadicSeminorm (S := S) X ω < ⊤) :
    UniformContinuous (fun x : dyadicWindowSet S => X x.val ω) := by
  let M := (dyadicSeminorm (S := S) X ω).toReal
  have hmod (x y : dyadicWindowSet S) :
      dist (X x.val ω) (X y.val ω) ^ 4 ≤ M * dist x y ^ (1 / 2 : ℝ) := by
    by_cases h : x = y
    · simp [h]
    · have hxy : 0 < dist x y := dist_pos.mpr h
      have hden : 0 < dist x y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxy _
      have hq := dyadicPair_le_seminorm X x y ω
      change ENNReal.ofReal (dist (X x.val ω) (X y.val ω) ^ 4 /
        dist x y ^ (1 / 2 : ℝ)) ≤ _ at hq
      exact (div_le_iff₀ hden).mp ((ENNReal.ofReal_le_iff_le_toReal hω.ne).mp hq)
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hcont : Continuous fun r : ℝ => M * r ^ (1 / 2 : ℝ) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by norm_num)))
  have hz : (fun r : ℝ => M * r ^ (1 / 2 : ℝ)) 0 = 0 := by
    simp
  have he : ∀ᶠ r : ℝ in 𝓝 0, M * r ^ (1 / 2 : ℝ) < ε ^ 4 :=
    hcont.continuousAt.eventually (gt_mem_nhds (hz.trans_lt (pow_pos hε 4)))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  have hb : dist x y ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg dist_nonneg] using hxy
  exact lt_of_not_ge fun h =>
    ((pow_le_pow_left₀ hε.le h 4).trans (hmod x y)).not_gt (hsmall _ hb)

private theorem ae_tendsto_dyadicCoordinates {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (A : ℝ≥0)
    (hA : ∀ s t, modFourth P (X s) (X t) ≤ ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - s) ^ 2))
    {S : ℝ≥0} (t : ModWindow S) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X (dyadicApproximant t n).val ω) atTop (𝓝 (X t ω)) := by
  let Y (n : ℕ) := X (dyadicApproximant t n).val
  have htail (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, dist (Y n ω) (X t ω) < ε := by
    let B (n : ℕ) := {ω | ε ≤ dist (Y n ω) (X t ω)}
    let c : ℝ≥0∞ := ENNReal.ofReal ((A : ℝ) * (S : ℝ) ^ 2 / ε ^ 4)
    have hbound (n : ℕ) : P (B n) ≤ c * (1 / 4 : ℝ≥0∞) ^ n := by
      let F (ω : Ω) := ENNReal.ofReal (dist (Y n ω) (X t ω) ^ 4)
      have hm : Measurable F := (((hX _).dist (hX t)).pow_const 4).ennreal_ofReal
      have hmom : (∫⁻ ω, F ω ∂P) ≤
          ENNReal.ofReal ((A : ℝ) * dist ((dyadicApproximant t n).val : ModWindow S) t ^ 2) := by
        rw [show (∫⁻ ω, F ω ∂P) = modFourth P (X t) (Y n) by
          simp only [F, modFourth, Real.dist_eq]]
        rw [Subtype.dist_eq, NNReal.dist_eq, sq_abs]
        exact hA t (dyadicApproximant t n).val
      have he : 0 < ε ^ 4 := pow_pos hε _
      have hdist := dyadicApproximant_dist t n
      have hsq := pow_le_pow_left₀ dist_nonneg hdist 2
      have hreal : (A : ℝ) * dist ((dyadicApproximant t n).val : ModWindow S) t ^ 2 / ε ^ 4 ≤
          ((A : ℝ) * (S : ℝ) ^ 2 / ε ^ 4) * (1 / 4 : ℝ) ^ n := by
        calc
          _ ≤ (A : ℝ) * ((S : ℝ) * (1 / 2 : ℝ) ^ n) ^ 2 / ε ^ 4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq A.coe_nonneg) he.le
          _ = _ := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul,
              show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
            ring
      calc
        P (B n) ≤ P {ω | ENNReal.ofReal (ε ^ 4) ≤ F ω} :=
          measure_mono fun ω hω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω 4)
        _ ≤ (∫⁻ ω, F ω ∂P) / ENNReal.ofReal (ε ^ 4) :=
          meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.mpr he).ne'
            ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((A : ℝ) * dist ((dyadicApproximant t n).val : ModWindow S) t ^ 2 /
            ε ^ 4) := by
          rw [ENNReal.ofReal_div_of_pos he]
          gcongr
        _ ≤ _ := by
          have hr : ENNReal.ofReal (1 / 4 : ℝ) = 1 / 4 := by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
            norm_num
          simpa only [c, ENNReal.ofReal_mul (show 0 ≤ (A : ℝ) * (S : ℝ) ^ 2 / ε ^ 4 by positivity),
            ENNReal.ofReal_pow (show 0 ≤ (1 / 4 : ℝ) by norm_num), hr] using
            ENNReal.ofReal_le_ofReal hreal
    have hsum : (∑' n, P (B n)) < ⊤ :=
      (tsum_le_tsum hbound).trans_lt (by
        rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (tsum_geometric_lt_top.mpr (by norm_num)))
    simpa only [B, mem_ofPred_eq, not_le] using ae_eventually_notMem hsum.ne
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n in atTop,
      dist (Y n ω) (X t ω) < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.2 fun k => htail _ (by positivity)
  filter_upwards [hall] with ω hω
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact eventually_atTop.1 ((hω k).mono fun _ hn => hn.trans hk)

private noncomputable def dyadicGoodEvent {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (S : ℝ≥0) : Set Ω := {ω | dyadicSeminorm (S := S) X ω < ⊤}

private noncomputable def dyadicExtendedPath {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (S : ℝ≥0) (ω : Ω) : C(ModWindow S, ℝ) := by
  classical
  let D := dense_dyadicWindowSet S
  exact if h : ω ∈ dyadicGoodEvent X S then
    ⟨D.extend (fun x => X x.val ω),
      (D.uniformContinuous_extend (uniformContinuous_dyadicCoordinates X ω h)).continuous⟩
  else ContinuousMap.const _ 0

private noncomputable def compactWindowModification {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (S : ℝ≥0) (ω : Ω) : C(ModWindow S, ℝ) :=
  if S = 0 then ContinuousMap.const _ (X 0 ω) else dyadicExtendedPath X S ω

private theorem compactWindowModification_spec {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (A : ℝ≥0)
    (hA : ∀ s t, modFourth P (X s) (X t) ≤ ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - s) ^ 2))
    (S : ℝ≥0) :
    Measurable (compactWindowModification X S) ∧ ∀ t : ModWindow S,
      (fun ω => compactWindowModification X S ω t) =ᵐ[P] X t := by
  classical
  rcases (zero_le : 0 ≤ S).eq_or_lt with h | hS
  · subst S
    refine ⟨ContinuousMap.measurable_iff_eval.2 fun _ => ?_, fun t => ?_⟩
    · simpa [compactWindowModification] using hX 0
    · have ht : (t : ℝ≥0) = 0 := le_antisymm t.property.2 t.property.1
      simp [compactWindowModification, ht]
  have hpath : compactWindowModification X S = dyadicExtendedPath X S :=
    funext fun _ => ite_eq_right hS.ne'
  rw [hpath]
  let G := dyadicGoodEvent X S
  let f := dyadicExtendedPath X S
  have hmG : MeasurableSet G :=
    measurableSet_lt (measurable_dyadicSeminorm X hX) measurable_const
  have hae : ∀ᵐ ω ∂P, ω ∈ G := ae_dyadicSeminorm_lt_top P X hX A hA hS
  have hf (ω : Ω) (x : dyadicWindowSet S) (hω : ω ∈ G) :
      f ω x = X x.val ω := by
    have hω' : ω ∈ dyadicGoodEvent X S := hω
    simp only [f, dyadicExtendedPath, dite_eq_left hω']
    exact (dense_dyadicWindowSet S).extend_of_ind (uniformContinuous_dyadicCoordinates X ω hω) x
  have htend (t : ModWindow S) (ω : Ω) :
      Tendsto (fun n => G.piecewise (X (dyadicApproximant t n).val) (fun _ => 0) ω)
        atTop (𝓝 (f ω t)) := by
    by_cases hω : ω ∈ G
    · have hlim : Tendsto (fun n => f ω (dyadicApproximant t n).val)
          atTop (𝓝 (f ω t)) :=
        (f ω).continuous.continuousAt.tendsto.comp (tendsto_dyadicApproximant t)
      simpa only [Set.piecewise_eq_of_mem G _ _ hω, hf ω _ hω] using hlim
    · have hω' : ω ∉ dyadicGoodEvent X S := hω
      simp [Set.piecewise, f, dyadicExtendedPath, hω, hω']
  refine ⟨ContinuousMap.measurable_iff_eval.2 fun t => ?_, fun t => ?_⟩
  · exact measurable_of_tendsto_metrizable
      (fun n => (hX (dyadicApproximant t n).val).piecewise hmG measurable_const)
      (tendsto_pi_nhds.2 (htend t))
  · filter_upwards [hae, ae_tendsto_dyadicCoordinates P X hX A hA t] with ω hω ht
    exact tendsto_nhds_unique
      (by simpa only [Set.piecewise_eq_of_mem G _ _ hω] using htend t ω) ht

/-! ## Simultaneous agreement on compact overlaps and gluing on the half-line. -/

private def windowInclusion {S T : ℝ≥0} (hST : S ≤ T)
    (t : Icc (0 : ℝ≥0) S) : Icc (0 : ℝ≥0) T :=
  ⟨t, t.property.1, t.property.2.trans hST⟩

private theorem continuous_windowInclusion {S T : ℝ≥0} (hST : S ≤ T) :
    Continuous (windowInclusion hST) :=
  continuous_subtype_val.subtype_mk _

private theorem agreement_of_dense {S T : ℝ≥0} (hST : S ≤ T)
    (f : C(Icc (0 : ℝ≥0) S, ℝ)) (g : C(Icc (0 : ℝ≥0) T, ℝ))
    {D : Set (Icc (0 : ℝ≥0) S)} (hd : Dense D)
    (he : ∀ t : D, f t = g (windowInclusion hST t)) :
    ∀ t, f t = g (windowInclusion hST t) := by
  intro t
  exact congrFun (f.continuous.ext_on hd (g.continuous.comp (continuous_windowInclusion hST))
    (fun x hx => he ⟨x, hx⟩)) t

/-- Two continuous modifications agree simultaneously throughout their common window. -/
theorem ae_window_modifications_agree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {S T : ℝ≥0} (hST : S ≤ T)
    (f : Ω → C(Icc (0 : ℝ≥0) S, ℝ)) (g : Ω → C(Icc (0 : ℝ≥0) T, ℝ))
    (hf : ∀ t : Icc (0 : ℝ≥0) S, (fun ω => f ω t) =ᵐ[P] X t)
    (hg : ∀ t : Icc (0 : ℝ≥0) T, (fun ω => g ω t) =ᵐ[P] X t) :
    ∀ᵐ ω ∂P, ∀ t : Icc (0 : ℝ≥0) S, f ω t = g ω ⟨t, t.property.1, t.property.2.trans hST⟩ := by
  obtain ⟨D, hc, hD⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ≥0) S)
  let : Countable D := hc.to_subtype
  have he : ∀ t : D, (fun ω => f ω t) =ᵐ[P] fun ω => g ω (windowInclusion hST t) :=
    fun t => (hf t).trans (hg (windowInclusion hST t)).symm
  filter_upwards [ae_all_iff.2 he] with ω hω
  exact agreement_of_dense hST (f ω) (g ω) hD hω

private theorem measurableSet_window_agreement {Ω : Type*} [MeasurableSpace Ω]
    {S T : ℝ≥0} (hST : S ≤ T)
    {f : Ω → C(Icc (0 : ℝ≥0) S, ℝ)} {g : Ω → C(Icc (0 : ℝ≥0) T, ℝ)}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | ∀ t, f ω t = g ω (windowInclusion hST t)} := by
  obtain ⟨D, hc, hD⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ≥0) S)
  let : Countable D := hc.to_subtype
  have he : {ω | ∀ t, f ω t = g ω (windowInclusion hST t)} =
      ⋂ (t : D), {ω | f ω t = g ω (windowInclusion hST t)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h t => h t, agreement_of_dense hST (f ω) (g ω) hD⟩
  rw [he]
  exact MeasurableSet.iInter fun t => measurableSet_eq_fun
    (ContinuousMap.measurable_iff_eval.1 hf t)
    (ContinuousMap.measurable_iff_eval.1 hg (windowInclusion hST t))

private noncomputable def modWindowIndex (t : ℝ≥0) : ℕ := ⌊t⌋₊ + 1

private theorem lt_modWindowIndex (t : ℝ≥0) : t < (modWindowIndex t : ℝ≥0) := by
  simpa [modWindowIndex] using Nat.lt_floor_add_one t

private noncomputable def modWindowPoint (t : ℝ≥0) : Icc (0 : ℝ≥0) (modWindowIndex t) :=
  ⟨t, zero_le, (lt_modWindowIndex t).le⟩

private def clampWindow (n : ℕ) (t : ℝ≥0) : Icc (0 : ℝ≥0) (n : ℝ≥0) :=
  ⟨min t n, zero_le, min_le_right _ _⟩

private theorem continuous_clampWindow (n : ℕ) : Continuous (clampWindow n) :=
  (continuous_id.min continuous_const).subtype_mk _

private theorem glueWindow_eq_clamp
    (W : ∀ n : ℕ, C(Icc (0 : ℝ≥0) (n : ℝ≥0), ℝ))
    (hW : ∀ m n (hmn : m ≤ n) t, W m t =
      W n (windowInclusion (by exact_mod_cast hmn) t))
    (n : ℕ) (t : ℝ≥0) (ht : t ≤ n) :
    W (modWindowIndex t) (modWindowPoint t) = W n (clampWindow n t) := by
  rcases le_total (modWindowIndex t) n with h | h
  · rw [hW _ _ h (modWindowPoint t)]
    congr 1
    exact Subtype.ext (min_eq_left ht).symm
  · rw [hW _ _ h (clampWindow n t)]
    congr 1
    exact Subtype.ext (min_eq_left ht).symm

private theorem continuous_gluedWindows
    (W : ∀ n : ℕ, C(Icc (0 : ℝ≥0) (n : ℝ≥0), ℝ))
    (hW : ∀ m n (hmn : m ≤ n) t, W m t =
      W n (windowInclusion (by exact_mod_cast hmn) t)) :
    Continuous (fun t => W (modWindowIndex t) (modWindowPoint t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let n := modWindowIndex t
  refine ((W n).continuous.comp (continuous_clampWindow n)).continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (lt_modWindowIndex t)] with x hx
  exact (glueWindow_eq_clamp W hW n x hx.le).symm

private theorem glue_modifications {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (W : ∀ n : ℕ, Ω → C(Icc (0 : ℝ≥0) (n : ℝ≥0), ℝ))
    (hWm : ∀ n, Measurable (W n))
    (hWe : ∀ (n : ℕ) (t : Icc (0 : ℝ≥0) (n : ℝ≥0)), (fun ω => W n ω t) =ᵐ[P] X t) :
    ∃ f : Ω → C(ℝ≥0, ℝ), Measurable f ∧ ∀ t, (fun ω => f ω t) =ᵐ[P] X t := by
  classical
  let G := {ω | ∀ m n (h : m ≤ n) t,
    W m ω t = W n ω (windowInclusion (by exact_mod_cast h) t)}
  have hmG : MeasurableSet G := by
    have hG : G = ⋂ m : ℕ, ⋂ n : ℕ, ⋂ h : m ≤ n,
        {ω | ∀ t, W m ω t = W n ω (windowInclusion (by exact_mod_cast h) t)} := by
      ext ω
      simp only [G, mem_ofPred_eq, mem_iInter]
    rw [hG]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun h =>
        measurableSet_window_agreement (by exact_mod_cast h) (hWm m) (hWm n)
  have heG : ∀ᵐ ω ∂P, ω ∈ G :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun n => ae_all_iff.2 fun h =>
      ae_window_modifications_agree (by exact_mod_cast h) (W m) (W n) (hWe m) (hWe n)
  let f (ω : Ω) : C(ℝ≥0, ℝ) :=
    if h : ω ∈ G then
      ⟨fun t => W (modWindowIndex t) ω (modWindowPoint t),
        continuous_gluedWindows (fun n => W n ω) h⟩
    else ContinuousMap.const _ 0
  have hf (t : ℝ≥0) (ω : Ω) :
      f ω t = G.piecewise (fun ω => W (modWindowIndex t) ω (modWindowPoint t)) (fun _ => 0) ω := by
    by_cases h : ω ∈ G <;> simp [f, Set.piecewise, h]
  refine ⟨f, ContinuousMap.measurable_iff_eval.2 fun t => ?_, fun t => ?_⟩
  · simp only [hf]
    exact (ContinuousMap.measurable_iff_eval.1 (hWm (modWindowIndex t))
      (modWindowPoint t)).piecewise hmG measurable_const
  · filter_upwards [heG, hWe (modWindowIndex t) (modWindowPoint t)] with ω hG he
    simpa [hf, Set.piecewise, hG, modWindowPoint] using he

/-- A process with a fourth increment moment bound has a measurable continuous
modification on the nonnegative half-line. -/
theorem exists_glued_window_modification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t))
    (A : ℝ≥0) (hA : ∀ s t : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal (|X t ω - X s ω| ^ 4) ∂P) ≤
        ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - (s : ℝ)) ^ 2)) :
    ∃ f : Ω → C(ℝ≥0, ℝ), Measurable f ∧ ∀ t, (fun ω => f ω t) =ᵐ[P] X t :=
  glue_modifications (fun n => compactWindowModification X (n : ℝ≥0))
    (fun n => (compactWindowModification_spec P X hX A hA n).1)
    (fun n => (compactWindowModification_spec P X hX A hA n).2)

end KPZDirectedLandscape.Brownian

end
