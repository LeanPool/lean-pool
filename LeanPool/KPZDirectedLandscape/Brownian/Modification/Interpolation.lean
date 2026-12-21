/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Piecewise affine interpolation of the actual coordinates on finite uniform meshes. -/

namespace KPZDirectedLandscape.Brownian

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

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

end KPZDirectedLandscape.Brownian
