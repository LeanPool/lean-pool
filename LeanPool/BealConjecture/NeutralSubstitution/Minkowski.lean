/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Gauge.NFLaws
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Product
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Gauge.Minkowski
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Geometry.MinimaBasic

/-! # Minkowski in the Neutral Substitution development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (finrank)

open scoped Classical in
/-- A (two-entry) row. -/
abbrev Row (R : Type*) := Fin 2 → R

open scoped Classical in
private theorem small {g : Place K → Row K → ℝ} (hg : Good g)
    {E} (hE : Rounds g E) :
    ∃ x ≠ 0, x ∈ ball g (cost g / 2 + (loss 2 E + fieldLoss K + mean E)) := by
  have hn : finrank K (Row K) = 2 := by simp [Row]
  have hs := (hg.sum_minHeight hE).2
  rw [hn] at hs
  norm_num [Finset.sum_range_succ] at hs
  have hm : minHeight g 0 ≤ minHeight g 1 :=
    hg.discrete.minimum_mono zero_le_one (by rw [hn]; decide)
  obtain ⟨x, -, hx, hx'⟩ := hg.discrete.exists_eq (i := 0) (by rw [hn]; decide)
  obtain ⟨c, hc, hx''⟩ := hg.represent hE x
  exact ⟨c • x, smul_ne_zero hc hx, ball_mono (by rw [hx']; linarith) hx''⟩

open scoped Classical in
/-- Bounds parallel to a frame. The two rows need not be orthogonal. -/
structure Box (K : Type) where
  /-- The `b` parameter of `Box`, of type `Fin 2 → Row K`. -/
  b : Fin 2 → Row K
  /-- The weight parameter of `Box`, of type `Fin 2 → ℝ`. -/
  w : Fin 2 → ℝ

namespace Box

omit [NumberField K] in
/-- Standard box. -/
def std : Box K := ⟨Pi.basisFun K _, 0⟩

variable (B : Box K) (v : FinPlace K)

omit [NumberField K] in
/-- The determinant for neutral substitution, given by `B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0`. -/
def det : K := B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0

omit [Field K] [NumberField K] in
/-- The volume for neutral substitution, given by `∑ i, B.w i`. -/
def vol : ℝ := ∑ i, B.w i

open scoped Classical in
/-- The unit det condition, expressed by `v.abv B.det = 1`. -/
def UnitDet : Prop := v.abv B.det = 1

open scoped Classical in
/-- The exact condition, expressed by `∀ i, ∃ a : K, v.abv a = exp (B.w i)`. -/
def Exact : Prop := ∀ i, ∃ a : K, v.abv a = exp (B.w i)

open scoped Classical in
/-- The contains condition, expressed by `∃ c : Fin 2 → K, (∀ i, v.abv (c i) ≤ exp (B.w i)) ∧ x
  = ∑ i, c i • B.b i`. -/
def Contains (x : Row K) : Prop :=
  ∃ c : Fin 2 → K, (∀ i, v.abv (c i) ≤ exp (B.w i)) ∧ x = ∑ i, c i • B.b i

omit [NumberField K] in
private lemma det_eq : (Pi.basisFun K _).det B.b = B.det := by
  simp only [Pi.basisFun_repr, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, det, mul_comm]

open scoped Classical in
@[simp] lemma unitDet_std : UnitDet std v := by simp [UnitDet, det, std]

omit [NumberField K] in
@[simp] lemma vol_std : (std : Box K).vol = 0 := by simp [std, vol]

open scoped Classical in
@[simp] lemma exact_std : Exact std v := fun _ => ⟨1, by simp [std]⟩

open scoped Classical in
lemma integral_std {x : Row K} (h : Contains std v x) (i : Fin 2) :
    v.abv (x i) ≤ 1 := by
  obtain ⟨c, hc, rfl⟩ := h
  simpa [std, Finset.sum_apply, Pi.single_apply] using hc i

open scoped Classical in
local notation "stdBasis" => Pi.basisFun K (Fin 2)

open scoped Classical in
private lemma gauge (hd : B.UnitDet v) :
    ∃ g, IsGauge v.place g ∧ logDet v.place g stdBasis ≤ -B.vol ∧
      (B.Exact v → ∀ x, ∃ a : K, v.abv a = g x) ∧
      (B = std → g = Gauge.sup v.place) ∧ ∀ x, g x ≤ 1 → B.Contains v x := by
  rw [UnitDet, ← det_eq] at hd
  obtain ⟨b, hb⟩ := exists_basis_det stdBasis (x := B.b) (by
    intro h
    rw [h, map_zero] at hd
    exact zero_ne_one hd)
  let g (x : Row K) := ⨆ i, exp (-B.w i) * v.abv (b.repr x i)
  have hs : IsSeminorm v.place g :=
    isSeminorm_iSup (fun i =>
      ((isSeminorm_abv v.place).comp (b.coord i)).scale (exp_pos _).le)
      (fun _ => Set.finite_range _ |>.bddAbove)
  have hl x i : v.abv (b.repr x i) ≤ exp (B.w i) * g x := by
    rw [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
    exact le_ciSup (f := fun i => exp (-B.w i) * v.abv (b.repr x i))
      (Set.finite_range _ |>.bddAbove) i
  obtain ⟨c, hc⟩ := exists_exp_upper (exp ∘ B.w)
  have hg : IsGauge v.place g := isGauge_of_basis hs b c fun x i =>
    (hl x i).trans (mul_le_mul_of_nonneg_right (hc i) (hs.nonneg x))
  refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
  · have hd' : abv v.place ((stdBasis).det b) = 1 := by rw [hb]; exact hd
    have h := hg.logDet_change stdBasis b
    rw [hd', log_one, add_zero] at h
    rw [← h, vol, ← Finset.sum_neg_distrib]
    refine hg.logDet_le_of_basis b _ fun i => ciSup_le fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simp [h, (exp_pos _).le]
  · intro e x
    choose a ha using e
    simpa [Gauge.sup, g, ha, exp_neg] using
      sup_mem_value v.place (fun i => (a i)⁻¹ * b.repr x i)
  · rintro rfl
    have hb' : b = stdBasis := DFunLike.coe_injective hb
    funext x
    simp [g, hb', std, Gauge.sup]
  · intro x hx
    exact ⟨_, fun i => (hl x i).trans (mul_le_of_le_one_right (exp_pos _).le hx),
      by rw [← hb, b.sum_repr]⟩

open scoped Classical in
/-- Minkowski bound.

Given local boxes with frames of unit determinant at the finite places, find
a simultaneous nonzero row whose archimedean size (sup norm) is controlled
by mean log-volume. The constant is uniform if the radii are realizable off
a fixed finite set; the boxes are standard off a variable finite set. -/
lemma minkowski (A : Set (FinPlace K)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ (F : FinPlace K → Box K),
      (∀ᶠ v in cofinite, F v = std) →
      (∀ v, (F v).UnitDet v) →
      (∀ v ∉ A, (F v).Exact v) →
      ∀ {r : Place K → ℝ} {m}, HasMean r m →
        (∀ v, r (.fin v) ≤ (F v).vol) → (∀ v, r (.inf v) ≤ 0) →
        ∃ x : Row K, x ≠ 0 ∧ (∀ v, (F v).Contains v x) ∧
          ∀ (v : InfinitePlace K) (i : Fin 2), v (x i) ≤ exp (C - m / 2) := by
  obtain ⟨E, -, -, hE⟩ := exists_roundBudget _ (hA.image Place.fin)
  refine ⟨loss 2 E + fieldLoss K + mean E, ?_⟩
  intro F hc hd he r m hm hf hi
  choose g hg hd' he' hc' hbox using fun v => (F v).gauge v (hd v)
  let G : Place K → Row K → ℝ
    | .inf v => Gauge.sup (.inf v : Place K)
    | .fin v => g v
  have hG : Good G := by
    refine good_of_eventuallyEq ?_ good_sup (Place.eventually_iff_fin.mpr ?_)
    · rintro (v | v)
      · exact isGauge_sup _
      · exact hg v
    · exact hc.mono hc'
  have hcst : cost G ≤ -m := by
    refine (hG.hasMean_logDet stdBasis).le hm.neg ?_
    rintro (v | v)
    · exact (logDet_sup_le_zero _).trans (neg_nonneg.mpr <| hi v)
    · exact (hd' v).trans (neg_le_neg (hf v))
  have heG := hE G hG.nonneg (by
    rintro (v | v) hv hi
    · simp at hi
    · exact he' v (he v fun h => hv ⟨v, h, rfl⟩))
  obtain ⟨x, hx, hx'⟩ := small hG heG
  refine ⟨x, hx, fun v => hbox v x ?_, fun v i => ?_⟩
  · simpa [arch] using hx' (.fin v)
  · refine (Gauge.le_sup (.inf v : Place K) x i).trans <|
      (hx' (.inf v)).trans <| exp_le_exp.mpr ?_
    rw [arch_eq (by simp)]
    linarith

end Box
end OAI.NumberTheory.Beal.NeutralSubstitution
