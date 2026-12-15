/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianTimeProduct

/-!
# Finite position laws for the native Brownian transitions

Prefix sums take independent increments to actual positions. Splitting off
the first increment gives a recursive nested expectation with the native
free law at the current position.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

namespace C187.PassB

/-- The position after each successive increment, with the initial position excluded. -/
noncomputable def brownianPrefixPositions {L : ℕ} :
    {n : ℕ} → KatoConfiguration L → (Fin n → KatoConfiguration L) →
      (Fin n → KatoConfiguration L)
  | 0, _, _ => Fin.elim0
  | _n + 1, a, z =>
    Fin.cons (a + z 0) (brownianPrefixPositions (a + z 0) (Fin.tail z))

private theorem measurable_brownianPrefixPositions (L n : ℕ) :
    Measurable (fun p : KatoConfiguration L × (Fin n → KatoConfiguration L) =>
      brownianPrefixPositions p.1 p.2) := by
  induction n with
  | zero =>
    apply measurable_pi_iff.2
    intro j
    exact Fin.elim0 j
  | succ n ih =>
    let P := KatoConfiguration L × (Fin (n + 1) → KatoConfiguration L)
    let head (p : P) := p.1 + p.2 0
    let tail (p : P) := Fin.tail p.2
    have hh : Measurable head := measurable_fst.add
      ((measurable_pi_apply (0 : Fin (n + 1))).comp measurable_snd)
    have ht : Measurable tail :=
      measurable_pi_iff.2 fun j => (measurable_pi_apply j.succ).comp measurable_snd
    have hr := ih.comp (hh.prodMk ht)
    apply measurable_pi_iff.2
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hh
    · exact (measurable_pi_apply i).comp hr

private theorem brownianPrefixPositions_differences {L n : ℕ}
    (x : Fin (n + 1) → KatoConfiguration L) :
    brownianPrefixPositions (x 0) (fun j => x j.succ - x j.castSucc) = fun j => x j.succ := by
  induction n with
  | zero => funext j; exact Fin.elim0 j
  | succ n ih =>
    let d (j : Fin (n + 1)) := x j.succ - x j.castSucc
    have h0 : x 0 + d 0 = Fin.tail x 0 := by
      change x 0 + (x (0 : Fin (n + 1)).succ - x 0) = x (0 : Fin (n + 1)).succ
      rw [← add_sub_assoc, add_sub_cancel_left]
    have ht : Fin.tail d = fun j : Fin n => (Fin.tail x) j.succ - (Fin.tail x) j.castSucc := by
      funext j
      change x j.succ.succ - x j.succ.castSucc = x j.succ.succ - x j.castSucc.succ
      rw [Fin.succ_castSucc]
    change (Fin.cons (x 0 + d 0) (brownianPrefixPositions (x 0 + d 0) (Fin.tail d)) :
      Fin (n + 1) → KatoConfiguration L) = _
    rw [h0, ht, ih (Fin.tail x)]
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl

private theorem configBrownian_start_ae {L : ℕ} (a : KatoConfiguration L) :
    ∀ᵐ ω ∂configBrownianMeasure L, configBrownian a 0 ω = a := by
  have hzero := occupationBrownian_isPreBrownianReal.eval_zero_ae_eq_zero
  have hfirst : MeasurePreserving Prod.fst (configBrownianMeasure L) (axisBrownianMeasure L) :=
    measurePreserving_fst
  have hsecond : MeasurePreserving Prod.snd (configBrownianMeasure L) (axisBrownianMeasure L) :=
    measurePreserving_snd
  have hx (i : Fin L) : ∀ᵐ ω ∂configBrownianMeasure L,
      occupationBrownian 0 (ω.1 i) = 0 :=
    ((measurePreserving_eval (fun _ : Fin L => brownianCylinderMeasure) i).comp
      hfirst).quasiMeasurePreserving.ae hzero
  have hy (i : Fin L) : ∀ᵐ ω ∂configBrownianMeasure L,
      occupationBrownian 0 (ω.2 i) = 0 :=
    ((measurePreserving_eval (fun _ : Fin L => brownianCylinderMeasure) i).comp
      hsecond).quasiMeasurePreserving.ae hzero
  filter_upwards [ae_all_iff.2 hx, ae_all_iff.2 hy] with ω hωx hωy
  funext i
  apply Prod.ext <;> simp [configBrownian, hωx i, hωy i]

/-- Prefix pushforward of the product of centered native free laws. -/
noncomputable def brownianPrefixPositionLaw {L n : ℕ} (a : KatoConfiguration L)
    (duration : Fin n → ℝ≥0) : Measure (Fin n → KatoConfiguration L) :=
  (Measure.pi fun j => configFreeLaw 0 (duration j)).map (brownianPrefixPositions a)

/-- The exact joint law of actual positions along any monotone clock starting at zero. -/
theorem brownianClockPositions_hasLaw {L n : ℕ} (a : KatoConfiguration L)
    (clock : Fin (n + 1) → ℝ≥0) (hclock : Monotone clock) (hstart : clock 0 = 0) :
    HasLaw (fun (ω : BrownianConfigurationPaths L) j => configBrownian a (clock j.succ) ω)
      (brownianPrefixPositionLaw a (brownianClockGap clock)) (configBrownianMeasure L) := by
  have hm : Measurable (brownianPrefixPositions (n := n) a) :=
    (measurable_brownianPrefixPositions L n).comp measurable_prodMk_left
  have hpush : HasLaw (brownianPrefixPositions a)
      (brownianPrefixPositionLaw a (brownianClockGap clock))
      (Measure.pi fun j => configFreeLaw 0 (brownianClockGap clock j)) :=
    hasLaw_map hm.aemeasurable
  refine (hpush.fun_comp (configClockIncrements_hasLaw clock hclock)).congr ?_
  filter_upwards [configBrownian_start_ae a] with ω h0
  let x (i : Fin (n + 1)) := configBrownian a (clock i) ω
  have hi : configClockIncrements clock ω = fun j => x j.succ - x j.castSucc :=
    funext (configClockIncrements_eq_sub a clock ω)
  have hx : x 0 = a := by simpa only [x, hstart] using h0
  change (fun j => x j.succ) = brownianPrefixPositions a (configClockIncrements clock ω)
  rw [hi, ← hx, brownianPrefixPositions_differences]

private theorem measurable_positionCons {L n : ℕ} :
    Measurable (fun p : KatoConfiguration L × (Fin n → KatoConfiguration L) =>
      (Fin.cons p.1 p.2 : Fin (n + 1) → KatoConfiguration L)) := by
  apply measurable_pi_iff.2
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

/-- An arbitrary measurable positional observable satisfies the finite
Markov recurrence. The tail is the same law started at the first endpoint. -/
theorem lintegral_brownianPrefixPositionLaw_succ {L n : ℕ} (a : KatoConfiguration L)
    (duration : Fin (n + 1) → ℝ≥0) (F : (Fin (n + 1) → KatoConfiguration L) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ x, F x ∂brownianPrefixPositionLaw a duration) =
      ∫⁻ y, ∫⁻ z, F (Fin.cons y z) ∂brownianPrefixPositionLaw y (Fin.tail duration)
        ∂configFreeLaw a (duration 0) := by
  let C := KatoConfiguration L
  let ν : Measure (Fin n → C) := Measure.pi fun j => configFreeLaw 0 (Fin.tail duration j)
  let U : Measure (Fin (n + 1) → C) := Measure.pi fun j => configFreeLaw 0 (duration j)
  let μ : Measure C := configFreeLaw 0 (duration 0)
  let Q (p : C × (Fin n → C)) := F (Fin.cons p.1 (brownianPrefixPositions p.1 p.2))
  let G (y : C) := ∫⁻ z, Q (y, z) ∂ν
  let H (p : C × (Fin n → C)) := Q (a + p.1, p.2)
  have hQ : Measurable Q := hF.comp (measurable_positionCons.comp
    (measurable_fst.prodMk (measurable_brownianPrefixPositions L n)))
  have hG : Measurable G := hQ.lintegral_prod_right'
  have hH : Measurable H := hQ.comp ((measurable_fst.const_add a).prodMk measurable_snd)
  have hprefix : Measurable (brownianPrefixPositions (n := n + 1) a) :=
    (measurable_brownianPrefixPositions L (n + 1)).comp measurable_prodMk_left
  have hsplit : HasLaw (fun z : Fin (n + 1) → C => (z 0, Fin.tail z)) (μ.prod ν) U :=
    (measurePreserving_piFinSuccAbove (fun j => configFreeLaw (0 : C) (duration j))
      (0 : Fin (n + 1))).hasLaw
  calc
    _ = ∫⁻ z, F (brownianPrefixPositions a z) ∂U := lintegral_map hF hprefix
    _ = ∫⁻ p, H p ∂μ.prod ν := hsplit.lintegral_comp hH.aemeasurable
    _ = ∫⁻ u, G (a + u) ∂μ := lintegral_prod H hH.aemeasurable
    _ = ∫⁻ y, G y ∂configFreeLaw a (duration 0) := by
      rw [← configFreeLaw_translate a (duration 0)]
      exact (lintegral_map (μ := μ) hG
        (show Measurable (fun u : C => a + u) from measurable_id.const_add a)).symm
    _ = _ := by
      apply lintegral_congr
      intro y
      exact (lintegral_map (μ := ν)
        (show Measurable (fun z : Fin n → C => F (Fin.cons y z))
          from hF.comp (measurable_positionCons.comp measurable_prodMk_left))
        ((measurable_brownianPrefixPositions L n).comp measurable_prodMk_left)).symm

/-- The empty positional observation has the value of its unique observable. -/
theorem lintegral_brownianPrefixPositionLaw_zero {L : ℕ} (a : KatoConfiguration L)
    (duration : Fin 0 → ℝ≥0) (F : (Fin 0 → KatoConfiguration L) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ x, F x ∂brownianPrefixPositionLaw a duration) = F Fin.elim0 := by
  let x0 : Fin 0 → KatoConfiguration L := fun i => i.elim0
  let μ : Measure (Fin 0 → KatoConfiguration L) :=
    Measure.pi (fun j => configFreeLaw (0 : KatoConfiguration L) (duration j))
  have hm : Measurable (brownianPrefixPositions (n := 0) a) :=
    (measurable_brownianPrefixPositions L 0).comp (measurable_prodMk_left (x := a))
  have hm0 : μ Set.univ = 1 := Measure.pi_empty_univ _
  calc
    _ = ∫⁻ z, F (brownianPrefixPositions a z) ∂μ := lintegral_map hF hm
    _ = F x0 * μ Set.univ := lintegral_const (F x0)
    _ = _ := by rw [hm0, mul_one]

/-- Specialized recurrence for products of a measurable occupation weight. -/
theorem lintegral_brownianPrefixOccupationProduct_succ {L n : ℕ} (a : KatoConfiguration L)
    (duration : Fin (n + 1) → ℝ≥0) (V : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) :
    (∫⁻ x, ∏ j, V (x j) ∂brownianPrefixPositionLaw a duration) =
      ∫⁻ y, V y * (∫⁻ z, ∏ j, V (z j) ∂brownianPrefixPositionLaw y (Fin.tail duration))
        ∂configFreeLaw a (duration 0) := by
  have hm : Measurable (fun x : Fin (n + 1) → KatoConfiguration L => ∏ j, V (x j)) :=
    Finset.measurable_prod _ (fun j _ => hV.comp (measurable_pi_apply j))
  rw [lintegral_brownianPrefixPositionLaw_succ a duration _ hm]
  apply lintegral_congr
  intro y
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  exact lintegral_const_mul _
    (Finset.measurable_prod _ (fun j _ => hV.comp (measurable_pi_apply j)))

end C187.PassB
