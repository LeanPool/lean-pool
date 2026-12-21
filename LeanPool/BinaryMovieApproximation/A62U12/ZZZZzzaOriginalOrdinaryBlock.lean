/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzIdealRealization

/-! The ordinary origin and any number of forward durations are jointly
identified with the CP10 marks/row products, now including the original
length weight and the very residual-time uniform fraction. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Path A62U12.Bridge MeasureTheory Set
open scoped ENNReal NNReal
/-- Finite block of `n+1` nonnegative holding durations. -/
abbrev Block (n : ℕ) := Fin (n+1)→ℝ≥0
/-- First `n+1` nonnegative-index entries of a two-sided length sequence. -/
def first (n : ℕ) (v : Lengths) : Block n := fun i => v i.val
theorem first_meas (n : ℕ) : Measurable (first n) := Measurable.of_eval
    (fun i => measurable_pi_apply (i.val:ℤ))
theorem block_measure (k c hc b n) : (atCross k c hc b).map (first n)=
    ∑ x,blockMass k b (pad x) n • oldRows k c hc b n x := by
  ext E mE
  rw [atCross,Measure.map_map (first_meas n) (center_meas b)]
  change (Measure.map (visitBlock b n) (indexed k c hc)) E=_
  rw [original_visit_block _ _ _ _ _ _
    mE];simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
/-- Integrate a block observable over residual time inside its first interval. -/
def integrateResidual {n : ℕ} (H : Block n × ℝ → ℝ≥0∞) (x : Block n) :=
  ∫⁻ a in Ioo 0 (x 0:ℝ), H (x,(x 0:ℝ)-a)
theorem integral_residual_form {n : ℕ} (H : Block n × ℝ → ℝ≥0∞) (mH : Measurable H) (x : Block n) :
    integrateResidual H x=(x 0:ℝ≥0∞)*∫⁻ θ,H (x,residualTime (x 0) θ) ∂uniformFraction := by
  rw [weighted_fraction_test (x 0) (F:=fun z => H (x,z)) (mH.comp measurable_prodMk_left)]
  let T (a : ℝ) := (x 0:ℝ)-a
  have mp := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
    (x 0:ℝ)).restrict_preimage (measurableSet_Ioo (a:=0) (b:=(x 0:ℝ)))
  have pre : T ⁻¹' Ioo 0 (x 0:ℝ)=Ioo 0 (x 0:ℝ) := by
    ext a;
    change (0<(x 0:ℝ)-a ∧ (x 0:ℝ)-a<x 0) ↔ _;
    simp only [sub_pos, sub_lt_self_iff, mem_Ioo];
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  change MeasurePreserving T (volume.restrict (T ⁻¹' Ioo 0 _)) (volume.restrict
    (Ioo 0 _)) at mp;rw [pre] at mp
  exact mp.lintegral_comp (mH.comp measurable_prodMk_left)
theorem original_ordinary_block (k c hc b n) (H : Block n × ℝ → ℝ≥0∞) (mH : Measurable H) :
    (∫⁻ p, H (first n p.1, (p.1 0 : ℝ) - p.2) ∂ordinary k c hc b) =
      ∑ x,
        blockMass k b (pad x) n *
          ∫⁻ v,
            (v 0 : ℝ≥0∞) *
              (∫⁻ θ, H (v, residualTime (v 0) θ) ∂uniformFraction) ∂oldRows k c hc b n x := by
  let U := {p : Block n × ℝ | 0 < p.2 ∧ p.2 < (p.1 0 : ℝ)}
  have mU : MeasurableSet U :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd
        (measurable_coe_nnreal_real.comp ((measurable_pi_apply 0).comp measurable_fst)))
  let G := U.indicator (fun p : Block n × ℝ => H (p.1, (p.1 0 : ℝ) - p.2))
  have mG : Measurable G :=
    (mH.comp
          (measurable_fst.prodMk
            ((measurable_coe_nnreal_real.comp
                  ((measurable_pi_apply 0).comp measurable_fst)).sub
              measurable_snd))).indicator
      mU
  have eg (v : Block n) : (∫⁻ a, G (v, a)) = integrateResidual H v := by
    change (∫⁻ a, (Ioo 0 (v 0 : ℝ)).indicator (fun z => H (v, (v 0 : ℝ) - z)) a) = _;
    rw [lintegral_indicator measurableSet_Ioo]; rfl
  rw [ordinary, ← lintegral_indicator inside_meas]
  change (∫⁻ p, G (first n p.1, p.2) ∂(atCross k c hc b).prod volume) = _
  rw [lintegral_prod (fun p : Lengths × ℝ => G (first n p.1, p.2))
      ((mG.comp (((first_meas n).comp measurable_fst).prodMk measurable_snd)).aemeasurable)]
  rw [← lintegral_map mG.lintegral_prod_right' (first_meas n), block_measure,
    lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl; intro x _
  rw [lintegral_smul_measure]; congr 1;
  exact lintegral_congr (fun v => (eg v).trans (integral_residual_form H mH v))
end A62U12.Ideal
