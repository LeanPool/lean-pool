/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzrRayGates

/-! Supports the binary-movie formalization, beginning with `leftRead_ignore_center`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open scoped NNReal ENNReal
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (b : X → Bool)
theorem leftRead_ignore_center (k u v z L) (J H : Set ℝ≥0) :
    leftRead k u v z L J=leftRead k u v z L H := by
  have same (i : Ix) (hi : atIx i<0) : gateCells u v z J i=gateCells u v z H i := by
    obtain ⟨c,n⟩ := i;cases c
    · rfl
    · have h : n≠0 := by intro q;subst n;norm_num [atIx] at hi
      simp [gateCells,h]
  ext m;constructor <;> rintro ⟨h,g⟩ <;> refine ⟨h,fun i mem hi => ?_⟩
  · rw [←same i hi];exact g i mem hi
  · rw [same i hi];exact g i mem hi
/-- Pinned past-flank timing law expressed through the stationary reverse dynamics. -/
def pastTiming (μ : Measure (ℝ → X)) (k : ℕ) (u v z L : ℝ) : Prop :=
  ∀ (x : Inside (opp b)) (F : Set ℝ),MeasurableSet F →
    (μ.restrict (pinPath 0 (x:X))) (ray (Iic 0) ⁻¹' leftOutcome b k u v z L univ F)=
    ENNReal.ofReal (C.π x)*clockSlice v (fun a => exitD (reversedRival C) (opp b) (farGate
      (reversedRival C) b u v z k) a x) F
/-- Pinned future-flank timing law expressed through the forward exit density. -/
def futureTiming (μ : Measure (ℝ → X)) (k : ℕ) (u v z R l r : ℝ) : Prop :=
  ∀ (x : Inside (opp b)) (E : Set ℝ),MeasurableSet E →
    (μ.restrict (pinPath 0 (x:X))) (ray (Ici 0) ⁻¹' rightOutcome b k u v z R (times l r) E)=
    ENNReal.ofReal (C.π x)*clockSlice u (fun p => exitD C (opp b) (visit C b l r
      (nearGate C b u v z k)) p x) E
theorem markov_halves_join (K : Skeleton X) {μ : Measure (ℝ → X)} [IsFiniteMeasure μ] (law :
    hiddenLaw K μ)
    (diag : ∀ t x y, K.step (some (t, x)) t y = @ite ℝ≥0∞ (x = y) (Classical.propDecidable _) 1 0)
    (pi0 : ∀ x, μ (pinPath 0 x) = ENNReal.ofReal (C.π x)) (k u v z L R l r)
    (past : pastTiming C b μ k u v z L) (future : futureTiming C b μ k u v z R l r) :
    matchesHalves C b (μ.map (tint b)) k u v z L R l r := by
  let J:=times l r;have mJ : MeasurableSet J:=times_meas ..
  let M:=filteredTimes (μ.map (tint b)) k u v z L R J
  let _ : IsFiniteMeasure M := by dsimp [M,filteredTimes];infer_instance
  change M=_
  apply Measure.ext_prod;intro E F me mf
  let A:=leftOutcome b k u v z L J F;let D:=rightOutcome b k u v z R J E
  have ma : MeasurableSet A:=lo_meas _ _ _ _ _ _ mJ mf
  have md : MeasurableSet D:=ro_meas _ _ _ _ _ _ mJ me
  have color (f : ℝ→X) (h : f∈(ray (Iic 0) ⁻¹' A) ∩ (ray (Ici 0) ⁻¹' D)) : b (f 0)=false := by
    have z0:=h.2.1.1
    simpa [nextView,ray] using z0
  change filteredTimes _ _ _ _ _ _ _ _ (E ×ˢ F)=_
  rw [filtered_rect _ _ _ _ _ _ _ _ mJ me mf,sum_pins b μ ((ma.preimage (ray_meas _)).inter
    (md.preimage (ray_meas _))) color]
  simp only [timedPair,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Measure.prod_prod]
  apply Finset.sum_congr rfl;intro x _
  have sep:=congrArg (fun P : Measure ((Iic (0:ℝ)→X)×(Ici (0:ℝ)→X)) => P
    (A ×ˢ D)) (time_zero_separates K law diag (x:X))
  simp only [_root_.smul_apply,smul_eq_mul,Measure.map_apply twoRays_meas (ma.prod
    md),Measure.prod_prod,
    Measure.map_apply (ray_meas _) ma,Measure.map_apply (ray_meas _) md,pi0] at sep
  have ex : A=leftOutcome b k u v z L univ F := by
    dsimp [A,leftOutcome];rw [leftRead_ignore_center _ _ _ _ _ J univ]
  have lx' := past x F mf;rw [←ex] at lx'
  rw [lx',future x E me] at sep
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (C.positive x)).ne' ENNReal.ofReal_ne_top).mp
  calc
    _ = _ := sep
    _ = _ := by ac_rfl
end A62U12.Ideal
