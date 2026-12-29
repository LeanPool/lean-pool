/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorOffsetBound
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyCondMeanAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowInBox
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CenteredCondL1
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStripAux

/-! # Integrable raw excess bounds for the window auxiliary sum -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.WindowAuxPrimeMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

theorem measurable_abs_real {α : Type*} [MeasurableSpace α] {q : α → ℝ}
    (h : Measurable q) : Measurable (fun x => |q x|) := by
  simpa only [Real.norm_eq_abs] using h.norm

/-- Supremal passage-time deficit over graph points in the rescaled box centered at `a`. -/
noncomputable def deficit (μ : PlaneNorm) (n : ℕ+) (a : Plane) (B : ℝ) (ω : Config) : ℝ≥0∞ :=
  ⨆ xy : {xy : MetricGraphPoint × MetricGraphPoint //
    (∀ i : Fin 2, |xy.1.val i - a i| ≤ B * (n : ℝ)) ∧
    (∀ i : Fin 2, |xy.2.val i - a i| ≤ B * (n : ℝ))},
    ENNReal.ofReal (μ.val (xy.val.2.val - xy.val.1.val) -
      (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ))

theorem measurable_deficit (a : Plane) (B : ℝ) : Measurable (deficit μ n a B) :=
by
  unfold deficit
  exact DeficitMeasurableAux.measurable_iSup_ofRealDeficit μ
    (fun xy : {xy : MetricGraphPoint × MetricGraphPoint //
      (∀ i : Fin 2, |xy.1.val i - a i| ≤ B * (n : ℝ)) ∧
      (∀ i : Fin 2, |xy.2.val i - a i| ≤ B * (n : ℝ))} => xy.val)

theorem measurable_forward (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (j : ℕ) :
    Measurable (fun x => copyForward π c x i j) :=
  copyMeasurable_forward f.h n measurable_fst (copyMeasurable_walk π c)
    (Roads.measurable_cutParameter (copyMeasurable_walk π c) _)
    (Roads.measurable_cutParameter (copyMeasurable_walk π c) _)

theorem nominal_bound (c : RoadCopy Λ) (i : ℤ) (t : ℝ)
    (ht : t ∈ Icc (i : ℝ) ((i : ℝ) + 100)) :
    ‖abCoord g (copyNominal g n c t - copyNominal g n c i)‖ ≤ 100 := by
  have he : copyNominal g n c t - copyNominal g n c i = (t - (i : ℝ)) • copyDirection g c := by
    simp only [copyNominal, sub_smul]; abel
  rw [he, WallStripAux.abCoord_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have hd : ‖abCoord g (copyDirection g c)‖ ≤ 1 := by
    unfold copyDirection
    cases c.isB <;> simp only [Bool.cond_false, Bool.cond_true,
      WallStripAux.abCoord_directionA, WallStripAux.abCoord_directionB]
    all_goals apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    all_goals intro k; fin_cases k <;> norm_num
  calc (t - (i : ℝ)) * ‖abCoord g (copyDirection g c)‖ ≤ (t - (i : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht.1)
    _ ≤ 100 := by linarith only [ht.2]

section Inputs
variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)

theorem deficit_world_bound (π : RoadPair P g n) (a : Plane) (B D : ℝ)
    (h : ∫⁻ ω, deficit μ n a B ω ∂P ≤ ENNReal.ofReal D) :
    ∫⁻ x : World π.U Λ, deficit μ n a B x.1 ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal D := by
  have hf := CopyPeriodDefectMeanAux.measurePreserving_world_fst (P := P) π.U Λ
  rw [← hf.lintegral_comp (measurable_deficit a B)] at h
  exact h

include hPF hp hMoment hAtom hμ

/-- Cancellation of anchor means, followed by the lower deficit bound, controls the absolute raw
excess.
-/
theorem raw_bound (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (j : ℕ) (hj : j ≤ 100)
    (a : Plane) (B M : ℝ) (hM : 0 ≤ M)
    (hK : ∫⁻ x : World π.U Λ, deficit μ n a B x.1 ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal M)
    (hbox : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ t : ℝ,
      (i : ℝ) ≤ (copyWalk π c x).val.2 t → (copyWalk π c x).val.2 t ≤ (i : ℝ) + 100 →
      ∀ k : Fin 2, |walkPoint (copyWalk π c x) t k - a k| ≤ B * (n : ℝ)) :
    ∫⁻ x, ENNReal.ofReal |copyForward π c x i j| ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (100 * π.value + 2 * M) := by
  let ν := worldLaw P π.U Λ
  let Q := fun x => copyForward π c x i j
  let K := fun x : World π.U Λ => (deficit μ n a B x.1).toReal
  obtain ⟨hKi, hKf, hKM⟩ := AnchorOffsetBoundAux.real_mean_bound
    ((measurable_deficit a B).comp measurable_fst) hM hK
  change Integrable K ν at hKi
  change (∫ x, K x ∂ν) ≤ M at hKM
  have hlo : ∀ᵐ x ∂ν, -K x ≤ Q x := by
    filter_upwards [hbox, hKf] with x hx hf
    have hc (t : ℝ) : (copyWalk π c x).val.2 (copyCut π c x t) = t :=
      Roads.clock_cutParameter (copyWalk π c x) t
    have hmono := Roads.monotone_cutParameter (copyWalk π c x)
    have hij : (i : ℝ) ≤ (i : ℝ) + j := by linarith only [Nat.cast_nonneg (α := ℝ) j]
    have hj' : (j : ℝ) ≤ 100 := by exact_mod_cast hj
    have h1 := hx (copyCut π c x i) (by rw [hc]) (by rw [hc]; linarith)
    have h2 := hx (copyCut π c x ((i : ℝ) + j)) (by rw [hc]; exact hij)
      (by rw [hc]; linarith only [hj'])
    have h := portionExcess_ge f n x.1 (copyWalk π c x) _ _ (hmono hij) a B h1 h2
    have hr := (ENNReal.ofReal_le_iff_le_toReal hf).mp h
    change -Q x ≤ K x at hr
    linarith only [hr]
  obtain ⟨G, hGi, hGm, hG⟩ := GridJourneyCondMeanAux.window_majorant hPF p hp hMoment hAtom hμ
    π c i (i + (j : ℤ)) (by omega)
  have hA := anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π c i
  have hB := anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π c (i + (j : ℤ))
  let V := fun x : World π.U Λ =>
    (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x ((i + (j : ℤ) : ℤ) : ℝ))).toReal
      -
    (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal
  have hVi : Integrable V ν := hB.1.sub hA.1
  have hVm : ∫ x, V x ∂ν = 0 := by
    dsimp only [V, ν]
    rw [integral_sub hB.1 hA.1, hB.2, hA.2, sub_self]
  have hcast : ((i + (j : ℤ) : ℤ) : ℝ) = (i : ℝ) + j := by push_cast; rfl
  have hq : ∀ᵐ x ∂ν, 0 ≤ Q x - V x ∧ Q x - V x ≤ G x := by
    filter_upwards [hG] with x hx
    have hmono := Roads.monotone_cutParameter (copyWalk π c x)
    have hh := hx (copyCut π c x i) (copyCut π c x ((i + (j : ℤ) : ℤ) : ℝ)) le_rfl
      (hmono (by rw [hcast]; linarith only [Nat.cast_nonneg (α := ℝ) j])) le_rfl
    simp only [occurrenceDefect, hcast] at hh
    dsimp only [Q, V, copyForward]
    rw [hcast]
    constructor <;> linarith only [hh.1, hh.2]
  have hQi : Integrable Q ν := by
    apply Integrable.mono' ((hGi.add hVi.abs).add (hKi.const_mul 2))
      (measurable_forward π c i j).aestronglyMeasurable
    filter_upwards [hq, hlo] with x hx hl
    change |Q x| ≤ G x + |V x| + 2 * K x
    have hv := le_abs_self (V x)
    have hk : 0 ≤ K x := ENNReal.toReal_nonneg
    have hv0 := abs_nonneg (V x)
    exact abs_le.mpr ⟨by linarith only [hl, hx.1, hx.2, hv0, hk], by linarith only [hx.2, hv, hk]⟩
  have hmean : ∫ x, Q x ∂ν ≤ 100 * π.value := by
    have hle := integral_mono_ae hQi (hGi.add hVi) (hq.mono fun x hx => by dsimp; linarith only
      [hx.2])
    change (∫ x, Q x ∂ν) ≤ ∫ x, G x + V x ∂ν at hle
    rw [integral_add hGi hVi, hVm, add_zero] at hle
    have hβ := GridJourneyCondMeanAux.one_le_value hPF p hp hMoment hAtom hμ π
    have hj' : (j : ℝ) ≤ 100 := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have he : ((i + (j : ℤ) - i : ℤ) : ℝ) = (j : ℝ) := by push_cast; ring
    rw [he] at hGm
    have hm := mul_le_mul_of_nonneg_right hj' hβ
    linarith only [hle, hGm, hm, hj0]
  have habs : ∫ x, |Q x| ∂ν ≤ 100 * π.value + 2 * M := by
    have hl : ∀ᵐ x ∂ν, |Q x| ≤ Q x + 2 * K x := by
      filter_upwards [hlo] with x hx
      have hKx : 0 ≤ K x := ENNReal.toReal_nonneg
      exact abs_le.mpr ⟨by linarith only [hx], by linarith only [hKx]⟩
    have hle := integral_mono_ae hQi.abs (hQi.add (hKi.const_mul 2)) hl
    change (∫ x, |Q x| ∂ν) ≤ ∫ x, Q x + 2 * K x ∂ν at hle
    rw [integral_add hQi (hKi.const_mul 2), integral_const_mul] at hle
    change (∫ x, K x ∂ν) ≤ M at hKM
    linarith only [hle, hmean, hKM]
  rw [← ofReal_integral_eq_lintegral_ofReal hQi.abs (Eventually.of_forall fun x => abs_nonneg (Q
    x))]
  exact ENNReal.ofReal_le_ofReal habs

end Inputs
end AhlbergHoffman.Strict.Improvement.WindowAuxPrimeMeanAux
