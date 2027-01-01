/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkCovarianceAuxMain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkIntegrableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkMeasurableAuxMain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurableAux

/-!
# World-level helpers for the period mean of the concatenated road

Source: Part V, Section 9.5. On the master world `x`:

* the gauge `psi m x = ψ_m` at the wall occurrence of the primary node of the selected end `t_m`
  (`psiAt` at `t_m`), so that the raw excess of the block walk is `β V_m + ψ_{m+1} - ψ_m`
  (`ae_excess_eq`, from
  `blockWalk_excess`);
* the block price and the gauge commute with translation through whole blocks
(`blockPrice_translate`,
  `psi_translate`), on the almost sure event `MGood` of the translated completions;
* `psi m` is measurable (`measurable_psi`) and integrable (`integrable_psi`), dominated by the
integrable majorant of
  the marked gauges of the finitely many marked periods met by the two possible selected ends.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.PeriodMeanBlocksAux

open BlockWalkCovarianceAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The gauge at the wall occurrence of the primary node `c_t` (`0` if the node is missing). -/
noncomputable def psiAt (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel) (t : ℤ) : ℝ
  :=
  (primaryNode π L φ t x).elim (0 : ℝ) fun v =>
    gaugeAt π (wall g n φ t) (completionWorld π L .primary x) (v.2 : ℝ)

/-- The gauge `ψ_m` at the primary node of the selected end `t_m`. -/
noncomputable def psi (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U BlockLabel) : ℝ :=
  psiAt π L φ x (selectedEnd π L φ m x)

/-- The raw excess of the block walk is `β V_m + ψ_{m+1} - ψ_m` (`blockWalk_excess`, in terms of
`psi`).
-/
theorem ae_excess_eq (π : RoadPair P g n) (L : ℕ) (φ : ℝ)
    (hexc : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (w : AnyWalk) (g₀ w₀ g₁ w₁ : ℤ),
      blockWalk π L φ m x = some w →
      primaryNode π L φ (selectedEnd π L φ m x) x = some (g₀, w₀) →
      primaryNode π L φ (selectedEnd π L φ (m + 1) x) x = some (g₁, w₁) →
      AnyWalk.excess f.h n x.1 w =
        π.value * blockPrice π L φ m x +
          gaugeAt π (wall g n φ (selectedEnd π L φ (m + 1) x)) (completionWorld π L .primary x) (w₁
            : ℝ) -
          gaugeAt π (wall g n φ (selectedEnd π L φ m x)) (completionWorld π L .primary x) (w₀ : ℝ))
            :
    ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (w : AnyWalk), blockWalk π L φ m x = some w →
      AnyWalk.excess f.h n x.1 w =
        π.value * blockPrice π L φ m x + psi π L φ (m + 1) x - psi π L φ m x := by
  filter_upwards [hexc] with x hx m w hw
  obtain ⟨⟨g₀, w₀, h₀⟩, ⟨g₁, w₁, h₁⟩⟩ := BlockWalkIntegrableAux.blockWalk_nodes π L φ m x hw
  rw [hx m w g₀ w₀ g₁ w₁ hw h₀ h₁]
  simp only [psi, psiAt, h₀, h₁, Option.elim_some]

/-! ### Translation through whole blocks -/

section Translate

variable {π : RoadPair P g n} {L : ℕ} {φ : ℝ} {z : ℤ × ℤ} {k : ℤ} {x : World π.U BlockLabel}

/-- The block price commutes with translation through `k` whole blocks. -/
theorem blockPrice_translate
    (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA g))
    (hx : MGood π L φ z (k * blockLength L) x) (m : ℤ) :
    blockPrice π L φ (m + k) x =
      blockPrice π L φ m (translateBlockWorld π z (k * blockLength L) k x) := by
  have hE := selectedEnd_translate hz hx m
  have hE1 : selectedEnd π L φ (m + k + 1) x =
      selectedEnd π L φ (m + 1) (translateBlockWorld π z (k * blockLength L) k x) + k * blockLength
        L := by
    have := selectedEnd_translate hz hx (m + 1)
    rwa [show m + 1 + k = m + k + 1 by ring] at this
  have hS := selectedPair_translate hz hx m
  have hsum : ∑ i ∈ Finset.Ico (selectedEnd π L φ (m + k) x) (selectedEnd π L φ (m + k + 1) x),
        crossingCost π L φ i x =
      ∑ i ∈ Finset.Ico (selectedEnd π L φ m (translateBlockWorld π z (k * blockLength L) k x))
        (selectedEnd π L φ (m + 1) (translateBlockWorld π z (k * blockLength L) k x)),
        crossingCost π L φ i (translateBlockWorld π z (k * blockLength L) k x) := by
    rw [hE, hE1]
    exact sum_Ico_reindex (fun i => crossingCost π L φ i x)
      (fun i => crossingCost π L φ i (translateBlockWorld π z (k * blockLength L) k x)) _ _ _
      (fun j => crossingCost_translate hz hx j)
  unfold blockPrice
  rw [hsum, hS, offerCost_translate hz hx]

/-- The gauge at the selected end commutes with translation through `k` whole blocks. -/
theorem psi_translate
    (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA g))
    (hx : MGood π L φ z (k * blockLength L) x) (m : ℤ) :
    psi π L φ (m + k) x = psi π L φ m (translateBlockWorld π z (k * blockLength L) k x) := by
  unfold psi
  rw [selectedEnd_translate hz hx m]
  generalize selectedEnd π L φ m (translateBlockWorld π z (k * blockLength L) k x) = j
  obtain ⟨kG, hg⟩ := hx .primary
  have hcw : completionWorld π L .primary (translateBlockWorld π z (k * blockLength L) k x) =
      Tg π z (k * blockLength L) (completionWorld π L .primary x) :=
    completionWorld_translate π L hz .primary x
  have hnode : primaryNode π L φ (j + k * blockLength L) x =
      (primaryNode π L φ j (translateBlockWorld π z (k * blockLength L) k x)).map
        (fun v => (v.1 + kG, v.2)) := by
    unfold primaryNode
    rw [hcw]
    exact gNode_translate hz hg j
  unfold psiAt
  rw [hnode]
  rcases hv : primaryNode π L φ j (translateBlockWorld π z (k * blockLength L) k x) with _ | v
  · simp
  · simp only [Option.map_some, Option.elim_some]
    rw [hcw]
    exact hg.gaugeAt_wall j _

end Translate

/-! ### Measurability and integrability of the gauge at the selected end -/

/-- The gauge at the primary node of a fixed level is measurable. -/
theorem measurable_psiAt (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (t : ℤ) :
    Measurable (fun x : World π.U BlockLabel => psiAt π L φ x t) := by
  let _ : MeasurableSpace (Option (ℤ × ℤ)) := ⊤
  have : MeasurableSingletonClass (Option (ℤ × ℤ)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  unfold psiAt
  refine copyMeasurable_select (k := primaryNode π L φ t)
    (BlockWalkMeasurableAux.measurable_primaryNode hPF π L φ t)
    (F := fun o x => o.elim (0 : ℝ) fun v =>
      gaugeAt π (wall g n φ t) (completionWorld π L .primary x) (v.2 : ℝ)) ?_
  intro o
  cases o with
  | none => exact measurable_const
  | some v =>
    exact (LinkMeasurableAux.gauge π (wall g n φ t) (u := fun _ => (v.2 : ℝ)) measurable_const).comp
      (OfferIndependenceAux.measurable_completionWorld hPF π L .primary)

/-- The gauge at the selected end is measurable. -/
theorem measurable_psi (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) :
    Measurable (psi π L φ m) :=
  copyMeasurable_select (k := selectedEnd π L φ m)
    (BlockWalkMeasurableAux.measurable_selectedEnd hPF π L φ m)
    (F := fun t x => psiAt π L φ x t) (fun t => measurable_psiAt hPF π L φ t)

/-- The gauge at the selected end of the block `m` is integrable. -/
theorem integrable_psi (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ)
    (hψ : ∀ (c : RoadCopy (Bool × ℤ)) (i : ℤ),
      Integrable (fun y : World π.U (Bool × ℤ) => markedGauge π c y i) (worldLaw P π.U (Bool × ℤ)))
    (hQ : ∀ (c : RoadCopy (Bool × ℤ)) (i : ℤ),
      Integrable (fun y : World π.U (Bool × ℤ) => copyForward π c y i 1) (worldLaw P π.U (Bool ×
        ℤ)))
    (hmp : MeasurePreserving (completionWorld π L .primary) (worldLaw P π.U BlockLabel)
      (worldLaw P π.U (Bool × ℤ)))
    (htr : ∀ c : RoadCopy (Bool × ℤ),
      ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)), BlockWalkIntegrableAux.CopyTracks π c y) :
    Integrable (psi π L φ m) (worldLaw P π.U BlockLabel) := by
  classical
  have := BlockWalkIntegrableAux.isProbabilityMeasure_worldLaw' π BlockLabel
  have := BlockWalkIntegrableAux.isProbabilityMeasure_worldLaw' π (Bool × ℤ)
  have hs : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  set r6 : ℝ := 6 * ((g.s : ℝ) / 1000) with hr6
  let T0 : ℤ → ℝ := fun T => copyParameterAt g n (wall g n φ T) ((T : ℝ) • directionA g)
  let IT : ℤ → Finset ℤ := fun T => Finset.Icc ⌊T0 T - r6⌋ ⌊T0 T + r6⌋
  let TS : Finset ℤ := {m * blockLength L, m * blockLength L + blockShift L}
  let Mg : World π.U (Bool × ℤ) → ℝ := fun z =>
    ∑ T ∈ TS, BlockWalkIntegrableAux.gaugeMaj π (wall g n φ T) (IT T) z
  have hMg : Integrable Mg (worldLaw P π.U (Bool × ℤ)) :=
    integrable_finsetSum _ fun T _ => BlockWalkIntegrableAux.integrable_gaugeMaj π _ _ (hψ _) (hQ _)
  have hM : Integrable (fun x => Mg (completionWorld π L .primary x)) (worldLaw P π.U BlockLabel) :=
    hmp.integrable_comp_of_integrable hMg
  have htrack : ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      ∀ T : ℤ, BlockWalkIntegrableAux.CopyTracks π (wall g n φ T) (completionWorld π L .primary x)
        := by
    have h2 : ∀ᵐ z ∂(worldLaw P π.U (Bool × ℤ)),
        ∀ T : ℤ, BlockWalkIntegrableAux.CopyTracks π (wall g n φ T) z :=
      ae_all_iff.mpr fun T => htr _
    exact hmp.quasiMeasurePreserving.ae h2
  refine hM.mono' (measurable_psi hPF π L φ m).aestronglyMeasurable ?_
  filter_upwards [htrack] with x ht
  have hMnn : 0 ≤ Mg (completionWorld π L .primary x) :=
    Finset.sum_nonneg fun T _ => BlockWalkIntegrableAux.gaugeMaj_nonneg π _ _ _
  rw [Real.norm_eq_abs]
  unfold psi psiAt
  have hmem : selectedEnd π L φ m x ∈ TS := by
    rcases selectedEnd_mem π L φ m x with h | h <;> simp [TS, h]
  rcases hv : primaryNode π L φ (selectedEnd π L φ m x) x with _ | ⟨gT, wT⟩
  · simpa using hMnn
  · simp only [Option.elim_some]
    obtain ⟨-, c1⟩ := BlockWalkIntegrableAux.node_clocks π L φ _ x hv
    have h1 := abs_le.mp c1
    have hI : ⌊(copyWalk π (wall g n φ (selectedEnd π L φ m x)) (completionWorld π L .primary
      x)).val.2
        (wT : ℝ)⌋ ∈ IT (selectedEnd π L φ m x) := by
      refine Finset.mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
      · linarith only [h1.1, hr6]
      · linarith only [h1.2, hr6]
    refine (BlockWalkIntegrableAux.abs_gaugeAt_le_maj π _ _ (ht _) hI).trans ?_
    exact Finset.single_le_sum (f := fun T => BlockWalkIntegrableAux.gaugeMaj π (wall g n φ T) (IT
      T)
      (completionWorld π L .primary x)) (fun T _ => BlockWalkIntegrableAux.gaugeMaj_nonneg π _ _ _)
        hmem

end AhlbergHoffman.Strict.Improvement.PeriodMeanBlocksAux
