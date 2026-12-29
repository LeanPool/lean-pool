/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Pointwise
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Exceptional
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Cutoffs
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Measurable
import LeanPool.FPPFluctuations.Lattice.PowDirect.Constant
import LeanPool.FPPFluctuations.Lattice.Exploration.Offers
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.Crude.Minima
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Transfer of near-optimal strict routes for both power movement regimes
(power.tex, lines 369–387; intrinsic.tex, lines 275–288). -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance

open scoped Classical in
/-- The statement assumed as `h_isC1HolderOnCircle_of_atom_lt_half` in
`pow_transfer_of_regularContact_of_predictableCopy_of_inputs`. -/
private abbrev IsC1HolderOnCircleOfAtomLtHalfInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
          (_hε' : ε < 1 / 2), IsC1HolderOnCircle μ (1 / 2 - ε)

open scoped Classical in
/-- The statement assumed as `h_pow_exists_forwardAt_goodEvent` in
`pow_transfer_of_regularContact_of_predictableCopy_of_inputs`. -/
private abbrev PowExistsForwardAtGoodEventInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : F {minWeight F} < 1 / 2)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (K : ℕ) (A : ℝ) (_hA : 0 < A) (a : ℝ) (_ha : 0 < a) (_ha₁ : a < 1),
          ∃ η : ℝ, 0 < η ∧ ∀ q : ℝ, 0 < q → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
            ∀ n : ℕ, n₀ ≤ n →
            ∃ G : Set (Config 1), MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) ∧
            ∀ (t p : ℝ), |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
            ∀ ψ : ℤ → ℝ, (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
            ∀ (ω : Config 1), ω ∈ G → ∀ (k y : ℤ), |(k : ℝ)| ≤ n →
            ∀ (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
              PowNearTerminal n ω (fun a => -p * a + ψ a) k y γ 3 →
              ∀ j : ℕ, j ≤ γ.length →
                PowRegularFrom μ n (γ.getVert j) K A a ((powFirstMove a n : ℝ) / 100) ω →
                PowForwardAt γ j (powFirstMove a n)

open scoped Classical in
/-- The statement assumed as `h_pow_rare_contact_of_contactBound` in
`pow_transfer_of_regularContact_of_predictableCopy_of_inputs`. -/
private abbrev PowRareContactOfContactBoundInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (κ a : ℝ) (_hκ : 0 < κ) (_ha : 0 < a)
          (_hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
            ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
              PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
              ∀ h : ℝ, 1 ≤ h →
                (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
                  ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a)))),
          ∃ (K : ℕ) (A : ℝ), 2 ≤ K ∧ 0 < A ∧
          ∀ C₀ : ℝ, 0 < C₀ → ∃ l₀ c C : ℝ, 2 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧
            ∀ n : ℕ, 2 ≤ n → ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
            PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f → ∀ l : ℝ, l₀ ≤ l →
            (∫⁻ lag : ℝ, ∑' x : Vertex 1, P {ω |
              (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (C₀ * l) x ∧
              ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω}) ≤
                ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10)))) ∧
            (∀ m : ℕ, 1 ≤ m → m ≤ C₀ * l →
              (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
                if C * l < powMoveCharge n m x ω ∧
                  (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (powMoveCharge n m x ω) x then
                  ENNReal.ofReal (powMoveCharge n m x ω) else 0 ∂P) ≤
                ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10)))))

open scoped Classical in
/-- The statement assumed as `hcontact` in
`pow_transfer_of_regularContact_of_predictableCopy_of_inputs`. -/
private abbrev PowTransferOfRegularContactOfPredictableCopyOfInputsHcontact
    (P : Measure (Config 1)) (μ : PtNorm 1) (κ a : ℝ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a)))

open scoped Classical in
/-- The statement assumed as `hcopy` in
`pow_transfer_of_regularContact_of_predictableCopy_of_inputs`. -/
private abbrev PowTransferOfRegularContactOfPredictableCopyOfInputsHcopy
    (P : Measure (Config 1)) : Prop :=
    ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P

open scoped Classical in
/-- The conclusion of `pow_transfer_of_regularContact_of_predictableCopy_of_inputs`. -/
private abbrev PowTransferOfRegularContactOfPredictableCopyOfInputsConclusion
    (P : Measure (Config 1)) (μ : PtNorm 1) (κ a : ℝ) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
      (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let m := powMovement a movementParameter n
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
      (movementParameter = none → ∀ k ∈ I₁ ∪ I₂, |(k : ℝ)| ≤ n) →
      |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      ∃ (K₀ : ℕ) (A : ℝ) (G : Set (Config 1)), 2 ≤ K₀ ∧ 0 < A ∧ MeasurableSet G ∧
        (movementParameter.isSome = true → G = Set.univ) ∧
      ∃ L : ℝ × Config 1 → ℝ≥0∞,
        L = (fun z => powLossCharge μ n m K₀ A a I₁ I₂ g₁ g₂ f G z.1 z.2) ∧ Measurable L ∧
        (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal ε ∧
        (∀ᵐ lag : ℝ ∂volume,
          ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
            (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
            Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
            (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
            (∀ᵐ ω ∂P, ∀ ξ : Config 1,
              ∀ (move : Bool) (i y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)),
                i ∈ (if move then I₁ else I₂) → IsStripWalk 0 n γ →
                (∀ x : Vertex 1, γ.support.count x ≤ 2) →
                (∀ x ∈ γ.support, if move then PowStrictFirst n I₁ I₂ g₁ g₂ lag ω x
                  else PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x) →
                (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
                  (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + 3 →
                (∑ j ∈ Finset.range γ.length, powEdgeExcess move m ω (powFill (copy ω) ω ξ)
                  (γ.getVert j) (γ.getVert (j + 1))) ≤ L (lag, ω)))

open scoped Classical in
private theorem pow_transfer_of_regularContact_of_predictableCopy_of_inputs_core_part1
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ (b : ℝ), (0 : ℝ) < b ∧ Integrable (fun (x : ℝ≥0) ↦ Real.exp (b * (↑x : ℝ))) F)
    (_hatom : (F : Set ℝ≥0 → ℝ≥0∞) {minWeight F} < (1 / 2 : ℝ≥0∞)) (P : Measure (Config (1 : ℕ)))
    [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm (1 : ℕ)) (κ a : ℝ)
    (hcopy : PowTransferOfRegularContactOfPredictableCopyOfInputsHcopy P) (K : ℕ) (A : ℝ)
    (hgeo : ∀ᵐ (ω : Config (1 : ℕ)) ∂P, ∀ (a b : ℤ), a + (2 : ℤ) ≤ b → ∀ (u v : Vertex (1 : ℕ)),
        InStrip a b u → InStrip a b v → ∃ (p : (latticeGraph (1 : ℕ)).Walk u v), IsStripWalk a b p
        ∧ p.IsPath ∧ (↑(walkCost ω p) : ℝ≥0∞) = stripTime a b ω u v) (_mmin n m : ℕ)
    (hn : (2 : ℕ) ≤ n) (hm : (8 : ℕ) ≤ m) (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ)
    (hord : PowOrderedOffers μ κ I J g₁ g₂ f) (G : Set (Config (1 : ℕ)))
    (hfwd : ∀ ω ∈ G, ∀ k ∈ I ∪ J, ∀ (y : ℤ) (q : (latticeGraph (1 : ℕ)).Walk (vtx (0 : ℤ) k) (vtx
        (↑n : ℤ) y)), PowNearTerminal n ω f k y q (3 : ℝ) → ∀ j ≤ q.length, PowRegularFrom μ n
        (q.getVert j) K A a ((↑m : ℝ) / (100 : ℝ)) ω → PowForwardAt q j (↑m : ℝ)) :
    ∀ᵐ (lag : ℝ), ∃ (copy : Config (1 : ℕ) → Edge (1 : ℕ) → Option (Edge (1 : ℕ))), (∀ᵐ (ω :
        Config (1 : ℕ)) ∂P, PowCopyTrace n m I J g₁ g₂ lag ω (copy ω)) ∧ (Measurable fun (z :
        Config (1 : ℕ) × Config (1 : ℕ)) ↦ powFill (copy z.1) z.1 z.2) ∧ Measure.map (fun (z :
        Config (1 : ℕ) × Config (1 : ℕ)) ↦ powFill (copy z.1) z.1 z.2) (P.prod P) = P ∧ ∀ᵐ (ω :
        Config (1 : ℕ)) ∂P, ∀ (ξ : Config (1 : ℕ)) (move : Bool) (i y : ℤ) (γ : (latticeGraph (1 :
        ℕ)).Walk (vtx (0 : ℤ) i) (vtx (↑n : ℤ) y)), (i ∈ if move = true then I else J) →
        IsStripWalk (0 : ℤ) (↑n : ℤ) γ → (∀ (x : Vertex (1 : ℕ)), List.count x γ.support ≤ (2 :
        ℕ)) → (∀ x ∈ γ.support, if move = true then PowStrictFirst n I J g₁ g₂ lag ω x else
        PowStrictSecond n I J g₁ g₂ lag ω x) → (↑((if move = true then g₁ i else g₂ i + lag) +
        (↑(walkCost ω γ) : ℝ) + f y) : EReal) ≤ (powCompetition n I J g₁ g₂ f).U ω lag + (3 :
        EReal) → ∑ j ∈ Finset.range γ.length, powEdgeExcess move m ω (powFill (copy ω) ω ξ)
        (γ.getVert j) (γ.getVert (j + (1 : ℕ))) ≤ powLossCharge μ n m K A a I J g₁ g₂ f G lag ω :=
          by
  have hIJ : I.Nonempty ∧ J.Nonempty := by
    rcases hord.2 with ⟨i, j, _, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, _, _, _⟩
    · exact ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _⟩
    · exact ⟨⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩, ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩⟩
  have hN : (0 : ℤ) + 2 ≤ n := by exact_mod_cast hn
  have hs (S : Finset ℤ) : ∀ x ∈ S.image (vtx 0), InStrip 0 n x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact crude_inStrip_vtx_left (by omega) i
  have hnt := ae_ae_offerNoTies P hN (I.image (vtx 0)) (J.image (vtx 0))
    (hIJ.1.image _) (hIJ.2.image _) (hs I) (hs J) (fun s => g₁ (s.2 0)) (fun s => g₂ (s.2 0))
  filter_upwards [hcopy n hn m (by omega) I J hIJ.1 hIJ.2 g₁ g₂, hnt] with lag hl hntl
  obtain ⟨copy, htrace, hmeas, hlaw⟩ := hl
  refine ⟨copy, htrace, hmeas, hlaw, ?_⟩
  filter_upwards [htrace, hntl, hgeo] with ω htr hntω hg
  intro ξ move i y γ hi hγ hcount hstrict hcost
  refine powTransfer_routeExpense_le_lossCharge hn hm G hord hIJ.1 hIJ.2 htr hntω ?_
    (hfwd ω) ξ move γ hi hγ hcount hstrict hcost
  intro u v hu hv
  obtain ⟨p, hp, _, hpc⟩ := hg 0 n hN u v hu hv
  exact ⟨p, hp, hpc⟩

open scoped Classical in
/-- The proof of `pow_transfer_of_regularContact_of_predictableCopy_of_inputs`, stated with names
for its long hypotheses and its conclusion. -/
private theorem pow_transfer_of_regularContact_of_predictableCopy_of_inputs_core
    (h_isC1HolderOnCircle_of_atom_lt_half : IsC1HolderOnCircleOfAtomLtHalfInput)
    (h_pow_exists_forwardAt_goodEvent : PowExistsForwardAtGoodEventInput)
    (h_pow_rare_contact_of_contactBound : PowRareContactOfContactBoundInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ a : ℝ) (hκ : 0 < κ)
    (ha : (0 < a ∧ a < 1) ∨ a = 200)
    (hcontact : PowTransferOfRegularContactOfPredictableCopyOfInputsHcontact P μ κ a)
    (hcopy : PowTransferOfRegularContactOfPredictableCopyOfInputsHcopy P) :
    PowTransferOfRegularContactOfPredictableCopyOfInputsConclusion P μ κ a := by
  unfold PowTransferOfRegularContactOfPredictableCopyOfInputsConclusion
  classical
  have ha₀ : 0 < a := ha.elim And.left (fun h => h ▸ (by norm_num))
  obtain ⟨K, A, hK, hA, hrare⟩ :=
    h_pow_rare_contact_of_contactBound F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P
      hP μ hμ κ a hκ ha₀ hcontact
  obtain ⟨l₁, c₁, D₁, hl₁, hc₁, hD₁, hr₁⟩ := hrare 100 (by norm_num)
  let E := max 1 D₁
  have hE₁ : 1 ≤ E := le_max_left _ _
  have hE : 0 < E := zero_lt_one.trans_le hE₁
  obtain ⟨l₂, c₂, D₂, _, hc₂, hD₂, hr₂⟩ := hrare E hE
  obtain ⟨B, hB, hExc⟩ :=
    powTransfer_exists_exceptional_bound F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom)
      P hP μ hμ κ E hκ hE
  have hgeo := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F
    (assumptionW_of_atom_lt_half F hexp hatom).2 P hP
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
      h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by
        norm_num)
  obtain ⟨ηfixed, hηfixed, mmin, _, hfixed⟩ := pow_forwardAt_of_regularFrom μ
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ) hC1 K A hA
  have integrate (ε : ℝ) (hε : 0 < ε) :
      ∃ R : ℝ, 2 ≤ R ∧ ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → R ≤ (m : ℝ) / 100 →
      ∀ (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ), PowOrderedOffers μ κ I J g₁ g₂ f →
      ∀ (G : Set (Config 1)), MeasurableSet G → ∀ V : ℝ, 0 ≤ V →
      powTransferRestrictedMass P (powCompetition n I J g₁ g₂ f) (E * ((m : ℝ) / 100))
        (fun _ => Gᶜ) ≤ ENNReal.ofReal V →
      2 * (E * ((m : ℝ) / 100)) * V ≤ ε / 2 →
      (∫⁻ lag : ℝ, ∫⁻ ω, powLossCharge μ n m K A a I J g₁ g₂ f G lag ω ∂P) ≤
        ENNReal.ofReal ε := by
    obtain ⟨L, hL⟩ := eventually_atTop.mp
      (powTransfer_eventually_rare_charge a c₁ c₂ D₁ D₂ E (ε / 2) hc₁ hc₂ hD₁ hD₂ hE (by
        positivity))
    refine ⟨max l₁ (max l₂ L), hl₁.trans (le_max_left _ _), ?_⟩
    intro n hn m hm hml I J g₁ g₂ f hord G hG V hV hMass hVsmall
    let l := (m : ℝ) / 100
    have hl₁' : l₁ ≤ l := (le_max_left _ _).trans hml
    have hl₂' : l₂ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hml
    have hL' : L ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hml
    let u := D₁ * Real.exp (-(c₁ * l / (Real.log l) ^ (4 * a / 10)))
    let v := D₂ * Real.exp (-(c₂ * l / (Real.log l) ^ (4 * a / 10)))
    have hInt := powTransfer_lintegral_lossCharge_le P μ n m K A a I J g₁ g₂ f G hG
      (D₁ * l) (E * l) u v (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      ((hr₁ n hn I J g₁ g₂ f hord l hl₁').2 m hm (by dsimp only [l]; linarith))
      (hr₂ n hn I J g₁ g₂ f hord l hl₂').1
    have hcoef : 2 * ENNReal.ofReal (D₁ * l) ≤ 2 * ENNReal.ofReal (E * l) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by
        positivity))) _
    refine hInt.trans ((add_le_add le_rfl (mul_le_mul' hcoef (add_le_add le_rfl hMass))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ v) hV, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ)
        ≤ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (E * l)),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ 4 * u) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsmall : 4 * u + 2 * (E * l) * v ≤ ε / 2 := hL l hL'
    change 2 * (E * l) * V ≤ ε / 2 at hVsmall
    rw [mul_add]
    linarith only [hsmall, hVsmall]
  have assemble (n m : ℕ) (hn : 2 ≤ n) (hm : 8 ≤ m)
      (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) (hord : PowOrderedOffers μ κ I J g₁ g₂ f)
      (G : Set (Config 1))
      (hfwd : ∀ ω ∈ G, ∀ k ∈ I ∪ J, ∀ y : ℤ,
        ∀ q : (latticeGraph 1).Walk (vtx 0 k) (vtx n y),
          PowNearTerminal n ω f k y q 3 → ∀ j ≤ q.length,
            PowRegularFrom μ n (q.getVert j) K A a ((m : ℝ) / 100) ω → PowForwardAt q j m) :
      ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I J g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
          (∀ᵐ ω ∂P, ∀ ξ : Config 1,
            ∀ (move : Bool) (i y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)),
              i ∈ (if move then I else J) → IsStripWalk 0 n γ →
              (∀ x : Vertex 1, γ.support.count x ≤ 2) →
              (∀ x ∈ γ.support, if move then PowStrictFirst n I J g₁ g₂ lag ω x
                else PowStrictSecond n I J g₁ g₂ lag ω x) →
              (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
                (powCompetition n I J g₁ g₂ f).U ω lag + 3 →
              (∑ j ∈ Finset.range γ.length, powEdgeExcess move m ω (powFill (copy ω) ω ξ)
                (γ.getVert j) (γ.getVert (j + 1))) ≤ powLossCharge μ n m K A a I J g₁ g₂ f G lag ω)
                  := by
    exact pow_transfer_of_regularContact_of_predictableCopy_of_inputs_core_part1 F hexp hatom P hP
      μ κ a hcopy K A hgeo mmin n m hn hm I J g₁ g₂ f hord G hfwd
  rcases ha with ⟨ha', ha₁⟩ | ha'
  · obtain ⟨η, hη, hdir⟩ := h_pow_exists_forwardAt_goodEvent F hexp hatom P hP μ hμ K A hA a ha' ha₁
    refine ⟨η, hη, ?_⟩
    intro ε hε
    obtain ⟨R, hRpos, hInt⟩ := integrate ε hε
    obtain ⟨N, hN, hGn⟩ := hdir 20 (by norm_num)
    obtain ⟨N₁, hfirst⟩ := eventually_atTop.mp (powTransfer_eventually_firstMove ha' ha₁ R)
    have hlim : Tendsto (fun n : ℕ => (2 * E * B) * (n : ℝ) ^ (-3 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop (by norm_num : (0 :
        ℝ) < 3)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * E * B)
    obtain ⟨N₂, hdec⟩ := eventually_atTop.mp (hlim.eventually (eventually_le_nhds (by positivity :
      0 < ε / 2)))
    refine ⟨1, le_rfl, ?_⟩
    intro movementParameter hconstant
    cases movementParameter with
    | some m => exact ((by linarith only [ha₁, hconstant.1]) : False).elim
    | none =>
      refine ⟨max N (max N₁ N₂), hN.trans (le_max_left _ _), ?_⟩
      intro n hn
      have hNn := (le_max_left N (max N₁ N₂)).trans hn
      have hn₂ := hN.trans hNn
      obtain ⟨hm, hR, hupper⟩ := hfirst n ((le_max_left N₁ N₂).trans ((le_max_right _ _).trans hn))
      obtain ⟨G, hG, hGtail, hGdir⟩ := hGn n hNn
      intro m I J g₁ g₂ t p ψ hstarts ht hp hψ f hord
      let l := (m : ℝ) / 100
      let V := B * (n : ℝ) ^ (-4 : ℝ)
      have hm' : 8 ≤ m := hm
      have hm₀ : 1 ≤ m := by omega
      have hR₂ : 2 ≤ l := hRpos.trans hR
      have hW : 1 ≤ E * l := by nlinarith only [mul_le_mul_of_nonneg_right hE₁ (show 0 ≤
        l by linarith), hR₂]
      have hMass := hExc n hn₂ I J g₁ g₂ f hord
        (fun i hi => hstarts rfl i (Finset.mem_union_left _ hi)) (E * l) hW
        (mul_le_mul_of_nonneg_left hupper hE.le) Gᶜ hG.compl hGtail
      have hx : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hsmall : 2 * (E * l) * V ≤ ε / 2 := by
        calc
          _ ≤ 2 * (E * n) * V := by
            gcongr
            exact hupper
          _ = (2 * E * B) * (n : ℝ) ^ (-3 : ℝ) := by
            dsimp [V]
            rw [show (2 * (E * n) * (B * (n : ℝ) ^ (-4 : ℝ))) =
                (2 * E * B) * ((n : ℝ) * (n : ℝ) ^ (-4 : ℝ)) by ring]
            conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hx, show (1 : ℝ) + -4 = -3 by norm_num]
          _ ≤ _ := hdec n ((le_max_right N₁ N₂).trans ((le_max_right _ _).trans hn))
      refine ⟨K, A, G, hK, hA, hG, by simp, _, rfl,
        powTransfer_measurable_lossCharge μ n m K A a I J g₁ g₂ f G hG,
        hInt n hn₂ m hm₀ hR I J g₁ g₂ f hord G hG V (by positivity) hMass hsmall, ?_⟩
      exact assemble n m hn₂ hm' I J g₁ g₂ f hord G
        (fun ω hω k hk y q hq j hj hjreg =>
          hGdir t p ht hp ψ hψ ω hω k y (hstarts rfl k hk) q hq j hj hjreg)
  · refine ⟨ηfixed, hηfixed, ?_⟩
    intro ε hε
    obtain ⟨R, _, hInt⟩ := integrate ε hε
    let M := max 8 (max mmin ⌈100 * R⌉₊)
    refine ⟨M, (by norm_num : 1 ≤ 8).trans (le_max_left _ _), ?_⟩
    intro movementParameter hconstant
    cases movementParameter with
    | none => exact ((by linarith only [ha', hconstant.2]) : False).elim
    | some m =>
      have hMm : M ≤ m := hconstant.2
      have hm : 8 ≤ m := (le_max_left _ _).trans hMm
      have hmmin : mmin ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hMm)
      have hRm : R ≤ (m : ℝ) / 100 := by
        have hh : ⌈100 * R⌉₊ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hMm)
        have hcast : (⌈100 * R⌉₊ : ℝ) ≤ m := by exact_mod_cast hh
        linarith only [(Nat.le_ceil (100 * R)).trans hcast]
      obtain ⟨N, hN, hf⟩ := hfixed m hmmin
      refine ⟨N, hN, ?_⟩
      intro n hn _m I J g₁ g₂ t p ψ _ ht hp hψ f hord
      have hn₂ := hN.trans hn
      have hMass (C : StripCompetition) (h : ℝ) :
          powTransferRestrictedMass P C h (fun _ => (univ : Set (Config 1))ᶜ) ≤ ENNReal.ofReal 0 :=
            by
        simp only [powTransferRestrictedMass, compl_univ, mem_empty_iff_false, and_false,
          ofPred_false,
          measure_empty, tsum_zero, lintegral_zero, ENNReal.ofReal_zero, le_rfl]
      refine ⟨K, A, univ, hK, hA, MeasurableSet.univ, fun _ => rfl, _, rfl,
        powTransfer_measurable_lossCharge μ n m K A a I J g₁ g₂ f univ MeasurableSet.univ,
        hInt n hn₂ m (by omega) hRm I J g₁ g₂ f hord univ MeasurableSet.univ 0 le_rfl
          (hMass _ _) (by simp only [mul_zero]; positivity), ?_⟩
      exact assemble n m hn₂ hm I J g₁ g₂ f hord univ
        (fun ω _ k _ y q hq j hj hjreg => hf n hn t p ht hp ψ hψ ω k y q hq j hj (ha' ▸ hjreg))

open scoped Classical in
theorem pow_transfer_of_regularContact_of_predictableCopy_of_inputs
    (h_isC1HolderOnCircle_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
          (_hε' : ε < 1 / 2), IsC1HolderOnCircle μ (1 / 2 - ε))
    (h_pow_exists_forwardAt_goodEvent : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : F {minWeight F} < 1 / 2)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (K : ℕ) (A : ℝ) (_hA : 0 < A) (a : ℝ) (_ha : 0 < a) (_ha₁ : a < 1),
          ∃ η : ℝ, 0 < η ∧ ∀ q : ℝ, 0 < q → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
            ∀ n : ℕ, n₀ ≤ n →
            ∃ G : Set (Config 1), MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) ∧
            ∀ (t p : ℝ), |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
            ∀ ψ : ℤ → ℝ, (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
            ∀ (ω : Config 1), ω ∈ G → ∀ (k y : ℤ), |(k : ℝ)| ≤ n →
            ∀ (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
              PowNearTerminal n ω (fun a => -p * a + ψ a) k y γ 3 →
              ∀ j : ℕ, j ≤ γ.length →
                PowRegularFrom μ n (γ.getVert j) K A a ((powFirstMove a n : ℝ) / 100) ω →
                PowForwardAt γ j (powFirstMove a n))
    (h_pow_rare_contact_of_contactBound : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (κ a : ℝ) (_hκ : 0 < κ) (_ha : 0 < a)
          (_hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
            ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
              PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
              ∀ h : ℝ, 1 ≤ h →
                (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
                  ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a)))),
          ∃ (K : ℕ) (A : ℝ), 2 ≤ K ∧ 0 < A ∧
          ∀ C₀ : ℝ, 0 < C₀ → ∃ l₀ c C : ℝ, 2 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧
            ∀ n : ℕ, 2 ≤ n → ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
            PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f → ∀ l : ℝ, l₀ ≤ l →
            (∫⁻ lag : ℝ, ∑' x : Vertex 1, P {ω |
              (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (C₀ * l) x ∧
              ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω}) ≤
                ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10)))) ∧
            (∀ m : ℕ, 1 ≤ m → m ≤ C₀ * l →
              (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
                if C * l < powMoveCharge n m x ω ∧
                  (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (powMoveCharge n m x ω) x then
                  ENNReal.ofReal (powMoveCharge n m x ω) else 0 ∂P) ≤
                ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10))))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ a : ℝ) (hκ : 0 < κ) (ha : (0 < a ∧ a < 1) ∨ a = 200)
    (hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))))
    (hcopy : ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
      (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let m := powMovement a movementParameter n
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
      (movementParameter = none → ∀ k ∈ I₁ ∪ I₂, |(k : ℝ)| ≤ n) →
      |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      ∃ (K₀ : ℕ) (A : ℝ) (G : Set (Config 1)), 2 ≤ K₀ ∧ 0 < A ∧ MeasurableSet G ∧
        (movementParameter.isSome = true → G = Set.univ) ∧
      ∃ L : ℝ × Config 1 → ℝ≥0∞,
        L = (fun z => powLossCharge μ n m K₀ A a I₁ I₂ g₁ g₂ f G z.1 z.2) ∧ Measurable L ∧
        (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal ε ∧
        (∀ᵐ lag : ℝ ∂volume,
          ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
            (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
            Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
            (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
            (∀ᵐ ω ∂P, ∀ ξ : Config 1,
              ∀ (move : Bool) (i y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)),
                i ∈ (if move then I₁ else I₂) → IsStripWalk 0 n γ →
                (∀ x : Vertex 1, γ.support.count x ≤ 2) →
                (∀ x ∈ γ.support, if move then PowStrictFirst n I₁ I₂ g₁ g₂ lag ω x
                  else PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x) →
                (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
                  (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + 3 →
                (∑ j ∈ Finset.range γ.length, powEdgeExcess move m ω (powFill (copy ω) ω ξ)
                  (γ.getVert j) (γ.getVert (j + 1))) ≤ L (lag, ω))) :=
  pow_transfer_of_regularContact_of_predictableCopy_of_inputs_core
    h_isC1HolderOnCircle_of_atom_lt_half h_pow_exists_forwardAt_goodEvent
    h_pow_rare_contact_of_contactBound F hexp hatom P hP μ hμ κ a hκ ha hcontact hcopy

end FPPLattice
