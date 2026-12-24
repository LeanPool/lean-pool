/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.OrdinaryKramers.NativeUpper
public import LeanPool.OrdinaryKramers.NativeLower

/-! # Single data-only selector and decoder for C110's ordinary finite-strength experiment
The input consists of known calibration parameters, recorded base scalar readings,
and at most one selected legal orientation word and its raw scalar reading.
The physical menu is not an argument to either selection or decoding. -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
namespace C110.SingleStrength.PrivatePreflight
open AbphLean.GRR01.QuaternionMirror (RQuat)
open AbphLean.GRR01.HolonomyReduction (QMat)
open GRR01.PhysicalGramRepair (FullIndex FullGram projector)
open NativeMenu

/-- Rule for choosing an optional orientation word from the public calibration and base readings. -/
abbrev Selector (k : ℕ) := (ρ h τ : ℝ) → 0 ≤ τ → (BaseQuery k → ℝ) → Option (OrientationWord k)
/-- Rule for returning one projector per label from measured base data and an optional
word reading. -/
abbrev Decoder (k : ℕ) := ℝ → ℝ → (BaseQuery k → ℝ) → Option (OrientationWord k × ℝ) →
  Fin (k+1) → FullGram (k+1)

/-- Predicted half trace of the ordered product of candidate gains on a selected word. -/
def predicted {k : ℕ} (U : NonanchorId k → RQuat) (w : OrientationWord k) : ℝ :=
  predictedTraceFromSlots w.slots U

/-- Candidate gains after resolving their common mirror choice with the optional extra reading. -/
def updatedGains {k : ℕ} (ρ h : ℝ) (y : BaseQuery k → ℝ) (z : Option (OrientationWord k × ℝ)) :
    NonanchorId k → RQuat :=
  let C := searchPositiveGains (dataNormalizedGains ρ h y)
  match z with
  | none => C
  | some (w, v) =>
    let trace := predictedTraceFromSlots w.slots
    orientReconstructionGains C (predictedTraceMean trace C) (predictedTraceDifference trace C)
      (oneRingTrace w.n ρ h v)

/-- Radius estimates from the pair observations in the raw base data. -/
def rawRadii {k : ℕ} (ρ h : ℝ) (y : BaseQuery k → ℝ) (pair : UpperPair (Fin (k + 1))) : ℝ :=
  decodedRadius ρ h (y (Sum.inl pair))

/-- A reconstructed overlap block built from its measured radius and oriented gain;
diagonal blocks are identities. -/
def fromRawBlock {k : ℕ} (ρ h : ℝ) (y : BaseQuery k → ℝ) (U : NonanchorId k → RQuat)
    (i j : Fin (k + 1)) : QMat :=
  reconstructionBlockFromRadii (rawRadii ρ h y) U i j

/-- A single total decoder, independent of the physical source and of the theorem's witness map. -/
def rawDecode {k : ℕ} : Decoder k := fun ρ h y z i =>
  let U := updatedGains ρ h y z
  projector (reconstructionGramFromRadii (rawRadii ρ h y) U) i

/-- Physical accuracy relative to one common isometric embedding on the original joint span.
There is no idealized Gram matrix, branch label, or recovery hypothesis in this predicate. -/
def OutputOK {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (Q : Fin (k + 1) → Matrix p (Fin 2) ℂ) (E : Fin (k + 1) → FullGram (k + 1)) (δ : ℝ) : Prop :=
  let A : Matrix p (FullIndex (k+1)) ℂ := fun a s => Q s.1 a s.2
  ∃ J : Matrix (FullIndex (k+1)) p ℂ,
    (∀ x ∈ A.toEuclideanLin.range, ‖J.toEuclideanLin x‖ = ‖x‖) ∧
    (∀ x ∈ A.toEuclideanLin.rangeᗮ, J.toEuclideanLin x = 0) ∧
    (∀ i, (E i).IsHermitian ∧ E i * E i = E i ∧ (E i).rank = 2) ∧
    Finset.univ.sup' Finset.univ_nonempty (fun i => ‖E i-J*(Q i*(Q i)ᴴ)*Jᴴ‖) ≤ δ

variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p] {S : NativeMenu k p}

theorem none_is_physical (R : S.BaseTranscript) :
    rawDecode S.rho S.h R.rawObservation none =
      decodedPhysicalProjector R.radii (searchPositiveGains R.normalizedCandidate) := rfl

theorem some_is_physical (R : S.BaseTranscript) (w : CandidateWord k) (hw : w.admissible)
    (O : R.radii.WordRead w.2 hw) :
    rawDecode S.rho S.h R.rawObservation (some (w.toOrientation hw, O.y)) =
      decodedPhysicalProjector R.radii (R.measuredCertifiedGain w O.estimate) := rfl

private theorem output_of_accuracy (R : S.BaseTranscript) (U : NonanchorId k → RQuat) (δ : ℝ)
    (acc : R.AccuracyOnObservedGains U δ) :
    OutputOK S.Q (decodedPhysicalProjector R.radii U) δ := by
  obtain ⟨_,_,_,C,h⟩ := acc
  exact ⟨C.J,C.J_original_span,C.J_orthogonal_zero,C.physical_rank_two,h⟩

/-- Exactly base-or-base-plus-one raw readings, and one physically accurate family for each
legal transcript. The optional measurement, when selected, reuses the observed pair calibration. -/
def ObservedGuarantee (select : Selector k) (decode : Decoder k) (R : S.BaseTranscript)
    (δ : ℝ) : Prop :=
  let pick := select S.rho S.h S.noiseBudget S.noiseBudget_nonneg
  let y := R.rawObservation
  let q := R.tailFlag pick
  Fintype.card (QueryWithOrientation k q) = baseCount k + q.val ∧
    Fintype.card (QueryWithOrientation k q) ≤
      (k+1).choose 2 + k.choose 2 + (k.choose 2).choose 2 + 1 ∧
    ‖pairController‖ = 1 ∧
    (∀ i : NonanchorId k, ‖R.radii.calibratedWord (triWord i) (triWord_legal i)‖ ≤ 1) ∧
    (∀ e : UpperPair (NonanchorId k),
       ‖R.radii.calibratedWord (dotWord e.1.1 e.1.2) (dotWord_legal e.1.1 e.1.2)‖ ≤ 1) ∧
    ((pick y = none ∧ q=0 ∧ OutputOK S.Q (decode S.rho S.h y none) δ) ∨
      ∃ w : OrientationWord k, pick y = some w ∧ q=1 ∧
        ‖R.radii.calibratedWord w.slots w.cyclic‖ ≤ 1 ∧
        Nonempty (R.radii.WordRead w.slots w.cyclic) ∧
        ∀ O : R.radii.WordRead w.slots w.cyclic, OutputOK S.Q (decode S.rho S.h y (some (w,O.y))) δ)

theorem observe_only (R : S.BaseTranscript) (δ : ℝ) (acc : R.OrdinaryCountAndAccuracy δ) :
    ObservedGuarantee (@rawCandidateSelector k) (@rawDecode k) R δ := by
  refine ⟨(count_with_optional_orientation k _).1,acc.rawCount,acc.pairNorm,acc.triangleNorm,
    acc.dotNorm,?_⟩
  rcases acc.branches with ⟨hsel,hq,hout⟩ | ⟨w,hw,hsel,hq,hK,hne,hout⟩
  · exact Or.inl ⟨hsel,hq,output_of_accuracy R _ _ hout⟩
  · exact Or.inr ⟨w.toOrientation hw,hsel,hq,hK,hne,fun O => output_of_accuracy R _ _ (hout O)⟩

universe u

/-- The selector and decoder are fixed *before* the source dimension, physical menu, and tolerances.
This is the ordinary m≥3 branch; the independent m=2 pair and lower W5 targets are separate. -/
theorem uniform_ordinary_raw_protocol (k : ℕ) :
    ∃ select : Selector k, ∃ decode : Decoder k,
    ∀ (p : Type u) [Fintype p] [DecidableEq p] [Nonempty p] (S : NativeMenu k p)
      (δ : ℝ) (_ : 0<δ) (_ : 0<EdgeCount k) (η β : ℝ) (_ : 0≤η) (_ : 0≤β)
      (_ : η≤S.Δ*(S.ordinaryResourceTarget δ)^2/18) (_ : β≤S.ordinaryResourceTarget δ/3),
      ∃ T : NativeMenu k p, T.H=S.H ∧ T.Q=S.Q ∧ T.U=S.U ∧ T.r=S.r ∧
        T.rho=S.rho ∧ T.Δ=S.Δ ∧
        T.h=C110.Resources.ordinaryStrength S.Δ (S.ordinaryResourceTarget δ) ∧
        T.η=η ∧ T.β=β ∧ 0<T.h ∧ T.h≤T.Δ/4 ∧ Nonempty T.BaseTranscript ∧
        (∀ R : T.BaseTranscript, ObservedGuarantee select decode R δ) := by
  refine ⟨@rawCandidateSelector k,@rawDecode k,?_⟩
  intro p _ _ _ S δ hδ hN η β hη0 hβ0 hη hβ
  let T := S.ordinaryRecipeMenu δ hδ hN η β hη0 hβ0 hη hβ
  obtain ⟨_,_,_,_,_,_,_,_,hne,hkeep⟩ :=
    S.ordinary_appendixE_finite_count_and_accuracy δ hδ hN η β hη0 hβ0 hη hβ
  exact ⟨T,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,T.hh,T.hsmall,hne,
    fun R => observe_only R δ (hkeep R)⟩

end C110.SingleStrength.PrivatePreflight
