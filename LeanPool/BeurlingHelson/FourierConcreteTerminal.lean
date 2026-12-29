/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierComplexPolar
public import LeanPool.BeurlingHelson.FourierConcreteGates

/-! # Terminal cover with concrete gate capacities -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierConcreteTerminal
open MeasureTheory FourierConcreteGates FourierSmoothGate FourierMaskList FourierListTermination
open FourierTerminalCover FourierHitCover FourierMeasureTransfer FourierMeasureGates
open FourierListCompression FourierActualM10 FourierJointSelector FourierReverseGates
open FourierSmoothSelfCharge FourierMassDrop

/-- An explicit count of gate labels in terms of `M`, the list length `J` and the subset size bound
`h`. -/
def concreteCapacity (M : ℝ) (J h : ℕ) : ℕ :=
  ((h+1)*(J+1)^h)*(J+1)*2*(meshN M (smoothEps (m8delta M))+1)^2

theorem concreteCapacity_mono (M : ℝ) (J K h : ℕ) (hJK : J ≤ K) :
    concreteCapacity M J h≤concreteCapacity M K h := by
  unfold concreteCapacity
  gcongr

theorem actual_concrete_terminal_cover (ν : Measure ℝ) [IsFiniteMeasure ν]
    (θ : ℝ → ℂ) (base : ℝ → ℝ) (q : ℝ → ℝ)
    (M c γ : ℝ) (R h : ℕ)
    (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6) (hγ : γ ≤ 1 / 20) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hBaseM : Measurable base) (hBase : ∀ y, 0 ≤ base y ∧ base y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ base v‖ ≤ 2)
    (hq : UniformContinuous q)
        (harg : ∀ y, rawSignal ν θ base y = (‖rawSignal ν θ base y‖ : ℂ) * phaseExp (q y))
    (hgood : ∀ y, 3 / 4 ≤ ‖rawSignal ν θ base y‖)
    (hR : compressionCapacity M c ≤ R) :
    ∃ L : List MaskRow, StateGood ν base M c γ R L ∧ L.length≤levelCap M*R ∧
      IsClosed (concreteHit ν θ base L h M) ∧
      ∃ n<appendCapacity M c (concreteCapacity M (levelCap M*R) h), ∃ s : Fin n→ℝ,
        (∀ i,s i∈concreteHit ν θ base L h M) ∧
        (∀ x∈concreteHit ν θ base L h M,∃ i,phaseDefect q (x-s i)≤2*Real.pi) := by
  classical
  let H : List MaskRow→Type:=fun L=>GateLabel L.length h M (m8delta M)
  let K : (L : List MaskRow)→Fin L.length→H L→ℝ×ℝ→ℝ:=fun L=>concreteGate base L h M
  let Tcap:=concreteCapacity M (levelCap M*R) h
  have hProperties (L : List MaskRow) (hL : StateGood ν base M c γ R L) (i : Fin L.length)
      (k : H L) :=
    concreteGate_properties ν base L h M γ (m8eta M) hM hBase hBaseM hL.masks i k
  have hCard (L : List MaskRow) (hL : StateGood ν base M c γ R L) :
      Fintype.card (H L)≤Tcap := by
    exact (gateLabel_card L.length h M (m8delta M)).trans
      (concreteCapacity_mono M L.length _ h (state_length_bound ν base M c γ R L hL))
  obtain ⟨L,hL,hLen,hNo⟩ := actual_dependent_terminal_mask_list ν θ base q M c γ R Tcap H
    (fun L=>inferInstanceAs (Fintype (GateLabel L.length h M (m8delta M))))
    (fun L=>inferInstanceAs (Nonempty (GateLabel L.length h M (m8delta M)))) K
    hM hc hc1 hγ hν hθm hθ hBaseM hBase hsup hq.continuous harg hgood hR hCard
    (fun L hL i k=>(hProperties L hL i k).1) (fun L hL i k=>(hProperties L hL i k).2)
  have he : actualHitSet ν θ L (K L)=concreteHit ν θ base L h M:=by
    ext x
    exact (concreteHit_iff_failure ν θ base L h M x).symm
  obtain ⟨n,hn,s,hs,hcover⟩:=terminal_noarray_cover ν θ q K (appendCapacity M c Tcap) L hq hNo
  rw [he] at hs hcover
  exact ⟨L,hL,hLen,concreteHit_closed ν θ base L h M γ (m8eta M) hM hBase hBaseM hθm hθ
      hL.masks,n,hn,s,hs,hcover⟩


end FourierConcreteTerminal

end
end FourierBank
