/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierStandardizedCompression
public import LeanPool.BeurlingHelson.FourierStandardizedAppend
public import LeanPool.BeurlingHelson.FourierDiagonalCapacityMonotone

/-! # Termination of standardized mask-list states -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierStandardizedTerminal
open MeasureTheory WeakVarianceCore WeakMeasureCore WeakSelectionCore StrongEntropySelector
open FourierStandardizedCompression FourierStandardizedHistory FourierStandardizedAppend
open FourierDiagonalCapacity FourierConcreteGates FourierConcreteTerminal FourierMaskList
open FourierListCompression FourierListTermination FourierTerminalCover FourierMassDrop
open FourierHitCover FourierMeasureTransfer FourierSmoothSelfCharge AdaptivePromotion
open scoped BigOperators

/-- A good standardized state: a good mask list with common witnesses and at most `R` rows at each
level. -/
structure StdStateGood (ν : Measure ℝ) (base : ℝ → ℝ) (M lam ε γ : ℝ) (R : ℕ)
    (L : List MaskRow) : Prop where
  masks : MaskListGood ν base M γ (m8eta M) L
  witnesses : StdCommonWitnessed ν M lam ε L
  counts : ∀ j<levelCap M,levelCount L j≤R

theorem std_state_empty (ν : Measure ℝ) (base : ℝ → ℝ) (M lam ε γ : ℝ) (R : ℕ) :
    StdStateGood ν base M lam ε γ R [] :=
  ⟨maskList_empty ν base M γ (m8eta M),std_common_empty ν M lam ε,by simp [levelCount]⟩

theorem std_state_length_bound (ν : Measure ℝ) (base : ℝ → ℝ) (M lam ε γ : ℝ) (R : ℕ)
    (L : List MaskRow) (hL : StdStateGood ν base M lam ε γ R L) : L.length≤levelCap M*R := by
  have hcap (e : MaskRow) (he : e∈L):e.level<levelCap M:=Nat.lt_succ_of_le (hL.masks.each e he).cap
  rw [←level_count_sum L (levelCap M) hcap]
  calc
    _≤∑ j∈Finset.range (levelCap M),R:=Finset.sum_le_sum
        (fun j hj=>hL.counts j (Finset.mem_range.mp hj))
    _=_:=by simp

theorem std_state_code_bound (ν : Measure ℝ) (base : ℝ → ℝ) (M lam ε γ : ℝ) (R : ℕ)
    (L : List MaskRow) (hL : StdStateGood ν base M lam ε γ R L) :
    listCode M R L+1≤(R+1)^(levelCap M) :=
  encodedCount_bound R (levelCap M) (levelCount L) hL.counts

theorem actual_std_append_step (ν : Measure ℝ) [IsFiniteMeasure ν]
    (θ : ℝ → ℂ) (base : ℝ → ℝ) (q : ℝ → ℝ) (M c lam ε γ : ℝ) (R h : ℕ)
    (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6) (hlam : 0 < lam) (hε : 0 < ε)
    (halpha : (1 + ε) * lam ≤ (c / M) ^ 2)
    (hγ : γ ≤ 1 / 20) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hBaseM : Measurable base) (hBase : ∀ y, 0 ≤ base y ∧ base y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ base v‖ ≤ 2)
    (hq : Continuous q) (harg : ∀ y, rawSignal ν θ base y = (‖rawSignal ν θ base y‖ : ℂ) * phaseExp
        (q y))
    (hgood : ∀ y, 3 / 4 ≤ ‖rawSignal ν θ base y‖)
    (L : List MaskRow) (hL : StdStateGood ν base M lam ε γ R L)
    (hRoom : ∀ j < levelCap M, levelCount L j < R)
    (N : ℕ) (hN : 0 < N)
    (hSize : (20 : ℝ) ≤ (N : ℝ) * stdAppendFrac M lam ε
        (Fintype.card (GateLabel L.length h M (m8delta M))))
    (hHit : SeparatedIn (concreteHit ν θ base L h M) (phaseDefect q) (2 * Real.pi) N) :
    ∃ L' : List MaskRow,StdStateGood ν base M lam ε γ R L' ∧ listCode M R L<listCode M R L' := by
  classical
  let _ : Nonempty (Fin N):=⟨⟨0,hN⟩⟩
  obtain ⟨s,hFail,hSep⟩:=hHit
  let S : Finset (Fin N):=Finset.univ
  have hS : S.Nonempty:=Finset.univ_nonempty
  have hSize' : (20:ℝ)≤(S.card:ℝ)*Real.exp (-(16*M/lam*(M*Real.log ((1+ε)/ε))+
      FourierJointSelector.jointD M
          (8*(Fintype.card (GateLabel L.length h M (m8delta M)):ℝ))*M)):=by
    simp only [S,Finset.card_univ,Fintype.card_fin]
    exact hSize
  obtain ⟨T,hT,hSub,hT20,hStd,hApp,hDiag,hRow⟩:=
    actual_standardized_concrete_append ν θ base q M c lam ε γ (m8eta M) hM hc hc1
      hlam hε halpha hγ hν hθm hθ hBaseM hBase hsup hq harg hgood L h hL.masks s S hS
      (fun t _=>hFail t) (fun i _ j _ hij=>hSep i j hij) hSize'
  let e : MaskRow:=⟨0,fun x=>‖witnessMean (uniformOn T) s x‖^2⟩
  have hW:=std_common_extend ν M lam ε L (L++[e]) e (fun _ : Unit=>1)
    (fun _=>uniformOn T) (fun _=>s) hL.witnesses hRow (fun a ha=>by simpa using ha)
  obtain ⟨hCount,hMono⟩:=append_zero_count_progress M R L e rfl hRoom
  exact ⟨L++[e],⟨hApp,hW,hCount⟩,hMono⟩

theorem actual_std_terminal_cover (ν : Measure ℝ) [IsFiniteMeasure ν]
    (θ : ℝ → ℂ) (base : ℝ → ℝ) (q : ℝ → ℝ)
    (M c lam ε γ : ℝ) (R h : ℕ)
    (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6) (hlam : 0 < lam) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (halpha : (1 + ε) * lam ≤ (c / M) ^ 2)
    (hclip : (⌊M / m8eta M⌋₊ : ℝ) * ε ≤ m8delta M)
    (hγ : γ ≤ 1 / 20) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hBaseM : Measurable base) (hBase : ∀ y, 0 ≤ base y ∧ base y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ base v‖ ≤ 2)
    (hq : UniformContinuous q)
        (harg : ∀ y, rawSignal ν θ base y = (‖rawSignal ν θ base y‖ : ℂ) * phaseExp (q y))
    (hgood : ∀ y, 3 / 4 ≤ ‖rawSignal ν θ base y‖)
    (hR : stdCompressCapacity M lam ε ≤ R) :
    ∃ L : List MaskRow, StdStateGood ν base M lam ε γ R L ∧ L.length≤levelCap M*R ∧
      ¬SeparatedIn (concreteHit ν θ base L h M) (phaseDefect q) (2*Real.pi)
        (stdAppendCapacity M lam ε (concreteCapacity M (levelCap M*R) h)) ∧
      IsClosed (concreteHit ν θ base L h M) ∧
      ∃ n<stdAppendCapacity M lam ε (concreteCapacity M (levelCap M*R) h), ∃ s : Fin n→ℝ,
        (∀ i,s i∈concreteHit ν θ base L h M) ∧
        (∀ x∈concreteHit ν θ base L h M,∃ i,phaseDefect q (x-s i)≤2*Real.pi) := by
  classical
  let Tcap:=concreteCapacity M (levelCap M*R) h
  let N:=stdAppendCapacity M lam ε Tcap
  let B := (R+1)^(levelCap M)
  let rem := fun L : List MaskRow=>B-listCode M R L
  let Done := fun L : List MaskRow=>StdStateGood ν base M lam ε γ R L ∧ L.length≤levelCap M*R ∧
    ¬SeparatedIn (concreteHit ν θ base L h M) (phaseDefect q) (2*Real.pi) N
  have hlamC : lam≤c^2/M^2:=by
    rw [div_pow] at halpha
    nlinarith [mul_nonneg hε.le hlam.le]
  have descend (L : List MaskRow) (hL : StdStateGood ν base M lam ε γ R L) :
      Done L ∨ ∃ L',StdStateGood ν base M lam ε γ R L' ∧ listCode M R L<listCode M R L' := by
    by_cases hFull:∃ j<levelCap M,R≤levelCount L j
    · obtain ⟨e,hLG,hW,hC,hMono⟩:=complete_std_compression_step ν base M c lam ε γ L R
        hM hν hc hc1 hlam hε hε1 hlamC hclip hBaseM hBase hL.masks hL.witnesses hR hFull hL.counts
      exact Or.inr ⟨compressAt L e,⟨hLG,hW,hC⟩,hMono⟩
    · by_cases hh:SeparatedIn (concreteHit ν θ base L h M) (phaseDefect q) (2*Real.pi) N
      · have hRoom : ∀ j<levelCap M,levelCount L j<R:=by
          intro j hj
          by_contra! hbad
          exact hFull ⟨j,hj,hbad⟩
        have hCard : Fintype.card (GateLabel L.length h M (m8delta M))≤Tcap :=
          (gateLabel_card L.length h M (m8delta M)).trans
            (concreteCapacity_mono M L.length _ h (std_state_length_bound ν base M lam ε γ R L hL))
        have hCpos : 1≤Fintype.card (GateLabel L.length h M (m8delta M)):=Fintype.card_pos
        have hSize := stdAppendCapacity_dominates M lam ε _ Tcap hM hCpos hCard
        exact Or.inr (actual_std_append_step ν θ base q M c lam ε γ R h hM hc hc1 hlam hε halpha
          hγ hν hθm hθ hBaseM hBase hsup hq.continuous harg hgood L hL hRoom N
          (stdAppendCapacity_pos M lam ε Tcap) hSize hh)
      · exact Or.inl ⟨hL,std_state_length_bound ν base M lam ε γ R L hL,hh⟩
  have terminate (n : ℕ) (L : List MaskRow) (hL : StdStateGood ν base M lam ε γ R L)
      (hn : rem L=n) : ∃ L',Done L' := by
    induction n using Nat.strong_induction_on generalizing L with
    | ind n ih =>
      rcases descend L hL with hDone|⟨L',hL',hMono⟩
      · exact ⟨L,hDone⟩
      · have hBound : listCode M R L'+1≤B:=std_state_code_bound ν base M lam ε γ R L' hL'
        have hDec : rem L'<n:=by
          unfold rem at hn ⊢
          omega
        exact ih (rem L') hDec L' hL' rfl
  obtain ⟨L,hL,hLen,hNo⟩:=terminate (rem []) [] (std_state_empty ν base M lam ε γ R) rfl
  obtain ⟨n,hn,s,hs,hcover⟩:=finite_packing_cover _ _ _ (defect_even q hq) N hNo
  exact ⟨L,hL,hLen,hNo,concreteHit_closed ν θ base L h M γ (m8eta M) hM hBase hBaseM hθm hθ
      hL.masks,n,hn,s,hs,hcover⟩


end FourierStandardizedTerminal

end
end FourierBank
