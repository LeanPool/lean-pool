/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierStandardizedJoint
public import LeanPool.BeurlingHelson.FourierDiagonalMixture
public import LeanPool.BeurlingHelson.FourierAppend
public import LeanPool.BeurlingHelson.FourierStandardizedHistory
public import LeanPool.BeurlingHelson.FourierConcreteGates

/-! # Appending masks with standardized witnesses -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierStandardizedAppend
open scoped BigOperators
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierReverseGates WeakVarianceCore
    WeakSelectionCore
open RelativeSelector RelativeMeasureEntropy StrongEntropySelector FourierJointSelector
    FourierMassDrop
open FourierHitCover FourierAppend
open FourierMaskList FourierSmoothSelfCharge FourierAdaptiveCompression FourierMeasureSelfCharge
    FourierActualM10 FourierStrongComposition
open FourierStandardizedHistory FourierConcreteGates
open FourierStandardizedSelector FourierStandardizedJoint FourierStandardizedDiagonal
    FourierDiagonalCovariance FourierDiagonalMixture
variable {τ : Type} {H : Type*} [Fintype τ] [DecidableEq τ] [Fintype H] [DecidableEq H] [Nonempty H]
variable (ν : Measure ℝ) [IsFiniteMeasure ν]

omit [DecidableEq H] in
theorem actual_standardized_level_zero_append (θ : ℝ → ℂ) (base : ℝ → ℝ) (q : ℝ → ℝ)
    (M c lam ε γ η : ℝ) (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hlam : 0 < lam) (heps : 0 < ε) (halpha : (1 + ε) * lam ≤ (c / M) ^ 2)
    (hγ : γ ≤ 1 / 20) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hBaseM : Measurable base) (hBase : ∀ y, 0 ≤ base y ∧ base y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ base v‖ ≤ 2)
    (hq : Continuous q) (harg : ∀ y, rawSignal ν θ base y = (‖rawSignal ν θ base y‖ : ℂ) * phaseExp
        (q y))
    (hgood : ∀ y, 3 / 4 ≤ ‖rawSignal ν θ base y‖)
    (L : List MaskRow) (hL : MaskListGood ν base M γ η L)
    (K : Fin L.length → H → ℝ × ℝ → ℝ) (hKm : ∀ i k, Measurable (K i k))
    (hKR : ∀ i k xy, |K i k xy| ≤ rowResidual M (L.get i) xy)
    (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (hfail : ∀ t ∈ S, ∀ i, ∃ k : H, 1 / 100 ≤ ‖pairTest ν θ (s t) (K i k)‖)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * Real.pi < phaseDefect q (s i - s j))
    (hSize : (20 : ℝ) ≤ (S.card : ℝ) * Real.exp
        (-(16 * M / lam * (M * Real.log ((1 + ε) / ε)) +
          jointD M (8 * (Fintype.card H : ℝ)) * M))) :
    ∃ T : Finset τ, T.Nonempty ∧ T⊆S ∧ 20≤T.card ∧
      standardized ν (uniformOn T) (fun t=>χ (s t)) M lam ε ∧
      let e : MaskRow := ⟨0,fun y=>‖witnessMean (uniformOn T) s y‖^2⟩
      MaskListGood ν base M γ η (L++[e]) ∧
      diagBound ν (uniformOn T) (fun t=>χ (s t))
        (varianceWeight (uniformOn T) (fun t=>χ (s t)) (lam/M) ε) ∧
      StdRowWitness ν M lam ε e (fun _ : Unit=>1) (fun _=>uniformOn T) (fun _=>s) := by
  classical
  let α := c/M
  have hM0 : 0<M := by linarith
  have hα : 0<α := div_pos hc hM0
  have herror : M*α≤1/1000 := by
    dsimp [α]
    rw [show M*(c/M)=c by field_simp]
    linarith only [hc1]
  let R := fun i : Fin L.length=>rowResidual M (L.get i)
  have hRp (i : Fin L.length) : Continuous (R i) ∧ (∀ xy,0≤R i xy ∧ R i xy≤1) := by
    have hg := hL.each _ (List.get_mem L i)
    exact maskResidual_properties M _ hM0 hg.cont hg.bounds
  obtain ⟨T,hT,hsub,hStd,hNovel,hfrac⟩ :=
    standardized_joint_hit_selector ν θ 0 K R s S hS M lam ε α hM hlam heps hα halpha hν hθm hθ hKm
      (fun i=>(hRp i).1.measurable) (fun i xy=>((hRp i).2 xy).1) (fun i xy=>((hRp i).2 xy).2)
      hKR (fun t ht i=>by simpa using hfail t ht i) herror
  have hS0 : 0<(S.card:ℝ) := by exact_mod_cast hS.card_pos
  have hT20' : (20:ℝ)≤T.card := by
    have H := (le_div_iff₀ hS0).1 hfrac
    rw [mul_comm] at H
    exact hSize.trans H
  have hT20 : 20≤T.card := by exact_mod_cast hT20'
  let e : MaskRow := ⟨0,fun y=>‖witnessMean (uniformOn T) s y‖^2⟩
  have hStrong0 := standardized_to_strong_old ν (uniformOn T) (fun t=>χ (s t)) M lam ε hM0 hlam.le
      heps
    (uniformOn_nonneg _) (uniformOn_sum _ hT) (fun _=>χ_measurable _) (fun _ _=>(χ_norm _ _).le)
        hStd
  have hStrong : strongWeak ν (uniformOn T) (fun t=>χ (s t)) M ((c/M)^2) :=
    fun h hm hb hE=>(hStrong0 h hm hb hE).trans halpha
  have hProps := append_mask_properties ν (uniformOn T) s M c hM hν hc.le hc1
    (uniformOn_nonneg _) (uniformOn_sum _ hT) hStrong
  change Continuous e.mask ∧ (∀ y,0≤e.mask y ∧ e.mask y≤1) ∧ e.mask 0=1 ∧ rowNovelty ν M e
      e<1/10000 at hProps
  obtain ⟨heC,heB,he0,heSelf⟩ := hProps
  have hDrop := actual_uniform_separated_mask_drop ν θ base q T s hT20 hθm hθ hBaseM hBase
    hsup hq harg hgood (fun i hi j hj hij=>hsep i (hsub hi) j (hsub hj) hij)
  change 1/20≤massDrop ν base e.mask at hDrop
  have hpot : (e.level:ℝ)*η≤rootPotential ν e.mask := by
    rw [show e.level = 0 from rfl, Nat.cast_zero, zero_mul]
    exact integral_nonneg (fun _=>Real.sqrt_nonneg _)
  have hCap : e.level≤⌊M/η⌋₊ := Nat.zero_le _
  have heGood : MaskGood ν base M γ η e :=
    ⟨heC,heB,he0,hpot,heSelf.le,hγ.trans hDrop,hCap⟩
  have hOld (a : MaskRow) (ha : a∈L) : 1/1000≤rowNovelty ν M a e := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
    have H := hNovel i
    unfold rowNovelty
    rw [←hi]
    change 1/1000≤rootNovelty ν (rowResidual M (L.get i))
        (fun x=>Real.sqrt (‖witnessMean (uniformOn T) s x‖^2))
    simp_rw [Real.sqrt_sq (norm_nonneg _)]
    exact H
  have hNew := maskList_append_zero ν base M γ η L e hL heGood rfl hOld
  have hDiag :=
      (standardized_diagBound_iff ν (uniformOn T) (fun t=>χ (s t)) M lam ε hM0 hlam.le heps
    (uniformOn_nonneg _) (uniformOn_sum _ hT) (fun _=>χ_measurable _)
        (fun _ _=>(χ_norm _ _).le)).mp hStd
  have hRow : StdRowWitness ν M lam ε e (fun _ : Unit=>1) (fun _=>uniformOn T) (fun _=>s) := by
    constructor
    · intro t; norm_num
    · simp
    · exact fun _=>uniformOn_nonneg _
    · exact fun _=>uniformOn_sum _ hT
    · exact fun _=>hDiag
    · intro h hm hb
      simp [varianceWeight,pointVar,WeakMeasureCore.pointwiseVariance,variance,cmean,e]
    · funext y
      simp [primitiveMask,RelativeMeasureEntropy.rmean,weightedMaskMean,e]
  exact ⟨T,hT,hsub,hT20,hStd,hNew,hDiag,hRow⟩

theorem actual_standardized_concrete_append
    (θ : ℝ → ℂ) (base : ℝ → ℝ) (q : ℝ → ℝ)
    (M c lam ε γ η : ℝ) (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hlam : 0 < lam) (heps : 0 < ε) (halpha : (1 + ε) * lam ≤ (c / M) ^ 2)
    (hγ : γ ≤ 1 / 20) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hBaseM : Measurable base) (hBase : unitBound base)
    (hsup : ∀ v, ‖FourierMassDrop.rawSignal ν θ base v‖ ≤ 2)
    (hq : Continuous q)
    (harg : ∀ y, FourierMassDrop.rawSignal ν θ base y =
        (‖FourierMassDrop.rawSignal ν θ base y‖ : ℂ) * FourierHitCover.phaseExp (q y))
    (hgood : ∀ y, 3 / 4 ≤ ‖FourierMassDrop.rawSignal ν θ base y‖)
    (L : List MaskRow) (h : ℕ) (hL : MaskListGood ν base M γ η L)
    (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (hhit : ∀ t ∈ S, s t ∈ concreteHit ν θ base L h M)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * Real.pi < FourierHitCover.phaseDefect q (s i - s j))
    (hSize : (20 : ℝ) ≤ (S.card : ℝ) * Real.exp (-(16 * M / lam * (M * Real.log ((1 + ε) / ε)) +
      FourierJointSelector.jointD M (8 * (Fintype.card (GateLabel L.length h M (m8delta M)) : ℝ)) *
          M))) :
    ∃ T : Finset τ, T.Nonempty ∧ T⊆S ∧ 20≤T.card ∧
      standardized ν (uniformOn T) (fun t=>χ (s t)) M lam ε ∧
      let e : MaskRow := ⟨0,fun y=>‖witnessMean (WeakSelectionCore.uniformOn T) s y‖^2⟩
      MaskListGood ν base M γ η (L++[e]) ∧
      diagBound ν (uniformOn T) (fun t=>χ (s t))
        (varianceWeight (uniformOn T) (fun t=>χ (s t)) (lam/M) ε) ∧
      StdRowWitness ν M lam ε e (fun _ : Unit=>1) (fun _=>uniformOn T) (fun _=>s) := by
  apply actual_standardized_level_zero_append ν θ base q M c lam ε γ η hM hc hc1 hlam heps halpha
      hγ hν hθm hθ
    hBaseM hBase hsup hq harg hgood L hL (concreteGate base L h M)
    (fun i k=>(concreteGate_properties ν base L h M γ η hM hBase hBaseM hL i k).1)
    (fun i k=>(concreteGate_properties ν base L h M γ η hM hBase hBaseM hL i k).2) s S hS
  · exact fun t ht=>(concreteHit_iff_failure ν θ base L h M (s t)).mp (hhit t ht)
  · exact hsep
  · exact hSize

end FourierStandardizedAppend


end
end FourierBank
