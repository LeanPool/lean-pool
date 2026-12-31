/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierStandardizedDiagonal
public import LeanPool.BeurlingHelson.FourierStandardizedCover
public import LeanPool.BeurlingHelson.FourierJointSelector
public import LeanPool.BeurlingHelson.FourierSectorAverage

/-! # Priced refinement steps for standardized families -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierStandardizedJoint
open scoped BigOperators
open MeasureTheory WeakSelectionCore WeakVarianceCore WeakMeasureCore WeakMeasureSelection
    StrongEntropySelector
open FourierMeasureTransfer FourierMeasureGates FourierReverseGates FourierStrongComposition
    FourierSectorAverage
open FourierSector JointEntropyTree FourierJointSelector BinaryEntropy FourierMeasureSelfCharge
    FourierMeasureEntropy
open FourierStandardizedSelector FourierStandardizedDiagonal FourierStandardizedCover
/-- Classical decidable equality on the finite set of sector directions. -/
noncomputable local instance : DecidableEq ↥dirs := Classical.decEq _
variable {τ H : Type*} [Fintype τ] [DecidableEq τ] [Fintype H] [DecidableEq H] [Nonempty H]
section General
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

omit [DecidableEq H] in
theorem standardized_hit_macro_refinement (a : τ → X → ℂ) (Z : H → τ → ℂ) (S : Finset τ)
    (hS : S.Nonempty)
    (g M lam ε : ℝ) (hM : 0 < M) (hlam : 0 < lam) (he : 0 < ε)
    (hμ : μ.real Set.univ ≤ M) (ham : ∀ i, Measurable (a i)) (ha : ∀ i x, ‖a i x‖ ≤ 1)
    (hfail : ∀ i ∈ S, ∃ k : H, g ≤ ‖Z k i‖) :
    ∃ L B : List (Finset τ),
      (∀ U∈L,U.Nonempty ∧ U⊆S ∧ standardized μ (uniformOn U) a M lam ε ∧
        ∃ k : H,(9/10:ℝ)*g≤‖cmean (uniformOn U) (Z k)‖) ∧
      coverLinear S L ∧ coverLinear S B ∧
      (∀ V∈B,V.Nonempty ∧ V⊆S) ∧
      spent S L≤(S.card:ℝ)*Real.log (8*(Fintype.card H:ℝ))+(16*M/lam)*
        (leafValue (fun U=>logPotential μ (uniformOn U) a ε) L-
          leafValue (fun U=>logPotential μ (uniformOn U) a ε) B) := by
  classical
  classical
  obtain ⟨bin,hbin,hcount⟩ := hit_labels S Z g hfail
  have hH : 0<(Fintype.card H:ℝ) := by exact_mod_cast Fintype.card_pos
  have hk : 0<8*(Fintype.card H:ℝ) := by positivity
  have hcount' : ((S.image bin).card:ℝ)≤8*(Fintype.card H:ℝ) := by exact_mod_cast hcount
  obtain ⟨L,hL,hcover,hprice⟩ := standardized_macro_refinement μ a S hS bin (8*(Fintype.card H:ℝ))
      M lam ε
    hk hcount' hM hlam he hμ ham ha
  let B := (S.image bin).toList.map (fun b=>child S bin b)
  have hb := label_bins S bin
  refine ⟨L,B,?_,hcover,hb.2.1,?_,hprice⟩
  · intro U hU
    obtain ⟨hne,hsub,hgood,b,hb,hUb⟩ := hL U hU
    refine ⟨hne,hsub,hgood,b.1,?_⟩
    apply projected_uniform_average b.2.val (Z b.1) U hne ((9/10:ℝ)*g) b.2.property
    intro i hi
    have hbi : bin i=b := (Finset.mem_filter.mp (hUb hi)).2
    have hproj := hbin i (hsub hi)
    rwa [hbi] at hproj
  · intro V hV
    exact ⟨(hb.1 V hV).1,(hb.1 V hV).2.1⟩
end General

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

omit [DecidableEq H] in
theorem standardized_novelty_macro_refinement (θ : ℝ → ℂ) (x : ℝ) (K : H → ℝ × ℝ → ℝ)
    (R : ℝ × ℝ → ℝ) (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (M lam ε α : ℝ) (hM : 0 < M) (hlam : 0 < lam) (he : 0 < ε) (hα : 0 < α)
    (halpha : (1 + ε) * lam ≤ α ^ 2) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hKm : ∀ k, Measurable (K k)) (hRm : Measurable R)
    (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1) (hKR : ∀ k xy, |K k xy| ≤ R xy)
    (hfail : ∀ t ∈ S, ∃ k : H, 1 / 100 ≤ ‖pairTest ν θ (x + s t) (K k)‖)
    (herror : M * α ≤ 1 / 1000) :
    ∃ L B : List (Finset τ),
      (∀ U∈L,U.Nonempty ∧ U⊆S ∧ standardized ν (uniformOn U) (fun t=>χ (s t)) M lam ε ∧
        1/125≤FourierMeasureSelfCharge.rootNovelty ν R (fun y=>‖witnessMean (uniformOn U) s y‖)) ∧
      coverLinear S L ∧ coverLinear S B ∧
      (∀ V∈B,V.Nonempty ∧ V⊆S) ∧
      spent S L≤(S.card:ℝ)*Real.log (8*(Fintype.card H:ℝ))+(16*M/lam)*
        (leafValue (fun U=>logPotential ν (uniformOn U) (fun t=>χ (s t)) ε) L-
          leafValue (fun U=>logPotential ν (uniformOn U) (fun t=>χ (s t)) ε) B) := by
  classical
  let a := fun t=>χ (s t)
  let Z := fun k t=>pairTest ν θ (x+s t) (K k)
  have ham : ∀ t,Measurable (a t) := fun t=>χ_measurable _
  have ha : ∀ t y,‖a t y‖≤1 := fun t y=>(χ_norm _ _).le
  obtain ⟨L,B,hL,hLc,hBc,hB,hprice⟩ := standardized_hit_macro_refinement ν a Z S hS (1/100)
    M lam ε hM hlam he hν ham ha hfail
  refine ⟨L,B,?_,hLc,hBc,hB,?_⟩
  · intro U hU
    obtain ⟨hne,hsub,hStrong,k,hk⟩ := hL U hU
    refine ⟨hne,hsub,hStrong,?_⟩
    have hOld := standardized_to_strong_old ν (uniformOn U) a M lam ε hM hlam.le he
      (uniformOn_nonneg _) (uniformOn_sum _ hne) ham ha hStrong
    have hStrong' : strongWeak ν (uniformOn U) a M (α^2) :=
      fun h hm hb hE=>(hOld h hm hb hE).trans halpha
    have hweak := strongWeak_to_mweak ν (uniformOn U) a M (α^2) hν hStrong'
    have hk' : 9/1000≤‖cmean (uniformOn U) (fun t=>pairTest ν θ (x+s t) (K k))‖ := by
      dsimp [Z] at hk
      linarith
    exact macro_novelty_threshold ν θ x (K k) R (uniformOn U) s M α hθm hθ
      (hKm k) hRm hR hR1 (hKR k) hν hα.le (uniformOn_nonneg _) (uniformOn_sum _ hne) hweak hk'
          herror
  · exact hprice

omit [DecidableEq H] in
theorem standardized_macro_priced_step (ν : Measure ℝ) [IsFiniteMeasure ν]
    (polar : ℝ → ℂ) (x : ℝ) (K : H → ℝ × ℝ → ℝ) (R : ℝ × ℝ → ℝ)
    (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (M lam ε α : ℝ) (hM : 1 ≤ M) (hlam : 0 < lam) (he : 0 < ε) (hα : 0 < α)
    (halpha : (1 + ε) * lam ≤ α ^ 2) (hν : ν.real Set.univ ≤ M)
    (hpolarM : Measurable polar) (hpolar : ∀ y, ‖polar y‖ ≤ 1)
    (hKm : ∀ k, Measurable (K k)) (hRm : Measurable R)
    (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (hKR : ∀ k xy, |K k xy| ≤ R xy)
    (hfail : ∀ t ∈ S, ∃ k : H, 1 / 100 ≤ ‖pairTest ν polar (x + s t) (K k)‖)
    (herror : M * α ≤ 1 / 1000)
    (hbad : rootNovelty ν R (fun y => ‖witnessMean (uniformOn S) s y‖) < 1 / 1000) :
    ∃ U : Finset τ,U.Nonempty ∧ U⊂S ∧
      Real.log ((S.card:ℝ)/(U.card:ℝ))≤
      (16*M/lam)*(logPotential ν (uniformOn U) (fun t=>χ (s t)) ε-logPotential ν (uniformOn S)
          (fun t=>χ (s t)) ε)+
      jointD M (8*(Fintype.card H:ℝ))*(ordinaryP ν M s U-ordinaryP ν M s S) := by
  classical
  let a := fun t=>χ (s t)
  let E := fun U=>logPotential ν (uniformOn U) a ε
  let P := ordinaryP ν M s
  let C := (16*M/lam)
  let D := jointD M (8*(Fintype.card H:ℝ))
  have hM0 : 0<M := by linarith
  have hC : 0≤C := by unfold C; positivity
  have hK : (1:ℝ)≤8*(Fintype.card H:ℝ) := by
    have hH : 1≤Fintype.card H := Fintype.card_pos
    have hH' : (1:ℝ)≤Fintype.card H := by exact_mod_cast hH
    linarith
  have hgap : 0<macroGap M := by
    unfold macroGap
    have hlog := Real.log_pos (show (1:ℝ)<2*M by linarith)
    positivity
  have ham : ∀ t,Measurable (a t) := fun t=>χ_measurable _
  have ha : ∀ t y,‖a t y‖≤1 := fun t y=>(χ_norm _ _).le
  obtain ⟨L,B,hL,hLc,hBc,hB,hprice⟩ := standardized_novelty_macro_refinement ν polar x K R s S hS M
      lam ε α
    hM0 hlam he hα halpha hν hpolarM hpolar hKm hRm hR hR1 hKR hfail herror
  have hEB : (S.card:ℝ)*E S≤leafValue E B :=
    logPotential_nondec_cover ν a S hS B (fun V hV=>(hB V hV).1) hBc ε he ham ha
  have hP : (S.card:ℝ)*macroGap M≤leafValue P L-(S.card:ℝ)*P S :=
    macro_power_cover ν a S hS L (fun U hU=>(hL U hU).1) hLc R M hM hν ham ha hRm hR hR1
      hbad.le (fun U hU=>(hL U hU).2.2.2)
  have hcharged : spent S L≤leafValue (fun U=>C*E U+D*P U) L-(S.card:ℝ)*(C*E S+D*P S) := by
    change spent S L≤(S.card:ℝ)*Real.log (8*(Fintype.card H:ℝ))+C*(leafValue E L-leafValue E B)
        at hprice
    have hE := mul_le_mul_of_nonneg_left hEB hC
    have hD : 0≤D := div_nonneg (Real.log_nonneg hK) hgap.le
    have hP' := mul_le_mul_of_nonneg_left hP hD
    have hDgap : D*((S.card:ℝ)*macroGap M)=(S.card:ℝ)*Real.log (8*(Fintype.card H:ℝ)) := by
      calc
        _ = (S.card:ℝ)*(D*macroGap M) := by ring
        _ = _ := by
          have hh : D*macroGap M=Real.log (8*(Fintype.card H:ℝ)) := div_mul_cancel₀ _ hgap.ne'
          rw [hh]
    rw [hDgap] at hP'
    rw [leafValue_combination]
    linarith only [hprice,hE,hP']
  obtain ⟨U,hU,hUprice⟩ := leaf_price_exists S L (fun U=>C*E U+D*P U) hS
    (fun U hU=>(hL U hU).1) hLc hcharged
  obtain ⟨hUne,hUS,hUstrong,hUnov⟩ := hL U hU
  have hproper : U⊂S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hUS,?_⟩
    intro he
    rw [he] at hUnov
    linarith only [hbad,hUnov]
  exact ⟨U,hUne,hproper,by change _≤C*(E U-E S)+D*(P U-P S); linarith only [hUprice]⟩

theorem standardized_weak_priced_step (ν : Measure ℝ) [IsFiniteMeasure ν]
    (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (M lam ε K : ℝ) (hM : 1 ≤ M) (hlam : 0 < lam) (he : 0 < ε) (hν : ν.real Set.univ ≤ M)
        (hK : 1 ≤ K)
    (hbad : ¬standardized ν (uniformOn S) (fun t=>χ (s t)) M lam ε) :
    ∃ U : Finset τ,U.Nonempty ∧ U⊂S ∧
      Real.log ((S.card:ℝ)/(U.card:ℝ))≤
        (16*M/lam)*(logPotential ν (uniformOn U) (fun t=>χ (s t)) ε-logPotential ν (uniformOn S)
            (fun t=>χ (s t)) ε)+
        jointD M K*(ordinaryP ν M s U-ordinaryP ν M s S) := by
  let a := fun t=>χ (s t)
  let E := fun U=>logPotential ν (uniformOn U) a ε
  let P := ordinaryP ν M s
  let C := (16*M/lam)
  let D := jointD M K
  have hM0 : 0<M := by linarith
  have hgap : 0<macroGap M := by
    unfold macroGap
    have hlog := Real.log_pos (show (1:ℝ)<2*M by linarith)
    positivity
  have hD : 0≤D := div_nonneg (Real.log_nonneg hK) hgap.le
  have ham : ∀ t,Measurable (a t) := fun t=>χ_measurable _
  have ha : ∀ t y,‖a t y‖≤1 := fun t y=>(χ_norm _ _).le
  obtain ⟨L,hL,hLc,hprice⟩ := standardized_full_refinement ν a S hS M lam ε hM0 hlam he hν ham ha
  have hP : (S.card:ℝ)*P S≤leafValue P L :=
    power_nondec_cover ν a S hS L (fun U hU=>(hL U hU).1) hLc M hM ham ha
  change spent S L≤C*(leafValue E L-(S.card:ℝ)*E S) at hprice
  have hcharged : spent S L≤leafValue (fun U=>C*E U+D*P U) L-(S.card:ℝ)*(C*E S+D*P S) := by
    have hp := mul_le_mul_of_nonneg_left hP hD
    rw [leafValue_combination]
    linarith only [hprice,hp]
  obtain ⟨U,hU,hUprice⟩ := leaf_price_exists S L (fun U=>C*E U+D*P U) hS
    (fun U hU=>(hL U hU).1) hLc hcharged
  obtain ⟨hUne,hUS,hUstrong⟩ := hL U hU
  have hproper : U⊂S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hUS,?_⟩
    intro he
    rw [he] at hUstrong
    exact hbad hUstrong
  exact ⟨U,hUne,hproper,by change _≤C*(E U-E S)+D*(P U-P S); linarith only [hUprice]⟩

variable {I : Type*} [Fintype I]

omit [DecidableEq H] in
omit [Fintype I] in
/-- Literal joint selector for all old-mask novelties and bounded-L²
strong variance, on actual finite spectral measure. -/
theorem standardized_joint_hit_selector (ν : Measure ℝ) [IsFiniteMeasure ν]
    (polar : ℝ → ℂ) (x : ℝ) (K : I → H → ℝ × ℝ → ℝ) (R : I → ℝ × ℝ → ℝ)
    (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (M lam ε α : ℝ) (hM : 1 ≤ M) (hlam : 0 < lam) (he : 0 < ε) (hα : 0 < α)
    (halpha : (1 + ε) * lam ≤ α ^ 2) (hν : ν.real Set.univ ≤ M)
    (hpolarM : Measurable polar) (hpolar : ∀ y, ‖polar y‖ ≤ 1)
    (hKm : ∀ i k, Measurable (K i k)) (hRm : ∀ i, Measurable (R i))
    (hR : ∀ i xy, 0 ≤ R i xy) (hR1 : ∀ i xy, R i xy ≤ 1)
    (hKR : ∀ i k xy, |K i k xy| ≤ R i xy)
    (hfail : ∀ t ∈ S, ∀ i : I,∃ k : H,1/100≤‖pairTest ν polar (x+s t) (K i k)‖)
    (herror : M*α≤1/1000) :
    ∃ U : Finset τ,U.Nonempty ∧ U⊆S ∧
      standardized ν (uniformOn U) (fun t=>χ (s t)) M lam ε ∧
      (∀ i : I,1/1000≤rootNovelty ν (R i) (fun y=>‖witnessMean (uniformOn U) s y‖)) ∧
      Real.exp (-(16*M/lam*(M*Real.log ((1+ε)/ε))+jointD M (8*(Fintype.card H:ℝ))*M))≤
        (U.card:ℝ)/(S.card:ℝ) := by
  classical
  classical
  let a := fun t=>χ (s t)
  let E := fun U=>logPotential ν (uniformOn U) a ε
  let P := ordinaryP ν M s
  let C := (16*M/lam)
  let D := jointD M (8*(Fintype.card H:ℝ))
  let total := fun U : Finset τ=>C*E U+D*P U
  let good := fun U : Finset τ=>U⊆S →
    standardized ν (uniformOn U) a M lam ε ∧
    ∀ i : I,1/1000≤rootNovelty ν (R i) (fun y=>‖witnessMean (uniformOn U) s y‖)
  have hM0 : 0<M := by linarith
  have hC : 0≤C := by dsimp [C]; positivity
  have hK : (1:ℝ)≤8*(Fintype.card H:ℝ) := by
    have hH : 1≤Fintype.card H := Fintype.card_pos
    have hH' : (1:ℝ)≤Fintype.card H := by exact_mod_cast hH
    linarith
  have hgap : 0<macroGap M := by
    unfold macroGap
    have hlog := Real.log_pos (show (1:ℝ)<2*M by linarith)
    positivity
  have hD : 0≤D := div_nonneg (Real.log_nonneg hK) hgap.le
  have ham : ∀ t,Measurable (a t) := fun t=>χ_measurable _
  have ha : ∀ t y,‖a t y‖≤1 := fun t y=>(χ_norm _ _).le
  let B:=M*Real.log ((1+ε)/ε)
  have htotal (U : Finset τ) : 0≤total U ∧ total U≤C*B+D*M := by
    have hm : Measurable (vecMean (uniformOn U) a) := strong_meanM _ _ ham
    have hb : ∀ y,‖vecMean (uniformOn U) a y‖≤1 := by
      by_cases hU : U.Nonempty
      · exact vecMean_bound _ a (uniformOn_nonneg _) (uniformOn_sum _ hU) ha
      · have he : U=∅ := Finset.not_nonempty_iff_eq_empty.mp hU
        intro y
        simp [he,vecMean,cmean,uniformOn]
    have hEE : 0≤E U ∧ E U≤B := by
      by_cases hU : U.Nonempty
      · exact logPotential_range ν (uniformOn U) a M ε he hν (uniformOn_nonneg _)
            (uniformOn_sum _ hU) ham ha
      · have hu : U=∅:=Finset.not_nonempty_iff_eq_empty.mp hU
        have hv (x : ℝ) : pointVariance (uniformOn U) a x=0:=by
            simp [hu,pointVariance,WeakMeasureCore.pointwiseVariance,variance,uniformOn]
        have hEeq : E U=ν.real Set.univ*Real.log ((1+ε)/ε):=by
          unfold E logPotential
          simp [hv,integral_const,smul_eq_mul]
        have hL : 0≤Real.log ((1+ε)/ε):=Real.log_nonneg ((le_div_iff₀ he).2 (by linarith))
        rw [hEeq]
        exact ⟨mul_nonneg (by positivity) hL,mul_le_mul_of_nonneg_right hν hL⟩
    have hq := FourierEntropyScalar.macro_power_exponent M hM
    have hP := powerPotential_bounds ν (1+1/Real.log (4*M)) M (vecMean (uniformOn U) a)
        (by linarith [hq.1]) hν hm hb
    change 0≤P U ∧ P U≤M at hP
    change 0≤C*E U+D*P U ∧ C*E U+D*P U≤C*B+D*M
    exact ⟨add_nonneg (mul_nonneg hC hEE.1) (mul_nonneg hD hP.1),
      add_le_add (mul_le_mul_of_nonneg_left hEE.2 hC) (mul_le_mul_of_nonneg_left hP.2 hD)⟩
  have step (F : Finset τ) (hF : F.Nonempty) (hbad : ¬good F) :
      ∃ U : Finset τ,U.Nonempty ∧ U⊂F ∧ Real.log ((F.card:ℝ)/(U.card:ℝ))≤1*(total U-total F) := by
    have hsub : F⊆S := by
      by_contra hn
      exact hbad (fun h=>False.elim (hn h))
    by_cases hs : standardized ν (uniformOn F) a M lam ε
    · have hbadn : ¬∀ i : I,1/1000≤rootNovelty ν (R i) (fun y=>‖witnessMean (uniformOn F) s y‖) :=
        fun h=>hbad (fun _=>⟨hs,h⟩)
      push Not at hbadn
      obtain ⟨i,hi⟩ := hbadn
      obtain ⟨U,hU,hUF,hprice⟩ := standardized_macro_priced_step ν polar x (K i) (R i) s F hF M lam
          ε α hM hlam he hα halpha hν
        hpolarM hpolar (hKm i) (hRm i) (hR i) (hR1 i) (hKR i)
        (fun t ht=>hfail t (hsub ht) i) herror hi
      refine ⟨U,hU,hUF,?_⟩
      change Real.log ((F.card:ℝ)/(U.card:ℝ))≤1*((C*E U+D*P U)-(C*E F+D*P F))
      change Real.log ((F.card:ℝ)/(U.card:ℝ))≤C*(E U-E F)+D*(P U-P F) at hprice
      linarith only [hprice]
    · obtain ⟨U,hU,hUF,hprice⟩ :=
          standardized_weak_priced_step ν s F hF M lam ε (8*(Fintype.card H:ℝ))
        hM hlam he hν hK hs
      refine ⟨U,hU,hUF,?_⟩
      change Real.log ((F.card:ℝ)/(U.card:ℝ))≤1*((C*E U+D*P U)-(C*E F+D*P F))
      change Real.log ((F.card:ℝ)/(U.card:ℝ))≤C*(E U-E F)+D*(P U-P F) at hprice
      linarith only [hprice]
  obtain ⟨U,hU,hUS,hgood,hfrac⟩ := entropy_descent_fraction good total 1 (C*B+D*M)
    (by norm_num) htotal step S hS
  obtain ⟨hstrong,hnov⟩ := hgood hUS
  refine ⟨U,hU,hUS,hstrong,hnov,?_⟩
  change Real.exp (-(C*B+D*M))≤(U.card:ℝ)/(S.card:ℝ)
  have heq : -1*(C*B+D*M)=-(C*B+D*M) := by ring
  rw [heq] at hfrac
  exact hfrac

end FourierStandardizedJoint


end
end FourierBank
