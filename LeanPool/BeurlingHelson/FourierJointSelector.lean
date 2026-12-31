/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierMacroNovelty
public import LeanPool.BeurlingHelson.FourierMeasureEntropy
public import Mathlib.Data.List.OfFn

/-! # Joint selection over a tree of finite sets -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierJointSelector
open scoped BigOperators
open MeasureTheory WeakSelectionCore WeakVarianceCore WeakMeasureCore WeakMeasureSelection
    StrongEntropySelector
open FourierMeasureTransfer FourierMeasureEntropy FourierMacroNovelty FourierMeasureSelfCharge
    JointEntropyTree BinaryEntropy
variable {τ : Type*} [Fintype τ] [DecidableEq τ]
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem sum_get {A B : Type*} [AddCommMonoid B] (L : List A) (f : A → B) :
    (∑ i : Fin L.length,f (L.get i))=(L.map f).sum := by
  rw [←List.sum_ofFn]
  rw [←List.ofFn_get L] at *
  simp

/-- The cardinality of the `j`-th set of the list divided by the cardinality of `S`. -/
def leafProb (S : Finset τ) (L : List (Finset τ)) (j : Fin L.length) : ℝ :=
  ((L.get j).card:ℝ)/(S.card:ℝ)

omit [Fintype τ] [DecidableEq τ] in
theorem leafProb_nonneg (S : Finset τ) (L : List (Finset τ)) (j : Fin L.length) :
    0≤leafProb S L j := by unfold leafProb; positivity

omit [Fintype τ] [DecidableEq τ] in
theorem leafProb_sum (S : Finset τ) (hS : S.Nonempty) (L : List (Finset τ))
    (hc : coverLinear S L) : ∑ j,leafProb S L j=1 := by
  unfold leafProb
  rw [←Finset.sum_div,sum_get L (fun U=>(U.card:ℝ))]
  change massCard L/(S.card:ℝ)=1
  rw [coverLinear_mass S L hc,div_self (by exact_mod_cast hS.card_ne_zero)]

omit [Fintype τ] [DecidableEq τ] in
theorem leafProb_value (S : Finset τ) (L : List (Finset τ)) (E : Finset τ → ℝ) :
    (∑ j,leafProb S L j*E (L.get j))=leafValue E L/(S.card:ℝ) := by
  unfold leafProb
  have he (j : Fin L.length) : ((L.get j).card:ℝ)/(S.card:ℝ)*E (L.get j)=
      ((L.get j).card:ℝ)*E (L.get j)/(S.card:ℝ) := by ring
  simp_rw [he]
  rw [←Finset.sum_div,sum_get L (fun U=>(U.card:ℝ)*E U)]
  rfl

omit [MeasurableSpace X] in
theorem leafProb_barycenter (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (L : List (Finset τ)) (hL : ∀ U ∈ L, U.Nonempty) (hc : coverLinear S L) (x : X) :
    (∑ j,(leafProb S L j:ℂ)*vecMean (uniformOn (L.get j)) a x)=vecMean (uniformOn S) a x := by
  have hS0 : (S.card:ℂ)≠0 := by exact_mod_cast hS.card_ne_zero
  have he (j : Fin L.length) : (leafProb S L j:ℂ)*vecMean (uniformOn (L.get j)) a x=
      ((L.get j).card:ℂ)*vecMean (uniformOn (L.get j)) a x/(S.card:ℂ) := by
    unfold leafProb
    push_cast
    ring
  simp_rw [he]
  rw [←Finset.sum_div,sum_get L (fun U=>(U.card:ℂ)*vecMean (uniformOn U) a x),cover_barycenter a S
      hS L hL hc x]
  field_simp

theorem energy_nondec_cover (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (L : List (Finset τ)) (hL : ∀ U ∈ L, U.Nonempty) (hc : coverLinear S L)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    (S.card:ℝ)*menergy μ (vecMean (uniformOn S) a)≤
      leafValue (fun U=>menergy μ (vecMean (uniformOn U) a)) L := by
  let p := leafProb S L
  let m := fun j : Fin L.length=>vecMean (uniformOn (L.get j)) a
  let m0 := vecMean (uniformOn S) a
  have hprob := leafProb_sum S hS L hc
  have hp : ∀ j,0≤p j := leafProb_nonneg S L
  have hmM (j : Fin L.length) : Measurable (m j) := strong_meanM _ a ham
  have hmB (j : Fin L.length) (x : X) : ‖m j x‖≤1 := vecMean_bound _ a
    (uniformOn_nonneg _) (uniformOn_sum _ (hL _ (List.get_mem L j))) ha x
  have hm0 : vecMean p m=m0 := by funext x; exact leafProb_barycenter a S hS L hL hc x
  have he := measure_energy_variance μ p m hp hprob hmM hmB
  rw [hm0] at he
  have hpos : 0≤ ∑ j,p j*menergy μ (fun x=>m j x-m0 x) :=
    Finset.sum_nonneg (fun j _=>mul_nonneg (hp j) (menergy_nonneg μ _))
  have hnon : menergy μ m0≤∑ j,p j*menergy μ (m j) := by linarith
  change menergy μ m0≤∑ j,leafProb S L j*menergy μ (vecMean (uniformOn (L.get j)) a) at hnon
  rw [leafProb_value S L (fun U=>menergy μ (vecMean (uniformOn U) a))] at hnon
  simpa [mul_comm] using (le_div_iff₀ (by exact_mod_cast hS.card_pos :0<(S.card:ℝ))).1 hnon

/-- The power potential, with exponent `1 + 1/log (4M)`, of the uniform average of `a` over `U`. -/
def macroP (M : ℝ) (a : τ → X → ℂ) (U : Finset τ) : ℝ :=
  powerPotential μ (1+1/Real.log (4*M)) (vecMean (uniformOn U) a)

/-- The gap constant `exp (-12) / (32000 M log (2M))`. -/
def macroGap (M : ℝ) : ℝ := Real.exp (-12)/(32000*M*Real.log (2*M))

theorem macro_power_cover (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (L : List (Finset τ)) (hL : ∀ U ∈ L, U.Nonempty) (hc : coverLinear S L)
    (R : X × X → ℝ) (M : ℝ) (hM : 1 ≤ M) (hμ : μ.real Set.univ ≤ M)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hRm : Measurable R) (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (hparent : rootNovelty μ R (fun x => ‖vecMean (uniformOn S) a x‖) ≤ 1 / 1000)
    (hchild : ∀ U ∈ L, 1 / 125 ≤ rootNovelty μ R (fun x => ‖vecMean (uniformOn U) a x‖)) :
    (S.card:ℝ)*macroGap M≤leafValue (macroP μ M a) L-(S.card:ℝ)*macroP μ M a S := by
  let p := leafProb S L
  let m := vecMean (uniformOn S) a
  let z := fun j : Fin L.length=>vecMean (uniformOn (L.get j)) a
  have hp : ∀ j,0≤p j := leafProb_nonneg S L
  have hp1 : ∑ j,p j=1 := leafProb_sum S hS L hc
  have hbar (x : X) : ∑ j,(p j:ℂ)*z j x=m x := leafProb_barycenter a S hS L hL hc x
  have hmm : Measurable m := strong_meanM _ a ham
  have hzm (j : Fin L.length) : Measurable (z j) := strong_meanM _ a ham
  have hm (x : X) : ‖m x‖≤1 := vecMean_bound _ a (uniformOn_nonneg _) (uniformOn_sum _ hS) ha x
  have hz (j : Fin L.length) (x : X) : ‖z j x‖≤1 := vecMean_bound _ a
    (uniformOn_nonneg _) (uniformOn_sum _ (hL _ (List.get_mem L j))) ha x
  have H := macro_power_gain μ p m z R M hM hμ hp hp1 hbar hmm hzm hm hz hRm hR hR1
    hparent (fun j=>hchild _ (List.get_mem L j))
  change macroGap M≤(∑ j,leafProb S L j*macroP μ M a (L.get j))-macroP μ M a S at H
  rw [leafProb_value] at H
  have hS0 : 0<(S.card:ℝ) := by exact_mod_cast hS.card_pos
  have H' : macroGap M+macroP μ M a S≤leafValue (macroP μ M a) L/(S.card:ℝ) := by linarith
  have hmul := (le_div_iff₀ hS0).1 H'
  nlinarith

theorem power_nondec_cover (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (L : List (Finset τ)) (hL : ∀ U ∈ L, U.Nonempty) (hc : coverLinear S L)
    (M : ℝ) (hM : 1 ≤ M)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    (S.card:ℝ)*macroP μ M a S≤leafValue (macroP μ M a) L := by
  let p := leafProb S L
  let m := vecMean (uniformOn S) a
  let z := fun j : Fin L.length=>vecMean (uniformOn (L.get j)) a
  have hp : ∀ j,0≤p j := leafProb_nonneg S L
  have hp1 : ∑ j,p j=1 := leafProb_sum S hS L hc
  have hbar (x : X) : ∑ j,(p j:ℂ)*z j x=m x := leafProb_barycenter a S hS L hL hc x
  have hmm : Measurable m := strong_meanM _ a ham
  have hzm (j : Fin L.length) : Measurable (z j) := strong_meanM _ a ham
  have hm (x : X) : ‖m x‖≤1 := vecMean_bound _ a (uniformOn_nonneg _) (uniformOn_sum _ hS) ha x
  have hz (j : Fin L.length) (x : X) : ‖z j x‖≤1 := vecMean_bound _ a
    (uniformOn_nonneg _) (uniformOn_sum _ (hL _ (List.get_mem L j))) ha x
  have hq := FourierEntropyScalar.macro_power_exponent M hM
  have H := powerPotential_mean_nondecreasing μ p m z (1+1/Real.log (4*M))
    hq.1 hq.2 hp hp1 hbar hmm hzm hm hz
  change macroP μ M a S≤∑ j,leafProb S L j*macroP μ M a (L.get j) at H
  rw [leafProb_value] at H
  simpa [mul_comm] using (le_div_iff₀ (by exact_mod_cast hS.card_pos :0<(S.card:ℝ))).1 H

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
open FourierMeasureGates FourierReverseGates

/-- The `L^2` energy with respect to `ν` of the witness mean for the uniform law on `U`. -/
def ordinaryE (ν : Measure ℝ) (s : τ → ℝ) (U : Finset τ) : ℝ :=
  menergy ν (witnessMean (uniformOn U) s)

/-- The potential `macroP` of the characters with shifts `s`, averaged uniformly over `U`. -/
def ordinaryP (ν : Measure ℝ) (M : ℝ) (s : τ → ℝ) (U : Finset τ) : ℝ :=
  macroP ν M (fun t=>χ (s t)) U

/-- The constant `16 M / α^2`. -/
def jointC (M α : ℝ) : ℝ := 16*M/α^2
/-- The quantity `log K / macroGap M`. -/
def jointD (M K : ℝ) : ℝ := Real.log K/macroGap M

omit [DecidableEq H] in
theorem actual_macro_priced_step (ν : Measure ℝ) [IsFiniteMeasure ν]
    (polar : ℝ → ℂ) (x : ℝ) (K : H → ℝ × ℝ → ℝ) (R : ℝ × ℝ → ℝ)
    (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (M α : ℝ) (hM : 1 ≤ M) (hα : 0 < α) (hν : ν.real Set.univ ≤ M)
    (hpolarM : Measurable polar) (hpolar : ∀ y, ‖polar y‖ ≤ 1)
    (hKm : ∀ k, Measurable (K k)) (hRm : Measurable R)
    (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1)
    (hKR : ∀ k xy, |K k xy| ≤ R xy)
    (hfail : ∀ t ∈ S, ∃ k : H, 1 / 100 ≤ ‖pairTest ν polar (x + s t) (K k)‖)
    (herror : M * α ≤ 1 / 1000)
    (hbad : rootNovelty ν R (fun y => ‖witnessMean (uniformOn S) s y‖) < 1 / 1000) :
    ∃ U : Finset τ,U.Nonempty ∧ U⊂S ∧
      Real.log ((S.card:ℝ)/(U.card:ℝ))≤
      jointC M α*(ordinaryE ν s U-ordinaryE ν s S)+
      jointD M (8*(Fintype.card H:ℝ))*(ordinaryP ν M s U-ordinaryP ν M s S) := by
  classical
  let a := fun t=>χ (s t)
  let E := ordinaryE ν s
  let P := ordinaryP ν M s
  let C := jointC M α
  let D := jointD M (8*(Fintype.card H:ℝ))
  have hM0 : 0<M := by linarith
  have hC : 0≤C := by unfold C jointC; positivity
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
  obtain ⟨L,B,hL,hLc,hBc,hB,hprice⟩ := actual_novelty_macro_refinement ν polar x K R s S hS M α
    hM0 hα hν hpolarM hpolar hKm hRm hR hR1 hKR hfail herror
  have hEB : (S.card:ℝ)*E S≤leafValue E B :=
    energy_nondec_cover ν a S hS B (fun V hV=>(hB V hV).1) hBc ham ha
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

theorem actual_strong_priced_step (ν : Measure ℝ) [IsFiniteMeasure ν]
    (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (M α K : ℝ) (hM : 1 ≤ M) (hα : 0 < α) (hν : ν.real Set.univ ≤ M) (hK : 1 ≤ K)
    (hbad : ¬strongWeak ν (uniformOn S) (fun t=>χ (s t)) M (α^2)) :
    ∃ U : Finset τ,U.Nonempty ∧ U⊂S ∧
      Real.log ((S.card:ℝ)/(U.card:ℝ))≤
        jointC M α*(ordinaryE ν s U-ordinaryE ν s S)+
        jointD M K*(ordinaryP ν M s U-ordinaryP ν M s S) := by
  let a := fun t=>χ (s t)
  let E := ordinaryE ν s
  let P := ordinaryP ν M s
  let C := jointC M α
  let D := jointD M K
  have hM0 : 0<M := by linarith
  have hgap : 0<macroGap M := by
    unfold macroGap
    have hlog := Real.log_pos (show (1:ℝ)<2*M by linarith)
    positivity
  have hD : 0≤D := div_nonneg (Real.log_nonneg hK) hgap.le
  have ham : ∀ t,Measurable (a t) := fun t=>χ_measurable _
  have ha : ∀ t y,‖a t y‖≤1 := fun t y=>(χ_norm _ _).le
  obtain ⟨L,hL,hLc,hprice⟩ := actual_full_strong_refinement ν a S hS M α hM0 hα hν ham ha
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
theorem actual_joint_hit_selector (ν : Measure ℝ) [IsFiniteMeasure ν]
    (polar : ℝ → ℂ) (x : ℝ) (K : I → H → ℝ × ℝ → ℝ) (R : I → ℝ × ℝ → ℝ)
    (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (M α : ℝ) (hM : 1 ≤ M) (hα : 0 < α) (hν : ν.real Set.univ ≤ M)
    (hpolarM : Measurable polar) (hpolar : ∀ y, ‖polar y‖ ≤ 1)
    (hKm : ∀ i k, Measurable (K i k)) (hRm : ∀ i, Measurable (R i))
    (hR : ∀ i xy, 0 ≤ R i xy) (hR1 : ∀ i xy, R i xy ≤ 1)
    (hKR : ∀ i k xy, |K i k xy| ≤ R i xy)
    (hfail : ∀ t ∈ S, ∀ i : I,∃ k : H,1/100≤‖pairTest ν polar (x+s t) (K i k)‖)
    (herror : M*α≤1/1000) :
    ∃ U : Finset τ,U.Nonempty ∧ U⊆S ∧
      strongWeak ν (uniformOn U) (fun t=>χ (s t)) M (α^2) ∧
      (∀ i : I,1/1000≤rootNovelty ν (R i) (fun y=>‖witnessMean (uniformOn U) s y‖)) ∧
      Real.exp (-(jointC M α+jointD M (8*(Fintype.card H:ℝ)))*M)≤
        (U.card:ℝ)/(S.card:ℝ) := by
  classical
  classical
  let a := fun t=>χ (s t)
  let E := ordinaryE ν s
  let P := ordinaryP ν M s
  let C := jointC M α
  let D := jointD M (8*(Fintype.card H:ℝ))
  let total := fun U : Finset τ=>C*E U+D*P U
  let good := fun U : Finset τ=>U⊆S →
    strongWeak ν (uniformOn U) a M (α^2) ∧
    ∀ i : I,1/1000≤rootNovelty ν (R i) (fun y=>‖witnessMean (uniformOn U) s y‖)
  have hM0 : 0<M := by linarith
  have hC : 0≤C := by dsimp [C,jointC]; positivity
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
  have htotal (U : Finset τ) : 0≤total U ∧ total U≤(C+D)*M := by
    have hm : Measurable (vecMean (uniformOn U) a) := strong_meanM _ _ ham
    have hb : ∀ y,‖vecMean (uniformOn U) a y‖≤1 := by
      by_cases hU : U.Nonempty
      · exact vecMean_bound _ a (uniformOn_nonneg _) (uniformOn_sum _ hU) ha
      · have he : U=∅ := Finset.not_nonempty_iff_eq_empty.mp hU
        intro y
        simp [he,vecMean,cmean,uniformOn]
    have hE0 : 0≤E U := menergy_nonneg ν _
    have hE1 : E U≤M := menergy_bound ν _ M hν hm hb
    have hq := FourierEntropyScalar.macro_power_exponent M hM
    have hP := powerPotential_bounds ν (1+1/Real.log (4*M)) M (vecMean (uniformOn U) a)
        (by linarith [hq.1]) hν hm hb
    change 0≤P U ∧ P U≤M at hP
    change 0≤C*E U+D*P U ∧ C*E U+D*P U≤(C+D)*M
    refine ⟨add_nonneg (mul_nonneg hC hE0) (mul_nonneg hD hP.1),?_⟩
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hE1 hC) (mul_le_mul_of_nonneg_left hP.2 hD)
  have step (F : Finset τ) (hF : F.Nonempty) (hbad : ¬good F) :
      ∃ U : Finset τ,U.Nonempty ∧ U⊂F ∧ Real.log ((F.card:ℝ)/(U.card:ℝ))≤1*(total U-total F) := by
    have hsub : F⊆S := by
      by_contra hn
      exact hbad (fun h=>False.elim (hn h))
    by_cases hs : strongWeak ν (uniformOn F) a M (α^2)
    · have hbadn : ¬∀ i : I,1/1000≤rootNovelty ν (R i) (fun y=>‖witnessMean (uniformOn F) s y‖) :=
        fun h=>hbad (fun _=>⟨hs,h⟩)
      push Not at hbadn
      obtain ⟨i,hi⟩ := hbadn
      obtain ⟨U,hU,hUF,hprice⟩ := actual_macro_priced_step ν polar x (K i) (R i) s F hF M α hM hα hν
        hpolarM hpolar (hKm i) (hRm i) (hR i) (hR1 i) (hKR i)
        (fun t ht=>hfail t (hsub ht) i) herror hi
      refine ⟨U,hU,hUF,?_⟩
      change Real.log ((F.card:ℝ)/(U.card:ℝ))≤1*((C*E U+D*P U)-(C*E F+D*P F))
      change Real.log ((F.card:ℝ)/(U.card:ℝ))≤C*(E U-E F)+D*(P U-P F) at hprice
      linarith only [hprice]
    · obtain ⟨U,hU,hUF,hprice⟩ := actual_strong_priced_step ν s F hF M α (8*(Fintype.card H:ℝ))
        hM hα hν hK hs
      refine ⟨U,hU,hUF,?_⟩
      change Real.log ((F.card:ℝ)/(U.card:ℝ))≤1*((C*E U+D*P U)-(C*E F+D*P F))
      change Real.log ((F.card:ℝ)/(U.card:ℝ))≤C*(E U-E F)+D*(P U-P F) at hprice
      linarith only [hprice]
  obtain ⟨U,hU,hUS,hgood,hfrac⟩ := entropy_descent_fraction good total 1 ((C+D)*M)
    (by norm_num) htotal step S hS
  obtain ⟨hstrong,hnov⟩ := hgood hUS
  refine ⟨U,hU,hUS,hstrong,hnov,?_⟩
  change Real.exp (-(C+D)*M)≤(U.card:ℝ)/(S.card:ℝ)
  have he : -1*((C+D)*M)=-(C+D)*M := by ring
  rw [he] at hfrac
  exact hfrac

end FourierJointSelector


end
end FourierBank
