/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierStandardizedSelector
public import LeanPool.BeurlingHelson.FourierJointSelector

/-! # Variance and log potential under covers -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierStandardizedCover
open scoped BigOperators
open MeasureTheory WeakVarianceCore WeakMeasureCore WeakSelectionCore WeakMeasureSelection
    StrongEntropySelector
open FourierStandardizedSelector JointEntropyTree FourierJointSelector
variable {X τ : Type*} [MeasurableSpace X] [Fintype τ] [DecidableEq τ]
variable (μ : Measure X) [IsFiniteMeasure μ]

omit [MeasurableSpace X] in
theorem cover_total_variance (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (L : List (Finset τ)) (hL : ∀ U ∈ L, U.Nonempty) (hc : coverLinear S L) (x : X) :
    pointVariance (uniformOn S) a x =
      (∑ j : Fin L.length,leafProb S L j*pointVariance (uniformOn (L.get j)) a x) +
      ∑ j : Fin L.length,leafProb S L j*
        ‖vecMean (uniformOn (L.get j)) a x-vecMean (uniformOn S) a x‖^2 := by
  let p:=uniformOn S
  let q:=leafProb S L
  let P:=fun j : Fin L.length=>uniformOn (L.get j)
  have hp1 := uniformOn_sum S hS
  have hq1 : ∑ j,q j=1:=leafProb_sum S hS L hc
  have hP1 (j : Fin L.length) : ∑ t,P j t=1:=uniformOn_sum _ (hL _ (List.get_mem L j))
  have hm : cmean q (fun j=>cmean (P j) (fun t=>a t x))=cmean p (fun t=>a t x) :=
    leafProb_barycenter a S hS L hL hc x
  let a2 : τ→X→ℂ:=fun t x=>(Complex.normSq (a t x):ℂ)
  have h2 := leafProb_barycenter a2 S hS L hL hc x
  have h2r : ∑ j,q j*(∑ t,P j t*Complex.normSq (a t x))=∑ t,p t*Complex.normSq (a t x) := by
    have H := congrArg Complex.re h2
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,vecMean,cmean,a2] at H
    exact H
  have H := variance_mixture_identity q P (fun (_ : Fin L.length) t=>a t x) hq1 hP1
  have he : variance (joint q P) (fun st=>a st.2 x)=variance p (fun t=>a t x) := by
    rw [variance_second_moment _ _ (joint_sum_one q P hq1 hP1),variance_second_moment _ _ hp1]
    rw [joint_mean q P (fun (_ : Fin L.length) t=>a t x),hm,
      joint_second_moment q P (fun (_ : Fin L.length) t=>a t x),h2r]
  rw [he] at H
  change pointVariance p a x=_
  unfold pointVariance WeakMeasureCore.pointwiseVariance
  rw [H]
  congr 1
  unfold variance
  rw [hm]
  simp_rw [Complex.normSq_eq_norm_sq]
  rfl

omit [MeasurableSpace X] in
theorem cover_log_point_nondec (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (L : List (Finset τ)) (hL : ∀ U ∈ L, U.Nonempty) (hc : coverLinear S L) (ε : ℝ) (he : 0 < ε)
        (x : X) :
    Real.log ((1+ε)/(pointVariance (uniformOn S) a x+ε))≤
      ∑ j : Fin L.length,leafProb S L j*Real.log
          ((1+ε)/(pointVariance (uniformOn (L.get j)) a x+ε)) := by
  let p:=uniformOn S
  let q:=leafProb S L
  let P:=fun j : Fin L.length=>uniformOn (L.get j)
  let V:=pointVariance p a x
  have hq1 : ∑ j,q j=1:=leafProb_sum S hS L hc
  have hV : 0≤V:=pointVariance_nonneg p a (uniformOn_nonneg _) x
  have hD : 0≤V-∑ j,q j*pointVariance (P j) a x := by
    have H:=cover_total_variance a S hS L hL hc x
    have hp : 0≤∑ j : Fin L.length,q j*‖vecMean (P j) a x-vecMean p a x‖^2:=
      Finset.sum_nonneg (fun j _=>mul_nonneg (leafProb_nonneg S L j) (sq_nonneg _))
    change 0≤pointVariance p a x-∑ j,q j*pointVariance (P j) a x
    rw [show pointVariance p a x = (∑ j,q j*pointVariance (P j) a x)+
       ∑ j,q j*‖vecMean (P j) a x-vecMean p a x‖^2 from H]
    linarith
  have HE : (V-∑ j,q j*pointVariance (P j) a x)/(V+ε)=
      ∑ j,q j*((V-pointVariance (P j) a x)/(V+ε)) := by
    simp_rw [←mul_div_assoc,mul_sub]
    rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.sum_mul,hq1,one_mul]
  have H : 0≤(∑ j,q j*Real.log ((1+ε)/(pointVariance (P j) a x+ε)))-
      Real.log ((1+ε)/(V+ε)) := by
    calc
      _ ≤ (V-∑ j,q j*pointVariance (P j) a x)/(V+ε) := div_nonneg hD (by linarith)
      _ = _ := HE
      _ ≤ ∑ j,q j*(Real.log ((1+ε)/(pointVariance (P j) a x+ε))-Real.log ((1+ε)/(V+ε))) :=
        Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
          (log_tangent_decrease _ V ε (pointVariance_nonneg _ a (uniformOn_nonneg _) x) hV he)
          (leafProb_nonneg S L j))
      _ = _ := by simp_rw [mul_sub];rw [Finset.sum_sub_distrib,←Finset.sum_mul,hq1,one_mul]
  exact sub_nonneg.mp H

theorem logPotential_nondec_cover (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (L : List (Finset τ)) (hL : ∀ U ∈ L, U.Nonempty) (hc : coverLinear S L)
    (ε : ℝ) (he : 0 < ε) (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    (S.card:ℝ)*logPotential μ (uniformOn S) a ε≤
      leafValue (fun U=>logPotential μ (uniformOn U) a ε) L := by
  let p:=uniformOn S
  let q:=leafProb S L
  let P:=fun j : Fin L.length=>uniformOn (L.get j)
  have hI (j : Fin L.length):=logPotential_integrable μ (P j) a ε he (uniformOn_nonneg _)
    (uniformOn_sum _ (hL _ (List.get_mem L j))) ham ha
  have hK:=logPotential_integrable μ p a ε he (uniformOn_nonneg _) (uniformOn_sum _ hS) ham ha
  have H := integral_mono hK (integrable_finsetSum _ (fun j _=>(hI j).const_mul (q j)))
    (fun x=>cover_log_point_nondec a S hS L hL hc ε he x)
  change (∫ x,Real.log ((1+ε)/(pointVariance p a x+ε)) ∂μ)≤
    ∫ x,∑ j,q j*Real.log ((1+ε)/(pointVariance (P j) a x+ε)) ∂μ at H
  rw [integral_finsetSum _ (fun j _=>(hI j).const_mul _)] at H
  simp_rw [integral_const_mul] at H
  change logPotential μ p a ε≤∑ j,leafProb S L j*logPotential μ (uniformOn (L.get j)) a ε at H
  rw [leafProb_value S L (fun U=>logPotential μ (uniformOn U) a ε)] at H
  have hS0 : 0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  simpa [mul_comm] using (le_div_iff₀ hS0).mp H

end FourierStandardizedCover


end
end FourierBank
