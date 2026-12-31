/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierDiagonalSelfCharge
public import LeanPool.BeurlingHelson.FourierStandardizedHistory

/-! # Restriction of witnesses to positive-weight support -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierStandardizedSelfCharge
open MeasureTheory WeakVarianceCore WeakMeasureCore FourierMeasureTransfer FourierStrongComposition
open FourierDiagonalCovariance FourierDiagonalMixture FourierStandardizedHistory
open FourierDiagonalRoot FourierDiagonalSelfCharge FourierRootMixture FourierMaskList
    FourierActualM10
open FourierSmoothSelfCharge FourierMeasureSelfCharge
open scoped BigOperators

section Restriction
variable {τ : Type} [Fintype τ]

theorem sum_positive_support {R : Type*} [AddCommMonoid R] (p : τ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (F : τ → R) (hF : ∀ t, p t = 0 → F t = 0) :
    (∑ t : {j // 0<p j},F t.val) = ∑ t,F t := by
  classical
  have hsub := (Finset.univ.filter (fun j=>0<p j)).sum_subtype (p:=fun j=>0<p j) (F:=inferInstance)
      (by simp) F
  rw [←hsub]
  exact Finset.sum_filter_of_ne (fun t _ hne=>by
    have hh : p t≠0:=fun h=>hne (hF t h)
    exact lt_of_le_of_ne (hp t) (Ne.symm hh))

theorem support_mean (p : τ → ℝ) (hp : ∀ t, 0 ≤ p t) (z : τ → ℂ) :
    cmean (fun t : {j // 0<p j}=>p t.val) (fun t=>z t.val)=cmean p z := by
  unfold cmean
  exact sum_positive_support p hp (fun t=>(p t:ℂ)*z t) (fun t h=>by simp [h])

theorem support_variance (p : τ → ℝ) (hp : ∀ t, 0 ≤ p t) (z : τ → ℂ) :
    variance (fun t : {j // 0<p j}=>p t.val) (fun t=>z t.val)=variance p z := by
  unfold variance
  rw [support_mean p hp z]
  exact sum_positive_support p hp (fun t=>p t*Complex.normSq (z t-cmean p z)) (fun t h=>by simp [h])

theorem support_diag {X : Type*} [MeasurableSpace X] (ν : Measure X) (p : τ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (a : τ → X → ℂ) (k e : ℝ)
    (h : diagBound ν p a (varianceWeight p a k e)) :
    diagBound ν (fun t : {j // 0<p j}=>p t.val) (fun t=>a t.val)
      (varianceWeight (fun t : {j // 0<p j}=>p t.val) (fun t=>a t.val) k e) := by
  intro f hf hb
  have he : varianceWeight (fun t : {j // 0<p j}=>p t.val) (fun t=>a t.val) k e=
      varianceWeight p a k e:=by
    funext x
    unfold varianceWeight pointVar WeakMeasureCore.pointwiseVariance
    rw [support_variance p hp (fun t=>a t x)]
  rw [support_variance p hp (fun t=>mlin ν f (a t)),he]
  exact h f hf hb

end Restriction

section Row
variable {τ ι : Type} [Fintype τ] [Fintype ι]

theorem real_pointVar_eq (p : τ → ℝ) (w : τ → ℝ → ℝ) (hp1 : ∑ t, p t = 1) (x : ℝ) :
    pointVar p (fun t x=>(w t x:ℂ)) x=primitiveVariance p w x := by
  rw [pointVar_second p _ hp1]
  have hm : vecMean p (fun t x=>(w t x:ℂ)) x=(meanMask p w x:ℂ):=by
    unfold vecMean cmean meanMask weightedMaskMean
    push_cast
    rfl
  rw [hm]
  unfold primitiveVariance pairMean
  simp only [Complex.norm_real,Real.norm_eq_abs]
  simp_rw [sq_abs]
  simp only [pow_two,mul_assoc]

theorem std_row_self_charge (ν : Measure ℝ) [IsFiniteMeasure ν] (M lam ε : ℝ)
    (hM : 0 < M) (hlam : 0 ≤ lam) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hν : ν.real Set.univ ≤ M)
    (e : MaskRow) (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ)
    (hd : 0 < m8delta M) (hclip : (e.level : ℝ) * ε ≤ m8delta M)
    (h : StdRowWitness ν M lam ε e p q s) :
    rowNovelty ν M e e≤3*M^2*Real.sqrt (m8delta M)+4*M*Real.sqrt (2*lam) := by
  classical
  let T : Type:={t : τ // 0<p t}
  let P : T→ℝ:=fun t=>p t.val
  let Q : T→ι→ℝ:=fun t=>q t.val
  let S : T→ι→ℝ:=fun t=>s t.val
  have hP : ∀ t,0<P t:=fun t=>t.property
  have hP1 : ∑ t,P t=1:=(sum_positive_support p h.pnon p (fun _ h=>h)).trans h.psum
  have hprim (t : T) : diagBound ν (Q t) (fun i=>χ (S t i))
      (diagWeight (Q t) (fun i=>χ (S t i)) (lam/M) ε):=by
    have hh:=h.primitive t.val
    rwa [unit_varianceWeight_eq _ _ _ _ (h.qsum t.val) (fun _ _=>χ_norm _ _)] at hh
  have hCov := support_diag ν p h.pnon (primitiveValues q s) (lam/M) ((e.level:ℝ)*ε) h.diag
  have hFamily : (fun t : T=>primitiveValues q s t.val)=
      (fun t x=>((‖witnessMean (Q t) (S t) x‖^2:ℝ):ℂ)):=by
    funext t x
    unfold primitiveValues Q S
    push_cast
    rfl
  change diagBound ν P (fun t=>primitiveValues q s t.val)
    (varianceWeight P (fun t=>primitiveValues q s t.val) (lam/M) ((e.level:ℝ)*ε)) at hCov
  rw [hFamily] at hCov
  have hW : varianceWeight P (fun t x=>((‖witnessMean (Q t) (S t) x‖^2:ℝ):ℂ))
      (lam/M) ((e.level:ℝ)*ε)=
      fun x=>lam/M*(primitiveVariance P (fun t x=>‖witnessMean (Q t) (S t) x‖^2)
          x+(e.level:ℝ)*ε):=by
    funext x
    unfold varianceWeight
    rw [real_pointVar_eq P _ hP1 x]
  rw [hW] at hCov
  have hh:=actual_diagonal_self_charge ν P Q S (m8delta M) ε ((e.level:ℝ)*ε) lam M
    hP hP1 hd hclip hε hε1 hlam hM hν (fun t=>h.qnon t.val) (fun t=>h.qsum t.val) hprim hCov
  have hmean : meanMask P (fun t x=>‖witnessMean (Q t) (S t) x‖^2)=e.mask:=by
    funext x
    unfold meanMask weightedMaskMean P Q S
    have heq := sum_positive_support p h.pnon (fun t=>p t*‖witnessMean (q t) (s t) x‖^2)
      (fun t hp=>by simp [hp])
    rw [heq]
    exact congrArg (fun f : ℝ→ℝ=>f x) h.mask
  dsimp only at hh
  rw [hmean] at hh
  exact hh

end Row

end FourierStandardizedSelfCharge

end
end FourierBank
