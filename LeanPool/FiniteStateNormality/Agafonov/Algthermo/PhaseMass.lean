/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A single phase of a finite block code

Complete blocks at one offset are read by the block code. Uncovered
letters are uniform. Summing over completions realizes the letter cylinders
even when the last observed block is incomplete.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section


namespace Agafonov.Algthermo
open scoped BigOperators
noncomputable section

/-- Splitting a word at its exact length boundary. -/
def splitLetterWord (A : Type*) (p q : ℕ) :
    (Fin (p+q)→A) ≃ ((Fin p→A) × (Fin q→A)) where
  toFun w := (fun i=>w (Fin.castAdd q i),fun i=>w (Fin.natAdd p i))
  invFun w := Fin.addCases w.1 w.2
  left_inv w := by
    funext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simp
    · simp
  right_inv w := by ext i <;> simp

/-- Consecutive groups in increasing position, ordered by block then by
position inside the block. -/
def groupLetterWord (A : Type*) (m k : ℕ) :
    (Fin (k*m)→A) ≃ (Fin k→Fin m→A) where
  toFun w := fun i j=>w (finProdFinEquiv (i,j))
  invFun w := fun i=>w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv w := by
    funext i
    change w (finProdFinEquiv (finProdFinEquiv.symm i))=w i
    rw [Equiv.apply_symm_apply]
  right_inv w := by funext i j; simp

/-- The full word has r unused letters, k successive m-blocks, and t
unused final letters. The outer word uses no wraparound. -/
def phaseWordEquiv (A : Type*) (r m k t : ℕ) :
    (Fin (r+k*m+t)→A) ≃ (((Fin r→A) × (Fin k→Fin m→A)) × (Fin t→A)) :=
  (splitLetterWord A (r+k*m) t).trans
    (((splitLetterWord A r (k*m)).trans
      ((Equiv.refl _).prodCongr (groupLetterWord A m k))).prodCongr (Equiv.refl _))

/-- The complete blocks of a word after its initial offset. -/
def phaseBlocks {A : Type*} {r m k t : ℕ} (w : Fin (r + k * m + t) → A) : Fin k→Fin m→A :=
  (phaseWordEquiv A r m k t w).1.2

/-- A phase block reads the letter at the offset plus its block and internal indices. -/
theorem phaseBlocks_eq {A : Type*} {r m k t : ℕ} (w : Fin (r + k * m + t) → A)
    (i : Fin k) (j : Fin m) :
    phaseBlocks (r:=r) (m:=m) (k:=k) (t:=t) w i j =
      w ⟨r+i.val*m+j.val,by
        have a : i.val*m+j.val < k*m := by
          have h := (finProdFinEquiv (i,j)).isLt
          change j.val+m*i.val<k*m at h
          rw [Nat.mul_comm m i.val] at h
          omega
        omega⟩ := by
  unfold phaseBlocks phaseWordEquiv
  apply congrArg w
  apply Fin.ext
  change r+(j.val+m*i.val)=r+i.val*m+j.val
  rw [Nat.mul_comm m i.val]
  omega

/-- A one-phase block law on complete words. The two uniform factors
charge all uncovered letters, including the trailing overhang. -/
def phaseLikelihood {b r m k t : ℕ} (P : (Fin k → Fin m → Fin b) → ℝ)
    (w : Fin (r + k * m + t) → Fin b) : ℝ :=
  ((b:ℝ)^r)⁻¹ * P (phaseBlocks (r:=r) (m:=m) (k:=k) (t:=t) w) * ((b:ℝ)^t)⁻¹

/-- Positive block likelihoods and uniform uncovered letters give positive word likelihoods. -/
theorem phaseLikelihood_pos {b r m k t : ℕ} (hb : 0 < b)
    (P : (Fin k → Fin m → Fin b) → ℝ) (positive : ∀ w, 0 < P w)
    (w : Fin (r + k * m + t) → Fin b) :
    0<phaseLikelihood (r:=r) (t:=t) P w := by
  unfold phaseLikelihood
  have B : (0:ℝ)<(b:ℝ) := Nat.cast_pos.mpr hb
  exact mul_pos (mul_pos (inv_pos.mpr (pow_pos B _)) (positive _))
    (inv_pos.mpr (pow_pos B _))

/-- Adding uniform uncovered letters preserves normalization of the block likelihood. -/
theorem phaseLikelihood_sum {b r m k t : ℕ} (hb : 0 < b)
    (P : (Fin k → Fin m → Fin b) → ℝ) (normalized : ∑ w, P w = 1) :
    ∑ w : Fin (r+k*m+t)→Fin b, phaseLikelihood (r:=r) (t:=t) P w=1 := by
  classical
  let e := phaseWordEquiv (Fin b) r m k t
  rw [← e.symm.sum_comp]
  have Eval (p : ((Fin r→Fin b)×(Fin k→Fin m→Fin b))×(Fin t→Fin b)) :
      phaseLikelihood (r:=r) (t:=t) P (e.symm p) =
        ((b:ℝ)^r)⁻¹*P p.1.2*((b:ℝ)^t)⁻¹ := by
    unfold phaseLikelihood phaseBlocks
    change ((b:ℝ)^r)⁻¹*P (e (e.symm p)).1.2*((b:ℝ)^t)⁻¹=_
    rw [Equiv.apply_symm_apply]
  simp_rw [Eval]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have B : (b:ℝ)≠0 := Nat.cast_ne_zero.mpr hb.ne'
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_pi_const,Fintype.card_fin,Nat.cast_pow]
  have part (x : Fin k→Fin m→Fin b) :
      (b:ℝ)^t * (((b:ℝ)^r)⁻¹ * P x * ((b:ℝ)^t)⁻¹) =
        ((b:ℝ)^t * ((b:ℝ)^r)⁻¹ * ((b:ℝ)^t)⁻¹) * P x := by ring
  simp_rw [part]
  rw [← Finset.mul_sum,normalized,mul_one]
  calc
    _ = ((b:ℝ)^r*((b:ℝ)^r)⁻¹) * ((b:ℝ)^t*((b:ℝ)^t)⁻¹) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ (pow_ne_zero _ B),mul_inv_cancel₀ (pow_ne_zero _ B),mul_one]

/-- Rational block likelihoods give rational word likelihoods. -/
theorem phaseLikelihood_rational {b r m k t : ℕ}
    (P : (Fin k → Fin m → Fin b) → ℝ) (rat : ∀ w, ∃ q : ℚ, (q : ℝ) = P w)
    (w : Fin (r + k * m + t) → Fin b) :
    ∃ a : ℚ, (a:ℝ)=phaseLikelihood (r:=r) (t:=t) P w := by
  obtain ⟨q,Q⟩ := rat (phaseBlocks (r:=r) (m:=m) (k:=k) (t:=t) w)
  refine ⟨((b^r:ℕ):ℚ)⁻¹*q*((b^t:ℕ):ℚ)⁻¹,?_⟩
  simp [phaseLikelihood,Q,Rat.cast_pow]

/-- Marginalize over all length-K completions. The definition allows
zero outside the finite horizon; only cylinders at lengths ≤K are used. -/
def completionMass {A : Type*} [Fintype A] {K : ℕ}
    (D : (Fin K → A) → ℝ) (w : List A) : ℝ := by
  classical
  exact ∑ v, if (List.ofFn v).take w.length=w then D v else 0

/-- Summing completions of the empty word gives the total mass, equal to one. -/
theorem completionMass_empty {A : Type*} [Fintype A] {K : ℕ}
    (D : (Fin K → A) → ℝ) (hD : ∑ v, D v = 1) : completionMass D []=1 := by
  simp [completionMass,hD]

/-- A full-length word has exactly its prescribed mass under completion summation. -/
theorem completionMass_full {A : Type*} [Fintype A] {K : ℕ}
    (D : (Fin K → A) → ℝ) (w : Fin K → A) : completionMass D (List.ofFn w)=D w := by
  classical
  unfold completionMass
  simp only [List.length_ofFn]
  have Eq (v : Fin K→A) :
      (List.ofFn v).take K=List.ofFn w ↔ v=w := by
    have E : (List.ofFn v).take K=List.ofFn v := by simp
    rw [E,List.ofFn_injective.eq_iff]
  simp [Eq]

/-- Exact extension consistency even through a partial block. On each
complete word exactly one next letter is selected, if any. -/
theorem completionMass_consistent {A : Type*} [Fintype A] {K : ℕ}
    (D : (Fin K → A) → ℝ) (q : List A) (below : q.length < K) :
    (∑ a, completionMass D (q++[a]))=completionMass D q := by
  classical
  unfold completionMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have inside : q.length<(List.ofFn v).length := by simpa using below
  have E (a : A) : (List.ofFn v).take (q++[a]).length=q++[a] ↔
      (List.ofFn v).take q.length=q ∧ (List.ofFn v)[q.length]=a := by
    rw [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem inside]
    constructor
    · intro L
      have len : ((List.ofFn v).take q.length).length=q.length := by
        rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt inside)]
      obtain ⟨A,B⟩ := List.append_inj L len
      exact ⟨A,List.singleton_inj.mp B⟩
    · rintro ⟨A,B⟩
      rw [A,B]
  simp_rw [E]
  by_cases h : (List.ofFn v).take q.length=q
  · simp only [h,true_and,ite_true]
    rw [Finset.sum_eq_single ((List.ofFn v)[q.length])]
    · simp
    · intro a _ ne
      exact ite_eq_right ne.symm
    · simp
  · simp [h]

/-- Every word within the horizon has positive completion mass when all full words do. -/
theorem completionMass_pos {A : Type*} [Fintype A] {K : ℕ}
    (D : (Fin K → A) → ℝ) (positive : ∀ v, 0 < D v) (a₀ : A)
    (q : List A) (within : q.length ≤ K) :
    0<completionMass D q := by
  classical
  let extWord := q++List.replicate (K-q.length) a₀
  have length : extWord.length=K := by
    simp only [extWord,List.length_append,List.length_replicate]
    omega
  let w : Fin K→A := fun j=>extWord.get (Fin.cast length.symm j)
  have listed : List.ofFn w=extWord := by
    apply List.ext_getElem (by simp [length])
    intro i _ hi
    simp only [List.getElem_ofFn,w,Fin.val_cast,List.get_eq_getElem]
  have hit : (List.ofFn w).take q.length=q := by
    rw [listed]
    exact List.take_append_length
  unfold completionMass
  apply Finset.sum_pos'
  · intro v _
    split
    · exact (positive v).le
    · exact le_rfl
  · exact ⟨w,Finset.mem_univ _,by simpa only [hit,ite_true] using positive w⟩

/-- Finite summation over completions preserves rationality of masses. -/
theorem completionMass_rational {A : Type*} [Fintype A] {K : ℕ}
    (D : (Fin K → A) → ℝ) (rational : ∀ v, ∃ q : ℚ, (q : ℝ) = D v) (w : List A) :
    ∃ q : ℚ, (q:ℝ)=completionMass D w := by
  classical
  let f : (Fin K→A)→ℚ := fun v=>Classical.choose (rational v)
  refine ⟨∑ v, if (List.ofFn v).take w.length=w then f v else 0,?_⟩
  unfold completionMass
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  split
  · exact Classical.choose_spec (rational v)
  · exact Rat.cast_zero

/-- The common horizon with k full groups at each of the m phases. -/
def phaseHorizon (m k : ℕ) : ℕ := k*m+(m-1)

theorem phaseLayoutEq {m : ℕ} (phase : Fin m) (k : ℕ) :
    phase.val+k*m+(m-1-phase.val)=phaseHorizon m k := by
  unfold phaseHorizon
  have H := phase.isLt
  omega

/-- Reindex an input window into its initial phase, complete blocks, and final phase. -/
def commonPhaseWord {b m : ℕ} (phase : Fin m) (k : ℕ) :
    (Fin (phaseHorizon m k)→Fin b) ≃ (Fin (phase.val+k*m+(m-1-phase.val))→Fin b) :=
  (finCongr (phaseLayoutEq phase k).symm).arrowCongr (Equiv.refl _)

/-- The complete blocks at a chosen offset within the common phase horizon. -/
def commonPhaseBlocks {b m k : ℕ} (phase : Fin m)
    (w : Fin (phaseHorizon m k) → Fin b) : Fin k→Fin m→Fin b :=
  phaseBlocks (r:=phase.val) (k:=k) (m:=m) (t:=m-1-phase.val) (commonPhaseWord phase k w)

/-- Blocks at the common horizon read the letters at their absolute offset positions. -/
theorem commonPhaseBlocks_eq {b m k : ℕ} (phase : Fin m)
    (w : Fin (phaseHorizon m k) → Fin b) (i : Fin k) (j : Fin m) :
    commonPhaseBlocks phase w i j =
      w ⟨phase.val+i.val*m+j.val,by
        have h := (finProdFinEquiv (i,j)).isLt
        change j.val+m*i.val<k*m at h
        rw [Nat.mul_comm m i.val] at h
        have R := phase.isLt
        unfold phaseHorizon
        omega⟩ := by
  unfold commonPhaseBlocks
  rw [phaseBlocks_eq]
  rfl

/-- The phase's complete-word likelihood, on the common horizon. -/
def commonPhaseLikelihood {b m k : ℕ} (P : (Fin k → Fin m → Fin b) → ℝ)
    (phase : Fin m) (w : Fin (phaseHorizon m k) → Fin b) : ℝ :=
  phaseLikelihood (r:=phase.val) (m:=m) (k:=k) (t:=m-1-phase.val) P (commonPhaseWord phase k w)

/-- Each phase likelihood at the common horizon is positive. -/
theorem commonPhaseLikelihood_pos {b m k : ℕ} (hb : 0 < b)
    (P : (Fin k → Fin m → Fin b) → ℝ) (positive : ∀ w, 0 < P w)
    (phase : Fin m) (w : Fin (phaseHorizon m k) → Fin b) :
    0<commonPhaseLikelihood P phase w :=
  phaseLikelihood_pos hb P positive _

/-- Each phase likelihood at the common horizon sums to one. -/
theorem commonPhaseLikelihood_sum {b m k : ℕ} (hb : 0 < b)
    (P : (Fin k → Fin m → Fin b) → ℝ) (normalized : ∑ w, P w = 1)
    (phase : Fin m) : ∑ w,commonPhaseLikelihood P phase w=1 := by
  unfold commonPhaseLikelihood
  rw [(commonPhaseWord (b:=b) phase k).sum_comp]
  exact phaseLikelihood_sum (r:=phase.val) (t:=m-1-phase.val) hb P normalized

/-- Rational block laws give rational phase likelihoods at the common horizon. -/
theorem commonPhaseLikelihood_rational {b m k : ℕ}
    (P : (Fin k → Fin m → Fin b) → ℝ) (rat : ∀ w, ∃ q : ℚ, (q : ℝ) = P w)
    (phase : Fin m) (w : Fin (phaseHorizon m k) → Fin b) :
    ∃ q : ℚ,(q:ℝ)=commonPhaseLikelihood P phase w :=
  phaseLikelihood_rational P rat _

/-- The phase log likelihood is the block log likelihood minus the uniform cost of uncovered
  letters. -/
theorem commonPhaseLikelihood_log {b m k : ℕ} (hb : 0 < b)
    (P : (Fin k → Fin m → Fin b) → ℝ) (positive : ∀ w, 0 < P w)
    (phase : Fin m) (w : Fin (phaseHorizon m k) → Fin b) :
    Real.log (commonPhaseLikelihood P phase w) =
      Real.log (P (commonPhaseBlocks phase w)) - ((m-1:ℕ):ℝ)*Real.log (b:ℝ) := by
  let t := m-1-phase.val
  have B : (0:ℝ)<(b:ℝ) := Nat.cast_pos.mpr hb
  have W := (positive (commonPhaseBlocks phase w)).ne'
  have R : (((b:ℝ)^phase.val)⁻¹)≠0 := inv_ne_zero (pow_ne_zero _ B.ne')
  have T : (((b:ℝ)^t)⁻¹)≠0 := inv_ne_zero (pow_ne_zero _ B.ne')
  change Real.log (((b:ℝ)^phase.val)⁻¹ * P (commonPhaseBlocks phase w) * ((b:ℝ)^t)⁻¹) = _
  rw [Real.log_mul (mul_ne_zero R W) T,Real.log_mul R W,Real.log_inv,Real.log_inv,
    Real.log_pow,Real.log_pow]
  have sumNat : phase.val+t=m-1 := by
    have H := phase.isLt
    unfold t
    omega
  have sumReal : (phase.val:ℝ)+(t:ℝ)=((m-1:ℕ):ℝ) := by exact_mod_cast sumNat
  rw [← sumReal]
  ring

/-- Mixing every phase lets each chunk choose its strongest phase at
cost log m without changing the state machine on future chunks. -/
def phaseMixture {b m k : ℕ} (P : (Fin k → Fin m → Fin b) → ℝ)
    (w : Fin (phaseHorizon m k) → Fin b) : ℝ :=
  (∑ phase : Fin m, commonPhaseLikelihood P phase w)/(m:ℝ)

/-- The average of the positive phase likelihoods is positive. -/
theorem phaseMixture_pos {b m k : ℕ} (hb : 0 < b) (hm : 0 < m)
    (P : (Fin k → Fin m → Fin b) → ℝ) (positive : ∀ w, 0 < P w)
    (w : Fin (phaseHorizon m k) → Fin b) : 0<phaseMixture P w := by
  unfold phaseMixture
  apply div_pos _ (Nat.cast_pos.mpr hm)
  exact Finset.sum_pos' (fun r _ => (commonPhaseLikelihood_pos hb P positive r w).le)
    ⟨⟨0,hm⟩,Finset.mem_univ _,commonPhaseLikelihood_pos hb P positive _ w⟩

/-- Averaging normalized phase likelihoods gives a normalized word law. -/
theorem phaseMixture_sum {b m k : ℕ} (hb : 0 < b) (hm : 0 < m)
    (P : (Fin k → Fin m → Fin b) → ℝ) (normalized : ∑ w, P w = 1) :
    ∑ w,phaseMixture P w=1 := by
  unfold phaseMixture
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [commonPhaseLikelihood_sum hb P normalized,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,mul_inv_cancel₀ (show (m:ℝ)≠0 from Nat.cast_ne_zero.mpr
      hm.ne')]

/-- A finite average of rational phase likelihoods is rational. -/
theorem phaseMixture_rational {b m k : ℕ} (P : (Fin k → Fin m → Fin b) → ℝ)
    (rational : ∀ w, ∃ q : ℚ, (q : ℝ) = P w) (w : Fin (phaseHorizon m k) → Fin b) :
    ∃ q : ℚ, (q:ℝ)=phaseMixture P w := by
  let f : Fin m→ℚ := fun phase=>Classical.choose (commonPhaseLikelihood_rational P rational phase w)
  refine ⟨(∑ phase,f phase)/(m:ℚ),?_⟩
  unfold phaseMixture
  rw [Rat.cast_div,Rat.cast_sum,Rat.cast_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro phase _
  exact Classical.choose_spec (commonPhaseLikelihood_rational P rational phase w)

/-- The phase-mixture log likelihood dominates any phase log likelihood minus `log m`. -/
theorem phaseMixture_log_ge {b m k : ℕ} (hb : 0 < b) (hm : 0 < m)
    (P : (Fin k → Fin m → Fin b) → ℝ) (positive : ∀ w, 0 < P w)
    (phase : Fin m) (w : Fin (phaseHorizon m k) → Fin b) :
    Real.log (P (commonPhaseBlocks phase w)) - ((m-1:ℕ):ℝ)*Real.log (b:ℝ) -
      Real.log (m:ℝ) ≤ Real.log (phaseMixture P w) := by
  have P₀ := commonPhaseLikelihood_pos hb P positive phase w
  have M : (0:ℝ)<(m:ℝ) := Nat.cast_pos.mpr hm
  have L : commonPhaseLikelihood P phase w/(m:ℝ) ≤ phaseMixture P w := by
    unfold phaseMixture
    apply div_le_div_of_nonneg_right _ M.le
    exact Finset.single_le_sum (fun r _=>(commonPhaseLikelihood_pos hb P positive r w).le)
      (Finset.mem_univ phase)
  have H := Real.log_le_log (div_pos P₀ M) L
  rwa [Real.log_div P₀.ne' M.ne', commonPhaseLikelihood_log hb P positive phase w] at H

/-- At the common horizon, every sliding start before k*m has one
phase and one complete-block position in that phase. -/
theorem phase_cover_start {m k : ℕ} (hm : 0 < m) (i : ℕ) (inside : i < k * m) :
    ∃ q : Fin k, ∃ r : Fin m, q.val*m+r.val=i := by
  refine ⟨⟨i/m,(Nat.div_lt_iff_lt_mul hm).mpr inside⟩,⟨i%m,Nat.mod_lt i hm⟩,?_⟩
  change (i/m)*m+i%m=i
  rw [Nat.mul_comm]
  exact Nat.div_add_mod i m

/-- Cylinder table with the common finite horizon. -/
def phaseCylinder {b m k : ℕ} (P : (Fin k → Fin m → Fin b) → ℝ)
    (q : List (Fin b)) : ℝ :=
  completionMass (phaseMixture P) q

/-- The phase cylinder assigns mass one to the empty word. -/
theorem phaseCylinder_empty {b m k : ℕ} (hb : 0 < b) (hm : 0 < m)
    (P : (Fin k → Fin m → Fin b) → ℝ) (norm : ∑ w, P w = 1) : phaseCylinder P []=1 :=
  completionMass_empty _ (phaseMixture_sum hb hm P norm)

/-- Summing one-letter extensions recovers the cylinder mass before the phase horizon. -/
theorem phaseCylinder_consistent {b m k : ℕ} (P : (Fin k → Fin m → Fin b) → ℝ)
    (q : List (Fin b)) (inside : q.length < phaseHorizon m k) :
    (∑ a,phaseCylinder P (q++[a]))=phaseCylinder P q :=
  completionMass_consistent _ q inside

/-- Every word within the phase horizon has positive cylinder mass. -/
theorem phaseCylinder_pos {b m k : ℕ} (hb : 0 < b) (hm : 0 < m)
    (P : (Fin k → Fin m → Fin b) → ℝ) (positive : ∀ w, 0 < P w)
    (q : List (Fin b)) (inside : q.length ≤ phaseHorizon m k) :
    0<phaseCylinder P q :=
  completionMass_pos _ (phaseMixture_pos hb hm P positive) (⟨0,hb⟩ : Fin b) q inside

/-- Rational block likelihoods give rational cylinder masses. -/
theorem phaseCylinder_rational {b m k : ℕ} (P : (Fin k → Fin m → Fin b) → ℝ)
    (rational : ∀ w, ∃ r : ℚ, (r : ℝ) = P w) (q : List (Fin b)) :
    ∃ r : ℚ,(r:ℝ)=phaseCylinder P q :=
  completionMass_rational _ (phaseMixture_rational P rational) q

@[simp] theorem phaseCylinder_full {b m k : ℕ} (P : (Fin k → Fin m → Fin b) → ℝ)
    (w : Fin (phaseHorizon m k) → Fin b) :
    phaseCylinder P (List.ofFn w)=phaseMixture P w :=
  completionMass_full _ w

end
end Agafonov.Algthermo
