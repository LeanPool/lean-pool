/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.ResetCode
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.GamblerLikelihood
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Ring

/-!
## Exact realization of a reset code

Conditional cylinder ratios are fair rational wagers when cylinder
masses are rational. Resetting multiplies the likelihoods of successive
chunks and leaves only one bounded residual contribution.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section



namespace Agafonov.Algthermo

open scoped BigOperators
noncomputable section

/-- Initial memory of a code begins the next fresh chunk. -/
def resetInitial {A : Type*} {K : ℕ} (hK : 0 < K) : ResetMemory A K := ⟨[],hK⟩

private def extendedCodeMass {A : Type*} (K : ℕ) (mass : List A → ℝ) (w : List A) : ℝ :=
  if w.length≤K then mass w else 1

private theorem extendedCodeMass_pos {A : Type*} (K : ℕ) (mass : List A → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w) (w : List A) :
    0<extendedCodeMass K mass w := by
  by_cases h : w.length≤K
  · simp only [extendedCodeMass,ite_eq_left h]
    exact positive _ h
  · simp [extendedCodeMass,h]

theorem codeWager_pos_memory {A : Type*} {K : ℕ} (mass : List A → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w) (q : ResetMemory A K) (a : A) :
    0<codeWager mass q.val a := by
  unfold codeWager
  exact div_pos (positive _ (by simpa using Nat.succ_le_of_lt q.property))
    (positive _ (Nat.le_of_lt q.property))

theorem base_mul_code_factor (b : ℕ) (hb : 0 < b) (a : Fin b) (z : ℝ) :
    (LetterDistribution.uniform b hb).prob a * ((b:ℝ)*z)=z := by
  change (b:ℝ)⁻¹*((b:ℝ)*z)=z
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb.ne'),one_mul]

/-- A bounded positive cylinder table, realized by the exact uniform
weighted gambler. The positive mass and extension law are used only
within a chunk. -/
def resetGambler {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin b) → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q) :
    WeightedGambler (LetterDistribution.uniform b hb) (ResetMemory (Fin b) K) where
  step := resetMemoryStep hK
  start := resetInitial hK
  factor q a := (b:ℝ)*codeWager mass q.val a
  factor_nonneg q a := mul_nonneg (Nat.cast_nonneg _) (codeWager_pos_memory mass positive q a).le
  fair q := by
    simp_rw [base_mul_code_factor]
    simp only [codeWager,div_eq_mul_inv,← Finset.sum_mul,consistent _ q.property,
      mul_inv_cancel₀ (positive _ (Nat.le_of_lt q.property)).ne']

@[simp] theorem resetGambler_wager {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin b) → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q)
    (q : ResetMemory (Fin b) K) (a : Fin b) :
    (resetGambler hb hK mass positive consistent).wager q a = codeWager mass q.val a := by
  exact base_mul_code_factor b hb a _

/-- Positive cylinder masses give positive reset-gambler multipliers. -/
theorem resetGambler_positive {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin b) → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q) :
    (resetGambler hb hK mass positive consistent).Positive :=
  fun q a => mul_pos (Nat.cast_pos.mpr hb) (codeWager_pos_memory mass positive q a)

/-- Real code coefficients can be supplied as exact rational values on
the finite cylinder table without any approximation in the realized wagers. -/
theorem resetGambler_rational {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin b) → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q)
    (rational : ∀ w, w.length ≤ K → ∃ r : ℚ, (r : ℝ) = mass w) :
    (resetGambler hb hK mass positive consistent).RationalWagers := by
  intro q a
  obtain ⟨r,R⟩ := rational q.val (Nat.le_of_lt q.property)
  obtain ⟨u,U⟩ := rational (q.val++[a]) (by simpa using Nat.succ_le_of_lt q.property)
  refine ⟨u/r,?_⟩
  rw [Rat.cast_div,U,R,resetGambler_wager]
  rfl

private theorem resetGambler_word_eq_product {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin
  b) → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q)
    (q : ResetMemory (Fin b) K) (w : List (Fin b)) :
    stateWordLaw (resetGambler hb hK mass positive consistent) q w =
      resetWagerProduct (extendedCodeMass K mass) hK q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [stateWordLaw, resetGambler_wager, resetWagerProduct]
    change codeWager mass q.val a *
       stateWordLaw (resetGambler hb hK mass positive consistent) (resetMemoryStep hK q a) w = _
    rw [ih]
    have qK : q.val.length≤K := Nat.le_of_lt q.property
    have uK : (q.val++[a]).length≤K := by simpa using Nat.succ_le_of_lt q.property
    simp only [codeWager,extendedCodeMass,ite_eq_left qK,ite_eq_left uK]

/-- Within one reset window, word likelihood is the ratio of final and initial cylinder masses. -/
theorem resetGambler_word_div {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin b) → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q)
    (q : ResetMemory (Fin b) K) (w : List (Fin b)) (inside : q.val.length + w.length ≤ K) :
    stateWordLaw (resetGambler hb hK mass positive consistent) q w =
      mass (q.val++w)/mass q.val := by
  rw [resetGambler_word_eq_product,
    resetWagerProduct_eq_div _ (extendedCodeMass_pos K mass positive) _ _ _ inside]
  have uK : (q.val++w).length≤K := by simpa using inside
  simp only [extendedCodeMass,ite_eq_left uK,ite_eq_left (Nat.le_of_lt q.property)]

private theorem resetGambler_after_full {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin b) →
  ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q)
    (q : ResetMemory (Fin b) K) (w : List (Fin b)) (full : q.val.length + w.length = K) :
    (resetGambler hb hK mass positive consistent).run q w=resetInitial hK := by
  induction w generalizing q with
  | nil =>
    have h := q.property
    simp only [List.length_nil,Nat.add_zero] at full
    omega
  | cons a w ih =>
    change (resetGambler hb hK mass positive consistent).run (resetMemoryStep hK q a) w = _
    cases w with
    | nil =>
      change resetMemoryStep hK q a = resetInitial hK
      have e : (q.val++[a]).length=K := by simpa using full
      have hn : ¬ (q.val ++ [a]).length < K := by omega
      exact dite_eq_right hn
    | cons a' w =>
      have enough : (q.val++[a]).length<K := by
        simp only [List.length_cons,List.length_nil,List.length_append] at full ⊢
        omega
      have hstep : resetMemoryStep hK q a = ⟨q.val ++ [a], enough⟩ := by
        exact dite_eq_left enough
      rw [hstep]
      apply ih
      simp only [List.length_append,List.length_cons,List.length_nil] at full ⊢
      omega

private theorem resetGambler_word_append {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin
  b) → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q)
    (q : ResetMemory (Fin b) K) (u v : List (Fin b)) :
    let G := resetGambler hb hK mass positive consistent
    stateWordLaw G q (u++v)=stateWordLaw G q u * stateWordLaw G (G.run q u) v := by
  have A := (resetGambler hb hK mass positive consistent).capital_append q u v
  simp only [stateWordLaw_eq_capital,LetterDistribution.wordMass_append,A]
  ring

/-- The exact consecutive-chunk likelihood, including the final
incomplete chunk and the possibility that it is empty. -/
theorem resetGambler_chunks {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin b) → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q)
    (normalized : mass [] = 1) (chunks : List (List (Fin b)))
    (full : ∀ w ∈ chunks, w.length = K) (tail : List (Fin b)) (short : tail.length ≤ K) :
    let G := resetGambler hb hK mass positive consistent
    stateWordLaw G G.start (chunks.flatten++tail)=(chunks.map mass).prod * mass tail := by
  let G := resetGambler hb hK mass positive consistent
  let init : ResetMemory (Fin b) K := resetInitial hK
  have fromStart (w : List (Fin b)) (W : w.length≤K) :
      stateWordLaw G init w=mass w := by
    have R := resetGambler_word_div hb hK mass positive consistent init w
      (by simpa [init,resetInitial] using W)
    simpa [init,resetInitial,normalized] using R
  change stateWordLaw G init (chunks.flatten++tail)=(chunks.map mass).prod * mass tail
  induction chunks with
  | nil => simpa using fromStart tail short
  | cons w chunks ih =>
    have W := full w (by simp)
    have C := ih (fun u hu=>full u (by simp [hu]))
    have ret : G.run init w=init :=
      resetGambler_after_full hb hK mass positive consistent init w
        (by simpa [init,resetInitial] using W)
    have append := resetGambler_word_append hb hK mass positive consistent init w
      (chunks.flatten++tail)
    simp only [List.flatten_cons,List.append_assoc,List.map_cons,List.prod_cons]
    rw [show stateWordLaw G init (w++(chunks.flatten++tail)) =
        stateWordLaw G init w * stateWordLaw G (G.run init w) (chunks.flatten++tail) from append,
      ret,fromStart w W.le,C,mul_assoc]

/-- The genuine reset strategy never loses all capital, even on a
word not drawn from the measure used to build its code. -/
theorem resetGambler_word_pos {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin b) → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q)
    (q : ResetMemory (Fin b) K) (w : List (Fin b)) :
    0<stateWordLaw (resetGambler hb hK mass positive consistent) q w := by
  induction w generalizing q with
  | nil => exact zero_lt_one
  | cons a w ih =>
    rw [stateWordLaw,resetGambler_wager]
    exact mul_pos (codeWager_pos_memory mass positive q a) (ih _)

/-- One constant bounds the loss from a final nonfull chunk of any word.
There is no dependence on the number of complete chunks. -/
theorem exists_reset_tail_log_bound {b K : ℕ} (mass : List (Fin b) → ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ w, w.length≤K → -C≤Real.log (mass w) := by
  let C : ℝ := ∑ q : ResetMemory (Fin b) (K+1), |Real.log (mass q.val)|
  refine ⟨C,Finset.sum_nonneg (fun _ _=>abs_nonneg _),?_⟩
  intro w bound
  let q : ResetMemory (Fin b) (K+1) := ⟨w,Nat.lt_succ_of_le bound⟩
  have H : |Real.log (mass w)|≤C :=
    Finset.single_le_sum (f:=fun u : ResetMemory (Fin b) (K+1) => |Real.log (mass u.val)|)
      (fun _ _=>abs_nonneg _) (Finset.mem_univ q)
  exact (abs_le.mp H).1

/-- The log likelihood of full reset chunks and a tail is the sum of their log masses. -/
theorem resetGambler_chunk_log {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin b) → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q)
    (normalized : mass [] = 1) (chunks : List (List (Fin b)))
    (full : ∀ w ∈ chunks, w.length = K) (tail : List (Fin b)) (short : tail.length ≤ K) :
    let G := resetGambler hb hK mass positive consistent
    Real.log (stateWordLaw G G.start (chunks.flatten++tail)) =
      (chunks.map (fun w=>Real.log (mass w))).sum + Real.log (mass tail) := by
  let G := resetGambler hb hK mass positive consistent
  have P : 0<(chunks.map mass).prod := by
    induction chunks with
    | nil => exact zero_lt_one
    | cons w chunks ih =>
      exact mul_pos (positive w (full w (List.mem_cons_self ..)).le)
        (ih (fun u h=>full u (List.mem_cons_of_mem _ h)))
  have L : Real.log (chunks.map mass).prod =
      (chunks.map (fun w=>Real.log (mass w))).sum := by
    induction chunks with
    | nil => simp
    | cons w chunks ih =>
      have head := positive w (full w (List.mem_cons_self ..)).le
      have tail : 0<(chunks.map mass).prod := by
        have T : 0<mass w * (chunks.map mass).prod := P
        exact pos_of_mul_pos_right T head.le
      simp only [List.map_cons,List.prod_cons,List.sum_cons]
      rw [Real.log_mul head.ne' tail.ne']
      exact congrArg (fun x=>Real.log (mass w)+x)
        (ih (fun u h=>full u (List.mem_cons_of_mem _ h)) tail)
  have M : stateWordLaw G G.start (chunks.flatten++tail) =
      (chunks.map mass).prod * mass tail :=
    resetGambler_chunks hb hK mass positive consistent normalized chunks full tail short
  change Real.log (stateWordLaw G G.start (chunks.flatten++tail))=_
  rw [M, Real.log_mul P.ne' (positive tail short).ne',L]

/-- The uniform-source log gale is the word log likelihood plus the scaled alphabet log mass. -/
theorem resetGambler_gale_log {b K : ℕ} (hb : 0 < b) (hK : 0 < K) (mass : List (Fin b) → ℝ)
    (positive : ∀ w, w.length ≤ K → 0 < mass w)
    (consistent : ∀ q, q.length < K → (∑ a, mass (q ++ [a])) = mass q)
    (q : ResetMemory (Fin b) K) (w : List (Fin b)) (s : ℝ) :
    let G := resetGambler hb hK mass positive consistent
    Real.log (G.galeValue s q w) =
      s*(w.length:ℝ)*Real.log (b:ℝ) + Real.log (stateWordLaw G q w) := by
  let G := resetGambler hb hK mass positive consistent
  let W := (LetterDistribution.uniform b hb).wordMass w
  have wPos : 0<W := by
    dsimp only [W]
    rw [LetterDistribution.uniform_wordMass]
    exact inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hb) _)
  have cPos : 0<G.capital q w := by
    have H := resetGambler_word_pos hb hK mass positive consistent q w
    rw [stateWordLaw_eq_capital] at H
    exact pos_of_mul_pos_right H wPos.le
  have wLog : Real.log W = -((w.length:ℝ)*Real.log (b:ℝ)) := by
    dsimp only [W]
    rw [LetterDistribution.uniform_wordMass,Real.log_inv,Real.log_pow]
  change Real.log (W^(1-s)*G.capital q w) = _
  rw [Real.log_mul (Real.rpow_pos_of_pos wPos _).ne' cPos.ne',
    Real.log_rpow wPos,stateWordLaw_eq_capital,Real.log_mul wPos.ne' cPos.ne']
  rw [wLog]
  ring

end
end Agafonov.Algthermo
