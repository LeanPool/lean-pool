/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformBarringtonWords

/-!
# Random access to padded Barrington instructions

Holzer (2002), Theorems 5(2) and 8. A block digit and a local offset
select one child. An inverse block reflects its offset and inverts
the returned instruction; no explicit padded list is built.
-/

@[expose] public section


namespace Agafonov.Holzer

/-- The one-child block selector; the other seven blocks are identities. -/
def uniformBarringtonNegAt {n : ℕ} (b r : ℕ)
    (P : ℕ → BarringtonInstruction n) : BarringtonInstruction n :=
  if b=0 then P r else uniformBarringtonIdentity

/-- The four active conjunction blocks, with reversed indices for
the two inverse words (Barrington's commutator construction). -/
def uniformBarringtonAndAt {n : ℕ} (L b r : ℕ)
    (P Q : ℕ → BarringtonInstruction n) : BarringtonInstruction n :=
  match b with
  | 0 => P r
  | 1 => Q r
  | 2 => barringtonInstructionInv (P (L-1-r))
  | 3 => barringtonInstructionInv (Q (L-1-r))
  | _ => uniformBarringtonIdentity

/-- The disjunction starts with the explicit target, then the inverse
commutator blocks in execution order (Holzer, Theorem 5(2)). -/
def uniformBarringtonOrAt {n : ℕ} (a : BarringtonPerm) (L b r : ℕ)
    (P Q : ℕ → BarringtonInstruction n) : BarringtonInstruction n :=
  match b with
  | 0 => if r=0 then .fixedPermutation (barringtonTarget a) else uniformBarringtonIdentity
  | 1 => Q r
  | 2 => P r
  | 3 => barringtonInstructionInv (Q (L-1-r))
  | 4 => barringtonInstructionInv (P (L-1-r))
  | _ => uniformBarringtonIdentity

/-- Pure single-branch random access. The fuel, not formula depth,
determines the base-eight block size. The contract is for indices
strictly less than 8^fuel; other inputs require no list access. -/
def uniformBarringtonInstrAt {n : ℕ} (f : HolzerFormula n) :
    ℕ → BarringtonPerm → Bool → ℕ → BarringtonInstruction n
  | 0, a, e, j =>
      if j=0 then uniformBarringtonLeafInstruction f a e else uniformBarringtonIdentity
  | h+1, a, e, j =>
      let L := (8 : ℕ)^h
      let b := j/L
      let r := j%L
      match f with
      | .const _ =>
          if j=0 then uniformBarringtonLeafInstruction f a e else uniformBarringtonIdentity
      | .var _ =>
          if j=0 then uniformBarringtonLeafInstruction f a e else uniformBarringtonIdentity
      | .neg g =>
          uniformBarringtonNegAt b r (fun k => uniformBarringtonInstrAt g h a (!e) k)
      | .conj g k =>
          if e then
            uniformBarringtonOrAt a L b r
              (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) (!e) t)
              (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) (!e) t)
          else
            uniformBarringtonAndAt L b r
              (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) e t)
              (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) e t)
      | .disj g k =>
          if e then
            uniformBarringtonAndAt L b r
              (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) e t)
              (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) e t)
          else
            uniformBarringtonOrAt a L b r
              (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) (!e) t)
              (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) (!e) t)
termination_by h _ _ _ => h

private theorem barrington_digit_cases {L j : ℕ} (hL : 0 < L) (hj : j < 8 * L) :
    j/L=0 ∨ j/L=1 ∨ j/L=2 ∨ j/L=3 ∨ j/L=4 ∨ j/L=5 ∨ j/L=6 ∨ j/L=7 := by
  have hb : j/L<8 := (Nat.div_lt_iff_lt_mul hL).mpr hj
  have digit (b : ℕ) (h : b<8) :
      b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by
    clear hb hj hL
    omega
  exact digit (j/L) hb

private theorem barrington_eight_get {n : ℕ}
    (A B C D E F G H : List (BarringtonInstruction n)) {L j : ℕ}
    (hA : A.length = L) (hB : B.length = L) (hC : C.length = L) (hD : D.length = L)
    (hE : E.length = L) (hF : F.length = L) (hG : G.length = L) (_hH : H.length = L)
    (hL : 0 < L) (hj : j < 8 * L) :
    (uniformBarringtonEight A B C D E F G H)[j]? =
      match j/L with
      | 0 => A[j%L]?
      | 1 => B[j%L]?
      | 2 => C[j%L]?
      | 3 => D[j%L]?
      | 4 => E[j%L]?
      | 5 => F[j%L]?
      | 6 => G[j%L]?
      | 7 => H[j%L]?
      | _ => none := by
  have hr := Nat.mod_lt j hL
  have hs := Nat.div_add_mod j L
  have hlenTwo : (A ++ B).length = 2*L := by
    simp only [List.length_append, hA, hB]; omega
  have hlenThree : ((A ++ B) ++ C).length = 3*L := by
    simp only [List.length_append, hA, hB, hC]; omega
  have hlenFour : (((A ++ B) ++ C) ++ D).length = 4*L := by
    simp only [List.length_append, hA, hB, hC, hD]; omega
  have hlenFive : ((((A ++ B) ++ C) ++ D) ++ E).length = 5*L := by
    simp only [List.length_append, hA, hB, hC, hD, hE]; omega
  have hlenSix : (((((A ++ B) ++ C) ++ D) ++ E) ++ F).length = 6*L := by
    simp only [List.length_append, hA, hB, hC, hD, hE, hF]; omega
  have hlenSeven : ((((((A ++ B) ++ C) ++ D) ++ E) ++ F) ++ G).length = 7*L := by
    simp only [List.length_append, hA, hB, hC, hD, hE, hF, hG]; omega
  have hassoc : uniformBarringtonEight A B C D E F G H =
    (((((((A ++ B) ++ C) ++ D) ++ E) ++ F) ++ G) ++ H) := by
    simp only [uniformBarringtonEight, List.append_assoc]
  rw [hassoc]
  rcases barrington_digit_cases hL hj with hd|hd|hd|hd|hd|hd|hd|hd
  · rw [hd] at hs ⊢
    rw [List.getElem?_append_left (show j<((((((A ++ B) ++ C) ++ D) ++ E) ++ F) ++ G).length by
      rw [hlenSeven]; omega)]
    rw [List.getElem?_append_left (show j<(((((A ++ B) ++ C) ++ D) ++ E) ++ F).length by
      rw [hlenSix]; omega)]
    rw [List.getElem?_append_left (show j<((((A ++ B) ++ C) ++ D) ++ E).length by
      rw [hlenFive]; omega)]
    rw [List.getElem?_append_left (show j<(((A ++ B) ++ C) ++ D).length by
      rw [hlenFour]; omega)]
    rw [List.getElem?_append_left (show j<((A ++ B) ++ C).length by
      rw [hlenThree]; omega)]
    rw [List.getElem?_append_left (show j<(A ++ B).length by
      rw [hlenTwo]; omega)]
    rw [List.getElem?_append_left (show j<(A).length by rw [hA]; omega)]
    have hi : j=j%L := by omega
    change A[j]? = A[j%L]?
    exact congrArg (fun t => A[t]?) hi
  · rw [hd] at hs ⊢
    rw [List.getElem?_append_left (show j<((((((A ++ B) ++ C) ++ D) ++ E) ++ F) ++ G).length by
      rw [hlenSeven]; omega)]
    rw [List.getElem?_append_left (show j<(((((A ++ B) ++ C) ++ D) ++ E) ++ F).length by
      rw [hlenSix]; omega)]
    rw [List.getElem?_append_left (show j<((((A ++ B) ++ C) ++ D) ++ E).length by
      rw [hlenFive]; omega)]
    rw [List.getElem?_append_left (show j<(((A ++ B) ++ C) ++ D).length by
      rw [hlenFour]; omega)]
    rw [List.getElem?_append_left (show j<((A ++ B) ++ C).length by
      rw [hlenThree]; omega)]
    rw [List.getElem?_append_left (show j<(A ++ B).length by
      rw [hlenTwo]; omega)]
    rw [List.getElem?_append_right (show (A).length≤j by rw [hA]; omega), hA]
    have hi : j-L=j%L := by omega
    change B[j-L]? = B[j%L]?
    exact congrArg (fun t => B[t]?) hi
  · rw [hd] at hs ⊢
    rw [List.getElem?_append_left (show j<((((((A ++ B) ++ C) ++ D) ++ E) ++ F) ++ G).length by
      rw [hlenSeven]; omega)]
    rw [List.getElem?_append_left (show j<(((((A ++ B) ++ C) ++ D) ++ E) ++ F).length by
      rw [hlenSix]; omega)]
    rw [List.getElem?_append_left (show j<((((A ++ B) ++ C) ++ D) ++ E).length by
      rw [hlenFive]; omega)]
    rw [List.getElem?_append_left (show j<(((A ++ B) ++ C) ++ D).length by
      rw [hlenFour]; omega)]
    rw [List.getElem?_append_left (show j<((A ++ B) ++ C).length by
      rw [hlenThree]; omega)]
    rw [List.getElem?_append_right (show (A ++ B).length≤j by rw [hlenTwo]; omega), hlenTwo]
    have hi : j-2*L=j%L := by omega
    change C[j-2*L]? = C[j%L]?
    exact congrArg (fun t => C[t]?) hi
  · rw [hd] at hs ⊢
    rw [List.getElem?_append_left (show j<((((((A ++ B) ++ C) ++ D) ++ E) ++ F) ++ G).length by
      rw [hlenSeven]; omega)]
    rw [List.getElem?_append_left (show j<(((((A ++ B) ++ C) ++ D) ++ E) ++ F).length by
      rw [hlenSix]; omega)]
    rw [List.getElem?_append_left (show j<((((A ++ B) ++ C) ++ D) ++ E).length by
      rw [hlenFive]; omega)]
    rw [List.getElem?_append_left (show j<(((A ++ B) ++ C) ++ D).length by
      rw [hlenFour]; omega)]
    rw [List.getElem?_append_right (show ((A ++ B) ++ C).length≤j by rw [hlenThree]; omega),
      hlenThree]
    have hi : j-3*L=j%L := by omega
    change D[j-3*L]? = D[j%L]?
    exact congrArg (fun t => D[t]?) hi
  · rw [hd] at hs ⊢
    rw [List.getElem?_append_left (show j<((((((A ++ B) ++ C) ++ D) ++ E) ++ F) ++ G).length by
      rw [hlenSeven]; omega)]
    rw [List.getElem?_append_left (show j<(((((A ++ B) ++ C) ++ D) ++ E) ++ F).length by
      rw [hlenSix]; omega)]
    rw [List.getElem?_append_left (show j<((((A ++ B) ++ C) ++ D) ++ E).length by
      rw [hlenFive]; omega)]
    rw [List.getElem?_append_right (show (((A ++ B) ++ C) ++ D).length≤j by rw [hlenFour]; omega),
      hlenFour]
    have hi : j-4*L=j%L := by omega
    change E[j-4*L]? = E[j%L]?
    exact congrArg (fun t => E[t]?) hi
  · rw [hd] at hs ⊢
    rw [List.getElem?_append_left (show j<((((((A ++ B) ++ C) ++ D) ++ E) ++ F) ++ G).length by
      rw [hlenSeven]; omega)]
    rw [List.getElem?_append_left (show j<(((((A ++ B) ++ C) ++ D) ++ E) ++ F).length by
      rw [hlenSix]; omega)]
    rw [List.getElem?_append_right (show ((((A ++ B) ++ C) ++ D) ++ E).length≤j by
      rw [hlenFive]; omega), hlenFive]
    have hi : j-5*L=j%L := by omega
    change F[j-5*L]? = F[j%L]?
    exact congrArg (fun t => F[t]?) hi
  · rw [hd] at hs ⊢
    rw [List.getElem?_append_left (show j<((((((A ++ B) ++ C) ++ D) ++ E) ++ F) ++ G).length by
      rw [hlenSeven]; omega)]
    rw [List.getElem?_append_right (show (((((A ++ B) ++ C) ++ D) ++ E) ++ F).length≤j by
      rw [hlenSix]; omega), hlenSix]
    have hi : j-6*L=j%L := by omega
    change G[j-6*L]? = G[j%L]?
    exact congrArg (fun t => G[t]?) hi
  · rw [hd] at hs ⊢
    rw [List.getElem?_append_right (show ((((((A ++ B) ++ C) ++ D) ++ E) ++ F) ++ G).length≤j by
      rw [hlenSeven]; omega), hlenSeven]
    have hi : j-7*L=j%L := by omega
    change H[j-7*L]? = H[j%L]?
    exact congrArg (fun t => H[t]?) hi

private theorem barrington_padding_get {n : ℕ} (i : BarringtonInstruction n)
    {L j : ℕ} (hj : j < L) :
    (i :: List.replicate (L-1) uniformBarringtonIdentity)[j]? =
      some (if j=0 then i else uniformBarringtonIdentity) := by
  by_cases hz : j=0
  · subst j
    rfl
  · simp only [List.getElem?_cons, ite_eq_right hz]
    exact List.getElem?_replicate_of_lt (by omega)

private theorem barrington_identity_get {n : ℕ} {L j : ℕ} (hj : j < L) :
    (uniformBarringtonIdentityBlock L : List (BarringtonInstruction n))[j]? =
      some uniformBarringtonIdentity := by
  change (List.replicate L (uniformBarringtonIdentity : BarringtonInstruction n))[j]? = _
  exact List.getElem?_replicate_of_lt hj

private theorem barrington_identity_length {n : ℕ} (L : ℕ) :
    (uniformBarringtonIdentityBlock L : List (BarringtonInstruction n)).length=L := by
  simp [uniformBarringtonIdentityBlock]

private theorem barrington_target_length {n : ℕ} (a : BarringtonPerm) {L : ℕ}
    (hL : 0 < L) :
    (uniformBarringtonTargetBlock a L : List (BarringtonInstruction n)).length=L := by
  simp only [uniformBarringtonTargetBlock, List.length_cons, List.length_replicate]
  omega

private theorem barrington_inverse_get {n : ℕ} (P : List (BarringtonInstruction n))
    (p : ℕ → BarringtonInstruction n) {L r : ℕ}
    (hP : P.length = L) (hr : r < L)
    (hp : ∀ k, k < L → P[k]? = some (p k)) :
    (barringtonInverse P)[r]? = some (barringtonInstructionInv (p (L-1-r))) := by
  have hr' : r<P.length := by rw [hP]; exact hr
  have hrev : L-1-r<L := by omega
  unfold barringtonInverse
  rw [List.getElem?_map, List.getElem?_reverse hr', hP, hp (L-1-r) hrev]; rfl

private theorem barrington_neg_at_get {n : ℕ}
    (P : List (BarringtonInstruction n)) (p : ℕ → BarringtonInstruction n)
    {L j : ℕ} (hP : P.length = L) (hL : 0 < L) (hj : j < 8 * L)
    (hp : ∀ r, r < L → P[r]? = some (p r)) :
    (uniformBarringtonNegBlock P L)[j]? = some (uniformBarringtonNegAt (j/L) (j%L) p) := by
  let I : List (BarringtonInstruction n) := uniformBarringtonIdentityBlock L
  have hI : I.length=L := barrington_identity_length (n := n) L
  have hr := Nat.mod_lt j hL
  have hId : I[j%L]? = some uniformBarringtonIdentity := by
    change (uniformBarringtonIdentityBlock L : List (BarringtonInstruction n))[j%L]? = _
    exact barrington_identity_get (n := n) (L := L) (j := j%L) hr
  have hP' := hp _ hr
  change (uniformBarringtonEight P I I I I I I I)[j]? = _
  rw [barrington_eight_get P I I I I I I I hP hI hI hI hI hI hI hI hL hj]
  rcases barrington_digit_cases hL hj with hd|hd|hd|hd|hd|hd|hd|hd
  · rw [hd]
    change P[j%L]? = some (p (j%L))
    exact hP'
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId

private theorem barrington_and_at_get {n : ℕ}
    (P Q : List (BarringtonInstruction n)) (p q : ℕ → BarringtonInstruction n)
    {L j : ℕ} (hP : P.length = L) (hQ : Q.length = L) (hL : 0 < L) (hj : j < 8 * L)
    (hp : ∀ r, r < L → P[r]? = some (p r))
    (hq : ∀ r, r < L → Q[r]? = some (q r)) :
    (uniformBarringtonAndBlock P Q L)[j]? =
      some (uniformBarringtonAndAt L (j/L) (j%L) p q) := by
  let I : List (BarringtonInstruction n) := uniformBarringtonIdentityBlock L
  have hI : I.length=L := barrington_identity_length (n := n) L
  have hPi : (barringtonInverse P).length=L := (barringtonInverse_length P).trans hP
  have hQi : (barringtonInverse Q).length=L := (barringtonInverse_length Q).trans hQ
  have hr := Nat.mod_lt j hL
  have hId : I[j%L]? = some uniformBarringtonIdentity := by
    change (uniformBarringtonIdentityBlock L : List (BarringtonInstruction n))[j%L]? = _
    exact barrington_identity_get (n := n) (L := L) (j := j%L) hr
  have hP' := hp _ hr
  have hQ' := hq _ hr
  have hPi' := barrington_inverse_get P p hP hr hp
  have hQi' := barrington_inverse_get Q q hQ hr hq
  change (uniformBarringtonEight P Q (barringtonInverse P) (barringtonInverse Q) I I I I)[j]? = _
  rw [barrington_eight_get P Q (barringtonInverse P) (barringtonInverse Q) I I I I
    hP hQ hPi hQi hI hI hI hI hL hj]
  rcases barrington_digit_cases hL hj with hd|hd|hd|hd|hd|hd|hd|hd
  · rw [hd]
    change P[j%L]? = some (p (j%L))
    exact hP'
  · rw [hd]
    change Q[j%L]? = some (q (j%L))
    exact hQ'
  · rw [hd]
    change (barringtonInverse P)[j%L]? = some (barringtonInstructionInv (p (L-1-j%L)))
    exact hPi'
  · rw [hd]
    change (barringtonInverse Q)[j%L]? = some (barringtonInstructionInv (q (L-1-j%L)))
    exact hQi'
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId

private theorem barrington_or_at_get {n : ℕ} (a : BarringtonPerm)
    (P Q : List (BarringtonInstruction n)) (p q : ℕ → BarringtonInstruction n)
    {L j : ℕ} (hP : P.length = L) (hQ : Q.length = L) (hL : 0 < L) (hj : j < 8 * L)
    (hp : ∀ r, r < L → P[r]? = some (p r))
    (hq : ∀ r, r < L → Q[r]? = some (q r)) :
    (uniformBarringtonOrBlock a P Q L)[j]? =
      some (uniformBarringtonOrAt a L (j/L) (j%L) p q) := by
  let I : List (BarringtonInstruction n) := uniformBarringtonIdentityBlock L
  let T : List (BarringtonInstruction n) := uniformBarringtonTargetBlock a L
  have hI : I.length=L := barrington_identity_length (n := n) L
  have hT : T.length=L := barrington_target_length (n := n) a hL
  have hPi : (barringtonInverse P).length=L := (barringtonInverse_length P).trans hP
  have hQi : (barringtonInverse Q).length=L := (barringtonInverse_length Q).trans hQ
  have hr := Nat.mod_lt j hL
  have hId : I[j%L]? = some uniformBarringtonIdentity := by
    change (uniformBarringtonIdentityBlock L : List (BarringtonInstruction n))[j%L]? = _
    exact barrington_identity_get (n := n) (L := L) (j := j%L) hr
  have hT' : T[j%L]? =
    some (if j%L=0 then .fixedPermutation (barringtonTarget a) else uniformBarringtonIdentity) := by
    change ((BarringtonInstruction.fixedPermutation (barringtonTarget a)) ::
      List.replicate (L-1) (uniformBarringtonIdentity : BarringtonInstruction n))[j%L]? = _
    exact barrington_padding_get (.fixedPermutation (barringtonTarget a)) hr
  have hP' := hp _ hr
  have hQ' := hq _ hr
  have hPi' := barrington_inverse_get P p hP hr hp
  have hQi' := barrington_inverse_get Q q hQ hr hq
  change (uniformBarringtonEight T Q P (barringtonInverse Q) (barringtonInverse P) I I I)[j]? = _
  rw [barrington_eight_get T Q P (barringtonInverse Q) (barringtonInverse P) I I I
    hT hQ hP hQi hPi hI hI hI hL hj]
  rcases barrington_digit_cases hL hj with hd|hd|hd|hd|hd|hd|hd|hd
  · rw [hd]
    change T[j%L]? = some (if j%L=0 then .fixedPermutation (barringtonTarget a) else
      uniformBarringtonIdentity)
    exact hT'
  · rw [hd]
    change Q[j%L]? = some (q (j%L))
    exact hQ'
  · rw [hd]
    change P[j%L]? = some (p (j%L))
    exact hP'
  · rw [hd]
    change (barringtonInverse Q)[j%L]? = some (barringtonInstructionInv (q (L-1-j%L)))
    exact hQi'
  · rw [hd]
    change (barringtonInverse P)[j%L]? = some (barringtonInstructionInv (p (L-1-j%L)))
    exact hPi'
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId
  · rw [hd]
    change I[j%L]? = some uniformBarringtonIdentity
    exact hId

/-- Exact random access at every legal index, even with insufficient
fuel for formula evaluation (Holzer, Theorems 5(2) and 8). -/
theorem uniformBarringtonInstrAt_correct {n : ℕ} (f : HolzerFormula n)
    (h : ℕ) (a : BarringtonPerm) (e : Bool) (j : ℕ) (hj : j < (8 : ℕ) ^ h) :
    (uniformBarringtonWord f h a e)[j]? = some (uniformBarringtonInstrAt f h a e j) := by
  induction h generalizing f a e j with
  | zero =>
      have hz : j=0 := by
        simp only [pow_zero] at hj
        omega
      subst j
      cases f <;> rw [uniformBarringtonWord, uniformBarringtonInstrAt] <;>
        first | rfl | (intros; contradiction)
  | succ h ih =>
      have hL : 0<(8 : ℕ)^h := Nat.pow_pos (by decide)
      have hj' : j<8*(8 : ℕ)^h := by
        rw [pow_succ] at hj
        omega
      cases f with
      | const b =>
          rw [uniformBarringtonWord_const, uniformBarringtonInstrAt]
          change (uniformBarringtonLeafInstruction (.const b : HolzerFormula n) a e ::
            List.replicate (8^(h+1)-1) uniformBarringtonIdentity)[j]? =
            some (if j=0 then uniformBarringtonLeafInstruction (.const b) a e
              else uniformBarringtonIdentity)
          exact barrington_padding_get _ hj
      | var i =>
          rw [uniformBarringtonWord_var, uniformBarringtonInstrAt]
          change (uniformBarringtonLeafInstruction (.var i : HolzerFormula n) a e ::
            List.replicate (8^(h+1)-1) uniformBarringtonIdentity)[j]? =
            some (if j=0 then uniformBarringtonLeafInstruction (.var i) a e
              else uniformBarringtonIdentity)
          exact barrington_padding_get _ hj
      | neg g =>
          rw [uniformBarringtonWord, uniformBarringtonInstrAt]
          change (uniformBarringtonNegBlock (uniformBarringtonWord g h a (!e)) (8^h))[j]? =
            some (uniformBarringtonNegAt (j/(8^h)) (j%(8^h))
              (fun t => uniformBarringtonInstrAt g h a (!e) t))
          exact barrington_neg_at_get _ _ (uniformBarringtonWord_length g h a (!e)) hL hj'
            (fun k hk => ih g a (!e) k hk)
      | conj g k =>
          cases e with
          | false =>
              rw [uniformBarringtonWord, uniformBarringtonInstrAt]
              change (uniformBarringtonAndBlock
                (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) false)
                (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) false) (8^h))[j]? =
                some (uniformBarringtonAndAt (8^h) (j/(8^h)) (j%(8^h))
                  (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) false t)
                  (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) false
                    t))
              exact barrington_and_at_get _ _ _ _
                (uniformBarringtonWord_length g h (a * uniformBarringtonConjugatorS) false)
                (uniformBarringtonWord_length k h (a * uniformBarringtonConjugatorT) false)
                hL hj'
                (fun t ht => ih g (a * uniformBarringtonConjugatorS) false t ht)
                (fun t ht => ih k (a * uniformBarringtonConjugatorT) false t ht)
          | true =>
              rw [uniformBarringtonWord, uniformBarringtonInstrAt]
              change (uniformBarringtonOrBlock a
                (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) false)
                (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) false) (8^h))[j]? =
                some (uniformBarringtonOrAt a (8^h) (j/(8^h)) (j%(8^h))
                  (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) false t)
                  (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) false
                    t))
              exact barrington_or_at_get a _ _ _ _
                (uniformBarringtonWord_length g h (a * uniformBarringtonConjugatorS) false)
                (uniformBarringtonWord_length k h (a * uniformBarringtonConjugatorT) false)
                hL hj'
                (fun t ht => ih g (a * uniformBarringtonConjugatorS) false t ht)
                (fun t ht => ih k (a * uniformBarringtonConjugatorT) false t ht)
      | disj g k =>
          cases e with
          | false =>
              rw [uniformBarringtonWord, uniformBarringtonInstrAt]
              change (uniformBarringtonOrBlock a
                (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) true)
                (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) true) (8^h))[j]? =
                some (uniformBarringtonOrAt a (8^h) (j/(8^h)) (j%(8^h))
                  (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) true t)
                  (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) true t))
              exact barrington_or_at_get a _ _ _ _
                (uniformBarringtonWord_length g h (a * uniformBarringtonConjugatorS) true)
                (uniformBarringtonWord_length k h (a * uniformBarringtonConjugatorT) true)
                hL hj'
                (fun t ht => ih g (a * uniformBarringtonConjugatorS) true t ht)
                (fun t ht => ih k (a * uniformBarringtonConjugatorT) true t ht)
          | true =>
              rw [uniformBarringtonWord, uniformBarringtonInstrAt]
              change (uniformBarringtonAndBlock
                (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) true)
                (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) true) (8^h))[j]? =
                some (uniformBarringtonAndAt (8^h) (j/(8^h)) (j%(8^h))
                  (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) true t)
                  (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) true t))
              exact barrington_and_at_get _ _ _ _
                (uniformBarringtonWord_length g h (a * uniformBarringtonConjugatorS) true)
                (uniformBarringtonWord_length k h (a * uniformBarringtonConjugatorT) true)
                hL hj'
                (fun t ht => ih g (a * uniformBarringtonConjugatorS) true t ht)
                (fun t ht => ih k (a * uniformBarringtonConjugatorT) true t ht)

/-- The same random-access contract with the ordinary bounded list
index used by the layered program. -/
theorem uniformBarringtonInstrAt_getElem {n : ℕ} (f : HolzerFormula n)
    (h : ℕ) (a : BarringtonPerm) (e : Bool) (j : ℕ)
    (hj : j < (uniformBarringtonWord f h a e).length) :
    (uniformBarringtonWord f h a e)[j]'hj = uniformBarringtonInstrAt f h a e j := by
  have hb : j<(8 : ℕ)^h := by
    rw [← uniformBarringtonWord_length f h a e]
    exact hj
  obtain ⟨_,he⟩ := List.getElem?_eq_some_iff.mp (uniformBarringtonInstrAt_correct f h a e j hb)
  exact he

/-- Random access at the uniform family's prescribed logarithmic fuel. -/
def uniformBarringtonFamilyInstrAt (F : (n : ℕ) → HolzerFormula n)
    (C n j : ℕ) : BarringtonInstruction n :=
  uniformBarringtonInstrAt (F n) (uniformBarringtonHeight C n) 1 false j

/-- The family decoder agrees with the explicit padded word at every
legal instruction index, independently of the input bits. -/
theorem uniformBarringtonFamilyInstrAt_correct (F : (n : ℕ) → HolzerFormula n)
    (C n j : ℕ) (hj : j < (uniformBarringtonFamilyWord F C n).length) :
    (uniformBarringtonFamilyWord F C n)[j]'hj = uniformBarringtonFamilyInstrAt F C n j :=
  uniformBarringtonInstrAt_getElem (F n) (uniformBarringtonHeight C n) 1 false j hj

/-- The actual layered node is computable from the random-access
instruction and the current slot (Holzer, Theorem 8). -/
theorem uniformBarringtonFamilyInstrAt_node (F : (n : ℕ) → HolzerFormula n)
    (C n : ℕ) (t : Fin (uniformBarringtonFamilyProgram F C n).depth) (s : Fin 5) :
    (uniformBarringtonFamilyProgram F C n).nodes t s =
      barringtonNode (uniformBarringtonFamilyInstrAt F C n t.val) s := by
  change barringtonNode ((uniformBarringtonFamilyWord F C n)[t.val]'t.isLt) s = _
  exact congrArg (fun i => barringtonNode i s)
    (uniformBarringtonFamilyInstrAt_correct F C n t.val t.isLt)

end Agafonov.Holzer
