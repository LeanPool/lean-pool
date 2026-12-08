/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.StationaryConditionalEntropy

/-!
# Zero-entropy disjointness (Kamae 1973, Lemma 3.2)

Finite-block proof of Lemma 3.2 of T. Kamae, *Subsequences of normal sequences*,
Israel J. Math. 16 (1973), p. 139: a joining of the i.i.d. law of `P` with a
block family of entropy rate zero is the product joining.

* `blockFamily_split_marginals`, `blockEntropy_subadditive`: splitting an
  `(m+n)`-block gives the two stationary marginals, hence subadditivity of block
  entropy.
* `finiteLaw_replication_inequality`: independent first-coordinate blocks force
  `M` copies of the length-`r` mutual information below the entropy of the
  second-coordinate `M*r`-block.
* `zeroEntropy_disjoint`: dividing by `M*r` and letting `M` grow gives zero mutual
  information at every length, so every finite law of the joining is the product.
-/

@[expose] public section



namespace Agafonov.Kamae1973
open Filter Topology
open scoped BigOperators
noncomputable section

private def reversePairLaw {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    ((Fin n → B) × (Fin n → A)) → ℝ :=
  fun vu => ν.pairLaw n (vu.2, vu.1)

private def blockConditionalEntropy {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) : ℝ :=
  finiteConditionalEntropy (reversePairLaw ν n)

private theorem pairLaw_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ)
    (uv : (Fin n → A) × (Fin n → B)) :
    0 ≤ ν.pairLaw n uv :=
  ν.nonneg n (fun i => (uv.1 i, uv.2 i))

private theorem pairLaw_sum {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    ∑ uv, ν.pairLaw n uv = 1 := by
  classical
  calc
    (∑ uv, ν.pairLaw n uv) =
        ∑ uv : (Fin n → A) × (Fin n → B),
          ν.law n ((pairWordEquiv (A := A) (B := B) n) uv) := by
      rfl
    _ = ∑ w : Fin n → A × B, ν.law n w := by
      exact (pairWordEquiv (A := A) (B := B) n).sum_comp
        (fun w => ν.law n w)
    _ = 1 := ν.normalized n

private theorem pairLaw_fst {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    finiteFstMarginal (ν.pairLaw n) = ν.fst n := by
  rfl

private theorem pairLaw_snd {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    finiteSndMarginal (ν.pairLaw n) = ν.snd n := by
  rfl

private theorem reversePairLaw_fst {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    finiteFstMarginal (reversePairLaw ν n) = ν.snd n := by
  rfl

private theorem reversePairLaw_entropy {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    finiteLawEntropy (reversePairLaw ν n) = finiteLawEntropy (ν.pairLaw n) := by
  let e : ((Fin n → B) × (Fin n → A)) ≃
      ((Fin n → A) × (Fin n → B)) :=
    { toFun := fun x => (x.2, x.1)
      invFun := fun x => (x.2, x.1)
      left_inv := fun x => by rcases x with ⟨u, v⟩; rfl
      right_inv := fun x => by rcases x with ⟨u, v⟩; rfl }
  change finiteLawEntropy (fun d => ν.pairLaw n (e d)) =
    finiteLawEntropy (ν.pairLaw n)
  exact finiteLawEntropy_equiv e (ν.pairLaw n)

private theorem blockMutualInformation_eq_entropy_sub_conditional
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    ν.blockMutualInformation n =
      finiteLawEntropy (ν.fst n) - blockConditionalEntropy ν n := by
  unfold BlockFamily.blockMutualInformation finiteMutualInformation
    blockConditionalEntropy finiteConditionalEntropy
  rw [pairLaw_fst, pairLaw_snd, reversePairLaw_entropy, reversePairLaw_fst]
  ring

private theorem blockMutualInformation_nonneg
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    0 ≤ ν.blockMutualInformation n := by
  exact finiteMutualInformation_nonneg
    (ν.pairLaw n) (pairLaw_nonneg ν n) (pairLaw_sum ν n)

private theorem blockMutualInformation_le_sndEntropy
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    ν.blockMutualInformation n ≤ finiteLawEntropy (ν.snd n) := by
  have hcond := finiteConditionalEntropy_nonneg
    (ν.pairLaw n) (pairLaw_nonneg ν n)
  unfold finiteConditionalEntropy at hcond
  rw [pairLaw_fst] at hcond
  unfold BlockFamily.blockMutualInformation finiteMutualInformation
  rw [pairLaw_fst, pairLaw_snd]
  linarith

private theorem append_pairWord
    {A B : Type*} {m n : ℕ}
    (u : Fin m → A) (u' : Fin n → A)
    (v : Fin m → B) (v' : Fin n → B) :
    (fun i => (Fin.append u u' i, Fin.append v v' i)) =
      Fin.append (fun i => (u i, v i)) (fun i => (u' i, v' i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

private def conditionalSplitLaw
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ) :
    (((Fin m → B) × (Fin n → B)) ×
      ((Fin m → A) × (Fin n → A))) → ℝ :=
  fun z => reversePairLaw ν (m + n)
    (Fin.append z.1.1 z.1.2, Fin.append z.2.1 z.2.2)

private theorem conditionalSplitLaw_nonneg
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ)
    (z : ((Fin m → B) × (Fin n → B)) ×
      ((Fin m → A) × (Fin n → A))) :
    0 ≤ conditionalSplitLaw ν m n z := by
  exact ν.nonneg (m + n)
    (fun i => (Fin.append z.2.1 z.2.2 i, Fin.append z.1.1 z.1.2 i))

private theorem conditionalSplitLaw_entropy
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ) :
    finiteConditionalEntropy (conditionalSplitLaw ν m n) =
      blockConditionalEntropy ν (m + n) := by
  unfold conditionalSplitLaw blockConditionalEntropy
  exact finiteConditionalEntropy_equiv
    (Fin.appendEquiv (α := B) m n)
    (Fin.appendEquiv (α := A) m n)
    (reversePairLaw ν (m + n))

private theorem coupledLeftMarginal_conditionalSplitLaw
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ) :
    coupledLeftMarginal (conditionalSplitLaw ν m n) = reversePairLaw ν m := by
  classical
  funext yx
  rcases yx with ⟨y, x⟩
  change (∑ y' : Fin n → B, ∑ x' : Fin n → A,
      ν.law (m + n)
        (fun i => (Fin.append x x' i, Fin.append y y' i))) =
    ν.law m (fun i => (x i, y i))
  simp_rw [append_pairWord]
  calc
    (∑ y' : Fin n → B, ∑ x' : Fin n → A,
        ν.law (m + n)
          (Fin.append (fun i => (x i, y i)) (fun i => (x' i, y' i)))) =
        ∑ z : (Fin n → B) × (Fin n → A),
          ν.law (m + n)
            (Fin.append (fun i => (x i, y i)) (fun i => (z.2 i, z.1 i))) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ w : Fin n → A × B,
          ν.law (m + n) (Fin.append (fun i => (x i, y i)) w) := by
      change (∑ z : (Fin n → B) × (Fin n → A),
          ν.law (m + n)
            (Fin.append (fun i => (x i, y i))
              ((reversePairWordEquiv (A := A) (B := B) n) z))) =
        ∑ w : Fin n → A × B,
          ν.law (m + n) (Fin.append (fun i => (x i, y i)) w)
      exact (reversePairWordEquiv (A := A) (B := B) n).sum_comp
        (fun w => ν.law (m + n) (Fin.append (fun i => (x i, y i)) w))
    _ = ν.law m (fun i => (x i, y i)) := by
      change (∑ w : Fin n → A × B,
        splitBlockLaw ν m n ((fun i => (x i, y i)), w)) =
          ν.law m (fun i => (x i, y i))
      exact sum_suffix_splitBlockLaw ν m n (fun i => (x i, y i))

private theorem coupledRightMarginal_conditionalSplitLaw
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ) :
    coupledRightMarginal (conditionalSplitLaw ν m n) = reversePairLaw ν n := by
  classical
  funext yx
  rcases yx with ⟨y, x⟩
  change (∑ y' : Fin m → B, ∑ x' : Fin m → A,
      ν.law (m + n)
        (fun i => (Fin.append x' x i, Fin.append y' y i))) =
    ν.law n (fun i => (x i, y i))
  simp_rw [append_pairWord]
  calc
    (∑ y' : Fin m → B, ∑ x' : Fin m → A,
        ν.law (m + n)
          (Fin.append (fun i => (x' i, y' i)) (fun i => (x i, y i)))) =
        ∑ z : (Fin m → B) × (Fin m → A),
          ν.law (m + n)
            (Fin.append (fun i => (z.2 i, z.1 i)) (fun i => (x i, y i))) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ w : Fin m → A × B,
          ν.law (m + n) (Fin.append w (fun i => (x i, y i))) := by
      change (∑ z : (Fin m → B) × (Fin m → A),
          ν.law (m + n)
            (Fin.append ((reversePairWordEquiv (A := A) (B := B) m) z)
              (fun i => (x i, y i)))) =
        ∑ w : Fin m → A × B,
          ν.law (m + n) (Fin.append w (fun i => (x i, y i)))
      exact (reversePairWordEquiv (A := A) (B := B) m).sum_comp
        (fun w => ν.law (m + n) (Fin.append w (fun i => (x i, y i))))
    _ = ν.law n (fun i => (x i, y i)) := by
      change (∑ w : Fin m → A × B,
        splitBlockLaw ν m n (w, (fun i => (x i, y i)))) =
          ν.law n (fun i => (x i, y i))
      exact sum_prefix_splitBlockLaw ν m n (fun i => (x i, y i))

private theorem blockConditionalEntropy_subadditive
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ) :
    blockConditionalEntropy ν (m + n) ≤
      blockConditionalEntropy ν m + blockConditionalEntropy ν n := by
  have h := finiteConditionalEntropy_pair_le
    (conditionalSplitLaw ν m n)
    (conditionalSplitLaw_nonneg ν m n)
  rw [conditionalSplitLaw_entropy,
    coupledLeftMarginal_conditionalSplitLaw,
    coupledRightMarginal_conditionalSplitLaw] at h
  exact h

private def iidWordLaw {A : Type*}
    (q : A → ℝ) (n : ℕ) : (Fin n → A) → ℝ :=
  fun w => ∏ i, q (w i)

private theorem iidWordLaw_nonneg {A : Type*}
    (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (n : ℕ) (w : Fin n → A) :
    0 ≤ iidWordLaw q n w := by
  unfold iidWordLaw
  exact Finset.prod_nonneg fun i _ => hq0 (w i)

private theorem iidWordLaw_sum {A : Type*} [Fintype A]
    (q : A → ℝ) (hq1 : ∑ a, q a = 1) :
    ∀ n : ℕ, ∑ w, iidWordLaw q n w = 1 := by
  classical
  intro n
  induction n with
  | zero =>
      simp [iidWordLaw]
  | succ n ih =>
      calc
        (∑ w : Fin (n + 1) → A, iidWordLaw q (n + 1) w) =
            ∑ aw : A × (Fin n → A),
              iidWordLaw q (n + 1)
                ((Fin.consEquiv (fun _ : Fin (n + 1) => A)) aw) := by
          exact ((Fin.consEquiv (fun _ : Fin (n + 1) => A)).sum_comp
            (iidWordLaw q (n + 1))).symm
        _ = ∑ aw : A × (Fin n → A),
              q aw.1 * iidWordLaw q n aw.2 := by
          apply Finset.sum_congr rfl
          intro aw _
          rcases aw with ⟨a, w⟩
          change (∏ i : Fin (n + 1),
              q ((Fin.cons a w : Fin (n + 1) → A) i)) =
            q a * ∏ i : Fin n, q (w i)
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
        _ = ∑ a : A, ∑ w : Fin n → A,
              q a * iidWordLaw q n w := by
          rw [Fintype.sum_prod_type]
        _ = ∑ a : A, q a * (∑ w : Fin n → A, iidWordLaw q n w) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
        _ = 1 := by
          rw [ih]
          simpa only [mul_one] using hq1

private theorem iidWordLaw_append {A : Type*}
    (q : A → ℝ) (m n : ℕ) (u : Fin m → A) (v : Fin n → A) :
    iidWordLaw q (m + n) (Fin.append u v) =
      iidWordLaw q m u * iidWordLaw q n v := by
  unfold iidWordLaw
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem iidWordLaw_entropy_add {A : Type*} [Fintype A]
    (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (m n : ℕ) :
    finiteLawEntropy (iidWordLaw q (m + n)) =
      finiteLawEntropy (iidWordLaw q m) +
      finiteLawEntropy (iidWordLaw q n) := by
  calc
    finiteLawEntropy (iidWordLaw q (m + n)) =
        finiteLawEntropy (fun uv : (Fin m → A) × (Fin n → A) =>
          iidWordLaw q (m + n) ((Fin.appendEquiv (α := A) m n) uv)) := by
      exact (finiteLawEntropy_equiv
        (Fin.appendEquiv (α := A) m n) (iidWordLaw q (m + n))).symm
    _ = finiteLawEntropy (fun uv : (Fin m → A) × (Fin n → A) =>
          iidWordLaw q m uv.1 * iidWordLaw q n uv.2) := by
      apply congrArg finiteLawEntropy
      funext uv
      change iidWordLaw q (m + n) (Fin.append uv.1 uv.2) =
        iidWordLaw q m uv.1 * iidWordLaw q n uv.2
      exact iidWordLaw_append q m n uv.1 uv.2
    _ = finiteLawEntropy (iidWordLaw q m) +
        finiteLawEntropy (iidWordLaw q n) := by
      exact finiteLawEntropy_prod
        (iidWordLaw q m) (iidWordLaw q n)
        (iidWordLaw_nonneg q hq0 m)
        (iidWordLaw_sum q hq1 m)
        (iidWordLaw_nonneg q hq0 n)
        (iidWordLaw_sum q hq1 n)

private theorem blockMutualInformation_superadditive
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (q : A → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (hfst : ∀ k : ℕ, ν.fst k = iidWordLaw q k)
    (m n : ℕ) :
    ν.blockMutualInformation m + ν.blockMutualInformation n ≤
      ν.blockMutualInformation (m + n) := by
  have hcond := blockConditionalEntropy_subadditive ν m n
  have hent :
      finiteLawEntropy (ν.fst (m + n)) =
        finiteLawEntropy (ν.fst m) + finiteLawEntropy (ν.fst n) := by
    rw [hfst (m + n), hfst m, hfst n]
    exact iidWordLaw_entropy_add q hq0 hq1 m n
  rw [blockMutualInformation_eq_entropy_sub_conditional ν m,
    blockMutualInformation_eq_entropy_sub_conditional ν n,
    blockMutualInformation_eq_entropy_sub_conditional ν (m + n)]
  linarith

/-- Replication inequality for the finite law at length `M*r`: independent `X`-blocks
force `M` copies of the length-`r` mutual information below the entropy of the whole
`Y`-block. This is Kamae 1973, Lemma 3.2 (p. 139). -/
theorem finiteLaw_replication_inequality
    {b : ℕ} {C : Type*} [Fintype C]
    (P : LetterDistribution b) (ν : BlockFamily (Fin b × C))
    (hfst : ∀ n : ℕ, ν.fst n =
      fun w : Fin n → Fin b => ∏ i : Fin n, P.prob (w i))
    (M r : ℕ) :
    (M : ℝ) * ν.blockMutualInformation r ≤
      finiteLawEntropy (ν.snd (M * r)) := by
  have hfst' : ∀ n : ℕ, ν.fst n = iidWordLaw P.prob n := by
    intro n
    unfold iidWordLaw
    exact hfst n
  have hrep : ∀ M : ℕ,
      (M : ℝ) * ν.blockMutualInformation r ≤
        ν.blockMutualInformation (M * r) := by
    intro M
    induction M with
    | zero =>
        simpa only [Nat.cast_zero, zero_mul, Nat.zero_mul] using
          blockMutualInformation_nonneg ν 0
    | succ M ih =>
        have hadd := blockMutualInformation_superadditive
          ν P.prob P.nonneg P.sum_eq_one hfst' (M * r) r
        calc
          ((M + 1 : ℕ) : ℝ) * ν.blockMutualInformation r =
              (M : ℝ) * ν.blockMutualInformation r +
                ν.blockMutualInformation r := by
            rw [Nat.cast_succ]
            ring
          _ ≤ ν.blockMutualInformation (M * r) +
                ν.blockMutualInformation r :=
              add_le_add ih (le_refl _)
          _ ≤ ν.blockMutualInformation ((M + 1) * r) := by
            rw [Nat.add_mul, one_mul]
            exact hadd
  exact (hrep M).trans (blockMutualInformation_le_sndEntropy ν (M * r))

private theorem blockMutualInformation_eq_zero_of_zeroEntropy
    {b : ℕ} {C : Type*} [Fintype C]
    (P : LetterDistribution b) (μ : BlockFamily C)
    (ν : BlockFamily (Fin b × C))
    (hfst : ∀ n : ℕ, ν.fst n =
      fun w : Fin n → Fin b => ∏ i : Fin n, P.prob (w i))
    (hsnd : ∀ n : ℕ, ν.snd n = μ.law n)
    (hzero : μ.entropyRate = 0)
    (r : ℕ) (hr : 1 ≤ r) :
    ν.blockMutualInformation r = 0 := by
  have hlimit := Agafonov.tendsto_div_of_subadditive
    (fun n => μ.blockEntropy n)
    (fun n => finiteLawEntropy_nonneg
      (μ.law n) (μ.nonneg n) (μ.normalized n))
    (blockEntropy_subadditive μ)
  change Tendsto
    (fun k : ℕ => μ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ))
    atTop (𝓝 μ.entropyRate) at hlimit
  have hlimitZero : Tendsto
      (fun k : ℕ => μ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    rw [hzero] at hlimit
    exact hlimit
  have hrposNat : 0 < r := Nat.zero_lt_one.trans_le hr
  have hindexSucc (k : ℕ) :
      (k * r + (r - 1)) + 1 = (k + 1) * r := by
    calc
      (k * r + (r - 1)) + 1 = k * r + ((r - 1) + 1) :=
        Nat.add_assoc _ _ _
      _ = k * r + r := by rw [Nat.sub_add_cancel hr]
      _ = (k + 1) * r := by rw [Nat.add_mul, one_mul]
  have hindex : Tendsto (fun k : ℕ => k * r + (r - 1)) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro N
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkr : k ≤ k * r := by
      have hmul := Nat.mul_le_mul_left k hr
      simpa only [Nat.mul_one] using hmul
    exact hk.trans (hkr.trans (Nat.le_add_right _ _))
  have hsubsequenceRaw := hlimitZero.comp hindex
  have hsubsequence : Tendsto
      (fun k : ℕ =>
        μ.blockEntropy ((k + 1) * r) / (((k + 1) * r : ℕ) : ℝ))
      atTop (𝓝 0) := by
    apply (tendsto_congr' ?_).mp hsubsequenceRaw
    filter_upwards with k
    simp only [Function.comp_apply]
    rw [hindexSucc k]
  have hscaled : Tendsto
      (fun k : ℕ => (r : ℝ) *
        (μ.blockEntropy ((k + 1) * r) / (((k + 1) * r : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hsubsequence)
  let c : ℝ := ν.blockMutualInformation r
  have hbound : ∀ k : ℕ,
      c ≤ (r : ℝ) *
        (μ.blockEntropy ((k + 1) * r) / (((k + 1) * r : ℕ) : ℝ)) := by
    intro k
    have hrep := finiteLaw_replication_inequality P ν hfst (k + 1) r
    rw [hsnd ((k + 1) * r)] at hrep
    change ((k + 1 : ℕ) : ℝ) * c ≤
      μ.blockEntropy ((k + 1) * r) at hrep
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.succ_pos k)
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrposNat
    have hcdiv : c ≤ μ.blockEntropy ((k + 1) * r) /
        ((k + 1 : ℕ) : ℝ) := by
      apply (le_div_iff₀ hkpos).2
      simpa only [mul_comm] using hrep
    calc
      c ≤ μ.blockEntropy ((k + 1) * r) / ((k + 1 : ℕ) : ℝ) := hcdiv
      _ = (r : ℝ) *
          (μ.blockEntropy ((k + 1) * r) /
            (((k + 1) * r : ℕ) : ℝ)) := by
        rw [Nat.cast_mul]
        field_simp [ne_of_gt hkpos, ne_of_gt hrpos]
  have hcle : c ≤ 0 :=
    ge_of_tendsto hscaled (Eventually.of_forall hbound)
  have hcge : 0 ≤ c := blockMutualInformation_nonneg ν r
  exact le_antisymm hcle hcge

private theorem zero_length_product
    {b : ℕ} {C : Type*} [Fintype C]
    (P : LetterDistribution b) (μ : BlockFamily C)
    (ν : BlockFamily (Fin b × C)) :
    ν.law 0 = BlockFamily.prod P μ 0 := by
  funext w
  have hν := ν.normalized 0
  rw [Fintype.sum_unique] at hν
  have hμ := μ.normalized 0
  rw [Fintype.sum_unique] at hμ
  have hw : w = default := Subsingleton.elim _ _
  subst w
  unfold BlockFamily.prod
  rw [hν, Fin.prod_univ_zero, one_mul]
  have hfun :
      (fun i : Fin 0 => ((default : Fin 0 → Fin b × C) i).2) =
        (default : Fin 0 → C) := Subsingleton.elim _ _
  rw [hfun, hμ]

/-- A Bernoulli block process is disjoint from every zero-entropy stationary block
family. The finite replication argument is Kamae 1973, Lemma 3.2 (p. 139). -/
theorem zeroEntropy_disjoint : ZeroEntropyDisjointStatement := by
  intro b C instC P μ ν hfst hsnd hzero n
  cases n with
  | zero =>
      exact zero_length_product P μ ν
  | succ r =>
      have hn : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      have hmi : ν.blockMutualInformation (r + 1) = 0 :=
        blockMutualInformation_eq_zero_of_zeroEntropy
          P μ ν hfst hsnd hzero (r + 1) hn
      have hprod := (finiteMutualInformation_eq_zero_iff
        (ν.pairLaw (r + 1)) (pairLaw_nonneg ν (r + 1))
          (pairLaw_sum ν (r + 1))).mp hmi
      funext w
      let u : Fin (r + 1) → Fin b := fun i => (w i).1
      let v : Fin (r + 1) → C := fun i => (w i).2
      have huv := hprod u v
      change ν.law (r + 1) (fun i => (u i, v i)) =
        ν.fst (r + 1) u * ν.snd (r + 1) v at huv
      have huw : (fun i => (u i, v i)) = w := by
        funext i
        exact Prod.eta (w i)
      rw [huw, congrFun (hfst (r + 1)) u, congrFun (hsnd (r + 1)) v] at huv
      simpa [BlockFamily.prod, u, v] using huv


end
end Agafonov.Kamae1973
