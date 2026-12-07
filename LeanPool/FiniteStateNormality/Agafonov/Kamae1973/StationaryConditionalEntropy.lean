/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Statements
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Conditional entropy inequalities for stationary block laws

Kamae (1973), Lemma 3.2.
-/

@[expose] public section



namespace Agafonov.Kamae1973
open Filter Topology
open scoped BigOperators
noncomputable section

/-- Relabeling the outcomes along an equivalence preserves entropy.
Kamae (1973), Lemma 3.2. -/
theorem finiteLawEntropy_equiv {D E : Type*} [Fintype D] [Fintype E]
    (e : D ≃ E) (p : E → ℝ) :
    finiteLawEntropy (fun d => p (e d)) = finiteLawEntropy p := by
  classical
  unfold finiteLawEntropy
  exact e.sum_comp (fun x => Real.negMulLog (p x))

private def prodCongrEquiv {A A' B B' : Type*}
    (eA : A' ≃ A) (eB : B' ≃ B) : A' × B' ≃ A × B where
  toFun x := (eA x.1, eB x.2)
  invFun x := (eA.symm x.1, eB.symm x.2)
  left_inv x := by
    rcases x with ⟨a, b⟩
    simp
  right_inv x := by
    rcases x with ⟨a, b⟩
    simp

/-- Separate relabelings of the two coordinates preserve conditional entropy.
Kamae (1973), Lemma 3.2. -/
theorem finiteConditionalEntropy_equiv
    {A A' B B' : Type*} [Fintype A] [Fintype A'] [Fintype B] [Fintype B']
    (eA : A' ≃ A) (eB : B' ≃ B) (p : A × B → ℝ) :
    finiteConditionalEntropy (fun x : A' × B' => p (eA x.1, eB x.2)) =
      finiteConditionalEntropy p := by
  classical
  have hjoint :
      finiteLawEntropy (fun x : A' × B' => p (eA x.1, eB x.2)) =
        finiteLawEntropy p := by
    change finiteLawEntropy (fun x : A' × B' => p ((prodCongrEquiv eA eB) x)) =
      finiteLawEntropy p
    exact finiteLawEntropy_equiv (prodCongrEquiv eA eB) p
  have hmarg :
      finiteFstMarginal (fun x : A' × B' => p (eA x.1, eB x.2)) =
        fun a => finiteFstMarginal p (eA a) := by
    funext a
    unfold finiteFstMarginal
    exact eB.sum_comp (fun b => p (eA a, b))
  unfold finiteConditionalEntropy
  rw [hjoint, hmarg, finiteLawEntropy_equiv eA (finiteFstMarginal p)]

/-- Pairing words coordinatewise identifies pairs of words with words of pairs.
Kamae (1973), Lemma 3.2. -/
def pairWordEquiv {A B : Type*} (n : ℕ) :
    ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) where
  toFun uv i := (uv.1 i, uv.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv uv := by
    rcases uv with ⟨u, v⟩
    ext i <;> rfl
  right_inv w := by
    funext i
    exact Prod.eta (w i)

/-- Identify pairs of words in reverse coordinate order with words of pairs.
Kamae (1973), Lemma 3.2. -/
def reversePairWordEquiv {A B : Type*} (n : ℕ) :
    ((Fin n → B) × (Fin n → A)) ≃ (Fin n → A × B) where
  toFun vu i := (vu.2 i, vu.1 i)
  invFun w := (fun i => (w i).2, fun i => (w i).1)
  left_inv vu := by
    rcases vu with ⟨v, u⟩
    ext i <;> rfl
  right_inv w := by
    funext i
    exact Prod.eta (w i)

private theorem law_cast {C : Type*} [Fintype C]
    (μ : BlockFamily C) {m n : ℕ} (h : m = n) (w : Fin n → C) :
    μ.law m (w ∘ Fin.cast h) = μ.law n w := by
  cases h
  rfl

/-- The law of the first `m` letters and the following `n` letters, encoded as a pair.
This is the block-splitting law used in Kamae 1973, Lemma 3.2 (p. 139). -/
def splitBlockLaw {C : Type*} [Fintype C] (μ : BlockFamily C) (m n : ℕ) :
    ((Fin m → C) × (Fin n → C)) → ℝ :=
  fun uv => μ.law (m + n) (Fin.append uv.1 uv.2)

/-- Summing out the suffix of a split word recovers its prefix law.
Kamae (1973), Lemma 3.2. -/
theorem sum_suffix_splitBlockLaw {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) (u : Fin m → C) :
    (∑ v : Fin n → C, splitBlockLaw μ m n (u, v)) = μ.law m u := by
  classical
  induction n with
  | zero =>
      rw [Fintype.sum_unique]
      unfold splitBlockLaw
      have happ :
          Fin.append u (default : Fin 0 → C) =
            u ∘ Fin.cast (Nat.add_zero m) := by
        simpa using Fin.append_right_nil u (default : Fin 0 → C) rfl
      calc
        μ.law (m + 0) (Fin.append u (default : Fin 0 → C)) =
            μ.law (m + 0) (u ∘ Fin.cast (Nat.add_zero m)) :=
          congrArg (μ.law (m + 0)) happ
        _ = μ.law m u := law_cast μ (Nat.add_zero m) u
  | succ n ih =>
      calc
        (∑ v : Fin (n + 1) → C, splitBlockLaw μ m (n + 1) (u, v)) =
            ∑ v : Fin (n + 1) → C,
              μ.law (m + (n + 1)) (Fin.append u v) := by
                rfl
        _ = ∑ cv : C × (Fin n → C),
              μ.law (m + (n + 1))
                (Fin.append u ((Fin.snocEquiv (fun _ : Fin (n + 1) => C)) cv)) := by
              exact ((Fin.snocEquiv (fun _ : Fin (n + 1) => C)).sum_comp
                (fun v => μ.law (m + (n + 1)) (Fin.append u v))).symm
        _ = ∑ cv : C × (Fin n → C),
              μ.law (m + (n + 1))
                (Fin.append u (Fin.snoc cv.2 cv.1)) := by
              rfl
        _ = ∑ v : Fin n → C, ∑ c : C,
              μ.law (m + (n + 1)) (Fin.append u (Fin.snoc v c)) := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = ∑ v : Fin n → C, μ.law (m + n) (Fin.append u v) := by
              apply Finset.sum_congr rfl
              intro v _
              simp only [Fin.append_snoc]
              exact μ.prefix_consistent (m + n) (Fin.append u v)
        _ = μ.law m u := by
              exact ih

/-- Summing out the prefix of a split word recovers its suffix law.
Kamae (1973), Lemma 3.2. -/
theorem sum_prefix_splitBlockLaw {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) (v : Fin n → C) :
    (∑ u : Fin m → C, splitBlockLaw μ m n (u, v)) = μ.law n v := by
  classical
  induction m with
  | zero =>
      rw [Fintype.sum_unique]
      unfold splitBlockLaw
      have happ :
          Fin.append (default : Fin 0 → C) v =
            v ∘ Fin.cast (Nat.zero_add n) := by
        simpa using Fin.append_left_nil (default : Fin 0 → C) v rfl
      calc
        μ.law (0 + n) (Fin.append (default : Fin 0 → C) v) =
            μ.law (0 + n) (v ∘ Fin.cast (Nat.zero_add n)) :=
          congrArg (μ.law (0 + n)) happ
        _ = μ.law n v := law_cast μ (Nat.zero_add n) v
  | succ m ih =>
      calc
        (∑ u : Fin (m + 1) → C, splitBlockLaw μ (m + 1) n (u, v)) =
            ∑ u : Fin (m + 1) → C,
              μ.law ((m + 1) + n) (Fin.append u v) := by
                rfl
        _ = ∑ cu : C × (Fin m → C),
              μ.law ((m + 1) + n)
                (Fin.append ((Fin.consEquiv (fun _ : Fin (m + 1) => C)) cu) v) := by
              exact ((Fin.consEquiv (fun _ : Fin (m + 1) => C)).sum_comp
                (fun u => μ.law ((m + 1) + n) (Fin.append u v))).symm
        _ = ∑ cu : C × (Fin m → C),
              μ.law ((m + 1) + n)
                (Fin.append (Fin.cons cu.1 cu.2) v) := by
              rfl
        _ = ∑ u : Fin m → C, ∑ c : C,
              μ.law ((m + 1) + n) (Fin.append (Fin.cons c u) v) := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = ∑ u : Fin m → C, μ.law (m + n) (Fin.append u v) := by
              apply Finset.sum_congr rfl
              intro u _
              calc
                (∑ c : C,
                    μ.law ((m + 1) + n) (Fin.append (Fin.cons c u) v)) =
                    ∑ c : C,
                      μ.law ((m + n) + 1) (Fin.cons c (Fin.append u v)) := by
                    apply Finset.sum_congr rfl
                    intro c _
                    rw [Fin.append_cons]
                    exact law_cast μ (Nat.add_right_comm m 1 n)
                      (Fin.cons c (Fin.append u v))
                _ = μ.law (m + n) (Fin.append u v) :=
                  μ.shift_invariant (m + n) (Fin.append u v)
        _ = μ.law n v := by
              exact ih

private theorem splitBlockLaw_nonneg {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) (uv : (Fin m → C) × (Fin n → C)) :
    0 ≤ splitBlockLaw μ m n uv :=
  μ.nonneg (m + n) (Fin.append uv.1 uv.2)

private theorem splitBlockLaw_sum {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    ∑ uv, splitBlockLaw μ m n uv = 1 := by
  classical
  calc
    (∑ uv, splitBlockLaw μ m n uv) =
        ∑ uv : (Fin m → C) × (Fin n → C),
          μ.law (m + n) ((Fin.appendEquiv (α := C) m n) uv) := by
      rfl
    _ = ∑ w : Fin (m + n) → C, μ.law (m + n) w := by
      exact (Fin.appendEquiv (α := C) m n).sum_comp
        (fun w => μ.law (m + n) w)
    _ = 1 := μ.normalized (m + n)

private theorem splitBlockLaw_entropy {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    finiteLawEntropy (splitBlockLaw μ m n) = μ.blockEntropy (m + n) := by
  classical
  unfold BlockFamily.blockEntropy finiteLawEntropy
  calc
    (∑ uv, Real.negMulLog (splitBlockLaw μ m n uv)) =
        ∑ uv : (Fin m → C) × (Fin n → C),
          Real.negMulLog (μ.law (m + n) ((Fin.appendEquiv (α := C) m n) uv)) := by
      rfl
    _ = ∑ w : Fin (m + n) → C, Real.negMulLog (μ.law (m + n) w) := by
      exact (Fin.appendEquiv (α := C) m n).sum_comp
        (fun w => Real.negMulLog (μ.law (m + n) w))

private theorem finiteFstMarginal_splitBlockLaw {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    finiteFstMarginal (splitBlockLaw μ m n) = μ.law m := by
  funext u
  change (∑ v : Fin n → C, splitBlockLaw μ m n (u, v)) = μ.law m u
  exact sum_suffix_splitBlockLaw μ m n u

private theorem finiteSndMarginal_splitBlockLaw {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    finiteSndMarginal (splitBlockLaw μ m n) = μ.law n := by
  funext v
  change (∑ u : Fin m → C, splitBlockLaw μ m n (u, v)) = μ.law n v
  exact sum_prefix_splitBlockLaw μ m n v

/-- Splitting an `(m+n)`-block into its first and last blocks has precisely the two
stationary marginals. This is the finite reindexing in Kamae 1973, Lemma 3.2 (p. 139). -/
theorem blockFamily_split_marginals {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    finiteFstMarginal (splitBlockLaw μ m n) = μ.law m ∧
      finiteSndMarginal (splitBlockLaw μ m n) = μ.law n :=
  ⟨finiteFstMarginal_splitBlockLaw μ m n,
    finiteSndMarginal_splitBlockLaw μ m n⟩

/-- Block entropy is subadditive. The proof splits a block and applies finite entropy
subadditivity to its two marginals, as in Kamae 1973, Lemma 3.2 (p. 139). -/
theorem blockEntropy_subadditive {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    μ.blockEntropy (m + n) ≤ μ.blockEntropy m + μ.blockEntropy n := by
  have h := finiteLawEntropy_le_add_marginals
    (splitBlockLaw μ m n)
    (splitBlockLaw_nonneg μ m n)
    (splitBlockLaw_sum μ m n)
  rw [splitBlockLaw_entropy,
    finiteFstMarginal_splitBlockLaw, finiteSndMarginal_splitBlockLaw] at h
  exact h

private theorem sum_div_const {D : Type*} [Fintype D]
    (p : D → ℝ) (s : ℝ) :
    (∑ d, p d / s) = (∑ d, p d) / s := by
  classical
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]

private def scaledEntropy {D : Type*} [Fintype D] (p : D → ℝ) : ℝ :=
  finiteLawEntropy p - Real.negMulLog (∑ d, p d)

private theorem pointwise_zero_of_sum_zero {D : Type*} [Fintype D]
    (p : D → ℝ) (h0 : ∀ d, 0 ≤ p d) (hsum : ∑ d, p d = 0) :
    ∀ d, p d = 0 := by
  classical
  intro d
  apply le_antisymm
  · calc
      p d ≤ ∑ e, p e := Finset.single_le_sum
        (f := p) (fun e _ => h0 e) (Finset.mem_univ d)
      _ = 0 := hsum
  · exact h0 d

private theorem scaledEntropy_eq_mass_mul {D : Type*} [Fintype D]
    (p : D → ℝ) (hmass : 0 < ∑ d, p d) :
    scaledEntropy p =
      (∑ d, p d) * finiteLawEntropy (fun d => p d / ∑ e, p e) := by
  classical
  let s : ℝ := ∑ d, p d
  have hs : s ≠ 0 := ne_of_gt (by simpa only [s] using hmass)
  have hp (d : D) : s * (p d / s) = p d := by
    field_simp [hs]
  have hqsum : ∑ d, p d / s = 1 := by
    rw [sum_div_const]
    change s / s = 1
    exact div_self hs
  calc
    scaledEntropy p =
        (∑ d, Real.negMulLog (p d)) - Real.negMulLog s := by
      rfl
    _ = (∑ d, Real.negMulLog (s * (p d / s))) - Real.negMulLog s := by
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      rw [hp d]
    _ = s * finiteLawEntropy (fun d => p d / s) := by
      simp only [Real.negMulLog_mul, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hqsum]
      simp [finiteLawEntropy]
    _ = (∑ d, p d) *
        finiteLawEntropy (fun d => p d / ∑ e, p e) := by
      rfl

private theorem scaledEntropy_nonneg {D : Type*} [Fintype D]
    (p : D → ℝ) (h0 : ∀ d, 0 ≤ p d) :
    0 ≤ scaledEntropy p := by
  classical
  let s : ℝ := ∑ d, p d
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun d _ => h0 d
  by_cases hs : s = 0
  · have hpzero : ∀ d, p d = 0 :=
      pointwise_zero_of_sum_zero p h0 (by simpa only [s] using hs)
    simp [scaledEntropy, finiteLawEntropy, hpzero]
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    rw [scaledEntropy_eq_mass_mul p (by simpa only [s] using hspos)]
    apply mul_nonneg hspos.le
    apply finiteLawEntropy_nonneg
    · intro d
      exact div_nonneg (h0 d) hspos.le
    · change (∑ d, p d / s) = 1
      rw [sum_div_const]
      change s / s = 1
      exact div_self hs

private theorem sum_finiteFstMarginal {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) :
    (∑ a, finiteFstMarginal p a) = ∑ x, p x := by
  classical
  unfold finiteFstMarginal
  rw [Fintype.sum_prod_type]

private theorem sum_finiteSndMarginal {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) :
    (∑ b, finiteSndMarginal p b) = ∑ x, p x := by
  classical
  unfold finiteSndMarginal
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private theorem scaledEntropy_le_add_marginals
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    scaledEntropy p ≤ scaledEntropy (finiteFstMarginal p) +
      scaledEntropy (finiteSndMarginal p) := by
  classical
  let s : ℝ := ∑ x, p x
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => h0 x
  by_cases hs : s = 0
  · have hpzero : ∀ x, p x = 0 :=
      pointwise_zero_of_sum_zero p h0 (by simpa only [s] using hs)
    have hfst : finiteFstMarginal p = fun _ => 0 := by
      funext a
      simp [finiteFstMarginal, hpzero]
    have hsnd : finiteSndMarginal p = fun _ => 0 := by
      funext b
      simp [finiteSndMarginal, hpzero]
    rw [hfst, hsnd]
    simp [scaledEntropy, finiteLawEntropy, hpzero]
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    let q : A × B → ℝ := fun x => p x / s
    have hq0 : ∀ x, 0 ≤ q x := fun x => div_nonneg (h0 x) hspos.le
    have hqsum : ∑ x, q x = 1 := by
      change (∑ x, p x / s) = 1
      rw [sum_div_const]
      change s / s = 1
      exact div_self hs
    have hqsub := finiteLawEntropy_le_add_marginals q hq0 hqsum
    have hpScale : scaledEntropy p = s * finiteLawEntropy q := by
      change scaledEntropy p =
        (∑ x, p x) * finiteLawEntropy (fun x => p x / ∑ y, p y)
      exact scaledEntropy_eq_mass_mul p (by simpa only [s] using hspos)
    have hfstsum : (∑ a, finiteFstMarginal p a) = s := by
      rw [sum_finiteFstMarginal]
    have hsndsum : (∑ b, finiteSndMarginal p b) = s := by
      rw [sum_finiteSndMarginal]
    have hfstpos : 0 < ∑ a, finiteFstMarginal p a := by
      rw [hfstsum]
      exact hspos
    have hsndpos : 0 < ∑ b, finiteSndMarginal p b := by
      rw [hsndsum]
      exact hspos
    have hqfst :
        finiteFstMarginal q = fun a => finiteFstMarginal p a / s := by
      funext a
      change (∑ b, p (a, b) / s) = (∑ b, p (a, b)) / s
      exact sum_div_const (fun b => p (a, b)) s
    have hqsnd :
        finiteSndMarginal q = fun b => finiteSndMarginal p b / s := by
      funext b
      change (∑ a, p (a, b) / s) = (∑ a, p (a, b)) / s
      exact sum_div_const (fun a => p (a, b)) s
    have hfstScale :
        scaledEntropy (finiteFstMarginal p) =
          s * finiteLawEntropy (finiteFstMarginal q) := by
      have h := scaledEntropy_eq_mass_mul (finiteFstMarginal p) hfstpos
      rw [hfstsum] at h
      rw [← hqfst] at h
      exact h
    have hsndScale :
        scaledEntropy (finiteSndMarginal p) =
          s * finiteLawEntropy (finiteSndMarginal q) := by
      have h := scaledEntropy_eq_mass_mul (finiteSndMarginal p) hsndpos
      rw [hsndsum] at h
      rw [← hqsnd] at h
      exact h
    rw [hpScale, hfstScale, hsndScale]
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hqsub hspos.le

private theorem finiteConditionalEntropy_eq_sum_scaledEntropy
    {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ) :
    finiteConditionalEntropy p =
      ∑ a, scaledEntropy (fun b => p (a, b)) := by
  classical
  unfold finiteConditionalEntropy scaledEntropy finiteLawEntropy finiteFstMarginal
  rw [Fintype.sum_prod_type, Finset.sum_sub_distrib]

/-- Finite conditional entropy is nonnegative for nonnegative weights.
Kamae (1973), Lemma 3.2. -/
theorem finiteConditionalEntropy_nonneg
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    0 ≤ finiteConditionalEntropy p := by
  classical
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy]
  exact Finset.sum_nonneg fun a _ =>
    scaledEntropy_nonneg (fun b => p (a, b)) (fun b => h0 (a, b))

private theorem sum_scaledEntropy_fibers_le_snd
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    (∑ a, scaledEntropy (fun b => p (a, b))) ≤
      scaledEntropy (finiteSndMarginal p) := by
  have hsub := scaledEntropy_le_add_marginals p h0
  rw [← finiteConditionalEntropy_eq_sum_scaledEntropy p]
  unfold finiteConditionalEntropy scaledEntropy at hsub ⊢
  rw [sum_finiteFstMarginal, sum_finiteSndMarginal] at hsub
  rw [sum_finiteSndMarginal]
  linarith

private def conditionalLeftMarginal
    {A B C : Type*} [Fintype C]
    (p : A × (B × C) → ℝ) : A × B → ℝ :=
  fun x => ∑ c, p (x.1, (x.2, c))

private def conditionalRightMarginal
    {A B C : Type*} [Fintype B]
    (p : A × (B × C) → ℝ) : A × C → ℝ :=
  fun x => ∑ b, p (x.1, (b, x.2))

private theorem finiteConditionalEntropy_subadditive
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : A × (B × C) → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    finiteConditionalEntropy p ≤
      finiteConditionalEntropy (conditionalLeftMarginal p) +
      finiteConditionalEntropy (conditionalRightMarginal p) := by
  classical
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy p]
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy (conditionalLeftMarginal p)]
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy (conditionalRightMarginal p)]
  calc
    (∑ a, scaledEntropy (fun bc => p (a, bc))) ≤
        ∑ a, (scaledEntropy
          (finiteFstMarginal (fun bc => p (a, bc))) +
          scaledEntropy
          (finiteSndMarginal (fun bc => p (a, bc)))) := by
      apply Finset.sum_le_sum
      intro a _
      exact scaledEntropy_le_add_marginals
        (fun bc => p (a, bc)) (fun bc => h0 (a, bc))
    _ = (∑ a, scaledEntropy (fun b => conditionalLeftMarginal p (a, b))) +
        ∑ a, scaledEntropy (fun c => conditionalRightMarginal p (a, c)) := by
      rw [Finset.sum_add_distrib]
      rfl

private def forgetSecondBase
    {A C B : Type*} [Fintype C]
    (p : (A × C) × B → ℝ) : A × B → ℝ :=
  fun x => ∑ c, p ((x.1, c), x.2)

private def forgetFirstBase
    {A C B : Type*} [Fintype A]
    (p : (A × C) × B → ℝ) : C × B → ℝ :=
  fun x => ∑ a, p ((a, x.1), x.2)

private theorem finiteConditionalEntropy_forgetSecondBase_le
    {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]
    (p : (A × C) × B → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    finiteConditionalEntropy p ≤
      finiteConditionalEntropy (forgetSecondBase p) := by
  classical
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy p]
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy (forgetSecondBase p)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro a _
  let pa : C × B → ℝ := fun cb => p ((a, cb.1), cb.2)
  have h := sum_scaledEntropy_fibers_le_snd pa
    (fun cb => h0 ((a, cb.1), cb.2))
  have hmarg : finiteSndMarginal pa = fun b => ∑ c, p ((a, c), b) := by
    rfl
  rw [hmarg] at h
  exact h

private theorem finiteConditionalEntropy_forgetFirstBase_le
    {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]
    (p : (A × C) × B → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    finiteConditionalEntropy p ≤
      finiteConditionalEntropy (forgetFirstBase p) := by
  classical
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy p]
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy (forgetFirstBase p)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro c _
  let pc : A × B → ℝ := fun ab => p ((ab.1, c), ab.2)
  have h := sum_scaledEntropy_fibers_le_snd pc
    (fun ab => h0 ((ab.1, c), ab.2))
  have hmarg : finiteSndMarginal pc = fun b => ∑ a, p ((a, c), b) := by
    rfl
  rw [hmarg] at h
  exact h

private def firstOutputMarginal
    {A C B D : Type*} [Fintype D]
    (p : (A × C) × (B × D) → ℝ) : (A × C) × B → ℝ :=
  fun x => ∑ d, p (x.1, (x.2, d))

private def secondOutputMarginal
    {A C B D : Type*} [Fintype B]
    (p : (A × C) × (B × D) → ℝ) : (A × C) × D → ℝ :=
  fun x => ∑ b, p (x.1, (b, x.2))

/-- The joint marginal on the two first coordinates.
Kamae (1973), Lemma 3.2. -/
def coupledLeftMarginal
    {A C B D : Type*} [Fintype C] [Fintype D]
    (p : (A × C) × (B × D) → ℝ) : A × B → ℝ :=
  fun x => ∑ c, ∑ d, p ((x.1, c), (x.2, d))

/-- The joint marginal on the two second coordinates.
Kamae (1973), Lemma 3.2. -/
def coupledRightMarginal
    {A C B D : Type*} [Fintype A] [Fintype B]
    (p : (A × C) × (B × D) → ℝ) : C × D → ℝ :=
  fun x => ∑ a, ∑ b, p ((a, x.1), (b, x.2))

/-- Conditional entropy of a pair is bounded by the sum of its coordinate bounds.
Kamae (1973), Lemma 3.2. -/
theorem finiteConditionalEntropy_pair_le
    {A C B D : Type*} [Fintype A] [Fintype C] [Fintype B] [Fintype D]
    (p : (A × C) × (B × D) → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    finiteConditionalEntropy p ≤
      finiteConditionalEntropy (coupledLeftMarginal p) +
      finiteConditionalEntropy (coupledRightMarginal p) := by
  classical
  have hsplit := finiteConditionalEntropy_subadditive p h0
  have hleft := finiteConditionalEntropy_forgetSecondBase_le
    (firstOutputMarginal p)
    (fun x => Finset.sum_nonneg fun d _ => h0 (x.1, (x.2, d)))
  have hright := finiteConditionalEntropy_forgetFirstBase_le
    (secondOutputMarginal p)
    (fun x => Finset.sum_nonneg fun b _ => h0 (x.1, (b, x.2)))
  change finiteConditionalEntropy p ≤
      finiteConditionalEntropy (firstOutputMarginal p) +
      finiteConditionalEntropy (secondOutputMarginal p) at hsplit
  change finiteConditionalEntropy (firstOutputMarginal p) ≤
      finiteConditionalEntropy (coupledLeftMarginal p) at hleft
  change finiteConditionalEntropy (secondOutputMarginal p) ≤
      finiteConditionalEntropy (coupledRightMarginal p) at hright
  exact hsplit.trans (add_le_add hleft hright)

end

end Agafonov.Kamae1973
