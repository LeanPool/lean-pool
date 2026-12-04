/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PIMatrixRegev
public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.Proofs.RingProperties.P85.Def

/-! # A prime PI ring has finite left uniform dimension

**Theorem** (`P51.false_of_iSupIndep_of_P9`).  Let `R` be a prime ring satisfying a multilinear
identity `∑_σ c_σ x_{σ0} ⋯ x_{σ(d-1)}` with `c_1 = 1`.  Then `R` has no `d` independent nonzero
left ideals, so its left uniform dimension is at most `d - 1` (`P51.P85_left_of_P9_of_P51`).

This is the "PI-induction" of L. H. Rowen, *Ring Theory*, Vol. II, Academic Press (1988),
§6.1, Exercises 17 and 17′ (Posner's original theorem, that prime PI rings are Goldie, verified
directly from the Goldie conditions).  No central polynomials are needed.

**Proof.**  Let `L 0, …, L (d-1)` be independent nonzero left ideals.  For `m ≤ d` let `S m` be
the permutations fixing every `i ≥ m`, and `f_m(y_0,…,y_{m-1}) = ∑_{σ ∈ S m} c_σ y_{σ0} ⋯
    y_{σ(m-1)}`.
We show `f_m` vanishes whenever `y_i ∈ L i`, by downward induction on `m`; `f_d` is the identity.
Given `f_{m+1}`, evaluate it at `y_m = r v` with `0 ≠ v ∈ L m`: the monomials with `σ m = m` sum to
`f_m(y) r v ∈ L m`, while every other monomial ends in some `y_j ∈ L j`, `j < m`.  Independence
forces `f_m(y) r v = 0` for every `r`, and primeness gives `f_m(y) = 0`.  Finally
`f_0 = c_1 = 1`, so `1 = 0`. -/

@[expose] public section



namespace DartLean

namespace P51

variable {R : Type*} [Ring R]

/-- The permutations of `Fin d` fixing every index `≥ m`. -/
def fixAbove (d m : ℕ) : Finset (Equiv.Perm (Fin d)) :=
  Finset.univ.filter fun σ => ∀ i : Fin d, m ≤ (i : ℕ) → σ i = i

theorem mem_fixAbove {d m : ℕ} {σ : Equiv.Perm (Fin d)} :
    σ ∈ fixAbove d m ↔ ∀ i : Fin d, m ≤ (i : ℕ) → σ i = i := by
  simp [fixAbove]

/-- A permutation fixing every index `≥ m` maps indices `< m` to indices `< m`. -/
theorem lt_of_mem_fixAbove {d m : ℕ} {σ : Equiv.Perm (Fin d)} (hσ : σ ∈ fixAbove d m)
    {i : Fin d} (hi : (i : ℕ) < m) : (σ i : ℕ) < m := by
  by_contra h
  have h1 := (mem_fixAbove.mp hσ) (σ i) (not_lt.mp h)
  have : σ i = i := σ.injective h1
  rw [this] at h
  exact h hi

/-- The partial identity `f_m` of the module docstring. -/
noncomputable def partialPI {d : ℕ} (c : Equiv.Perm (Fin d) → ℤ) (m : ℕ) (hm : m ≤ d)
    (V : Fin d → R) : R :=
  ∑ σ ∈ fixAbove d m, c σ • (List.ofFn fun i : Fin m => V (σ (Fin.castLE hm i))).prod

/-- One peeling step of the induction. -/
theorem partialPI_eq_zero_of_succ (hR : P9 R) {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ}
    {L : Fin d → Submodule R R} (hind : iSupIndep L) {m : ℕ} (hm : m + 1 ≤ d)
    (hne : L ⟨m, hm⟩ ≠ ⊥)
    (h : ∀ V : Fin d → R, (∀ i, V i ∈ L i) → partialPI c (m + 1) hm V = 0)
    (V : Fin d → R) (hV : ∀ i, V i ∈ L i) :
    partialPI c m (Nat.le_of_succ_le hm) V = 0 := by
  classical
  set a : Fin d := ⟨m, hm⟩ with ha
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set A := partialPI c m (Nat.le_of_succ_le hm) V with hA
  -- the span of the earlier ideals
  set B : Submodule R R := ⨆ (j : Fin d) (_ : j ≠ a), L j with hB
  refine (hR A v fun r => ?_).resolve_right hv0
  set W := Function.update V a (r * v) with hW
  have hWmem : ∀ i, W i ∈ L i := by
    intro i
    by_cases hi : i = a
    · subst hi; simpa [hW] using (L a).smul_mem r hv
    · simpa [hW, Function.update_of_ne hi] using hV i
  have hsplit : ∀ σ : Equiv.Perm (Fin d),
      (List.ofFn fun i : Fin (m + 1) => W (σ (Fin.castLE hm i))).prod =
        (List.ofFn fun i : Fin m => W (σ (Fin.castLE (Nat.le_of_succ_le hm) i))).prod *
          W (σ a) := by
    intro σ
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    rfl
  -- monomials with `σ m = m`
  have hfix : ∀ σ ∈ fixAbove d m,
      (List.ofFn fun i : Fin m => W (σ (Fin.castLE (Nat.le_of_succ_le hm) i))).prod =
        (List.ofFn fun i : Fin m => V (σ (Fin.castLE (Nat.le_of_succ_le hm) i))).prod := by
    intro σ hσ
    congr 1
    refine List.ofFn_inj.mpr (funext fun i => ?_)
    have hlt := lt_of_mem_fixAbove hσ (i := Fin.castLE (Nat.le_of_succ_le hm) i) i.isLt
    have hne : σ (Fin.castLE (Nat.le_of_succ_le hm) i) ≠ a := by
      intro h; rw [h] at hlt; simp [ha] at hlt
    simp [hW, Function.update_of_ne hne]
  have hsub : fixAbove d m ⊆ fixAbove d (m + 1) := by
    intro σ hσ
    rw [mem_fixAbove] at hσ ⊢
    exact fun i hi => hσ i (by omega)
  have hfixa : ∀ σ ∈ fixAbove d m, σ a = a := fun σ hσ => mem_fixAbove.mp hσ a le_rfl
  have hrest : ∀ σ ∈ fixAbove d (m + 1) \ fixAbove d m,
      c σ • ((List.ofFn fun i : Fin m => W (σ (Fin.castLE (Nat.le_of_succ_le hm) i))).prod *
        W (σ a)) ∈ B := by
    intro σ hσ
    rw [Finset.mem_sdiff] at hσ
    have hσa : σ a ≠ a := by
      intro h
      apply hσ.2
      rw [mem_fixAbove]
      intro i hi
      rcases Nat.lt_or_ge (i : ℕ) (m + 1) with h' | h'
      · have : i = a := Fin.ext (by simp [ha]; omega)
        rw [this, h]
      · exact mem_fixAbove.mp hσ.1 i h'
    refine Submodule.smul_of_tower_mem _ _ ?_
    refine (le_iSup₂ (f := fun (j : Fin d) (_ : j ≠ a) => L j) (σ a) hσa) ?_
    exact (L (σ a)).smul_mem _ (hWmem _)
  have hW0 := h W hWmem
  simp only [partialPI] at hW0
  rw [← Finset.sum_sdiff hsub] at hW0
  have hmain : (∑ σ ∈ fixAbove d m, c σ •
      (List.ofFn fun i : Fin (m + 1) => W (σ (Fin.castLE hm i))).prod) = A * (r * v) := by
    rw [hA, partialPI, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hsplit, hfix σ hσ, hfixa σ hσ, smul_mul_assoc]
    simp [hW]
  rw [hmain] at hW0
  have hmemB : A * (r * v) ∈ B := by
    rw [eq_neg_of_add_eq_zero_right hW0]
    refine B.neg_mem (B.sum_mem fun σ hσ => ?_)
    rw [hsplit]
    exact hrest σ hσ
  have hmemL : A * (r * v) ∈ L a := (L a).smul_mem A ((L a).smul_mem r hv)
  have hdisj := (iSupIndep_def.mp hind) a
  have : A * (r * v) = 0 := (Submodule.disjoint_def.mp hdisj) _ hmemL hmemB
  rw [mul_assoc]; exact this

/-- **A prime PI ring has no `d` independent nonzero left ideals** (`d` = degree of a multilinear
identity with coefficient `1`): the hypotheses force `1 = 0`. -/
theorem one_eq_zero_of_iSupIndep (hR : P9 R) {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ}
    (hc : c 1 = 1) (hid : ∀ V : Fin d → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0)
    {L : Fin d → Submodule R R} (hne : ∀ i, L i ≠ ⊥) (hind : iSupIndep L) : (1 : R) = 0 := by
  classical
  -- every `f_m` vanishes on `∏ L i`
  have key : ∀ k (hk : k ≤ d), ∀ V : Fin d → R, (∀ i, V i ∈ L i) →
      partialPI c (d - k) (Nat.sub_le d k) V = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ V _
      have h1 : fixAbove d (d - 0) = Finset.univ :=
        Finset.filter_true_of_mem fun σ _ i hi => absurd i.isLt (by omega)
      simp only [partialPI, h1]
      simpa using hid V
    | succ k ih =>
      intro hk V hV
      have hm : d - (k + 1) + 1 ≤ d := by omega
      have e : d - (k + 1) + 1 = d - k := by omega
      refine partialPI_eq_zero_of_succ hR hind hm (hne _) (fun W hW => ?_) V hV
      have := ih (by omega) W hW
      convert this using 2
  have h0 := key d le_rfl (fun _ => 0) fun i => (L i).zero_mem
  simp only [Nat.sub_self, partialPI] at h0
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))] at h0
  · simpa [hc] using h0
  · intro σ hσ h1
    exact absurd (Equiv.ext fun i => mem_fixAbove.mp hσ i (Nat.zero_le _)) h1
  · intro h1
    exact absurd (mem_fixAbove.mpr fun _ _ => rfl) h1

/-- Bounded form: a nontrivial prime ring with a multilinear identity of degree `d` (coefficient
`1`) has no family of `d` independent nonzero left ideals. -/
theorem false_of_iSupIndep [Nontrivial R] (hR : P9 R) {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ}
    (hc : c 1 = 1) (hid : ∀ V : Fin d → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0)
    {L : Fin d → Submodule R R} (hne : ∀ i, L i ≠ ⊥) (hind : iSupIndep L) : False :=
  one_ne_zero (one_eq_zero_of_iSupIndep hR hc hid hne hind)

/-- **A prime PI ring has finite left uniform dimension** (Rowen, *Ring Theory* II, §6.1,
Ex. 17′; Posner). -/
theorem P85_left_of_P9_of_P51 (hR : P9 R) (hPI : P51 R) : P85.left R := by
  rintro ⟨f, hne, hind⟩
  obtain ⟨d, c, hc, hid⟩ := Regev.exists_perm_identity hPI
  have : Nontrivial R := by
    obtain ⟨x, -, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne 0)
    exact ⟨⟨x, 0, hx⟩⟩
  exact false_of_iSupIndep hR hc hid (L := fun i : Fin d => f i) (fun i => hne i)
    (hind.comp Fin.val_injective)

end P51

end DartLean
