/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.GrassmannSupport.TriangularPositivity
public import LeanPool.GrassmannSupport.SubspaceCounting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Lemma

/-!
# Minimum support and the incidence certificate

Resolves the conjecture of Filmus–Ihringer (`arXiv:2612.11396`, Section 7, eq. (19)) and
Kiermaier–Mannaert–Wassermann (2025, Remark 4.5) affirmatively: for every
finite field `K` (`q = |K|`) and all `n ≥ 2k`, `0 ≤ d ≤ k`,
`m_q(n, k, d) = [n - d choose k - d]_q`.

## Proof Architecture
The formalization is split into four modules mirroring the paper:

1. `GaussianBinomial` — natural-number recursion, Gaussian absorption, basis-counting product
   identity, and the closed-form intersection counts `tailCount` (`C_{r, s}`).
2. `TriangularPositivity` — back-substitution construction of `tailWeight` solving
   `∑_{s ∈ [r, d)} C_{r, s} w_s = 1` and its division-free `TP₂` proof of strict positivity
   `w_r > 0`.
3. `SubspaceCounting` — zero-quotient double counting of subspace extensions yielding
   `|Ω_k(V)| = [n choose k]_q`, `|S_A| = [n - d choose k - d]_q`, and Le's Lemma 3
   (`|{Y ∈ Ω_k(V) : A ≤ Y, dim (X ∩ Y) = s}| = C_{r, s}`).
4. `Solution` (this file) — constructs the fractional `q`-Steiner dual certificate
   `h_X = 1_{X} + g_X` pinned at `X`, establishes the exact inner-product identity (eq. (14)),
   and proves Theorem 1 (sharp `ℓ₁/ℓ_∞` bound `nonneg_sum_ge_gaussBinom_mul`, exact minimum
   support `conjecture_holds`, and the `d`-intersecting equality criterion
   `min_support_d_intersecting`), closing `main_target`.
-/

@[expose] public section

namespace GrassmannMinSupport

/-! ## Dual Certificate and Inner-Product Identity (`1 ≤ d < k`) -/

/-- The tail weight function `g_X : Ω_k(V) → ℝ` pinned at `X`, supported on
`{Y ∈ Ω_k(V) : dim (X ∩ Y) < d}` with value `w_{dim (X ∩ Y)}`. -/
noncomputable def tailPart {K : Type} [Field K] [Fintype K] {n k : ℕ} (d : ℕ)
    (X Y : SubspaceOfDim K n k) : ℝ :=
  if Module.finrank K ↥(X.1 ⊓ Y.1) < d then
    tailWeight (Fintype.card K) n k d (Module.finrank K ↥(X.1 ⊓ Y.1))
  else 0

/-- The fractional `q`-Steiner dual certificate `h_X = 1_{X} + g_X : Ω_k(V) → ℝ` pinned at `X`. -/
private noncomputable def dualCert {K : Type} [Field K] [Fintype K] {n k : ℕ} (d : ℕ)
    (X Y : SubspaceOfDim K n k) : ℝ :=
  open Classical in
  (if Y = X then 1 else 0) + tailPart d X Y

private lemma tailPart_nonneg {K : Type} [Field K] [Fintype K] {n k d : ℕ}
    (hn : 2 * k ≤ n) (hd : d < k) (X Y : SubspaceOfDim K n k) :
    0 ≤ tailPart d X Y := by
  unfold tailPart
  split_ifs with hlt
  · exact le_of_lt (tailWeight_pos Fintype.one_lt_card hn hd hlt)
  · exact le_rfl

/-- Every `d`-pencil `[A]` sums to `[n - d choose k - d]_q` over `Ω_k(V)`. -/
private lemma sum_pencil_eq_gaussBinom {K : Type} [Field K] [Fintype K] {n k d : ℕ}
    [Fintype (SubspaceOfDim K n k)] (hd : d ≤ k) (hk : k ≤ n) (A : SubspaceOfDim K n d) :
    ∑ Y : SubspaceOfDim K n k, pencil K n k A.1 Y =
      (gaussBinom (Fintype.card K) (n - d) (k - d) : ℝ) := by
  classical
  have hsum :
      ∑ Y : SubspaceOfDim K n k, pencil K n k A.1 Y =
        ∑ Y ∈ Finset.univ.filter (fun Y : SubspaceOfDim K n k => A.1 ≤ Y.1), (1 : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro Y _
    simp [pencil, Set.indicator]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
    card_star hd hk A]

/-- The dual certificate `h_X` satisfies `⟨h_X, [A]⟩ = 1` for every `d`-subspace `A ∈ Ω_d(V)`. -/
private lemma dualCert_inner_pencil {K : Type} [Field K] [Fintype K] {n k d : ℕ}
    [Fintype (SubspaceOfDim K n k)] (hn : 2 * k ≤ n) (hd : d < k)
    (X : SubspaceOfDim K n k) (A : SubspaceOfDim K n d) :
    ∑ Y : SubspaceOfDim K n k, dualCert d X Y * pencil K n k A.1 Y = 1 := by
  classical
  have hsplit :
      ∑ Y : SubspaceOfDim K n k, dualCert d X Y * pencil K n k A.1 Y =
        pencil K n k A.1 X + ∑ Y : SubspaceOfDim K n k, tailPart d X Y * pencil K n k A.1 Y := by
    have hterm : ∀ Y : SubspaceOfDim K n k,
        dualCert d X Y * pencil K n k A.1 Y =
          (if Y = X then pencil K n k A.1 Y else 0) + tailPart d X Y * pencil K n k A.1 Y := by
      intro Y
      unfold dualCert
      split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [hsplit]
  by_cases hAX : A.1 ≤ X.1
  · have hpX : pencil K n k A.1 X = 1 := by simp [pencil, Set.indicator, hAX]
    have htail : ∑ Y : SubspaceOfDim K n k, tailPart d X Y * pencil K n k A.1 Y = 0 := by
      apply Finset.sum_eq_zero
      intro Y _
      by_cases hAY : A.1 ≤ Y.1
      · have hle : A.1 ≤ X.1 ⊓ Y.1 := le_inf hAX hAY
        have hdim : d ≤ Module.finrank K ↥(X.1 ⊓ Y.1) := by
          rw [← A.2]
          exact Submodule.finrank_mono hle
        have hzero : tailPart d X Y = 0 := by
          have hnot : ¬ Module.finrank K ↥(X.1 ⊓ Y.1) < d := by omega
          simp only [tailPart, hnot, ↓reduceIte]
        rw [hzero, zero_mul]
      · have hpY : pencil K n k A.1 Y = 0 := by simp [pencil, Set.indicator, hAY]
        rw [hpY, mul_zero]
    rw [hpX, htail, add_zero]
  · have hpX : pencil K n k A.1 X = 0 := by simp [pencil, Set.indicator, hAX]
    rw [hpX, zero_add]
    set r := Module.finrank K ↥(A.1 ⊓ X.1)
    have hlt_sub : A.1 ⊓ X.1 < A.1 := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro heq
      apply hAX
      rw [← heq]
      exact inf_le_right
    have hrd : r < d := by
      have h := Submodule.finrank_lt_finrank_of_lt hlt_sub
      rwa [A.2] at h
    let S := Finset.univ.filter
      (fun Y : SubspaceOfDim K n k => A.1 ≤ Y.1 ∧ Module.finrank K ↥(X.1 ⊓ Y.1) < d)
    have hfilt :
        ∑ Y : SubspaceOfDim K n k, tailPart d X Y * pencil K n k A.1 Y =
          ∑ Y ∈ S, tailWeight (Fintype.card K) n k d (Module.finrank K ↥(X.1 ⊓ Y.1)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro Y _
      by_cases hAY : A.1 ≤ Y.1
      · by_cases hlt : Module.finrank K ↥(X.1 ⊓ Y.1) < d
        · simp [tailPart, pencil, Set.indicator, hAY, hlt]
        · simp [tailPart, pencil, Set.indicator, hAY, hlt]
      · simp [pencil, Set.indicator, hAY]
    rw [hfilt]
    have hmaps : ∀ Y ∈ S, Module.finrank K ↥(X.1 ⊓ Y.1) ∈ Finset.Ico r d := by
      intro Y hYS
      have hcond := (Finset.mem_filter.mp hYS).2
      rw [Finset.mem_Ico]
      refine ⟨?_, hcond.2⟩
      have hle : A.1 ⊓ X.1 ≤ X.1 ⊓ Y.1 := le_inf inf_le_right (inf_le_left.trans hcond.1)
      exact Submodule.finrank_mono hle
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hslice : ∀ s ∈ Finset.Ico r d,
        ∑ Y ∈ S.filter (fun Y => Module.finrank K ↥(X.1 ⊓ Y.1) = s),
            tailWeight (Fintype.card K) n k d (Module.finrank K ↥(X.1 ⊓ Y.1)) =
          (tailCount (Fintype.card K) n k d r s : ℝ) * tailWeight (Fintype.card K) n k d s := by
      intro s hs
      have hrs : r ≤ s := (Finset.mem_Ico.mp hs).1
      have hsd : s < d := (Finset.mem_Ico.mp hs).2
      have hcongr :
          ∑ Y ∈ S.filter (fun Y => Module.finrank K ↥(X.1 ⊓ Y.1) = s),
              tailWeight (Fintype.card K) n k d (Module.finrank K ↥(X.1 ⊓ Y.1)) =
            ∑ _Y ∈ S.filter (fun Y => Module.finrank K ↥(X.1 ⊓ Y.1) = s),
              tailWeight (Fintype.card K) n k d s := by
        apply Finset.sum_congr rfl
        intro Y hY
        rw [(Finset.mem_filter.mp hY).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hset_eq :
          S.filter (fun Y => Module.finrank K ↥(X.1 ⊓ Y.1) = s) =
            Finset.univ.filter
              (fun Y : SubspaceOfDim K n k => A.1 ≤ Y.1 ∧ Module.finrank K ↥(X.1 ⊓ Y.1) = s) := by
        ext Y
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hsd⟩, h3⟩⟩
      rw [hset_eq, ← Fintype.card_subtype,
        card_tail_slice hn hd X A rfl hrd hrs hsd]
    rw [Finset.sum_congr rfl hslice]
    have hq1 : 1 ≤ Fintype.card K := by
      have := Fintype.one_lt_card (α := K)
      omega
    exact tailWeight_sum_eq_one hq1 hn (by omega) hrd

/-- Exact dual-certificate identity (Le, Section 3): for every degree-`≤ d` function `f`
(`1 ≤ d < k`, `n ≥ 2k`) and every `X ∈ Ω_k(V)`,
`(1 / [n - d choose k - d]_q) · ∑_Y f(Y) = f(X) + ∑_Y g_X(Y) · f(Y)`. -/
theorem dualCert_identity {K : Type} [Field K] [Fintype K] {n k d : ℕ}
    [Fintype (SubspaceOfDim K n k)] (hn : 2 * k ≤ n) (hd : d < k)
    {f : SubspaceOfDim K n k → ℝ} (hf : HasDegreeLe K n k d f)
    (X : SubspaceOfDim K n k) :
    (1 / (gaussBinom (Fintype.card K) (n - d) (k - d) : ℝ)) *
        (∑ Y : SubspaceOfDim K n k, f Y) =
      f X + ∑ Y : SubspaceOfDim K n k, tailPart d X Y * f Y := by
  classical
  set M : ℝ := (gaussBinom (Fintype.card K) (n - d) (k - d) : ℝ)
  have hM_ne : M ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (gaussBinom_pos (Fintype.card K) (by omega)))
  have hinner :
      ∑ Y : SubspaceOfDim K n k, dualCert d X Y * f Y =
        (1 / M) * ∑ Y : SubspaceOfDim K n k, f Y := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨A, rfl⟩
      rw [dualCert_inner_pencil hn hd X A, sum_pencil_eq_gaussBinom (by omega) (by omega) A]
      change 1 = (1 / M) * M
      field_simp [hM_ne]
    · simp
    · intro f₁ f₂ _ _ ih₁ ih₂
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [ih₁, ih₂]
    · intro c f₁ _ ih
      simp only [Pi.smul_apply, smul_eq_mul]
      have h1 :
          ∑ Y : SubspaceOfDim K n k, dualCert d X Y * (c * f₁ Y) =
            c * ∑ Y : SubspaceOfDim K n k, dualCert d X Y * f₁ Y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro Y _
        ring
      have h2 :
          ∑ Y : SubspaceOfDim K n k, c * f₁ Y = c * ∑ Y : SubspaceOfDim K n k, f₁ Y :=
        (Finset.mul_sum _ _ _).symm
      rw [h1, h2, ih]
      ring
  rw [← hinner]
  have hterm : ∀ Y : SubspaceOfDim K n k,
      dualCert d X Y * f Y = (if Y = X then f Y else 0) + tailPart d X Y * f Y := by
    intro Y
    unfold dualCert
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma charFun_nonneg {K : Type} [Field K] {n k : ℕ}
    (F : Finset (SubspaceOfDim K n k)) (Y : SubspaceOfDim K n k) :
    0 ≤ charFun K n k F Y := by
  classical
  by_cases h : Y ∈ F <;> simp [charFun, Set.indicator, h]

private lemma sum_charFun {K : Type} [Field K] {n k : ℕ} [Fintype (SubspaceOfDim K n k)]
    (F : Finset (SubspaceOfDim K n k)) :
    ∑ Y : SubspaceOfDim K n k, charFun K n k F Y = (F.card : ℝ) := by
  classical
  calc
    _ = ∑ Y ∈ F, (1 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ F)]
      · exact Finset.sum_congr rfl fun Y hY ↦ by simp [charFun, Set.indicator, hY]
      · intro Y _ hY
        simp [charFun, Set.indicator, hY]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ## Theorem 1: Sharp `ℓ₁/ℓ_∞` Bound, Minimum Support, and `d`-Intersecting Extremals -/

private lemma hasDegreeLe_zero_const {K : Type} [Field K] {n k : ℕ}
    {f : SubspaceOfDim K n k → ℝ} (hf : HasDegreeLe K n k 0 f) :
    ∃ c : ℝ, ∀ X, f X = c := by
  have hsub :
      { g : SubspaceOfDim K n k → ℝ | ∃ A : SubspaceOfDim K n 0, g = pencil K n k A.1 } ⊆
        {(fun _ : SubspaceOfDim K n k => (1 : ℝ))} := by
    rintro g ⟨A, rfl⟩
    rw [Set.mem_singleton_iff]
    have hbot : A.1 = ⊥ := Submodule.finrank_eq_zero.mp A.2
    ext X
    simp [pencil, hbot, Set.indicator]
  have hf' : f ∈ Submodule.span ℝ ({(fun _ : SubspaceOfDim K n k => (1 : ℝ))} : Set _) :=
    Submodule.span_mono hsub hf
  rw [Submodule.mem_span_singleton] at hf'
  obtain ⟨c, rfl⟩ := hf'
  exact ⟨c, fun _ => by simp⟩

/-- Theorem 1(1) (Sharp `ℓ₁/ℓ_∞` Bound): every nonnegative degree-`≤ d` function
`f : Ω_k(V) → ℝ` (`n ≥ 2k`, `0 ≤ d ≤ k`) satisfies
`[n - d choose k - d]_q · f(X) ≤ ∑_{Y ∈ Ω_k(V)} f(Y)` for every `X ∈ Ω_k(V)`. -/
theorem nonneg_sum_ge_gaussBinom_mul {K : Type} [Field K] [Fintype K] {n k d : ℕ}
    [Fintype (SubspaceOfDim K n k)] (hn : 2 * k ≤ n) (hd : d ≤ k)
    {f : SubspaceOfDim K n k → ℝ} (hf : HasDegreeLe K n k d f)
    (hnonneg : ∀ Y, 0 ≤ f Y) (X : SubspaceOfDim K n k) :
    (gaussBinom (Fintype.card K) (n - d) (k - d) : ℝ) * f X ≤
      ∑ Y : SubspaceOfDim K n k, f Y := by
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨c, hc⟩ := hasDegreeLe_zero_const hf
    simp_rw [hc, Nat.sub_zero]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_subspaceOfDim K (by omega)]
  · by_cases hdk : d = k
    · subst hdk
      rw [Nat.sub_self, gaussBinom_zero_right, Nat.cast_one, one_mul]
      exact Finset.single_le_sum (fun Y _ => hnonneg Y) (Finset.mem_univ X)
    · have hlt : d < k := lt_of_le_of_ne hd hdk
      have hid := dualCert_identity hn hlt hf X
      have htail_nonneg : 0 ≤ ∑ Y : SubspaceOfDim K n k, tailPart d X Y * f Y :=
        Finset.sum_nonneg (fun Y _ => mul_nonneg (tailPart_nonneg hn hlt X Y) (hnonneg Y))
      have hM_pos : (0 : ℝ) < (gaussBinom (Fintype.card K) (n - d) (k - d) : ℝ) :=
        Nat.cast_pos.mpr (gaussBinom_pos (Fintype.card K) (by omega))
      have hle : f X ≤ (∑ Y : SubspaceOfDim K n k, f Y) /
          (gaussBinom (Fintype.card K) (n - d) (k - d) : ℝ) := by
        rw [← one_div_mul_eq_div, hid]
        exact le_add_of_nonneg_right htail_nonneg
      rw [mul_comm]
      exact (le_div_iff₀ hM_pos).mp hle

/-- Theorem 1(3) (Self-Contained `d`-Intersecting Equality Criterion): if `1 ≤ d ≤ k`, `n ≥ 2k`,
and a nonempty family `F ⊆ Ω_k(V)` of degree `≤ d` attains `|F| = [n - d choose k - d]_q`,
then `dim (X ∩ Y) ≥ d` for all `X, Y ∈ F`. -/
theorem min_support_d_intersecting {K : Type} [Field K] [Fintype K] {n k d : ℕ}
    (hn : 2 * k ≤ n) (hd : d ≤ k)
    (F : Finset (SubspaceOfDim K n k))
    (hdeg : HasDegreeLe K n k d (charFun K n k F))
    (hcard : F.card = gaussBinom (Fintype.card K) (n - d) (k - d)) :
    ∀ X ∈ F, ∀ Y ∈ F, d ≤ Module.finrank K ↥(X.1 ⊓ Y.1) := by
  classical
  have : Finite (Submodule K (Fin n → K)) := Finite.of_injective _ SetLike.coe_injective
  let : Fintype (SubspaceOfDim K n k) := Fintype.ofFinite _
  intro X hXF Y hYF
  by_cases hdk : d = k
  · subst hdk
    rw [Nat.sub_self, gaussBinom_zero_right] at hcard
    have hXY : X = Y := Finset.card_le_one.mp (le_of_eq hcard) X hXF Y hYF
    subst hXY
    rw [inf_idem, X.2]
  · have hlt : d < k := lt_of_le_of_ne hd hdk
    have hid := dualCert_identity hn hlt hdeg X
    have hcharX : charFun K n k F X = 1 := by simp [charFun, Set.indicator, hXF]
    have hM_ne : (gaussBinom (Fintype.card K) (n - d) (k - d) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (gaussBinom_pos (Fintype.card K) (by omega)))
    rw [sum_charFun, hcard, hcharX] at hid
    have hlhs :
        (1 / (gaussBinom (Fintype.card K) (n - d) (k - d) : ℝ)) *
          (gaussBinom (Fintype.card K) (n - d) (k - d) : ℝ) = 1 := by
      field_simp [hM_ne]
    rw [hlhs] at hid
    have htail_zero : ∑ Z : SubspaceOfDim K n k, tailPart d X Z * charFun K n k F Z = 0 := by
      linarith
    have hnonneg (Z : SubspaceOfDim K n k) : 0 ≤ tailPart d X Z * charFun K n k F Z :=
      mul_nonneg (tailPart_nonneg hn hlt X Z) (charFun_nonneg F Z)
    have hterm_zero : tailPart d X Y * charFun K n k F Y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun Z _ => hnonneg Z)).mp htail_zero Y (Finset.mem_univ Y)
    have hcharY : charFun K n k F Y = 1 := by simp [charFun, Set.indicator, hYF]
    rw [hcharY, mul_one] at hterm_zero
    by_contra hlt_dim
    have hdim_lt : Module.finrank K ↥(X.1 ⊓ Y.1) < d := Nat.lt_of_not_le hlt_dim
    have hpos : 0 < tailPart d X Y := by
      simp only [tailPart, hdim_lt, ↓reduceIte]
      exact tailWeight_pos Fintype.one_lt_card hn hlt hdim_lt
    linarith

/-- Theorem 1(2) (Exact Minimum Support): `m_q(n, k, d) = [n - d choose k - d]_q` for every
finite field `K` and all `2 * k ≤ n`, `d ≤ k`. -/
theorem conjecture_holds : ConjectureStatement := by
  intro K _ _ n k d hn hd
  classical
  have : Finite (Submodule K (Fin n → K)) := Finite.of_injective _ SetLike.coe_injective
  let : Fintype (SubspaceOfDim K n k) := Fintype.ofFinite _
  set M := gaussBinom (Fintype.card K) (n - d) (k - d)
  let S : Set ℕ := { m : ℕ | ∃ F : Finset (SubspaceOfDim K n k),
    F.Nonempty ∧ HasDegreeLe K n k d (charFun K n k F) ∧ F.card = m }
  have hM_mem : M ∈ S := by
    obtain ⟨A⟩ := exists_subspaceOfDim K (n := n) (k := d) (by omega)
    let F : Finset (SubspaceOfDim K n k) :=
      Finset.univ.filter (fun Y : SubspaceOfDim K n k => A.1 ≤ Y.1)
    have hF_card : F.card = M := by
      rw [← Fintype.card_subtype]
      exact card_star hd (by omega) A
    have hF_ne : F.Nonempty := by
      rw [← Finset.card_pos, hF_card]
      exact gaussBinom_pos (Fintype.card K) (by omega)
    have hF_char : charFun K n k F = pencil K n k A.1 := by
      ext Y
      simp [charFun, pencil, F, Set.indicator]
    refine ⟨F, hF_ne, ?_, hF_card⟩
    rw [hF_char]
    exact Submodule.subset_span ⟨A, rfl⟩
  apply le_antisymm
  · exact Nat.sInf_le hM_mem
  · apply le_csInf ⟨M, hM_mem⟩
    rintro m ⟨F, ⟨X, hXF⟩, hdeg, rfl⟩
    have hbound := nonneg_sum_ge_gaussBinom_mul hn hd hdeg (charFun_nonneg F) X
    have hcharX : charFun K n k F X = 1 := by simp [charFun, Set.indicator, hXF]
    rw [hcharX, mul_one, sum_charFun] at hbound
    exact Nat.cast_le.mp hbound

end GrassmannMinSupport
