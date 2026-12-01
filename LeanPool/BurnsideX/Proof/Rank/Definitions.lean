/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

module

public import LeanPool.BurnsideX.Proof.Relators.Basic
public import LeanPool.BurnsideX.ART.CubeFree.Basic

/-!
# Rank: Definitions

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Definition obligation: the canonical representative at a finite rank. -/
@[reducible] noncomputable def rankCanonicalForm {m : ℕ} (n r : ℕ) :
    FreeGroup (Fin m) → FreeGroup (Fin m) :=
  (StageRaw.stage n r).normal m

/-- Select the eventual value of the finite-rank sequence when it exists.
Existence and uniqueness of that eventual value are proved separately. -/
noncomputable def canonicalForm {m : ℕ} (n : ℕ) (x : FreeGroup (Fin m)) : FreeGroup (Fin m) :=
  Classical.epsilon (fun y => ∃ s : ℕ, ∀ i, s ≤ i → rankCanonicalForm n i x = y)

/-- Basic obligation: free-group elements are already freely reduced, so rank
zero canonicalization is the identity in this encoding. -/
theorem rankCanonicalForm_zero {m : ℕ} (n : ℕ) (x : FreeGroup (Fin m)) :
    rankCanonicalForm n 0 x = x := by
  rfl

/-- Definition obligation: a word contains a rank-`r` fractional power with
explicit period whose actual measure exceeds the given threshold. -/
def HasLargeRankPower {m : ℕ} (n r : ℕ) (q : ℚ) :
    FreeGroup (Fin m) → Prop := fun x =>
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧ a ^ n ∈ relators n r ∧
      ∃ k : ℕ, ∃ u : List (Fin m × Bool),
        u <:+: (List.replicate k a.toWord).flatten ∧ u <:+: x.toWord ∧
          q * (a.toWord.length : ℚ) < (u.length : ℚ)

/-- Basic obligation: a large fractional-power occurrence carries its explicit
primitive cyclic period, its literal occurrence, and the actual length ratio.
The cross-multiplied inequality is safe because a primitive period is nonempty. -/
theorem hasLargeRankPower_iff {m : ℕ} (n r : ℕ) (q : ℚ) (x : FreeGroup (Fin m)) :
    HasLargeRankPower n r q x ↔ ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧ a ^ n ∈ relators n r ∧
      ∃ k : ℕ, ∃ u : List (Fin m × Bool),
        u <:+: (List.replicate k a.toWord).flatten ∧ u <:+: x.toWord ∧
          q * (a.toWord.length : ℚ) < (u.length : ℚ) := by
  rfl

/-- A power exceeding a larger threshold exceeds every smaller threshold. -/
theorem HasLargeRankPower.mono_threshold {m n r : ℕ} {p q : ℚ}
    (hpq : p ≤ q) {x : FreeGroup (Fin m)} (hx : HasLargeRankPower n r q x) :
    HasLargeRankPower n r p x := by
  obtain ⟨a, ha, hcyc, hrel, k, u, hperiod, hword, hlen⟩ :=
    (hasLargeRankPower_iff n r q x).mp hx
  refine (hasLargeRankPower_iff n r p x).mpr
    ⟨a, ha, hcyc, hrel, k, u, hperiod, hword, ?_⟩
  exact (mul_le_mul_of_nonneg_right hpq (Nat.cast_nonneg _)).trans_lt hlen

/-- Definition obligation: the paper's power-freeness modulo a rank. -/
@[reducible] def IsPowerFreeModulo {m : ℕ} (n r exponent : ℕ) :
    FreeGroup (Fin m) → Prop := StageRaw.free n ((StageRaw.stage n r).history m) exponent

/-- Basic obligation: power-freeness modulo a rank excludes literal powers of
primitive periods whose n-th powers have not appeared at that rank or earlier. -/
theorem isPowerFreeModulo_iff {m : ℕ} (n r exponent : ℕ) (x : FreeGroup (Fin m)) :
    IsPowerFreeModulo n r exponent x ↔ ∀ a : FreeGroup (Fin m), IsPrimitive a →
      a ^ n ∉ (⋃ i ≤ r, relators n i) →
      ¬(List.replicate exponent a.toWord).flatten <:+: x.toWord := by
  simp only [IsPowerFreeModulo, StageRaw.free, relators, ← StageRaw.history_eq]

/-- The identity contains no positive power of a primitive word. -/
theorem isPowerFreeModulo_one {m : ℕ} (n r exponent : ℕ) (he : 0 < exponent) :
    IsPowerFreeModulo (m := m) n r exponent 1 := by
  apply (isPowerFreeModulo_iff n r exponent 1).mpr
  intro a ha _ hsub
  have hlen := hsub.length_le
  simp only [FreeGroup.toWord_one, List.length_nil, List.length_flatten,
    List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hlen
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hpos := Nat.mul_pos he hapos
  omega

/-- Definition obligation: a canonical triangle with the provisionally corrected
index: its sides are power-free modulo the current rank. The user approved this
minimal correction subject to proving the construction and IH 12 with this bound.
See `IsCanonicalTriangle.paper_conditions` for the original paper conditions. -/
@[reducible] def IsCanonicalTriangle {m : ℕ} (n r : ℕ) :
    FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) → Prop := fun d₁ d₂ d₃ =>
  IsPowerFreeModulo n r 15 d₁ ∧ IsPowerFreeModulo n r 15 d₂ ∧
    IsPowerFreeModulo n r 15 d₃ ∧
    d₁ * d₂ * d₃⁻¹ ∈ Subgroup.normalClosure ((StageRaw.stage n r).history m)

/-- Basic obligation: the corrected triangle characterization. No existence
claim is part of this elementary definition interface. -/
theorem isCanonicalTriangle_iff {m : ℕ} (n r : ℕ) (d₁ d₂ d₃ : FreeGroup (Fin m)) :
    IsCanonicalTriangle n r d₁ d₂ d₃ ↔
      IsPowerFreeModulo n r 15 d₁ ∧ IsPowerFreeModulo n r 15 d₂ ∧
      IsPowerFreeModulo n r 15 d₃ ∧
      d₁ * d₂ * d₃⁻¹ ∈ Subgroup.normalClosure (⋃ i ≤ r, relators n i) := by
  simp only [IsCanonicalTriangle, relators, ← StageRaw.history_eq]

/-- The current-rank bounds are part of the corrected triangle predicate. -/
theorem IsCanonicalTriangle.free {m n r : ℕ} {d₁ d₂ d₃ : FreeGroup (Fin m)}
    (h : IsCanonicalTriangle n r d₁ d₂ d₃) :
    IsPowerFreeModulo n r 15 d₁ ∧ IsPowerFreeModulo n r 15 d₂ ∧
      IsPowerFreeModulo n r 15 d₃ := by
  obtain ⟨h₁, h₂, h₃, _⟩ := (isCanonicalTriangle_iff n r d₁ d₂ d₃).mp h
  exact ⟨h₁, h₂, h₃⟩

/-- Freeness modulo an earlier rank implies freeness modulo a later rank,
since fewer primitive periods are excluded after more relators have appeared. -/
theorem IsPowerFreeModulo.mono_rank {m n r s exponent : ℕ} {x : FreeGroup (Fin m)}
    (hx : IsPowerFreeModulo n r exponent x) (hrs : r ≤ s) :
    IsPowerFreeModulo n s exponent x := by
  apply (isPowerFreeModulo_iff n s exponent x).mpr
  intro a ha hnot
  apply (isPowerFreeModulo_iff n r exponent x).mp hx a ha
  intro hearly
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hearly
  obtain ⟨hir, hai⟩ := Set.mem_iUnion.mp hi
  exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hir.trans hrs, hai⟩⟩)

/-- Definition obligation: a canonical triangle realizes the canonical product
with the displayed prefix, suffix, and maximal cancellation. -/
def TriangleRealizes {m : ℕ} (n r : ℕ)
    (A B p q X d₁ d₂ d₃ : FreeGroup (Fin m)) : Prop := IsCanonicalTriangle n r d₁ d₂ d₃ ∧
      A.toWord = p.toWord ++ d₁.toWord ++ X.toWord ∧
      B.toWord = X⁻¹.toWord ++ d₂.toWord ++ q.toWord ∧
      FreeGroup.IsReduced (p.toWord ++ d₁.toWord ++ d₂.toWord ++ q.toWord) ∧
      (rankCanonicalForm n r (A * B)).toWord = p.toWord ++ d₃.toWord ++ q.toWord

/-- Basic obligation exposing the exact word-level meaning of `TriangleRealizes`.
The reduction condition specifies that `X` removes the full cancellation. -/
theorem triangleRealizes_iff {m : ℕ} (n r : ℕ)
    (A B p q X d₁ d₂ d₃ : FreeGroup (Fin m)) :
    TriangleRealizes n r A B p q X d₁ d₂ d₃ ↔
      IsCanonicalTriangle n r d₁ d₂ d₃ ∧
      A.toWord = p.toWord ++ d₁.toWord ++ X.toWord ∧
      B.toWord = X⁻¹.toWord ++ d₂.toWord ++ q.toWord ∧
      FreeGroup.IsReduced (p.toWord ++ d₁.toWord ++ d₂.toWord ++ q.toWord) ∧
      (rankCanonicalForm n r (A * B)).toWord = p.toWord ++ d₃.toWord ++ q.toWord := by
  rfl

/-- The selected triangle's left word decomposition, derived from its explicit
word-level characterization rather than obtained from an instance. -/
theorem TriangleRealizes.left {m n r : ℕ}
    {A B p q X d₁ d₂ d₃ : FreeGroup (Fin m)}
    (h : TriangleRealizes n r A B p q X d₁ d₂ d₃) : A = p * d₁ * X := by
  have hw := ((triangleRealizes_iff n r A B p q X d₁ d₂ d₃).mp h).2.1
  have hg := congrArg FreeGroup.mk hw
  simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc] using hg

/-- The right word decomposition of a realizing triangle. -/
theorem TriangleRealizes.right {m n r : ℕ}
    {A B p q X d₁ d₂ d₃ : FreeGroup (Fin m)}
    (h : TriangleRealizes n r A B p q X d₁ d₂ d₃) : B = X⁻¹ * d₂ * q := by
  have hw := ((triangleRealizes_iff n r A B p q X d₁ d₂ d₃).mp h).2.2.1
  have hg := congrArg FreeGroup.mk hw
  simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc] using hg

/-- The canonical-product decomposition of a realizing triangle. -/
theorem TriangleRealizes.product {m n r : ℕ}
    {A B p q X d₁ d₂ d₃ : FreeGroup (Fin m)}
    (h : TriangleRealizes n r A B p q X d₁ d₂ d₃) :
    rankCanonicalForm n r (A * B) = p * d₃ * q := by
  have hw := ((triangleRealizes_iff n r A B p q X d₁ d₂ d₃).mp h).2.2.2.2
  have hg := congrArg FreeGroup.mk hw
  simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc] using hg

/-- In a square, the realizing triangle's cancellation word is exactly the
inverse of the cyclic-reduction conjugator. Compare the two length formulas for
the reduced square, then use equality of suffixes of the same length. -/
theorem TriangleRealizes.square_cancellation {m n r : ℕ}
    {A p q X d₁ d₂ d₃ : FreeGroup (Fin m)}
    (h : TriangleRealizes n r A A p q X d₁ d₂ d₃) :
    X.toWord = FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator A.toWord) := by
  obtain ⟨_, hleft, hright, hred, _⟩ := (triangleRealizes_iff n r A A p q X d₁ d₂ d₃).mp h
  let P := FreeGroup.reduceCyclically.conjugator A.toWord
  let W := FreeGroup.reduceCyclically A.toWord
  have hgroup : A * A = p * d₁ * d₂ * q := by
    calc
      _ = (p * d₁ * X) * (X⁻¹ * d₂ * q) := congrArg₂ (· * ·) h.left h.right
      _ = _ := by simp only [mul_assoc, mul_inv_cancel_left]
  have hmk : FreeGroup.mk (p.toWord ++ d₁.toWord ++ d₂.toWord ++ q.toWord) =
      p * d₁ * d₂ * q := by
    simp only [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
  have hmulword : (A * A).toWord = p.toWord ++ d₁.toWord ++ d₂.toWord ++ q.toWord := by
    rw [hgroup, ← hmk, FreeGroup.toWord_mk, hred.reduce_eq]
  have hword₂ : (A * A).toWord = P ++ (W ++ W) ++ FreeGroup.invRev P := by
    rw [← pow_two A, FreeGroup.toWord_pow,
      FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord 2,
      ite_eq_right (by omega : (2 : ℕ) ≠ 0)]
    simp only [P, W, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil]
  have hAdecomp : P ++ W ++ FreeGroup.invRev P = A.toWord :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically A.toWord
  have hleftLen := congrArg List.length hleft
  have hrightLen := congrArg List.length hright
  have hmulLen := congrArg List.length hmulword
  have hpowLen := congrArg List.length hword₂
  have hALen := congrArg List.length hAdecomp
  simp only [List.length_append, FreeGroup.toWord_inv,
    FreeGroup.invRev_length] at hleftLen hrightLen hmulLen hpowLen hALen
  have hXLen : X.toWord.length = P.length := by omega
  have hXsuf : X.toWord <:+ A.toWord := ⟨p.toWord ++ d₁.toWord, hleft.symm⟩
  have hPsuf : FreeGroup.invRev P <:+ A.toWord := ⟨P ++ W, hAdecomp⟩
  have hXPsuf : X.toWord <:+ FreeGroup.invRev P :=
    List.suffix_of_suffix_length_le hXsuf hPsuf (by rw [FreeGroup.invRev_length]; exact hXLen.le)
  exact hXPsuf.eq_of_length (by rw [FreeGroup.invRev_length]; exact hXLen)

/-- Removing the square's maximal cancellation leaves one copy of the cyclic
core on either side of the smoothing triangle. -/
theorem TriangleRealizes.square_body_decompositions {m n r : ℕ}
    {A p q X d₁ d₂ d₃ : FreeGroup (Fin m)}
    (h : TriangleRealizes n r A A p q X d₁ d₂ d₃) :
    p.toWord ++ d₁.toWord = FreeGroup.reduceCyclically.conjugator A.toWord ++
        FreeGroup.reduceCyclically A.toWord ∧
      d₂.toWord ++ q.toWord = FreeGroup.reduceCyclically A.toWord ++
        FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator A.toWord) := by
  obtain ⟨_, hleft, hright, _, _⟩ := (triangleRealizes_iff n r A A p q X d₁ d₂ d₃).mp h
  have hdecomp := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically A.toWord
  constructor
  · apply List.append_cancel_right (bs :=
      FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator A.toWord))
    rw [← h.square_cancellation]
    exact hleft.symm.trans (by simpa only [h.square_cancellation] using hdecomp.symm)
  · apply List.append_cancel_left (as := FreeGroup.reduceCyclically.conjugator A.toWord)
    rw [FreeGroup.toWord_inv, h.square_cancellation, FreeGroup.invRev_invRev] at hright
    simpa only [List.append_assoc] using hright.symm.trans hdecomp.symm

/-- Rank-zero realizing triangles exist by freely reduced multiplication; all
three correcting sides are the identity. The nontrivial cancellation law is
proved before any stagewise triangle family is selected. -/
theorem exists_triangleRealizes_zero (m n : ℕ) (A B : FreeGroup (Fin m)) :
    ∃ p q X : FreeGroup (Fin m), TriangleRealizes n 0 A B p q X 1 1 1 := by
  obtain ⟨P, Q, X, hA, hB, hred⟩ := exists_reduced_mul_decomposition A.toWord B.toWord
    FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  have hredA : FreeGroup.IsReduced (P ++ X) := by rw [← hA]; exact FreeGroup.isReduced_toWord
  have hredB : FreeGroup.IsReduced (FreeGroup.invRev X ++ Q) := by
    rw [← hB]; exact FreeGroup.isReduced_toWord
  have hPword : (FreeGroup.mk P).toWord = P := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hredA.left_of_append]
  have hQword : (FreeGroup.mk Q).toWord = Q := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hredB.right_of_append]
  have hXword : (FreeGroup.mk X).toWord = X := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hredA.right_of_append]
  have hAgroup : A = FreeGroup.mk P * FreeGroup.mk X := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hA
  have hBgroup : B = (FreeGroup.mk X)⁻¹ * FreeGroup.mk Q := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord] using congrArg
        FreeGroup.mk hB
  have hproduct : A * B = FreeGroup.mk (P ++ Q) := by
    rw [hAgroup, hBgroup]
    rw [mul_assoc, mul_inv_cancel_left, FreeGroup.mul_mk]
  have htri : IsCanonicalTriangle (m := m) n 0 1 1 1 := by
    apply (isCanonicalTriangle_iff n 0 1 1 1).mpr
    refine ⟨isPowerFreeModulo_one n 0 15 (by omega),
      isPowerFreeModulo_one n 0 15 (by omega),
      isPowerFreeModulo_one n 0 15 (by omega), ?_⟩
    simp only [one_mul, inv_one]
    exact Subgroup.one_mem _
  refine ⟨FreeGroup.mk P, FreeGroup.mk Q, FreeGroup.mk X,
    (triangleRealizes_iff n 0 A B _ _ _ 1 1 1).mpr ⟨htri, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [hPword, hXword, FreeGroup.toWord_one, List.append_nil] using hA
  · simpa only [hQword, FreeGroup.toWord_inv, hXword, FreeGroup.toWord_one, List.append_nil] using
      hB
  · simpa only [hPword, hQword, FreeGroup.toWord_one, List.append_nil] using hred
  · rw [rankCanonicalForm_zero, hproduct, FreeGroup.toWord_mk, hred.reduce_eq,
      hPword, hQword, FreeGroup.toWord_one, List.append_nil]

end BurnsideX.Proof
