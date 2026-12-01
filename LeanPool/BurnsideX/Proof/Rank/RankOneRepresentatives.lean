/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneQuotient
public import LeanPool.BurnsideX.ART.Rank.RankOneBalancedWords

/-!
# Classification by explicit balanced rank-one representatives

These statements concern existing coproduct normal forms and their explicit
balanced expansions. Agreement with the deferred paper canonicalization is a
separate obligation; it is not assumed here.
-/

@[expose] public section

namespace BurnsideX.Proof.RankOneRepresentatives

open ART -- Pinned upstream proof declarations

/-- The balanced expansions of two cyclic-coproduct normal forms agree exactly
when their products agree in that existing coproduct. -/
theorem balanced_prod_eq_iff_prod_eq (m n : ℕ)
    (w v : Monoid.CoprodI.Word (fun _ : Fin m => Multiplicative (ZMod n))) :
    (w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod =
      (v.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod ↔
        w.prod = v.prod := by
  let φ : FreeGroup (Fin m) →* Monoid.CoprodI (fun _ : Fin m => Multiplicative (ZMod n)) :=
    FreeGroup.lift (fun i => Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
  have hφ : ∀ i : Fin m, φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1) :=
    fun _ => FreeGroup.lift_apply_of
  constructor
  · intro h
    rw [← RankOneNormalForms.map_balanced_prod n φ hφ w,
      ← RankOneNormalForms.map_balanced_prod n φ hφ v, h]
  · intro h
    have hwv : w = v := Monoid.CoprodI.Word.equiv.symm.injective h
    rw [hwv]

/-- Explicit balanced normal forms classify the actual rank-one relator
quotient. This uses no global rank-realization or canonical-form hypothesis. -/
theorem balanced_normalForm_eq_iff_quotient_eq (m n : ℕ)
    (x y : FreeGroup (Fin m)) :
    let w := Monoid.CoprodI.Word.equiv
      (FreeGroup.lift (fun i : Fin m =>
        Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod n))) x)
    let v := Monoid.CoprodI.Word.equiv
      (FreeGroup.lift (fun i : Fin m =>
        Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod n))) y)
    (w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod =
      (v.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod ↔
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i)) x =
          QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i)) y := by
  dsimp only
  rw [balanced_prod_eq_iff_prod_eq]
  have hprod (q : Monoid.CoprodI (fun _ : Fin m => Multiplicative (ZMod n))) :
      (Monoid.CoprodI.Word.equiv q).prod = q :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply q
  rw [hprod, hprod]
  obtain ⟨e, he⟩ := RankOneQuotient.exists_rankOne_quotient_mulEquiv m n
  rw [← he x, ← he y]
  exact e.injective.eq_iff

/-- A decoded normal form represents the original element in the actual
rank-one quotient. The proof transports the already checked forward map
identity through the quotient comparison isomorphism. -/
theorem balanced_normalForm_preserves_coset (m n : ℕ) (x : FreeGroup (Fin m)) :
    let w := Monoid.CoprodI.Word.equiv
      (FreeGroup.lift (fun i : Fin m =>
        Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod n))) x)
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i))
      ((w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i)) x := by
  dsimp only
  obtain ⟨e, he⟩ := RankOneQuotient.exists_rankOne_quotient_mulEquiv m n
  apply e.injective
  rw [he, he]
  rw [RankOneNormalForms.map_balanced_prod n _ (fun _ => FreeGroup.lift_apply_of)]
  exact Monoid.CoprodI.Word.equiv.symm_apply_apply _

/-- The image of explicit normalization is exactly the reduced words whose
constant signed-letter runs have length at most half the odd modulus. This
proves the image characterization, rather than assuming it as a defining law. -/
theorem range_balanced_normalForms_eq (m n : ℕ) (hn : Odd n) :
    Set.range (fun x : FreeGroup (Fin m) =>
      ((Monoid.CoprodI.Word.equiv
        (FreeGroup.lift (fun i : Fin m => Monoid.CoprodI.of (i := i)
          (Multiplicative.ofAdd (1 : ZMod n))) x)).toList.map
            (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) =
      {x | ∀ i b k, List.replicate k (i, b) <:+: x.toWord → k ≤ n / 2} := by
  let : NeZero n := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩ i b k hsub
    exact RankOneNormalForms.signed_run_length_le_balanced_prod n _ i b k hsub
  · intro hx
    refine ⟨x, ?_⟩
    exact RankOneBalancedWords.balanced_prod_image_eq n hn _
      (fun _ => FreeGroup.lift_apply_of) x hx

/-- Every rank-one coset contains exactly one bounded-run representative.
Existence and uniqueness are proved before the deferred canonicalization is
given a choice-specification law. -/
theorem existsUnique_balanced_representative (m n : ℕ) (hn : Odd n)
    (x : FreeGroup (Fin m)) :
    ∃! y : FreeGroup (Fin m),
      (∀ i b k, List.replicate k (i, b) <:+: y.toWord → k ≤ n / 2) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i)) y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i)) x := by
  let w := Monoid.CoprodI.Word.equiv
    (FreeGroup.lift (fun i : Fin m => Monoid.CoprodI.of (i := i)
      (Multiplicative.ofAdd (1 : ZMod n))) x)
  let : NeZero n := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
  refine ⟨(w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod,
    ⟨?_, balanced_normalForm_preserves_coset m n x⟩, ?_⟩
  · exact RankOneNormalForms.signed_run_length_le_balanced_prod n w
  · intro z hz
    have heq := (balanced_normalForm_eq_iff_quotient_eq m n z x).mpr hz.2
    have hzfixed := RankOneBalancedWords.balanced_prod_image_eq n hn
      (FreeGroup.lift (fun i : Fin m => Monoid.CoprodI.of (i := i)
        (Multiplicative.ofAdd (1 : ZMod n))))
      (fun _ => FreeGroup.lift_apply_of) z hz.1
    rw [hzfixed] at heq
    exact heq

end BurnsideX.Proof.RankOneRepresentatives
