/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.ExchangeElem
public import LeanPool.Dart.Proofs.Socle.LoewySeries
public import LeanPool.Dart.Proofs.RingProperties.P47.Def
public import LeanPool.Dart.Proofs.RingProperties.P177.Def
public import LeanPool.Dart.Proofs.Socle.SemiArtinian
public import LeanPool.Dart.Proofs.Annihilators.Singular

/-! # Database of Ring Theory logic entry 000563 -/

@[expose] public section

universe u

namespace DartLean

open ExchangeElem

variable {R : Type u} [Ring R]

/-- DART `LOG_000563`: *"ring is semi-Artinian on the right `===>` ring is exchange"*.

**Handedness.** The hypothesis `PROP_000177` carries DART side code `3` ("on the right"), which is
this repo's `.right` directly (`.right := toPred Rᵐᵒᵖ`; see the corrected note in `T417`'s
docstring). `T563` below is the literal transcription, obtained from the left-handed core
`T563_mirror` by the `Rᵐᵒᵖ` transport. The conclusion `P47` (exchange) is a
`SymmetricRingProperty` (Nicholson's left-right symmetry theorem), so no side question arises
there; in particular the handedness in DART's hypothesis is immaterial to the truth of the
rule, which holds for one-sided semi-Artinianness on either side.

DART's chain is `LOG_000563 → CITE_000572` (location "Theorem 1.4 p 139") `→ PUB_000321` =
**G. Baccella, *Exchange property and the natural preorder between simple modules over
semi-Artinian rings*, J. Algebra **253** (2002), no. 1, 133–166**: every right semi-Artinian ring
is an exchange ring.  (Baccella's *Semiartinian V-rings and semiartinian von Neumann regular
    rings*, J. Algebra **173** (1995), is a different paper.)

**Proof.**  The route below is self-contained and does not follow Baccella's; it replaces the
transfinite induction along the Loewy series by the Zorn induction `semiArtinian_induction` over
two-sided ideals, run on Nicholson's elementwise criterion (1)

`Q I : ∀ z, z - z² ∈ I → ∃ e² = e, e - z ∈ R(z - z²)`   ("idempotents lift modulo `I`, strongly")

which is *transitive along a tower of ideals* (`isSuitableElem_of_quotient`) and trivially closed
under unions of chains, holds at `⊥`, and at `⊤` is exactly the exchange condition
(`isExchange_of_forall_isSuitableElem`).  One layer up out of a proper two-sided `I`, working in
the semi-Artinian ring `A = R ⧸ I` (`p177_quotient`):

* if `J(A) ≠ 0`, take that layer: `J(A)` is nil for a semi-Artinian ring (`T555`, via
  `isNilpotent_of_mem_jacobson_of_semiArtinian`), and idempotents lift modulo a nil ideal in the
  strong sense by the Newton step `z ↦ 3z² - 2z³` (`isSuitableElem_of_isNilpotent`);
* if `J(A) = 0`, take the socle, which is nonzero by semi-Artinianness
  (`socle_ne_bot_of_semiArtinian`) and two-sided (`isTwoSided_socle`).  `A` is then semiprime, so
  Brauer's lemma makes every element of the socle von Neumann regular
  (`exists_mul_mul_self_of_mem_socle`), and if `z - z²` is regular then `z` is suitable
  (`isSuitableElem_of_regular`).

Note that the two cases are genuinely both needed: a semi-Artinian ring with `J(R) = 0` need
*not* be von Neumann regular (take the eventually-constant sequences in `∏_ℕ M₂(k)` whose limit
is upper triangular), so the familiar "semi-Artinian ⟹ `R ⧸ J(R)` regular ⟹ semiregular ⟹
exchange" shortcut, which is what `T556` does in the commutative case, is unavailable here. -/
theorem T563_mirror : P177.left R → P47 R := by
  intro hsa
  refine p₄₇_iff_isExchange.mpr (isExchange_of_forall_isSuitableElem fun a => ?_)
  have key : ∀ z : R, z - z * z ∈ (⊤ : Ideal R) → IsSuitableElem z := by
    refine semiArtinian_induction (fun I => ∀ z : R, z - z * z ∈ I → IsSuitableElem z)
      (fun z hz => ⟨z, ?_, 0, by simp⟩) (fun c hne hdir hc z hz => ?_) (fun I hI2 hIC hItop => ?_)
    -- `C ⊥`: `z - z² = 0` already makes `z` idempotent
    · exact (sub_eq_zero.mp (Ideal.mem_bot.mp hz)).symm
    -- `C` passes to unions of chains: the condition on `z` is membership of a single element
    · obtain ⟨J, hJc, hzJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hz
      exact (hc J hJc).2 z hzJ
    -- the step: one Loewy layer up out of a proper two-sided ideal `I`
    · have _ : I.IsTwoSided := hI2
      set A := R ⧸ I
      set f : R →+* A := Ideal.Quotient.mk I with hf
      have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
      have _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hItop
      have hsaA : P177.left A := p177_quotient I hsa
      -- a nonzero two-sided ideal of `A` modulo which idempotents lift strongly
      obtain ⟨X, hXbot, hX2, hXsuit⟩ :
          ∃ X : Ideal A, X ≠ ⊥ ∧ X.IsTwoSided ∧ ∀ w : A, w - w * w ∈ X → IsSuitableElem w := by
        by_cases hJ : Ring.jacobson A = ⊥
        · refine ⟨Ring.socle A, socle_ne_bot_of_semiArtinian hsaA, inferInstance, fun w hw => ?_⟩
          obtain ⟨c, hc⟩ := exists_mul_mul_self_of_mem_socle
            (DartLean.Goldie.semiprime_of_jacobson_eq_bot hJ) hw
          exact isSuitableElem_of_regular hc
        · exact ⟨Ring.jacobson A, hJ, inferInstance, fun w hw =>
            isSuitableElem_of_isNilpotent (isNilpotent_of_mem_jacobson_of_semiArtinian hsaA hw)⟩
      have _ : X.IsTwoSided := hX2
      refine ⟨Ideal.comap f X, ?_, inferInstance, fun z hz => ?_⟩
      · refine lt_of_le_of_ne (fun x hx => ?_) fun hcon => hXbot ?_
        · have hx0 : f x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hx
          rw [Ideal.mem_comap, hx0]
          exact X.zero_mem
        · rw [← Ideal.map_comap_of_surjective f hsurj X, ← hcon, hf, Ideal.map_quotient_self]
      · refine isSuitableElem_of_quotient hIC (hXsuit (f z) ?_)
        have hfz : f z - f z * f z = f (z - z * z) := by rw [map_sub, map_mul]
        rw [hfz]
        exact hz
  exact key a Submodule.mem_top

@[dart_ring_theorem]
theorem T563 : P177.right R → P47 R := fun h =>
  (SymmetricRingProperty.symmetric_iff R P47).mpr (T563_mirror (R := Rᵐᵒᵖ) h)

end DartLean
