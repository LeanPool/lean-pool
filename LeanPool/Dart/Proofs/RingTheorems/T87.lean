/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P78.Def
public import LeanPool.Dart.Proofs.RingProperties.P81.Def
public import LeanPool.Dart.Proofs.RingProperties.P102.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.PFRing
public import LeanPool.Dart.Proofs.ChainConditions.PFSymmetry
public import LeanPool.Dart.Proofs.QuasiFrobenius.OsofskyPF

/-! ## The three classical inputs

`T87` is derived from three separately citable theorems, stated and named below.  **All three are
now proved**; the only unfinished mathematics anywhere under `T87` is `T84`'s own residue
`DartLean.hasFiniteUniformDimension_of_injective_of_kasch`
    (`DartLean/Slop/QuasiFrobenius/PFRing.lean`), which
`DartLean.finitelyCogenerated_of_injective_of_kasch` quotes by name. -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]



/-- **Left PF `⟹` right Kasch** — the genuinely two-sided step of `LOG_000087`, and the only
place where the mixed sidedness of DART's rule bites.

Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 1.48 + Lemma 1.49, mirrored.  The proof is
elementwise and needs no right-module theory beyond `Rᵐᵒᵖ` bookkeeping.

Let `T` be a maximal left ideal of `Rᵐᵒᵖ` (`= ` maximal right ideal of `R`).

1. `R` is **semiperfect** (`isSemiperfectRing_of_p78`, Nicholson's theorem in
    `DartLean/Slop/QuasiFrobenius/PFRing.lean`),
   hence so is `Rᵐᵒᵖ` (`isSemiperfectRing_op`, `DartLean/Slop/ChainConditions/PFSymmetry.lean`).
     That supplies an
   idempotent `ε ≠ 0` with `1 - ε ∈ T` and `Rᵐᵒᵖ ε ⊓ T ⊆ J(Rᵐᵒᵖ)`
   (`IsSemiperfectRing.exists_idempotent_of_isMaximal`).  Writing `e = ε.unop`, this says
   `1 - e` lies in the right ideal `T` and `e R ⊓ T ⊆ J(R)`.
2. `R` is finitely cogenerated, so the nonzero left ideal `R e` contains a **minimal left ideal**
   `R a` (`exists_atom_le`, `DartLean/Slop/Modules/FinitelyCogenerated.lean`); `a * e = a` because
     `a ∈ R e`.
3. Left self-injectivity makes `a R` a *minimal right ideal*
   (`exists_mul_mul_eq_of_isSimpleModule_span`, N&Y Lemma 1.49 — this is `Soc(_R R) ⊆ Soc(R_R)`),
   and therefore `a * J(R) = 0`: if `a * j ≠ 0` then `a * j * c = a` for some `c`, so
   `a * (1 - j c) = 0` with `1 - j c` a unit, forcing `a = 0`.
4. For `t` in the right ideal `T`, split `t = (1 - e) t + e t`.  Now `a * (1 - e) = 0` by step 2,
   and `e t ∈ e R ⊓ T ⊆ J(R)` by step 1, so `a * t = 0` by step 3.

So every maximal left ideal of `Rᵐᵒᵖ` has nonzero right annihilator, which is exactly right
Kasch (`p81_left_of_forall_isMaximal_ann`, N&Y Proposition 1.44 (3)⇒(1)). -/
theorem T87_p81_right_of_p78 (h : P78.{u}.left R) : P81.right R := by
  obtain ⟨hinj, hfc⟩ := id h
  have hsp : IsSemiperfectRing Rᵐᵒᵖ := isSemiperfectRing_op (isSemiperfectRing_of_p78 h)
  refine p81_left_of_forall_isMaximal_ann (R := Rᵐᵒᵖ) ?_
  intro T hT
  obtain ⟨ε, hε, hε0, hεT, hεJ⟩ := hsp.exists_idempotent_of_isMaximal hT
  set e : R := ε.unop with hedef
  have hei : IsIdempotentElem e := by
    have : (ε * ε).unop = ε.unop := congrArg MulOpposite.unop hε.eq
    simpa [hedef, IsIdempotentElem] using this
  have he0 : e ≠ 0 := fun hc => hε0 (by
    have : MulOpposite.op e = MulOpposite.op (0 : R) := congrArg MulOpposite.op hc
    simpa [hedef] using this)
  -- a minimal left ideal inside `R e`
  have hne : (Ideal.span ({e} : Set R)) ≠ ⊥ := by
    intro hbot
    exact he0 (by simpa [hbot] using (Ideal.mem_span_singleton_self e))
  obtain ⟨S, hSatom, hSle⟩ := exists_atom_le hfc hne
  obtain ⟨a, haS, ha0⟩ := Submodule.ne_bot_iff S |>.mp hSatom.1
  have hspan : Submodule.span R ({a} : Set R) = S := by
    have hle : Submodule.span R ({a} : Set R) ≤ S :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haS)
    rcases hSatom.le_iff.mp hle with hb | hb
    · exact absurd (Submodule.mem_bot R |>.mp
        (hb ▸ Submodule.mem_span_singleton_self a)) ha0
    · exact hb
  have hsimple : IsSimpleModule R ↥(Submodule.span R ({a} : Set R)) :=
    isSimpleModule_iff_isAtom.mpr (hspan ▸ hSatom)
  have hae : a * e = a := mul_self_of_mem_span_singleton hei (hSle haS)
  -- `a * J(R) = 0`
  have haJ : ∀ j : R, j ∈ Ring.jacobson R → a * j = 0 := by
    intro j hj
    by_contra hne0
    obtain ⟨c, hc⟩ := exists_mul_mul_eq_of_isSimpleModule_span hinj hsimple hne0
    have hunit : IsUnit (1 - j * c) := by
      simpa [sub_eq_add_neg] using
        TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
          (neg_mem (Ideal.mul_mem_right c _ hj)) 1
    have h0 : a * (1 - j * c) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hc, sub_self]
    exact ha0 (hunit.mul_left_eq_zero.mp h0)
  refine ⟨MulOpposite.op a, ?_, ?_⟩
  · simpa using ha0
  · intro x hxT
    set t : R := x.unop with htdef
    -- `e * t` lies in `e R ⊓ T`, hence in `J(R)`
    have hxε : x * ε ∈ T := by
      have h1 : x * (1 - ε) ∈ T := Ideal.mul_mem_left T x hεT
      have h2 : x * ε = x - x * (1 - ε) := by noncomm_ring
      rw [h2]
      exact Submodule.sub_mem T hxT h1
    have hetJ : e * t ∈ Ring.jacobson R := by
      have := hεJ x hxε
      rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
      have hop : MulOpposite.op (e * t) = x * ε := by
        rw [MulOpposite.op_mul]
        simp [hedef, htdef]
      rwa [hop]
    have hat : a * t = 0 := by
      have hsplit : t = (1 - e) * t + e * t := by noncomm_ring
      rw [hsplit, mul_add, ← mul_assoc]
      rw [show a * (1 - e) = 0 by rw [mul_sub, mul_one, hae, sub_self]]
      rw [zero_mul, haJ _ hetJ, add_zero]
    have : x * MulOpposite.op a = MulOpposite.op (a * t) := by
      rw [MulOpposite.op_mul]
      simp [htdef]
    rw [this, hat, MulOpposite.op_zero]

/-- DART `LOG_000087`: *"ring is pseudo-Frobenius on the right `<==>` ring is Kasch on the left
**and** ring is cogenerator ring on the right."*

**Sidedness.** This rule is *not* stated uniformly on one side: DART gives `PROP_000078` side
code `3` ("on the right"), `PROP_000081` (Kasch) side code `2` ("on the left") and `PROP_000102`
(cogenerator ring) side code `3`, all three `symmetric: false`.  This repo formalizes each
property in its Mathlib-default *left* reading, so the whole rule is mirrored at once: DART's "on
the right" becomes `.left` and DART's "on the left" becomes `.right`.  Hence

> `R` is left PF `↔` `R` is right Kasch **and** `R` is a left cogenerator ring.

The mixed sidedness is genuine and must not be normalized away: the rule is verbatim
Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 1.56 (1)⇔(5) (Azumaya–Kato–Osofsky–Utumi),
and Lam, *Lectures on Modules and Rings*, (19.25)(1)⇔(7), both of which read "`R_R` is a
cogenerator **and** `R` is **left** Kasch".

**Structure of the proof.**  `DartLean/Slop/QuasiFrobenius/CogeneratorRing.lean` supplies the
    formal half:

* `p81_left_of_p102` — a left cogenerator ring is left Kasch (immediate);
* `p102_left_of_injective_of_p81` — N&Y Proposition 1.44 (4)⇒(5) mirrored: a left self-injective
  left Kasch ring is a left cogenerator ring;

so that, over a left self-injective ring, "left cogenerator" and "left Kasch" are literally the
same condition (`p102_left_iff_p81_left_of_injective`).  Everything then reduces to the three
named classical inputs above.

**Universes.** `P102.{u} : RingProperty.{u}` quantifies over modules `M : Type u` in `R`'s own
universe, which is the faithful reading of DART, and nothing is lost by it:
    `CogeneratorRing.lean`'s `cogenerates_of_p102` shows that `P102.{u}`
already implies the universe-**unrestricted** cogenerator condition, with no hypothesis on `R`.
That also shows the universe restriction noted in `P102/Def.lean` is harmless — `P102` really is
    DART's
"cogenerator ring". -/
@[dart_ring_theorem]
theorem T87 : P78.{u}.left R ↔ P81.right R ∧ P102.{u}.left R := by
  constructor
  · rintro h
    obtain ⟨hinj, hfc⟩ := id h
    exact ⟨T87_p81_right_of_p78 h,
      p102_left_of_injective_of_p81 hinj (kasch_of_injective_of_finitelyCogenerated hinj hfc)⟩
  · rintro ⟨hk, hcog⟩
    have hinj : Module.Injective R R := DartLean.injective_of_p102_of_p81_right hcog hk
    exact ⟨hinj, DartLean.finitelyCogenerated_of_injective_of_kasch hinj (p81_left_of_p102 hcog)⟩

end DartLean
