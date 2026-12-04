/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P68.Def
public import LeanPool.Dart.RingProperties.P112.Def
public import LeanPool.Dart.Proofs.RingProperties.P126.Def
public import LeanPool.Dart.Proofs.RingTheorems.T295
public import LeanPool.Dart.Proofs.RingTheorems.T307
public import Mathlib.RingTheory.Bezout

/-! # Database of Ring Theory logic entry 000294 -/

@[expose] public section

universe u

namespace DartLean

namespace T294

variable {A : Type u} [CommRing A] [IsDomain A]

/-- A principal ideal of a domain is projective: it is either `⊥` or isomorphic to `A` itself
via `LinearMap.toSpanSingleton`, which is injective because `A` has no zero divisors. -/
theorem projective_span_singleton (a : A) :
    Module.Projective A (Ideal.span {a} : Ideal A) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  · have hinj : Function.Injective (LinearMap.toSpanSingleton A A a) := by
      intro x y hxy
      simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_eq_mul_right_iff,
        or_iff_left ha] at hxy
      exact hxy
    have e : A ≃ₗ[A] (LinearMap.range (LinearMap.toSpanSingleton A A a)) :=
      LinearEquiv.ofInjective _ hinj
    have hrange : LinearMap.range (LinearMap.toSpanSingleton A A a)
        = (Ideal.span {a} : Ideal A) := by
      rw [← LinearMap.span_singleton_eq_range]
    exact Module.Projective.of_equiv (e.trans (LinearEquiv.ofEq _ _ hrange))

/-- **Cohn (1968), Theorem 2.8** (*Bezout rings and their subrings*, Proc. Camb. Phil. Soc. 64,
pp. 258–259), the substantive half: a domain in which every finitely generated ideal is
projective (Prüfer) and every element is primal (pre-Schreier) is Bézout.

Cohn reduces to a two-generator ideal `(x, y)`, represents it as the image of an idempotent
`2 × 2` matrix `E = [[a, b], [c, d]]`, shows `tr E = 1` and `det E = 0`, and then uses primality
of `a` to factor `a = a₁a₂`, `b = a₁d₂`, `c = a₂d₁`, `d = d₁d₂`, i.e. `E = (a₁, d₁)ᵀ (a₂, d₂)`.

The proof below is that argument with the matrices unwound.  Splitting the surjection
`R² ↠ (x, y)` gives `a, b, c, d` with

* `a * x + c * y = x`, `b * x + d * y = y`  (the splitting is a section), and
* `y * a = x * b`, `y * c = x * d`  (`R`-linearity of the section at `y • x = x • y`),

from which `x * (a * d - b * c) = 0`, so `a ∣ b * c`.  Primality then yields the factorization
above, and `g = a₁ * x + d₁ * y` generates: `x = a₂ * g` and `y = d₂ * g`.  (Cohn's trace
condition `a + d = 1` also follows, from `y * (a + d - 1) = 0`, but is not needed here.) -/
theorem span_pair_isPrincipal
    (hproj : ∀ I : Ideal A, I.FG → Module.Projective A I)
    (hprimal : ∀ a b c : A, a ∣ b * c → ∃ b' c' : A, a = b' * c' ∧ b' ∣ b ∧ c' ∣ c)
    (x y : A) : (Ideal.span {x, y} : Ideal A).IsPrincipal := by
  -- A sufficient criterion: exhibit a generator `g` of `span {x, y}` dividing both `x` and `y`.
  have key : ∀ g u v : A, x = u * g → y = v * g → g ∈ Ideal.span ({x, y} : Set A) →
      (Ideal.span {x, y} : Ideal A).IsPrincipal := by
    intro g u v hxu hyv hg
    refine ⟨⟨g, le_antisymm ?_ ?_⟩⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton'.mpr ⟨u, hxu.symm⟩,
        Ideal.mem_span_singleton'.mpr ⟨v, hyv.symm⟩⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hg
  have hxmem : x ∈ Ideal.span ({x, y} : Set A) := Ideal.subset_span (by simp)
  have hymem : y ∈ Ideal.span ({x, y} : Set A) := Ideal.subset_span (by simp)
  rcases eq_or_ne x 0 with rfl | hx
  · exact key y 0 1 (by ring) (by ring) hymem
  rcases eq_or_ne y 0 with rfl | hy
  · exact key x 1 0 (by ring) (by ring) hxmem
  -- Split the surjection `A² ↠ (x, y)`.
  set I : Ideal A := Ideal.span {x, y} with hI
  have hIfg : I.FG := by rw [hI]; exact Submodule.fg_span (Set.toFinite _)
  have : Module.Projective A I := hproj I hIfg
  let p : (A × A) →ₗ[A] A :=
    { toFun := fun w ↦ w.1 * x + w.2 * y
      map_add' := by intro w v; simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := by intro r w; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        RingHom.id_apply]; ring }
  have hpmem : ∀ w : A × A, p w ∈ I :=
    fun w ↦ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hxmem) (Ideal.mul_mem_left _ _ hymem)
  let f : (A × A) →ₗ[A] I := LinearMap.codRestrict I p hpmem
  have hsurj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hz
    exact ⟨(u, v), Subtype.ext huv⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property f (.id : I →ₗ[A] I) hsurj
  have hsec : ∀ w : I, (σ w).1 * x + (σ w).2 * y = (w : A) := fun w ↦
    congrArg Subtype.val (LinearMap.congr_fun hσ w)
  set a := (σ ⟨x, hxmem⟩).1 with ha
  set c := (σ ⟨x, hxmem⟩).2 with hc
  set b := (σ ⟨y, hymem⟩).1 with hb
  set d := (σ ⟨y, hymem⟩).2 with hd
  have e1 : a * x + c * y = x := hsec ⟨x, hxmem⟩
  have e2 : b * x + d * y = y := hsec ⟨y, hymem⟩
  -- `R`-linearity of `σ` at `y • x = x • y`.
  have hlin : y • σ ⟨x, hxmem⟩ = x • σ ⟨y, hymem⟩ := by
    rw [← map_smul, ← map_smul]
    congr 1
    exact Subtype.ext (by simp [smul_eq_mul, mul_comm])
  have e3 : y * a = x * b := congrArg Prod.fst hlin
  have e4 : y * c = x * d := congrArg Prod.snd hlin
  -- `det = 0`, i.e. `a * d = b * c`.
  have hdet : a * d = b * c := by
    have hz : x * (a * d - b * c) = 0 := by linear_combination (-a) * e4 + c * e3
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hx
    · linear_combination h
  rcases eq_or_ne a 0 with ha00 | ha0
  · -- degenerate case `a = 0`: then `x = c * y`, so `(x, y) = (y)`
    exact key y c 1 (by linear_combination -e1 + x * ha00) (by ring) hymem
  -- primality of `a`: `a ∣ b * c` because `b * c = a * d`
  obtain ⟨a₁, a₂, hfac, ⟨d₂, hbf⟩, ⟨d₁, hcf⟩⟩ := hprimal a b c ⟨d, hdet.symm⟩
  have hdfac : d = d₁ * d₂ := by
    have hz : a * (d - d₁ * d₂) = 0 := by
      rw [hbf, hcf] at hdet
      rw [hfac] at hdet ⊢
      linear_combination hdet
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h ha0
    · linear_combination h
  refine key (a₁ * x + d₁ * y) a₂ d₂ ?_ ?_ ?_
  · rw [hfac, hcf] at e1; linear_combination -e1
  · rw [hbf, hdfac] at e2; linear_combination -e2
  · exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hxmem) (Ideal.mul_mem_left _ _ hymem)

end T294

variable {R : Type u} [Ring R]

/-- DART `LOG_000294`: *"ring is Bezout domain on the left or right AND ring is commutative
`<==>` ring is Prufer domain AND ring is Schreier domain AND ring is commutative."*

**Sides.** `P68` (Bezout domain) is a plain `RingProperty` carrying DART side code `4`
("on the left or right"), formalized here as `P68.left R ∨ P68.right R` (as in `T295`).
`P1`, `P112` and `P126` are `SymmetricRingProperty`s (side code `0`).

**Forward (proved).**  Commutativity collapses the disjunction
(`RingProperty.left_iff_right_of_isMulCommutative`), leaving `IsDomain R ∧ IsBezout R`.

* *Prüfer.*  This repo defines `P112` as `IsDomain R` together with "every finitely generated
  ideal is projective" (see `P112/Def.lean`; there is no `IsPrufer` in Mathlib).  In a Bézout
  ring every f.g. ideal is principal (`IsBezout.isPrincipal_of_FG`), and a principal ideal of a
  domain is projective (`T294.projective_span_singleton`: it is `⊥`, or free of rank one via
  `LinearMap.toSpanSingleton`).  So this half is essentially definitional.
* *Schreier.*  Chain the two already-proved rules `T295` (Bézout domain + commutative ⟹ GCD
  domain) and `T307` (GCD domain ⟹ Schreier domain).

**Backward (proved).**  This is **Cohn, *Bezout rings and their subrings*, Proc. Camb. Phil.
Soc. 64 (1968), Theorem 2.8, pp. 258–259** — DART's own citation (`LOG_000294 → CITE_000073`,
location "Theorem 2.8", `→ PUB_000025`).  Cohn's argument avoids fractional ideals entirely:
reduce to a two-generator ideal, represent it by an idempotent `2 × 2` matrix, and use primality
to factor that matrix as a column times a row.  See `T294.span_pair_isPrincipal`.  Note that the
integral-closure half of `P126` is *not* used: pre-Schreier (primal) plus Prüfer already gives
Bézout, which is consistent with Cohn (integral closure is automatic for a Bézout domain). -/
@[dart_ring_theorem]
theorem T294 : (P68.left R ∨ P68.right R) ∧ P1 R ↔ P112 R ∧ P126 R ∧ P1 R := by
  constructor
  · rintro ⟨hor, hcomm⟩
    have hschreier : P126 R := T307 (T295 ⟨hor, hcomm⟩)
    refine ⟨?_, hschreier, hcomm⟩
    dsimp only [P68, P1, P112, SymmetricRingProperty.coe_apply, RingProperty.left] at *
    let _ : CommRing R := IsMulCommutative.instCommRing
    have h68 : P68.left R :=
      hor.elim id fun hr ↦ (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr hr
    obtain ⟨hdom, hbez⟩ := h68
    have _ := hdom
    have _ := hbez
    refine ⟨hcomm, hdom, fun I hI ↦ ?_⟩
    obtain ⟨a, ha⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
    rw [ha]
    exact T294.projective_span_singleton a
  · rintro ⟨h112, h126, hcomm⟩
    refine ⟨Or.inl ?_, hcomm⟩
    dsimp only [P68, P1, P112, P126, P127, SymmetricRingProperty.coe_apply,
      RingProperty.left] at *
    obtain ⟨hc1, hdom, hproj⟩ := h112
    obtain ⟨hc2, hnd, hprimal⟩ := h126
    let _ : CommRing R := IsMulCommutative.instCommRing
    have _ := hdom
    refine ⟨hdom, ?_⟩
    exact IsBezout.iff_span_pair_isPrincipal.mpr
      fun x y ↦ T294.span_pair_isPrincipal hproj hprimal x y

end DartLean
