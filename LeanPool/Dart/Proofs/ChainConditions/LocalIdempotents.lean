/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.PiRegular
public import LeanPool.Dart.Proofs.ChainConditions.Semiperfect
public import LeanPool.Dart.Proofs.Regular.Semiregular

/-! # Local idempotents and semiperfect rings

The theorem proved here is **Anderson–Fuller, *Rings and Categories of Modules*, Thm. 27.6**:

> if `1 = e₁ + ⋯ + eₙ` with every `eᵢ` a **local** idempotent (i.e. the corner ring `eᵢ R eᵢ` is
> local), then `R` is semiperfect.

Everything is elementwise: no corner ring is ever bundled, so `IsLocalIdempotent e` is spelled as
"`e` is a nonzero idempotent and every `a` with `e a = a = a e` either lies in `J(R)` or has a
two-sided inverse inside `e R e`".  (For `a` in the corner, `a ∈ J(R)` is the same as
`a ∈ J(eRe) = e J(R) e`, so this really is "`eRe` is local".)

The three steps, all in this file:

* **`IsLocalIdempotent.isAtom_span_quotient`** — `RBar ē` is a simple left `RBar`-module for
  `RBar = R ⧸ J(R)`.  Summing over the family gives `IsSemisimpleRing RBar`
  (`isSemisimpleRing_quotient_of_sum_local`), i.e. DART's `P24`.  This is the same argument as
  `isAtom_span_singleton_quotient` in `DartLean/Slop/Regular/PiRegular.lean`, with the π-regular
    corner dichotomy
  replaced by locality.
* **`exists_isIdempotentElem_mem_span_of_sum_local`** — such a ring is `I₀` (DART's `P48`,
  Nicholson's *semipotent*): a left ideal `⊄ J(R)` contains a nonzero idempotent.  The proof is a
  "matrix unit" computation: if `x ∉ J(R)` then some `eᵢ x eⱼ ∉ J(R)`, that element generates
  `RBar ēⱼ` by the previous step, and locality of `eⱼ` turns the resulting relation into an
  idempotent `b eᵢ x ∈ R x` with `(b eᵢ x) eⱼ = eⱼ ≠ 0`.
* **`idempotentsLiftModJacobson_of_i0_of_isArtinianRing`** — **Nicholson's lifting theorem**
  (W. K. Nicholson, *Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc. **229**
  (1977), 269–278; *Semiregular modules and rings*, Canad. J. Math. **28** (1976), 1105–1120):
  an `I₀` ring with `R ⧸ J(R)` Artinian has idempotents lifting modulo `J(R)`.  This half needs
  no local idempotents at all — only `I₀` and a descending chain condition on `RBar` — and is proved
  by peeling: `x ↦ x (1 - e₁)` for a nonzero idempotent `e₁ ∈ R x`, which strictly shrinks
  `RBar xBar`, and the pieces reassemble into an idempotent `e ∈ R x` with `x (1 - e) ∈ J(R)`, which
  is exactly the input of Nicholson's criterion
  `exists_isIdempotentElem_sub_mem_jacobson_of_lift` (`DartLean/Slop/Regular/Semiregular.lean`).

Two producers of local idempotents are supplied, one for each consumer:

* `isLocalIdempotent_of_chain` — a nonzero idempotent `e` whose principal left ideal `R e` has a
  **chain** of submodules (i.e. `R e` is uniserial) is local.  This is what makes a *serial* ring
  semiperfect (DART `LOG_000075`).
* `isLocalIdempotent_of_isPrimitiveIdempotent` — a **primitive** idempotent of an `I₀` ring is
  local (DART `LOG_000240`, via `exists_splitsIntoPrimitives_one`).

Both go through the same criterion `isLocalIdempotent_of_leftInv_dichotomy`: it is enough that for
every `a` in the corner, `a` or `e - a` is *left* invertible in the corner.
-/

@[expose] public section

namespace DartLean

universe u



variable {R : Type u} [Ring R]

section Def

/-- **`e` is a local idempotent**: `e` is a nonzero idempotent and the corner ring `e R e` is
local, spelled elementwise — every `a` with `e a = a = a e` is either in `J(R)` (equivalently in
`J(eRe) = e J(R) e`) or invertible in `e R e`. -/
structure IsLocalIdempotent (e : R) : Prop where
  /-- `e` is idempotent. -/
  isIdempotentElem : IsIdempotentElem e
  /-- `e` is nonzero (a local ring is nontrivial). -/
  ne_zero : e ≠ 0
  /-- Every element of the corner `eRe` is either in the radical or invertible in the corner. -/
  mem_jacobson_or_isUnit : ∀ a : R, e * a = a → a * e = a →
    a ∈ Ring.jacobson R ∨
      ∃ b : R, e * b = b ∧ b * e = b ∧ a * b = e ∧ b * a = e

theorem IsLocalIdempotent.not_mem_jacobson {e : R} (he : IsLocalIdempotent e) :
    e ∉ Ring.jacobson R := fun hmem =>
  he.ne_zero (eq_zero_of_isIdempotentElem_of_mem_jacobson he.isIdempotentElem hmem)

/-- An element invertible in the corner `eRe` becomes a unit of `R` after adding `1 - e`. -/
theorem isUnit_one_sub_add_of_corner_inv {e a b : R} (he : IsIdempotentElem e)
    (hea : e * a = a) (hae : a * e = a) (heb : e * b = b) (hbe : b * e = b)
    (hab : a * b = e) (hba : b * a = e) : IsUnit (1 - e + a) := by
  refine isUnit_iff_exists.mpr ⟨1 - e + b, ?_, ?_⟩
  · have hexp : (1 - e + a) * (1 - e + b) = 1 - e - e + e * e + b - e * b + a - a * e + a * b := by
      noncomm_ring
    rw [hexp, he.eq, heb, hae, hab]; abel
  · have hexp : (1 - e + b) * (1 - e + a) = 1 - e - e + e * e + a - e * a + b - b * e + b * a := by
      noncomm_ring
    rw [hexp, he.eq, hea, hbe, hba]; abel

/-- An element of the corner `eRe` lying in `J(R)` has `e - a` invertible in the corner: if
`u = (1 - a)⁻¹` then `e u e` is the inverse. -/
theorem exists_corner_inv_sub_of_mem_jacobson {e a : R} (he : IsIdempotentElem e)
    (hea : e * a = a) (hae : a * e = a) (ha : a ∈ Ring.jacobson R) :
    ∃ b : R, e * b = b ∧ b * e = b ∧ (e - a) * b = e ∧ b * (e - a) = e := by
  have hu1 : IsUnit (1 + -a) := by
    simpa using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left (R := R)).mp
      (by simpa using neg_mem ha) 1
  obtain ⟨u, hu⟩ := hu1.exists_right_inv
  -- `hu : (1 + -a) * u = 1`
  have hu' : (1 - a) * u = 1 := by rw [show (1 : R) - a = 1 + -a by abel]; exact hu
  have hul : u * (1 - a) = 1 := by
    have hunit : IsUnit (1 - a) := by
      rw [show (1 : R) - a = 1 + -a by abel]
      exact hu1
    obtain ⟨w, hw⟩ := hunit.exists_left_inv
    have hwu : w = u := by
      calc w = w * ((1 - a) * u) := by rw [hu', mul_one]
        _ = (w * (1 - a)) * u := by rw [mul_assoc]
        _ = u := by rw [hw, one_mul]
    rw [← hwu]; exact hw
  refine ⟨e * u * e, by rw [← mul_assoc, ← mul_assoc, he.eq], by rw [mul_assoc, he.eq], ?_, ?_⟩
  · have h1 : (e - a) * e = e - a := by rw [sub_mul, he.eq, hae]
    calc (e - a) * (e * u * e) = ((e - a) * e) * u * e := by noncomm_ring
      _ = (e - a) * u * e := by rw [h1]
      _ = (e * (1 - a)) * u * e := by rw [mul_sub, mul_one, hea]
      _ = e * ((1 - a) * u) * e := by noncomm_ring
      _ = e := by rw [hu', mul_one, he.eq]
  · have h1 : e * (e - a) = e - a := by rw [mul_sub, he.eq, hea]
    calc (e * u * e) * (e - a) = e * u * (e * (e - a)) := by noncomm_ring
      _ = e * u * (e - a) := by rw [h1]
      _ = e * u * ((1 - a) * e) := by rw [sub_mul, one_mul, hae]
      _ = e * (u * (1 - a)) * e := by noncomm_ring
      _ = e := by rw [hul, mul_one, he.eq]

end Def

section Criterion

variable {e : R}

/-- In the presence of the left-invertibility dichotomy, a left inverse inside the corner is
automatically a two-sided inverse. -/
private theorem corner_mul_eq_of_leftInv (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (hdich : ∀ a : R, e * a = a → a * e = a →
      (∃ b : R, e * b = b ∧ b * e = b ∧ b * a = e) ∨
        (∃ b : R, e * b = b ∧ b * e = b ∧ b * (e - a) = e))
    {a b : R} (hea : e * a = a) (hae : a * e = a) (hbe : b * e = b)
    (hba : b * a = e) : a * b = e := by
  have hg : (a * b) * (a * b) = a * b := by
    calc (a * b) * (a * b) = a * (b * a) * b := by noncomm_ring
      _ = a * e * b := by rw [hba]
      _ = a * b := by rw [hae]
  have heg : e * (a * b) = a * b := by rw [← mul_assoc, hea]
  have hge : (a * b) * e = a * b := by rw [mul_assoc, hbe]
  rcases hdich (a * b) heg hge with ⟨d, _, _, hd⟩ | ⟨d, _, _, hd⟩
  · calc a * b = e * (a * b) := heg.symm
      _ = (d * (a * b)) * (a * b) := by rw [hd]
      _ = d * ((a * b) * (a * b)) := by noncomm_ring
      _ = d * (a * b) := by rw [hg]
      _ = e := hd
  · exfalso
    have hg' : (e - a * b) * (e - a * b) = e - a * b := by
      calc (e - a * b) * (e - a * b)
          = e * e - e * (a * b) - (a * b) * e + (a * b) * (a * b) := by noncomm_ring
        _ = e - (a * b) - (a * b) + (a * b) := by rw [he.eq, heg, hge, hg]
        _ = e - a * b := by abel
    have hee : e * (e - a * b) = e - a * b := by rw [mul_sub, he.eq, heg]
    have hkey : e - a * b = e := by
      calc e - a * b = e * (e - a * b) := hee.symm
        _ = (d * (e - a * b)) * (e - a * b) := by rw [hd]
        _ = d * ((e - a * b) * (e - a * b)) := by noncomm_ring
        _ = d * (e - a * b) := by rw [hg']
        _ = e := hd
    have hab0 : a * b = 0 := by
      have := sub_eq_self.mp hkey
      simpa using this
    have ha0 : a = 0 := by
      calc a = a * e := hae.symm
        _ = a * (b * a) := by rw [hba]
        _ = (a * b) * a := by noncomm_ring
        _ = 0 := by rw [hab0, zero_mul]
    exact he0 (by rw [← hba, ha0, mul_zero])

/-- **Criterion for a local idempotent.**  A nonzero idempotent `e` is local as soon as, for every
`a` in the corner `eRe`, one of `a`, `e - a` is *left* invertible in the corner.

(This is the noncommutative "`a` or `1 - a` is a unit" characterisation of a local ring, Lam,
*FCNR*, (19.1), transported to the corner: a one-sided inverse suffices because a left-invertible
element of such a corner is invertible, `corner_mul_eq_of_leftInv`.) -/
theorem isLocalIdempotent_of_leftInv_dichotomy (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (hdich : ∀ a : R, e * a = a → a * e = a →
      (∃ b : R, e * b = b ∧ b * e = b ∧ b * a = e) ∨
        (∃ b : R, e * b = b ∧ b * e = b ∧ b * (e - a) = e)) :
    IsLocalIdempotent e := by
  refine ⟨he, he0, ?_⟩
  intro a hea hae
  by_cases hinv : ∃ b : R, e * b = b ∧ b * e = b ∧ a * b = e ∧ b * a = e
  · exact Or.inr hinv
  refine Or.inl ?_
  -- `a` is not even left invertible in the corner
  have hnotleft : ¬ ∃ b : R, e * b = b ∧ b * e = b ∧ b * a = e := by
    rintro ⟨b, heb, hbe, hba⟩
    exact hinv ⟨b, heb, hbe, corner_mul_eq_of_leftInv he he0 hdich hea hae hbe hba, hba⟩
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  set c : R := e * y * e with hcdef
  have hec : e * c = c := by rw [hcdef]; exact corner_mul_self_left he
  have hce : c * e = c := by rw [hcdef]; exact corner_self_mul_right he
  set u : R := e + c * a with hudef
  have heu : e * u = u := by rw [hudef, mul_add, he.eq, ← mul_assoc, hec]
  have hue : u * e = u := by rw [hudef, add_mul, he.eq, mul_assoc, hae]
  -- `u` is left invertible in the corner
  have hul : ∃ b : R, e * b = b ∧ b * e = b ∧ b * u = e := by
    rcases hdich u heu hue with h | ⟨d, hed, hde, hd⟩
    · exact h
    · exfalso
      refine hnotleft ⟨-(d * c), ?_, ?_, ?_⟩
      · rw [mul_neg, ← mul_assoc, hed]
      · rw [neg_mul, mul_assoc, hce]
      · have hsub : e - u = -(c * a) := by rw [hudef]; abel
        calc -(d * c) * a = -(d * (c * a)) := by noncomm_ring
          _ = d * (e - u) := by rw [hsub]; noncomm_ring
          _ = e := hd
  obtain ⟨b, heb, hbe, hbu⟩ := hul
  have hub : u * b = e := corner_mul_eq_of_leftInv he he0 hdich heu hue hbe hbu
  have hunit : IsUnit (1 - e + u) := isUnit_one_sub_add_of_corner_inv he heu hue heb hbe hub hbu
  have hrw : (1 : R) - e + u = 1 + c * a := by rw [hudef]; abel
  rw [hrw] at hunit
  -- transport `1 + c * a` to `1 + y * a`
  have hca : c * a = e * (y * a) := by rw [hcdef, mul_assoc, mul_assoc, hea, ← mul_assoc]
  rw [hca] at hunit
  have h2 : IsUnit (1 + (y * a) * e) := TauCeti.isUnit_one_add_mul_comm.mp hunit
  rwa [mul_assoc, hae] at h2

end Criterion
section Producers

/-- **A uniserial principal left ideal gives a local idempotent.**  If `e` is a nonzero idempotent
and the left ideals contained in `R e` form a chain, then `e` is local: `R a + R (e - a) = R e`
forces one of the two summands to be all of `R e`, i.e. `a` or `e - a` is left invertible in the
corner. -/
theorem isLocalIdempotent_of_chain {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (hchain : ∀ J K : Ideal R, J ≤ Ideal.span {e} → K ≤ Ideal.span {e} → J ≤ K ∨ K ≤ J) :
    IsLocalIdempotent e := by
  refine isLocalIdempotent_of_leftInv_dichotomy he he0 ?_
  intro a hea hae
  have hain : (Ideal.span {a} : Ideal R) ≤ Ideal.span {e} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr hae
  have hsubin : (Ideal.span {e - a} : Ideal R) ≤ Ideal.span {e} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr ?_
    rw [sub_mul, he.eq, hae]
  rcases hchain _ _ hain hsubin with hle | hle
  · -- `R a ≤ R (e - a)`, so `e = a + (e - a) ∈ R (e - a)`
    refine Or.inr ?_
    have hmem : e ∈ (Ideal.span {e - a} : Ideal R) := by
      have h1 : a ∈ (Ideal.span {e - a} : Ideal R) := hle (Ideal.mem_span_singleton_self a)
      have h2 := Ideal.add_mem _ h1 (Ideal.mem_span_singleton_self (e - a))
      simpa using h2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    rw [smul_eq_mul] at hr
    refine ⟨e * r * e, corner_mul_self_left he, corner_self_mul_right he, ?_⟩
    have hee : e * (e - a) = e - a := by rw [mul_sub, he.eq, hea]
    calc e * r * e * (e - a) = e * r * (e * (e - a)) := by noncomm_ring
      _ = e * (r * (e - a)) := by rw [hee]; noncomm_ring
      _ = e * e := by rw [hr]
      _ = e := he.eq
  · -- `R (e - a) ≤ R a`, so `e = a + (e - a) ∈ R a`
    refine Or.inl ?_
    have hmem : e ∈ (Ideal.span {a} : Ideal R) := by
      have h1 : e - a ∈ (Ideal.span {a} : Ideal R) := hle (Ideal.mem_span_singleton_self (e - a))
      have h2 := Ideal.add_mem _ h1 (Ideal.mem_span_singleton_self a)
      simpa using h2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    rw [smul_eq_mul] at hr
    refine ⟨e * r * e, corner_mul_self_left he, corner_self_mul_right he, ?_⟩
    calc e * r * e * a = e * r * (e * a) := by noncomm_ring
      _ = e * (r * a) := by rw [hea]; noncomm_ring
      _ = e * e := by rw [hr]
      _ = e := he.eq

/-- **A primitive idempotent of an `I₀` ring is local.**  If `a` in the corner is not in `J(R)`,
semipotence produces a nonzero idempotent `g = r a ∈ R a`, and `e g = (e r e) a` is then a nonzero
idempotent of the corner, hence equal to `e` by primitivity — so `a` is left invertible there.
If `a ∈ J(R)` then `e - a` is invertible in the corner. -/
theorem isLocalIdempotent_of_isPrimitiveIdempotent
    (hI0 : ∀ x : R, x ∉ Ring.jacobson R →
      ∃ f : R, IsIdempotentElem f ∧ f ∈ Ideal.span ({x} : Set R) ∧ f ≠ 0)
    {e : R} (he : TauCeti.IsPrimitiveIdempotent e) : IsLocalIdempotent e := by
  have hei : IsIdempotentElem e := he.isIdempotentElem
  refine isLocalIdempotent_of_leftInv_dichotomy hei he.ne_zero ?_
  intro a hea hae
  by_cases haJ : a ∈ Ring.jacobson R
  · obtain ⟨b, heb, hbe, -, hba⟩ := exists_corner_inv_sub_of_mem_jacobson hei hea hae haJ
    exact Or.inr ⟨b, heb, hbe, hba⟩
  · obtain ⟨g, hg, hgmem, hg0⟩ := hI0 a haJ
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hgmem
    rw [smul_eq_mul] at hr
    -- `c = e * (r * a)` is an idempotent of the corner
    have hc : IsIdempotentElem (e * (r * a)) := by
      change e * (r * a) * (e * (r * a)) = e * (r * a)
      calc e * (r * a) * (e * (r * a)) = e * r * (a * e) * r * a := by noncomm_ring
        _ = e * (r * a * (r * a)) := by rw [hae]; noncomm_ring
        _ = e * (g * g) := by rw [hr]
        _ = e * (r * a) := by rw [hg.eq, hr]
    have hec : e * (e * (r * a)) = e * (r * a) := by rw [← mul_assoc, hei.eq]
    have hce : e * (r * a) * e = e * (r * a) := by rw [mul_assoc, mul_assoc, hae]
    have hc0 : e * (r * a) ≠ 0 := by
      intro hcon
      refine hg0 ?_
      have hara : a * r * a = 0 := by
        calc a * r * a = (a * e) * (r * a) := by rw [hae, mul_assoc]
          _ = a * (e * (r * a)) := by noncomm_ring
          _ = 0 := by rw [hcon, mul_zero]
      calc g = g * g := hg.eq.symm
        _ = r * (a * r * a) := by rw [← hr]; noncomm_ring
        _ = 0 := by rw [hara, mul_zero]
    rcases he.eq_zero_or_eq hc hec hce with h0 | h1
    · exact absurd h0 hc0
    · refine Or.inl ⟨e * r * e, corner_mul_self_left hei, corner_self_mul_right hei, ?_⟩
      calc e * r * e * a = e * (r * a) := by rw [← mul_assoc, mul_assoc, hea]
        _ = e := h1

end Producers
section Semisimple

/-- **The simple summands.**  For a local idempotent `e` the left ideal `RBar ē` of
`RBar = R ⧸ J(R)` is an atom, i.e. a simple left `RBar`-module.

Same argument as `isAtom_span_singleton_quotient` in `DartLean/Slop/Regular/PiRegular.lean`, with
    the π-regular
corner dichotomy replaced by locality of `e`: a nonzero submodule `N ≤ RBar ē` contains `x ≠ 0`,
semiprimitivity of `RBar` produces `s` with `ē s x ≠ 0`, and the corresponding corner element
`d = e (r y) e` is then outside `J(R)`, hence invertible in `eRe`, and its inverse pushes `ē`
into `N`. -/
theorem IsLocalIdempotent.isAtom_span_quotient {e : R} (he : IsLocalIdempotent e) :
    IsAtom (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) e} :
      Ideal (R ⧸ Ring.jacobson R)) := by
  have hei : IsIdempotentElem e := he.isIdempotentElem
  set π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R) with hπ
  have hεi : IsIdempotentElem (π e) := hei.map π
  have hεne : π e ≠ 0 := fun h => he.not_mem_jacobson (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hJS : Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ := Ring.jacobson_quotient_jacobson R
  constructor
  · intro h
    exact hεne (by simpa [h] using (Ideal.mem_span_singleton_self (π e)))
  · intro N hN
    by_contra hNbot
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNbot
    have hxI : x ∈ (Ideal.span {π e} : Ideal (R ⧸ Ring.jacobson R)) := hN.le hxN
    have hxε : x * π e = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hεi).mp hxI
    have hex : ∃ s : R ⧸ Ring.jacobson R, π e * s * x ≠ 0 := by
      by_contra hno
      push Not at hno
      refine hx0 (eq_zero_of_forall_mul_mul_eq_zero hJS fun s => ?_)
      calc x * s * x = x * π e * s * x := by rw [hxε]
        _ = x * (π e * s * x) := by noncomm_ring
        _ = 0 := by rw [hno s, mul_zero]
    obtain ⟨s, hs⟩ := hex
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨d, hddef⟩ : ∃ d : R, d = e * (r * y) * e := ⟨_, rfl⟩
    have hπd : π d = π e * π r * π y := by
      rw [hddef]
      have : π (e * (r * y) * e) = π e * (π r * π y) * π e := by simp [map_mul]
      rw [this]
      calc π e * (π r * π y) * π e = π e * π r * (π y * π e) := by noncomm_ring
        _ = π e * π r * π y := by rw [hxε]
    have hd0 : π d ≠ 0 := by rw [hπd]; simpa [mul_assoc] using hs
    have hedge : e * d = d := by rw [hddef]; exact corner_mul_self_left hei
    have hdedge : d * e = d := by rw [hddef]; exact corner_self_mul_right hei
    rcases he.mem_jacobson_or_isUnit d hedge hdedge with hmem | ⟨b, -, -, -, hbd⟩
    · exact hd0 (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    · have hεmem : π e ∈ N := by
        have h2 : π b * π d = π e := by rw [← map_mul]; exact congrArg π hbd
        have hcalc : π b * π e * π r * π y = π e := by
          calc π b * π e * π r * π y = π b * (π e * π r * π y) := by noncomm_ring
            _ = π b * π d := by rw [hπd]
            _ = π e := h2
        rw [← hcalc]
        simpa [smul_eq_mul] using N.smul_mem (π b * π e * π r) hxN
      exact absurd (le_antisymm hN.le (by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hεmem)) hN.ne

/-- **A ring in which `1` is a finite sum of local idempotents is semilocal**: `R ⧸ J(R)` is a
finite sum of the simple left ideals `RBar ēᵢ`, hence semisimple.  (Neither orthogonality of the
family nor the absence of zero entries is needed.) -/
theorem isSemisimpleRing_quotient_of_sum_local {l : List R}
    (hloc : ∀ a ∈ l, a = 0 ∨ IsLocalIdempotent a) (hsum : l.sum = 1) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  refine IsSemisimpleModule.of_sSup_simples_eq_top ?_
  set N : Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) :=
    sSup {m : Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) |
      IsSimpleModule (R ⧸ Ring.jacobson R) m} with hNdef
  have hstep : ∀ a : R, (a = 0 ∨ IsLocalIdempotent a) →
      ∀ x : R ⧸ Ring.jacobson R, x * Ideal.Quotient.mk (Ring.jacobson R) a ∈ N := by
    intro a ha x
    rcases ha with rfl | ha
    · simp
    have hsimple : IsSimpleModule (R ⧸ Ring.jacobson R)
        (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) a} :
          Ideal (R ⧸ Ring.jacobson R)) :=
      isSimpleModule_iff_isAtom.mpr ha.isAtom_span_quotient
    have hle : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) a} :
        Ideal (R ⧸ Ring.jacobson R)) ≤ N := le_sSup hsimple
    exact hle (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have key : ∀ l' : List R, (∀ a ∈ l', a = 0 ∨ IsLocalIdempotent a) →
      ∀ x : R ⧸ Ring.jacobson R,
        x * Ideal.Quotient.mk (Ring.jacobson R) l'.sum ∈ N := by
    intro l'
    induction l' with
    | nil => intro _ x; simp
    | cons a t ih =>
      intro hp x
      have hsum' : (a :: t).sum = a + t.sum := by simp
      rw [hsum', map_add, mul_add]
      exact N.add_mem (hstep a (hp a List.mem_cons_self) x)
        (ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)) x)
  refine eq_top_iff.mpr fun x _ => ?_
  have := key l hloc x
  rwa [hsum, map_one, mul_one] at this

end Semisimple
section Semipotent

/-- **Semipotent** (`I₀`), elementwise: the left ideal `R x` generated by any element outside
`J(R)` contains a nonzero idempotent.  This is DART's `PROP_000048` (`P48`), which quantifies over
left ideals instead; `isSemipotentRing_iff` is the (elementary) bridge. -/
def IsSemipotentRing (R : Type u) [Ring R] : Prop :=
  ∀ x : R, x ∉ Ring.jacobson R →
    ∃ f : R, IsIdempotentElem f ∧ f ∈ Ideal.span ({x} : Set R) ∧ f ≠ 0

/-- `IsSemipotentRing` in DART's `P48` phrasing. -/
theorem isSemipotentRing_iff : IsSemipotentRing R ↔
    ∀ I : Ideal R, ¬ I ≤ Ring.jacobson R → ∃ e ∈ I, IsIdempotentElem e ∧ e ≠ 0 := by
  constructor
  · intro h I hI
    obtain ⟨x, hxI, hxJ⟩ : ∃ x ∈ I, x ∉ Ring.jacobson R := by
      by_contra hc
      push Not at hc
      exact hI hc
    obtain ⟨f, hf, hfmem, hf0⟩ := h x hxJ
    exact ⟨f, (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxI)) hfmem, hf, hf0⟩
  · intro h x hx
    obtain ⟨f, hfmem, hf, hf0⟩ :=
      h (Ideal.span {x}) fun hle => hx (hle (Ideal.mem_span_singleton_self x))
    exact ⟨f, hf, hfmem, hf0⟩

theorem sum_mul_mem_jacobson {l : List R} {y : R} (h : ∀ a ∈ l, a * y ∈ Ring.jacobson R) :
    l.sum * y ∈ Ring.jacobson R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, add_mul]
    exact Ideal.add_mem _ (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem mul_sum_mem_jacobson {l : List R} {y : R} (h : ∀ b ∈ l, y * b ∈ Ring.jacobson R) :
    y * l.sum ∈ Ring.jacobson R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, mul_add]
    exact Ideal.add_mem _ (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- If `1` is the sum of the entries of `l` and `x ∉ J(R)`, then some "matrix entry"
`a x b` (`a, b ∈ l`) is outside `J(R)`. -/
theorem exists_mul_mul_not_mem_jacobson {l : List R} (hsum : l.sum = 1) {x : R}
    (hx : x ∉ Ring.jacobson R) : ∃ a ∈ l, ∃ b ∈ l, a * x * b ∉ Ring.jacobson R := by
  by_contra hc
  push Not at hc
  refine hx ?_
  have h2 : l.sum * (x * l.sum) ∈ Ring.jacobson R :=
    sum_mul_mem_jacobson fun a ha => by
      rw [← mul_assoc]
      exact mul_sum_mem_jacobson fun b hb => hc a ha b hb
  rwa [hsum, one_mul, mul_one] at h2

/-- **A ring in which `1` is a finite sum of local idempotents is semipotent (`I₀`).**

Given `x ∉ J(R)`, pick `eᵢ, eⱼ` in the family with `a = eᵢ x eⱼ ∉ J(R)`.  Then `RBar ā = RBar ēⱼ`
because the latter is an atom, so `eⱼ - c a ∈ J(R)` for some `c`, and locality of `eⱼ` inverts
`eⱼ c a` in the corner, producing `b` with `b a = eⱼ` and `eⱼ b = b`.  The element
`f = b eᵢ x ∈ R x` is then idempotent with `f eⱼ = eⱼ ≠ 0`. -/
theorem isSemipotentRing_of_sum_local {l : List R}
    (hloc : ∀ a ∈ l, a = 0 ∨ IsLocalIdempotent a) (hsum : l.sum = 1) : IsSemipotentRing R := by
  intro x hx
  obtain ⟨ei, hei, ej, hej, ha0⟩ := exists_mul_mul_not_mem_jacobson hsum hx
  have hlj : IsLocalIdempotent ej := by
    rcases hloc ej hej with rfl | h
    · exact absurd (by simp) ha0
    · exact h
  have hjj : IsIdempotentElem ej := hlj.isIdempotentElem
  obtain ⟨a, hadef⟩ : ∃ a : R, a = ei * x * ej := ⟨_, rfl⟩
  have ha : a ∉ Ring.jacobson R := by rw [hadef]; exact ha0
  have haej : a * ej = a := by rw [hadef, mul_assoc, hjj.eq]
  -- `RBar ā` is a nonzero submodule of the atom `RBar ēⱼ`, hence equal to it
  have hpa : Ideal.Quotient.mk (Ring.jacobson R) a ≠ 0 := fun h =>
    ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hle : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) a} :
      Ideal (R ⧸ Ring.jacobson R)) ≤ Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) ej} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine (TauCeti.mem_span_singleton_iff_mul_eq_self
      (hjj.map (Ideal.Quotient.mk (Ring.jacobson R)))).mpr ?_
    rw [← map_mul, haej]
  have hne : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) a} :
      Ideal (R ⧸ Ring.jacobson R)) ≠ ⊥ := by
    intro hbot
    exact hpa (by simpa [hbot] using
      (Ideal.mem_span_singleton_self (Ideal.Quotient.mk (Ring.jacobson R) a)))
  have heq : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) a} :
      Ideal (R ⧸ Ring.jacobson R)) = Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) ej} :=
    ((hlj.isAtom_span_quotient).le_iff.mp hle).resolve_left hne
  have hmem : Ideal.Quotient.mk (Ring.jacobson R) ej ∈
      (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) a} : Ideal (R ⧸ Ring.jacobson R)) := by
    rw [heq]; exact Ideal.mem_span_singleton_self _
  obtain ⟨cq, hcq⟩ := Submodule.mem_span_singleton.mp hmem
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cq
  rw [smul_eq_mul, ← map_mul] at hcq
  -- `u = eⱼ c a` lies in the corner of `eⱼ` and is congruent to `eⱼ` modulo `J(R)`
  obtain ⟨u, hudef⟩ : ∃ u : R, u = ej * c * a := ⟨_, rfl⟩
  have hju : ej * u = u := by rw [hudef, ← mul_assoc, ← mul_assoc, hjj.eq]
  have huj : u * ej = u := by rw [hudef, mul_assoc, haej]
  have hmu : ej - u ∈ Ring.jacobson R := by
    have hstep : ej - u = ej * (ej - c * a) := by
      have hexp : ej * (ej - c * a) = ej * ej - ej * c * a := by noncomm_ring
      rw [hexp, hjj.eq, hudef]
    rw [hstep]
    exact Ideal.mul_mem_left _ _ (Ideal.Quotient.eq.mp hcq.symm)
  have huJ : u ∉ Ring.jacobson R := by
    intro hcon
    refine hlj.not_mem_jacobson ?_
    have hej : ej = (ej - u) + u := by abel
    rw [hej]
    exact Ideal.add_mem _ hmu hcon
  rcases hlj.mem_jacobson_or_isUnit u hju huj with hbad | ⟨v, hjv, -, -, hvu⟩
  · exact absurd hbad huJ
  · -- `b = v eⱼ c` satisfies `b a = eⱼ` and `eⱼ b = b`, so `f = b eᵢ x ∈ R x` is idempotent
    obtain ⟨b, hbdef⟩ : ∃ b : R, b = v * (ej * c) := ⟨_, rfl⟩
    have hjb : ej * b = b := by rw [hbdef, ← mul_assoc, hjv]
    have hba : b * a = ej := by
      have hexp : b * a = v * (ej * c * a) := by rw [hbdef]; noncomm_ring
      rw [hexp, ← hudef, hvu]
    have hfej : (b * (ei * x)) * ej = ej := by
      have hexp : (b * (ei * x)) * ej = b * (ei * x * ej) := by noncomm_ring
      rw [hexp, ← hadef, hba]
    refine ⟨b * (ei * x), ?_, ?_, ?_⟩
    · change (b * (ei * x)) * (b * (ei * x)) = b * (ei * x)
      calc (b * (ei * x)) * (b * (ei * x))
          = (b * (ei * x)) * ((ej * b) * (ei * x)) := by rw [hjb]
        _ = ((b * (ei * x)) * ej) * (b * (ei * x)) := by noncomm_ring
        _ = ej * (b * (ei * x)) := by rw [hfej]
        _ = (ej * b) * (ei * x) := by noncomm_ring
        _ = b * (ei * x) := by rw [hjb]
    · refine Submodule.mem_span_singleton.mpr ⟨b * ei, ?_⟩
      rw [smul_eq_mul, mul_assoc]
    · intro hcon
      refine hlj.ne_zero ?_
      rw [← hfej, hcon, zero_mul]

end Semipotent
section Lifting

/-- **Nicholson's lifting theorem**: in a semipotent (`I₀`) ring whose radical quotient is
Artinian, idempotents lift modulo `J(R)`.

W. K. Nicholson, *Semiregular modules and rings*, Canad. J. Math. **28** (1976), 1105–1120, and
*Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc. **229** (1977), 269–278.

The proof is a *peeling* recursion.  Given `x` with `x² ≡ x` and `x ∉ J(R)`, semipotence supplies
a nonzero idempotent `e₁ = c x ∈ R x`; the peeled element `x' = x (1 - e₁)` again squares to
itself modulo `J(R)`, and `RBar xBar' ⊊ RBar xBar` because `ē₁ ∈ RBar xBar \ RBar xBar'`.  The
descending chain
condition on `RBar` stops the recursion, and the pieces reassemble: if `e'` works for `x'` then
`e = e₁ + (1 - e₁) e'` is an idempotent of `R x` with `x (1 - e) = x' (1 - e') ∈ J(R)`.  That is
exactly the input of Nicholson's criterion `exists_isIdempotentElem_sub_mem_jacobson_of_lift`. -/
theorem idempotentsLiftModJacobson_of_isSemipotentRing (hI0 : IsSemipotentRing R)
    (hart : IsArtinianRing (R ⧸ Ring.jacobson R)) : IdempotentsLiftModJacobson R := by
  have hwf : WellFounded
      ((· < ·) : Ideal (R ⧸ Ring.jacobson R) → Ideal (R ⧸ Ring.jacobson R) → Prop) := hart
  suffices H : ∀ N : Ideal (R ⧸ Ring.jacobson R), ∀ x : R, x * x - x ∈ Ring.jacobson R →
      Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) x} ≤ N →
      ∃ f : R, IsIdempotentElem f ∧ f ∈ Ideal.span ({x} : Set R) ∧
        x * (1 - f) ∈ Ring.jacobson R by
    intro x hx
    obtain ⟨f, hf, hfmem, hsmall⟩ := H _ x hx le_rfl
    exact exists_isIdempotentElem_sub_mem_jacobson_of_lift hf hfmem hsmall hx
  intro N
  refine hwf.induction (C := fun N => ∀ x : R, x * x - x ∈ Ring.jacobson R →
      Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) x} ≤ N →
      ∃ f : R, IsIdempotentElem f ∧ f ∈ Ideal.span ({x} : Set R) ∧
        x * (1 - f) ∈ Ring.jacobson R) N ?_
  clear N
  intro N ih x hx hle
  by_cases hxJ : x ∈ Ring.jacobson R
  · exact ⟨0, IsIdempotentElem.zero, Submodule.zero_mem _, by simpa using hxJ⟩
  obtain ⟨e₁, he₁, he₁mem, he₁0⟩ := hI0 x hxJ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he₁mem
  rw [smul_eq_mul] at hc
  obtain ⟨x', hx'def⟩ : ∃ x' : R, x' = x - x * e₁ := ⟨_, rfl⟩
  have hx'mem : x' ∈ Ideal.span ({x} : Set R) := by
    refine Submodule.mem_span_singleton.mpr ⟨1 - x * c, ?_⟩
    rw [smul_eq_mul, hx'def, ← hc]; noncomm_ring
  have hspanle : (Ideal.span {x'} : Ideal R) ≤ Ideal.span {x} :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx'mem)
  have hx'e₁ : x' * e₁ = 0 := by
    rw [hx'def, sub_mul, mul_assoc, he₁.eq, sub_self]
  -- quotient bookkeeping
  have hXX : Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) x =
      Ideal.Quotient.mk (Ring.jacobson R) x := by
    rw [← map_mul]; exact Ideal.Quotient.eq.mpr hx
  have hEE : Ideal.Quotient.mk (Ring.jacobson R) e₁ * Ideal.Quotient.mk (Ring.jacobson R) e₁ =
      Ideal.Quotient.mk (Ring.jacobson R) e₁ := by rw [← map_mul, he₁.eq]
  have hEX : Ideal.Quotient.mk (Ring.jacobson R) e₁ * Ideal.Quotient.mk (Ring.jacobson R) x =
      Ideal.Quotient.mk (Ring.jacobson R) e₁ := by
    rw [← hc, map_mul, mul_assoc, hXX]
  have hE0 : Ideal.Quotient.mk (Ring.jacobson R) e₁ ≠ 0 := fun h =>
    he₁0 (eq_zero_of_isIdempotentElem_of_mem_jacobson he₁ (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hπx' : Ideal.Quotient.mk (Ring.jacobson R) x' =
      Ideal.Quotient.mk (Ring.jacobson R) x -
        Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) e₁ := by
    rw [hx'def, map_sub, map_mul]
  have hx' : x' * x' - x' ∈ Ring.jacobson R := by
    refine Ideal.Quotient.eq.mp ?_
    rw [map_mul, hπx']
    calc (Ideal.Quotient.mk (Ring.jacobson R) x -
            Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) e₁) *
          (Ideal.Quotient.mk (Ring.jacobson R) x -
            Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) e₁)
        = Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) x -
            Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) x *
              Ideal.Quotient.mk (Ring.jacobson R) e₁ -
            Ideal.Quotient.mk (Ring.jacobson R) x * (Ideal.Quotient.mk (Ring.jacobson R) e₁ *
              Ideal.Quotient.mk (Ring.jacobson R) x) +
            Ideal.Quotient.mk (Ring.jacobson R) x * (Ideal.Quotient.mk (Ring.jacobson R) e₁ *
              Ideal.Quotient.mk (Ring.jacobson R) x) * Ideal.Quotient.mk (Ring.jacobson R) e₁ := by
          noncomm_ring
      _ = Ideal.Quotient.mk (Ring.jacobson R) x -
            Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) e₁ := by
          rw [hXX, hEX, mul_assoc, hEE]; abel
  -- the strict decrease
  have hlt : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) x'} :
      Ideal (R ⧸ Ring.jacobson R)) < Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) x} := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      refine Submodule.mem_span_singleton.mpr ⟨1 - Ideal.Quotient.mk (Ring.jacobson R) (x * c), ?_⟩
      rw [smul_eq_mul, hπx', ← hc]
      simp only [map_mul]
      noncomm_ring
    · intro heq
      have hmem : Ideal.Quotient.mk (Ring.jacobson R) e₁ ∈
          (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) x'} : Ideal (R ⧸ Ring.jacobson R)) := by
        rw [heq, ← hc, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
      rw [smul_eq_mul] at hs
      refine hE0 ?_
      have hzero : Ideal.Quotient.mk (Ring.jacobson R) x' *
          Ideal.Quotient.mk (Ring.jacobson R) e₁ = 0 := by
        rw [← map_mul, hx'e₁, map_zero]
      calc Ideal.Quotient.mk (Ring.jacobson R) e₁
          = Ideal.Quotient.mk (Ring.jacobson R) e₁ * Ideal.Quotient.mk (Ring.jacobson R) e₁ :=
            hEE.symm
        _ = s * (Ideal.Quotient.mk (Ring.jacobson R) x' *
              Ideal.Quotient.mk (Ring.jacobson R) e₁) := by rw [← hs]; noncomm_ring
        _ = 0 := by rw [hzero, mul_zero]
  obtain ⟨e', he', he'mem, he'small⟩ := ih _ (lt_of_lt_of_le hlt hle) x' hx' le_rfl
  have he'e₁ : e' * e₁ = 0 := by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp he'mem
    rw [smul_eq_mul] at hs
    calc e' * e₁ = s * (x' * e₁) := by rw [← hs]; noncomm_ring
      _ = 0 := by rw [hx'e₁, mul_zero]
  refine ⟨e₁ + (e' - e₁ * e'), ?_, ?_, ?_⟩
  · have hek : e' * (e' - e₁ * e') = e' := by
      have hexp : e' * (e' - e₁ * e') = e' * e' - (e' * e₁) * e' := by noncomm_ring
      rw [hexp, he'.eq, he'e₁, zero_mul, sub_zero]
    have hk : (e' - e₁ * e') * (e' - e₁ * e') = e' - e₁ * e' := by
      have hexp : (e' - e₁ * e') * (e' - e₁ * e')
          = e' * (e' - e₁ * e') - e₁ * (e' * (e' - e₁ * e')) := by noncomm_ring
      rw [hexp, hek]
    have h1k : e₁ * (e' - e₁ * e') = 0 := by
      have hexp : e₁ * (e' - e₁ * e') = e₁ * e' - (e₁ * e₁) * e' := by noncomm_ring
      rw [hexp, he₁.eq, sub_self]
    have hk1 : (e' - e₁ * e') * e₁ = 0 := by
      have hexp : (e' - e₁ * e') * e₁ = e' * e₁ - e₁ * (e' * e₁) := by noncomm_ring
      rw [hexp, he'e₁, mul_zero, sub_zero]
    change (e₁ + (e' - e₁ * e')) * (e₁ + (e' - e₁ * e')) = e₁ + (e' - e₁ * e')
    calc (e₁ + (e' - e₁ * e')) * (e₁ + (e' - e₁ * e'))
        = e₁ * e₁ + e₁ * (e' - e₁ * e') + (e' - e₁ * e') * e₁ +
            (e' - e₁ * e') * (e' - e₁ * e') := by noncomm_ring
      _ = e₁ + (e' - e₁ * e') := by rw [he₁.eq, h1k, hk1, hk]; abel
  · refine Ideal.add_mem _ he₁mem ?_
    have : e' - e₁ * e' = (1 - e₁) * e' := by noncomm_ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hspanle he'mem)
  · have hone : (1 : R) - (e₁ + (e' - e₁ * e')) = (1 - e₁) * (1 - e') := by noncomm_ring
    rw [hone, ← mul_assoc]
    have : x * (1 - e₁) = x' := by rw [hx'def]; noncomm_ring
    rw [this]
    exact he'small

end Lifting

section Decomposition

/-- In an independent family of submodules, a finite sum of components vanishes only if every
component vanishes. -/
theorem eq_zero_of_sum_eq_zero_of_iSupIndep {ι : Type*} {M : Type*} [AddCommGroup M] [Module R M]
    {f : ι → Submodule R M} (hindep : iSupIndep f) {s : Finset ι} {z : ι → M}
    (hz : ∀ i ∈ s, z i ∈ f i) (hsum : ∑ i ∈ s, z i = 0) {j : ι} (hj : j ∈ s) : z j = 0 := by
  classical
  have hsplit : z j + ∑ i ∈ s.erase j, z i = 0 := by
    rw [Finset.add_sum_erase s z hj]; exact hsum
  have hrest : ∑ i ∈ s.erase j, z i ∈ ⨆ (i) (_ : i ≠ j), f i := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have hle : f i ≤ ⨆ (i') (_ : i' ≠ j), f i' := le_iSup_of_le i (le_iSup_of_le hij le_rfl)
    exact hle (hz i (Finset.mem_of_mem_erase hi))
  have hzj : z j ∈ ⨆ (i) (_ : i ≠ j), f i := by
    have : z j = -∑ i ∈ s.erase j, z i := by
      rw [eq_neg_iff_add_eq_zero]; exact hsplit
    rw [this]
    exact Submodule.neg_mem _ hrest
  have := (hindep j).le_bot ⟨hz j hj, hzj⟩
  simpa using this

/-- **From an internal direct sum decomposition of `R` into left ideals to idempotents.**
If `R = ⨁ᵢ fᵢ` as left ideals, then `1` is a finite sum `∑ᵢ aᵢ` with `aᵢ ∈ fᵢ`, and each `aᵢ`
occurring in the sum is idempotent (comparing the two decompositions of `aⱼ = aⱼ · 1`). -/
theorem exists_idempotents_of_iSupIndep {ι : Type*} {f : ι → Ideal R} (hindep : iSupIndep f)
    (hsup : ⨆ i, f i = ⊤) :
    ∃ (s : Finset ι) (a : ι → R), (∀ i, a i ∈ f i) ∧ (∀ i ∈ s, IsIdempotentElem (a i)) ∧
      ∑ i ∈ s, a i = 1 := by
  classical
  have hone : (1 : R) ∈ ⨆ i, f i := by rw [hsup]; trivial
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hone
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum f 1).mp hs
  refine ⟨s, fun i => (μ i : R), fun i => (μ i).property, ?_, hμ⟩
  intro j hj
  -- `aⱼ = aⱼ · 1 = ∑ᵢ aⱼ aᵢ` has two decompositions along the family
  have hzsum : ∑ i ∈ s, ((μ j : R) * (μ i : R) - if i = j then (μ j : R) else 0) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hμ, mul_one, Finset.sum_ite_eq' s j]
    simp [hj]
  have hzmem : ∀ i ∈ s, ((μ j : R) * (μ i : R) - if i = j then (μ j : R) else 0) ∈ f i := by
    intro i _
    by_cases hij : i = j
    · subst hij
      have hif : (if i = i then ((μ i : R)) else 0) = (μ i : R) := by simp
      rw [hif]
      exact Submodule.sub_mem _ (Ideal.mul_mem_left _ _ (μ i).property) (μ i).property
    · have hif : (if i = j then ((μ j : R)) else 0) = 0 := by simp [hij]
      rw [hif, sub_zero]
      exact Ideal.mul_mem_left _ _ (μ i).property
  have hz := eq_zero_of_sum_eq_zero_of_iSupIndep hindep hzmem hzsum hj
  have hif : (if j = j then ((μ j : R)) else 0) = (μ j : R) := by simp
  rw [hif, sub_eq_zero] at hz
  exact hz

end Decomposition

section Main

/-- **Anderson–Fuller, Thm. 27.6**: a ring in which `1` is a finite sum of local idempotents is
semiperfect.  The list is allowed to contain zeros, and — unlike in the textbook statement — the
family need not be orthogonal: orthogonality is never used, neither for semisimplicity of
`R ⧸ J(R)` nor for semipotence. -/
theorem isSemiperfectRing_of_sum_local {l : List R}
    (hloc : ∀ a ∈ l, a = 0 ∨ IsLocalIdempotent a) (hsum : l.sum = 1) : IsSemiperfectRing R := by
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_of_sum_local hloc hsum
  exact ⟨hss, idempotentsLiftModJacobson_of_isSemipotentRing
    (isSemipotentRing_of_sum_local hloc hsum)
    (isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mp hss)⟩

/-- **Nicholson's theorem**: a semipotent (`I₀`) ring with no infinite family of nonzero
orthogonal idempotents is semiperfect.  This is the `←` half of DART's `LOG_000240`.

Orthogonal finiteness splits `1` into finitely many primitive orthogonal idempotents
(`exists_splitsIntoPrimitives_one`); semipotence makes each of them local
(`isLocalIdempotent_of_isPrimitiveIdempotent`); and `isSemiperfectRing_of_sum_local` finishes. -/
theorem isSemiperfectRing_of_isSemipotentRing (hI0 : IsSemipotentRing R)
    (horth : ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0) : IsSemiperfectRing R := by
  obtain ⟨l, hprim, -, -, hsum⟩ := exists_splitsIntoPrimitives_one horth
  exact isSemiperfectRing_of_sum_local
    (fun a ha => Or.inr (isLocalIdempotent_of_isPrimitiveIdempotent hI0 (hprim a ha))) hsum

/-- **Finite uniform dimension forces orthogonal finiteness.**  An infinite family of nonzero
orthogonal idempotents `fₙ` gives the infinite independent family of nonzero left ideals
`R fₙ`. -/
theorem orthogonallyFinite_of_no_infinite_iSupIndep
    (h : ¬ ∃ g : ℕ → Submodule R R, (∀ n, g n ≠ ⊥) ∧ iSupIndep g) :
    ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0 := by
  rintro ⟨f, hf, hf0⟩
  refine h ⟨fun n => Ideal.span {f n}, fun n hbot => hf0 n ?_, ?_⟩
  · simpa [hbot] using (Ideal.mem_span_singleton_self (f n))
  · intro n
    rw [disjoint_iff, eq_bot_iff]
    rintro y ⟨hy1, hy2⟩
    have hker : (⨆ m, ⨆ _ : m ≠ n, (Ideal.span {f m} : Submodule R R)) ≤
        LinearMap.ker (LinearMap.mulRight R (f n)) := by
      refine iSup_le fun m => iSup_le fun hmn => ?_
      rw [Ideal.span_le, Set.singleton_subset_iff]
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulRight_apply]
      exact hf.ortho hmn
    have hy0 : y * f n = 0 := hker hy2
    have hyfix : y * f n = y :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self (hf.idem n)).mp hy1
    rw [Submodule.mem_bot, ← hyfix, hy0]

end Main

end DartLean
