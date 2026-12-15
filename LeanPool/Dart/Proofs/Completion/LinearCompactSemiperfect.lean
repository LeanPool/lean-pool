/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Completion.LinearCompact
public import LeanPool.Dart.Proofs.RingProperties.P25.Def

/-!
# Linearly compact rings are semiperfect

This file proves, for an arbitrary (noncommutative) ring `R`,

  `IsLinearlyCompact R R → P25 R`  (`p25_of_isLinearlyCompact`)

i.e. a ring that is linearly compact as a module over itself is **semiperfect**: `R ⧸ J(R)` is
Artinian and idempotents lift modulo `J(R)`.  This is DART's `LOG_000521`; see
`DartLean/Slop/RingTheorems/T521.lean`.

Both halves are elementary consequences of `IsLinearlyCompact.of_directed`
(`DartLean/Slop/Completion/LinearCompact.lean`) — no Jacobson density theorem, no Morita duality,
    and no
commutativity anywhere.

## The semilocal half

Zelinsky's route (*Linearly compact modules and rings*, Amer. J. Math. **75** (1953), Prop. 11 +
Prop. 12) runs through the density theorem.  The route taken here is the *supplement* route, which
is much cheaper:

* linear compactness + Zorn gives, for every submodule `N`, a **minimal supplement**: an `L`
  minimal with `N ⊔ L = ⊤` (`IsLinearlyCompact.exists_minimal_supplement`).  The chain step is
  exactly `of_directed`: for `m : M`, the cosets `(m + N) ⊓ Lα` form a downward directed family
  of nonempty linear varieties, so they meet, which is `N ⊔ ⨅ Lα = ⊤`.
* `N ⊓ L` is then *superfluous* (small) in `M` (`IsLinearlyCompact.inf_minimal_supplement_small`),
  by the modular law.
* For `M = R` a small left ideal lies in every maximal left ideal, hence in `J(R)`; so every left
  ideal of `R ⧸ J(R)` is a direct summand, i.e. `R ⧸ J(R)` is semisimple, hence Artinian.

(Equivalently: a linearly compact module is *supplemented*, and a supplemented module has
semisimple radical quotient.)

## The lift/rad half

Zelinsky proves this only for commutative rings (his Prop. 13), and his argument really does break
noncommutatively — but only because it is run with *two-sided* ideals.  Run with the **principal
left ideal** `R * (f * f - f)` instead, everything goes through, because the generator
`f * f - f` is a polynomial in `f` and therefore commutes with `f`.  Concretely, put

  `f ≼ g  :↔  g - f ∈ R * (f * f - f)`,

a transitive relation (`Prec.trans`) for which `R * (g * g - g) ⊆ R * (f * f - f)` whenever
`f ≼ g` (`idemIdeal_le_of_prec`).  A `≼`-chain is a downward directed family of cosets, so
`of_directed` bounds it, and Zorn (`exists_maximal_of_chains_bounded`, which needs only a
transitive relation, not a partial order) supplies a `≼`-maximal `e` above `x`.  Newton's
idempotent iteration `g = e + (1 - 2e) * u`, `u = e * e - e`, satisfies
`g * g - g = (4u² - 3u) * u`, so `e ≼ g`; maximality returns `g ≼ e`, which after multiplying by
`2e - 1` reads `u = w * u` with `w ∈ J(R)`, and `1 - w` is a unit, so `u = 0`.
-/

@[expose] public section

universe u v

namespace DartLean



open Submodule

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-! ### Minimal supplements -/

/-- The intersection of a **downward directed** family of supplements of `N` is again a
supplement.  This is the chain step for `exists_minimal_supplement`, and the only place where
linear compactness enters the semilocal half. -/
theorem IsLinearlyCompact.sup_sInf_eq_top (h : IsLinearlyCompact R M) (N : Submodule R M)
    {S : Set (Submodule R M)} (hne : S.Nonempty) (hchain : IsChain (· ≤ ·) S)
    (hsup : ∀ L ∈ S, N ⊔ L = ⊤) : N ⊔ sInf S = ⊤ := by
  classical
  rw [eq_top_iff]
  intro m _
  -- For each `L ∈ S` pick `c L ∈ L` with `c L - m ∈ N`.
  have hex : ∀ L : S, ∃ b : M, b ∈ (L : Submodule R M) ∧ b - m ∈ N := by
    rintro ⟨L, hL⟩
    have hm : m ∈ N ⊔ L := by rw [hsup L hL]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
    exact ⟨b, hb, by rw [← hab]; simpa using N.neg_mem ha⟩
  choose c hcL hcN using hex
  have hrefl : ∀ P : S, c P - c P ∈ N ⊓ (P : Submodule R M) := by
    intro P; simp
  have key : ∀ P Q : S, (P : Submodule R M) ≤ (Q : Submodule R M) →
      (c P - c Q ∈ N ⊓ (Q : Submodule R M) ∧
        N ⊓ (P : Submodule R M) ≤ N ⊓ (Q : Submodule R M)) := by
    intro P Q hPQ
    refine ⟨⟨?_, ?_⟩, inf_le_inf_left _ hPQ⟩
    · have hsplit : c P - c Q = (c P - m) - (c Q - m) := by abel
      rw [hsplit]; exact sub_mem (hcN P) (hcN Q)
    · exact sub_mem (hPQ (hcL P)) (hcL Q)
  -- The cosets `c L + (N ⊓ L)` are downward directed, so they have a common point.
  obtain ⟨z, hz⟩ := h.of_directed (ι := S) (fun L => N ⊓ (L : Submodule R M)) c (by
    rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
    rcases eq_or_ne L₁ L₂ with rfl | hne'
    · exact ⟨⟨L₁, hL₁⟩, ⟨hrefl _, le_rfl⟩, ⟨hrefl _, le_rfl⟩⟩
    rcases hchain hL₁ hL₂ hne' with hle | hle
    · exact ⟨⟨L₁, hL₁⟩, ⟨hrefl _, le_rfl⟩, key ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ hle⟩
    · exact ⟨⟨L₂, hL₂⟩, key ⟨L₂, hL₂⟩ ⟨L₁, hL₁⟩ hle, ⟨hrefl _, le_rfl⟩⟩)
  have hzS : z ∈ sInf S := by
    rw [Submodule.mem_sInf]
    rintro L hL
    have := (hz ⟨L, hL⟩).2
    simpa using add_mem this (hcL ⟨L, hL⟩)
  obtain ⟨L₀, hL₀⟩ := hne
  have hzN : m - z ∈ N := by
    have h1 : z - c ⟨L₀, hL₀⟩ ∈ N := (hz ⟨L₀, hL₀⟩).1
    have h2 : c ⟨L₀, hL₀⟩ - m ∈ N := hcN ⟨L₀, hL₀⟩
    have h3 : -((z - c ⟨L₀, hL₀⟩) + (c ⟨L₀, hL₀⟩ - m)) ∈ N := N.neg_mem (add_mem h1 h2)
    simpa using h3
  have hm : m = (m - z) + z := by abel
  rw [hm]
  exact Submodule.mem_sup.mpr ⟨m - z, hzN, z, hzS, rfl⟩

/-- **Every submodule of a linearly compact module has a minimal supplement.**

`L` is minimal with `N ⊔ L = ⊤`.  (Zorn over the supplements ordered by reverse inclusion; the
chain step is `IsLinearlyCompact.sup_sInf_eq_top`.) -/
theorem IsLinearlyCompact.exists_minimal_supplement (h : IsLinearlyCompact R M)
    (N : Submodule R M) :
    ∃ L : Submodule R M, N ⊔ L = ⊤ ∧ ∀ X : Submodule R M, X ≤ L → N ⊔ X = ⊤ → X = L := by
  classical
  obtain ⟨L, hL⟩ := exists_maximal_of_chains_bounded
    (r := fun P Q : {L : Submodule R M // N ⊔ L = ⊤} => (Q : Submodule R M) ≤ (P : Submodule R M))
    (fun s hs => by
      rcases s.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
      · exact ⟨⟨⊤, by simp⟩, by simp⟩
      · refine ⟨⟨sInf (Subtype.val '' s), ?_⟩, fun P hP => sInf_le ⟨P, hP, rfl⟩⟩
        refine h.sup_sInf_eq_top N ⟨(P₀ : Submodule R M), P₀, hP₀, rfl⟩ ?_ ?_
        · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
          rcases hs hP hQ (fun hPQ => hne (by rw [hPQ])) with hle | hle
          · exact Or.inr hle
          · exact Or.inl hle
        · rintro _ ⟨P, hP, rfl⟩
          exact P.property)
    (fun {a b c} hab hbc => hbc.trans hab)
  exact ⟨L, L.property, fun X hXL hX => le_antisymm hXL (hL ⟨X, hX⟩ hXL)⟩

/-- The intersection of `N` with a minimal supplement of `N` is **superfluous** (small) in `M`:
it can be dropped from any generating pair. -/
theorem IsLinearlyCompact.inf_minimal_supplement_small {N L : Submodule R M}
    (hL : N ⊔ L = ⊤) (hmin : ∀ X : Submodule R M, X ≤ L → N ⊔ X = ⊤ → X = L)
    {X : Submodule R M} (hX : (N ⊓ L) ⊔ X = ⊤) : X = ⊤ := by
  -- Modular law: `L = (N ⊓ L) ⊔ (X ⊓ L)`.
  have hmod : ((N ⊓ L) ⊔ X) ⊓ L = (N ⊓ L) ⊔ X ⊓ L :=
    sup_inf_assoc_of_le (α := Submodule R M) X inf_le_right
  rw [hX, top_inf_eq] at hmod
  -- Hence `X ⊓ L` is also a supplement of `N`, so `X ⊓ L = L` by minimality.
  have hLle : L ≤ N ⊔ X ⊓ L :=
    hmod.le.trans (sup_le (inf_le_left.trans le_sup_left) le_sup_right)
  have hsup : N ⊔ X ⊓ L = ⊤ := by
    rw [eq_top_iff, ← hL]
    exact sup_le le_sup_left hLle
  have hXL : X ⊓ L = L := hmin _ inf_le_right hsup
  have hLX : L ≤ X := by rw [← hXL]; exact inf_le_left
  refine top_le_iff.mp ?_
  rw [← hX]
  exact sup_le (inf_le_right.trans hLX) le_rfl

/-! ### The semilocal half -/

/-- A **small left ideal** lies in the Jacobson radical. -/
theorem le_jacobson_of_small {K : Ideal R} (hK : ∀ X : Ideal R, K ⊔ X = ⊤ → X = ⊤) :
    K ≤ Ring.jacobson R := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine le_sInf fun m hm => ?_
  by_contra hKm
  have hco : IsCoatom m := Ideal.isMaximal_def.mp hm
  have hlt : m < K ⊔ m := lt_of_le_of_ne le_sup_right fun hEq => hKm (hEq ▸ le_sup_left)
  exact hco.1 (hK m (hco.2 _ hlt))

/-- The identity map, viewed as a semilinear map from `R ⧸ I` as an `R`-module to `R ⧸ I` as an
`R ⧸ I`-module.  It is bijective, so the two module structures have the same submodule lattice. -/
def quotSemilinear (I : Ideal R) [I.IsTwoSided] :
    (R ⧸ I) →ₛₗ[Ideal.Quotient.mk I] (R ⧸ I) where
  toFun := id
  map_add' _ _ := rfl
  map_smul' r x := by
    induction x using Quotient.inductionOn with
    | _ y => rfl

/-- **`R ⧸ J(R)` is a semisimple module over `R`** for a linearly compact ring `R`: every left
ideal of `R ⧸ J(R)` is a direct summand, because a minimal supplement `L` of its preimage `I`
meets `I` inside `J(R)`. -/
theorem isSemisimpleModule_quotient_jacobson (h : IsLinearlyCompact R R) :
    IsSemisimpleModule R (R ⧸ Ring.jacobson R) := by
  rw [isSemisimpleModule_iff]
  constructor
  intro p
  obtain ⟨L, hLtop, hLmin⟩ := h.exists_minimal_supplement (p.comap (Ring.jacobson R).mkQ)
  have hsmall : (p.comap (Ring.jacobson R).mkQ) ⊓ L ≤ Ring.jacobson R :=
    le_jacobson_of_small fun X hX =>
      IsLinearlyCompact.inf_minimal_supplement_small hLtop hLmin hX
  refine ⟨L.map (Ring.jacobson R).mkQ, ?_, ?_⟩
  · -- disjointness: `I ⊓ L ≤ J` kills the intersection
    rw [disjoint_iff, eq_bot_iff]
    rintro y ⟨hyp, hyq⟩
    obtain ⟨b, hbL, rfl⟩ := hyq
    have hbJ : b ∈ Ring.jacobson R := hsmall ⟨Submodule.mem_comap.mpr hyp, hbL⟩
    have hb0 : (Ideal.Quotient.mk (Ring.jacobson R)) b = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hbJ
    simpa using hb0
  · -- codisjointness: `I ⊔ L = ⊤` maps onto `p ⊔ L.map`
    rw [codisjoint_iff, eq_top_iff]
    have hpI : (p.comap (Ring.jacobson R).mkQ).map (Ring.jacobson R).mkQ = p :=
      Submodule.map_comap_eq_self (by simp)
    have htop : (⊤ : Submodule R (R ⧸ Ring.jacobson R)) =
        p ⊔ L.map (Ring.jacobson R).mkQ := by
      rw [← hpI, ← Submodule.map_sup, hLtop, Submodule.map_top, Submodule.range_mkQ]
    exact htop.le

/-- **`R ⧸ J(R)` is a semisimple ring** for a linearly compact ring `R`. -/
theorem isSemisimpleRing_quotient_jacobson (h : IsLinearlyCompact R R) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  have hss := isSemisimpleModule_quotient_jacobson h
  have : RingHomSurjective (Ideal.Quotient.mk (Ring.jacobson R)) :=
    ⟨Ideal.Quotient.mk_surjective⟩
  exact ((quotSemilinear (Ring.jacobson R)).isSemisimpleModule_iff_of_bijective
    Function.bijective_id).mp hss

/-- `P24`: a linearly compact ring is **semilocal**. -/
theorem p24_of_isLinearlyCompact (h : IsLinearlyCompact R R) :
    IsArtinianRing (R ⧸ Ring.jacobson R) :=
  haveI := isSemisimpleRing_quotient_jacobson h
  inferInstance

/-! ### The lift/rad half -/

/-- The **principal left ideal** `R * (f * f - f)`.  Its generator commutes with `f`, which is
what makes the noncommutative Zorn argument below work. -/
def idemIdeal (f : R) : Ideal R := Ideal.span {f * f - f}

theorem mem_idemIdeal_iff {f y : R} : y ∈ idemIdeal f ↔ ∃ r : R, y = r * (f * f - f) := by
  simp only [idemIdeal, Submodule.mem_span_singleton, smul_eq_mul]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

theorem self_mem_idemIdeal (f : R) : f * f - f ∈ idemIdeal f :=
  mem_idemIdeal_iff.mpr ⟨1, by rw [one_mul]⟩

theorem idemIdeal_le_iff {f : R} {I : Ideal R} : idemIdeal f ≤ I ↔ f * f - f ∈ I :=
  Ideal.span_singleton_le_iff_mem _

/-- `Prec f g` (`f ≼ g`): `g` is a *refinement* of `f`, i.e. `g - f ∈ R * (f * f - f)`. -/
def Prec (f g : R) : Prop := g - f ∈ idemIdeal f

theorem Prec.refl (f : R) : Prec f f := by
  simp [Prec, sub_self]

/-- Refining shrinks the ideal.  This is where `(f * f - f) * f = f * (f * f - f)` is used, and
it is the step that fails for Zelinsky's two-sided ideals. -/
theorem idemIdeal_le_of_prec {f g : R} (h : Prec f g) : idemIdeal g ≤ idemIdeal f := by
  obtain ⟨r, hr⟩ := mem_idemIdeal_iff.mp h
  have hg : g = f + r * (f * f - f) := by rw [← hr]; abel
  refine idemIdeal_le_iff.mpr ?_
  rw [mem_idemIdeal_iff]
  refine ⟨1 + f * r + r * f + r * (f * f - f) * r - r, ?_⟩
  rw [hg]
  noncomm_ring

theorem Prec.trans {f g k : R} (hfg : Prec f g) (hgk : Prec g k) : Prec f k := by
  have hsplit : k - f = (k - g) + (g - f) := by abel
  rw [Prec, hsplit]
  exact add_mem (idemIdeal_le_of_prec hfg hgk) hfg

/-- **Idempotents lift modulo `J(R)` in a linearly compact ring.** -/
theorem liftRad_of_isLinearlyCompact (h : IsLinearlyCompact R R) : P25.LiftRad R := by
  classical
  rw [P25.liftRad_iff]
  intro x hx
  have hxJ : idemIdeal x ≤ Ring.jacobson R := idemIdeal_le_iff.mpr hx
  -- Zorn over the refinements of `x`; the chain step is `of_directed`.
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded
    (r := fun a b : {f : R // Prec x f} => Prec a.val b.val)
    (fun s hs => by
      rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
      · exact ⟨⟨x, Prec.refl x⟩, by simp⟩
      · obtain ⟨z, hz⟩ := h.of_directed (ι := s) (fun a => idemIdeal a.val.val) (fun a =>
          a.val.val) (by
          rintro ⟨⟨a, ha⟩, has⟩ ⟨⟨b, hb⟩, hbs⟩
          have hrefl : ∀ y : R, y - y ∈ idemIdeal y := by
            intro y; simp
          rcases eq_or_ne (⟨a, ha⟩ : {f : R // Prec x f}) ⟨b, hb⟩ with heq | hne
          · refine ⟨⟨⟨a, ha⟩, has⟩, ⟨hrefl a, le_rfl⟩, ?_⟩
            cases heq
            exact ⟨hrefl a, le_rfl⟩
          · rcases hs has hbs hne with hab | hba
            · exact ⟨⟨⟨b, hb⟩, hbs⟩, ⟨hab, idemIdeal_le_of_prec hab⟩, ⟨hrefl b, le_rfl⟩⟩
            · exact ⟨⟨⟨a, ha⟩, has⟩, ⟨hrefl a, le_rfl⟩, ⟨hba, idemIdeal_le_of_prec hba⟩⟩)
        exact ⟨⟨z, a₀.property.trans (hz ⟨a₀, ha₀⟩)⟩, fun a ha => hz ⟨a, ha⟩⟩)
    (fun {a b c} hab hbc => hab.trans hbc)
  -- `m` is a maximal refinement of `x`; we show it is idempotent.
  set e : R := m.val with he
  set u : R := e * e - e with hu
  have hem : Prec x e := m.property
  have huJ : u ∈ Ring.jacobson R := hxJ (idemIdeal_le_of_prec hem (self_mem_idemIdeal e))
  -- Newton's idempotent iteration.
  set g : R := e + (1 - 2 * e) * u with hg
  have hgu : g * g - g = (4 * u * u - 3 * u) * u := by rw [hg, hu]; noncomm_ring
  have hprec : Prec e g := by
    rw [Prec, hg, mem_idemIdeal_iff]
    exact ⟨1 - 2 * e, by rw [hu]; noncomm_ring⟩
  have hback : Prec g e := hm ⟨g, hem.trans hprec⟩ hprec
  obtain ⟨t, ht⟩ := mem_idemIdeal_iff.mp hback
  rw [hgu] at ht
  -- Multiply `ht` on the right by `2e - 1`; `u` commutes with everything in sight.
  have ht' : ((2 * e - 1) * u) * (2 * e - 1) =
      (t * ((4 * u * u - 3 * u) * u)) * (2 * e - 1) := by rw [← ht, hg, hu]; noncomm_ring
  have hLhs : ((2 * e - 1) * u) * (2 * e - 1) = (4 * u + 1) * u := by rw [hu]; noncomm_ring
  have hRhs : (t * ((4 * u * u - 3 * u) * u)) * (2 * e - 1) =
      (t * (4 * u - 3) * u * (2 * e - 1)) * u := by rw [hu]; noncomm_ring
  set w : R := t * (4 * u - 3) * u * (2 * e - 1) - 4 * u with hw
  have hwu : (1 - w) * u = 0 := by
    have hkey : (4 * u + 1) * u = (t * (4 * u - 3) * u * (2 * e - 1)) * u := by
      rw [← hLhs, ← hRhs, ht']
    have hexp : (1 - (t * (4 * u - 3) * u * (2 * e - 1) - 4 * u)) * u =
        (4 * u + 1) * u - (t * (4 * u - 3) * u * (2 * e - 1)) * u := by noncomm_ring
    rw [hw, hexp, hkey, sub_self]
  have hwJ : w ∈ Ring.jacobson R :=
    sub_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ huJ))
      (Ideal.mul_mem_left _ _ huJ)
  have hunit : IsUnit (1 - w) := by
    have hunit' := DartLean.mem_jacobson_iff_isUnit.mp hwJ (-1) 1
    simpa [sub_eq_add_neg] using hunit'
  have hu0 : u = 0 := hunit.mul_left_cancel (by rw [hwu, mul_zero])
  refine ⟨e, sub_eq_zero.mp (by rw [← hu]; exact hu0), hxJ hem⟩

/-- **A linearly compact ring is semiperfect** (DART `PROP_000025`). -/
theorem p25_of_isLinearlyCompact (h : IsLinearlyCompact R R) : P25 R :=
  ⟨p24_of_isLinearlyCompact h, liftRad_of_isLinearlyCompact h⟩

end DartLean
