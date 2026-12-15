/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.CentralCover
public import LeanPool.Dart.Proofs.Matrix.CompressibleSqZero
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-! # Goodearl 13.15 for a *continuous* regular ring, without the maximal quotient ring

Goodearl, *Von Neumann Regular Rings*, **13.15** produces, for a regular **right self-injective**
ring with no nonzero abelian central idempotent, a decomposition `R_R = I ⊕ J ⊕ K` with `I ≅ J`
and `K ≲ I`; **13.16** turns that into generation by idempotents.  Goodearl transports 13.15 to a
merely *continuous* regular ring through the maximal right quotient ring `Q` (13.13/13.17), which
is the step this file removes.

## What replaces injectivity

Self-injectivity is used in 13.15 exactly twice, and both times to **extend a monomorphism to
injective hulls**.  In a regular, left CS, left nonsingular ring the essential *closure* of a left
ideal is a direct summand `R d`, and it does the same job:

* `le_span_of_isEssentialIn` — if `N ≤ₑ D` and `N ≤ R u` (`u` idempotent), then `D ≤ R u`.  This
  is pure left nonsingularity: `x ↦ x (1 - u)` is a left-linear map on `D` killing the essential
  submodule `N`, hence killing `D`.  It replaces "the injective hull of a submodule of `M` embeds
  in `M`" and makes closures *relative*.
* `exists_partial_isometry` — the extension lemma itself.  If `R g` is the closure of the "sum
  graph" of a matching between `R e` and `R f`, then right multiplication by `e` (resp. `f`) is
  injective on `R g` and `R g e = R e` (resp. `R g f = R f`), and that already forces
  `R e ≅ R f`, elementwise: `a b = e`, `b a = f` with `a ∈ e R f`, `b ∈ f R e`.

## The two exhaustions

Both Zorn arguments run over **graphs**: a `Submodule R (R × R)` on which both projections are
injective is exactly an isomorphism between the two projected left ideals, and this survives
directed unions with no coherence bookkeeping (`Good`, `exists_maximal_good`).

* `exists_maximal_good (R w) (R w)` gives `w = e₁ + e₂ + e₃` with `R e₁ ≅ R e₂` (13.15's `I ≅ J`)
  and no nonzero matching inside `R e₃` (`no_good_inside`).
* `exists_maximal_good (R e₃) (R e₁)` then gives `e₃ ≲ e₁` (13.15's `K ≲ I`): maximality is
  unobstructed precisely because a clash between the two images would produce a matching inside
  `R e₃`.

`hno` ("no nonzero abelian central idempotent under `w`") enters in exactly one place,
`exists_sqZero_mem`: every nonzero left ideal of `R w` contains a nonzero square-zero element.
-/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-! ### Idempotents and the left ideals they generate -/

/-- `R e ≤ R f` as soon as `e f = e`. -/
theorem span_singleton_le_of_mul_eq {e f : R} (hf : IsIdempotentElem f) (h : e * f = e) :
    (Ideal.span {e} : Ideal R) ≤ Ideal.span {f} := by
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  exact (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mpr (by rw [mul_assoc, h])

/-- Orthogonality on one side already makes the two left ideals disjoint. -/
theorem disjoint_span_of_mul_eq_zero {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (h : f * e = 0) :
    Disjoint (Ideal.span {e} : Ideal R) (Ideal.span {f}) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨hxe, hxf⟩
  simp only [SetLike.mem_coe] at hxe hxf
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self he] at hxe
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self hf] at hxf
  rw [Submodule.mem_bot, ← hxe, ← hxf, mul_assoc, h, mul_zero]

/-! ### Essential closures -/

/-- **The CS condition, packaged as a closure operator**: every left ideal is essential in a
direct summand `R d`. -/
theorem exists_idem_isEssentialIn (hcs : IsCSRing R) (N : Ideal R) :
    ∃ d : R, IsIdempotentElem d ∧ IsEssentialIn N (Ideal.span {d}) := by
  obtain ⟨D, ⟨D', hcompl⟩, hess⟩ := hcs N
  obtain ⟨d, hd, hD⟩ := exists_isIdempotentElem_span_eq_of_isCompl hcompl
  exact ⟨d, hd, hD ▸ hess⟩

/-- **Closures are relative**: an essential extension of a left ideal inside `R u` stays inside
`R u`.

This is the substitute for "the injective hull of a submodule of `M` may be taken inside `M`", and
it is pure left nonsingularity: `x ↦ x (1 - u)` is left-linear on `D` and vanishes on `N`, which
is essential in `D`, so it vanishes on `D`. -/
theorem le_span_of_isEssentialIn (hns : IsLeftNonsingular R) {N D : Ideal R}
    (h : IsEssentialIn N D) {u : R} (hu : IsIdempotentElem u)
    (hN : N ≤ Ideal.span {u}) : D ≤ Ideal.span {u} := by
  intro x hx
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self hu]
  have hE : IsEssential (Submodule.comap (LinearMap.toSpanSingleton R R x) N) :=
    isEssential_comap_of_isEssentialIn (LinearMap.toSpanSingleton R R x) h
      (fun r => D.smul_mem r hx)
  have hann : IsEssential (leftAnnihilator {x * u - x}) := by
    refine IsEssential.mono (fun r hr => ?_) hE
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hr
    have : r * x * u = r * x := (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp (hN hr)
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
    rw [mul_sub, ← mul_assoc, this, sub_self]
  have := hns _ hann
  rw [sub_eq_zero] at this
  exact this

/-- The essential closure is **unique**: two summands in which `N` is essential, one inside the
other, coincide. -/
theorem span_eq_of_isEssentialIn (hns : IsLeftNonsingular R) {N : Ideal R} {d h : R}
    (hdess : IsEssentialIn N (Ideal.span {d})) (hh : IsIdempotentElem h)
    (h1 : N ≤ Ideal.span {h}) (h2 : (Ideal.span {h} : Ideal R) ≤ Ideal.span {d}) :
    (Ideal.span {h} : Ideal R) = Ideal.span {d} :=
  le_antisymm h2 (le_span_of_isEssentialIn hns hdess hh h1)

/-! ### Orthogonalising a disjoint pair of summands -/

/-- Two disjoint summands of a regular ring are generated by a pair of **orthogonal**
idempotents.

Write `R e ⊕ R f = R d` (a finitely generated left ideal of a regular ring is a summand) and split
`d = a + b` along the direct sum: then `a`, `b` are orthogonal idempotents generating `R e`,
`R f`. -/
theorem exists_orthogonal_of_disjoint (hreg : IsVonNeumannRegular R) {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hdisj : Disjoint (Ideal.span {e} : Ideal R) (Ideal.span {f})) :
    ∃ a b : R, IsIdempotentElem a ∧ IsIdempotentElem b ∧ a * b = 0 ∧ b * a = 0 ∧
      (Ideal.span {a} : Ideal R) = Ideal.span {e} ∧
      (Ideal.span {b} : Ideal R) = Ideal.span {f} := by
  classical
  have hfg : ((Ideal.span {e} : Ideal R) ⊔ Ideal.span {f}).FG :=
    Submodule.FG.sup (Submodule.fg_span_singleton e) (Submodule.fg_span_singleton f)
  obtain ⟨d, hd, hD⟩ := exists_isIdempotentElem_span_eq_of_fg hreg _ hfg
  have hdmem : d ∈ (Ideal.span {e} : Ideal R) ⊔ Ideal.span {f} := by
    rw [hD]; exact Ideal.mem_span_singleton_self _
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hdmem
  have hkey : ∀ z : R, z ∈ (Ideal.span {e} : Ideal R) ⊔ Ideal.span {f} →
      z ∈ (Ideal.span {e} : Ideal R) → z * a = z ∧ z * b = 0 := by
    intro z hzD hze
    have hzd : z * d = z := by
      rw [hD] at hzD
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self hd).mp hzD
    have hsplit : z * a + z * b = z := by rw [← mul_add, hab, hzd]
    have hza : z * a ∈ (Ideal.span {e} : Ideal R) := by
      simpa [smul_eq_mul] using (Ideal.span {e} : Ideal R).smul_mem z ha
    have hzb : z * b ∈ (Ideal.span {f} : Ideal R) := by
      simpa [smul_eq_mul] using (Ideal.span {f} : Ideal R).smul_mem z hb
    have hzb' : z * b ∈ (Ideal.span {e} : Ideal R) := by
      rw [eq_sub_of_add_eq' hsplit]
      exact Submodule.sub_mem _ hze hza
    have hzb0 : z * b = 0 := by
      simpa using hdisj.le_bot ⟨hzb', hzb⟩
    rw [hzb0, add_zero] at hsplit
    exact ⟨hsplit, hzb0⟩
  have hkey' : ∀ z : R, z ∈ (Ideal.span {e} : Ideal R) ⊔ Ideal.span {f} →
      z ∈ (Ideal.span {f} : Ideal R) → z * b = z ∧ z * a = 0 := by
    intro z hzD hzf
    have hzd : z * d = z := by
      rw [hD] at hzD
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self hd).mp hzD
    have hsplit : z * a + z * b = z := by rw [← mul_add, hab, hzd]
    have hza : z * a ∈ (Ideal.span {e} : Ideal R) := by
      simpa [smul_eq_mul] using (Ideal.span {e} : Ideal R).smul_mem z ha
    have hzb : z * b ∈ (Ideal.span {f} : Ideal R) := by
      simpa [smul_eq_mul] using (Ideal.span {f} : Ideal R).smul_mem z hb
    have hza' : z * a ∈ (Ideal.span {f} : Ideal R) := by
      rw [eq_sub_of_add_eq hsplit]
      exact Submodule.sub_mem _ hzf hzb
    have hza0 : z * a = 0 := by
      simpa using hdisj.le_bot ⟨hza, hza'⟩
    rw [hza0, zero_add] at hsplit
    exact ⟨hsplit, hza0⟩
  have haD : a ∈ (Ideal.span {e} : Ideal R) ⊔ Ideal.span {f} := Submodule.mem_sup_left ha
  have hbD : b ∈ (Ideal.span {e} : Ideal R) ⊔ Ideal.span {f} := Submodule.mem_sup_right hb
  obtain ⟨haa, hab0⟩ := hkey a haD ha
  obtain ⟨hbb, hba0⟩ := hkey' b hbD hb
  refine ⟨a, b, haa, hbb, hab0, hba0, ?_, ?_⟩
  · refine le_antisymm (span_singleton_le_of_mul_eq he
      ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mp ha))
      (fun z hz => ?_)
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self haa).mpr (hkey z (Submodule.mem_sup_left hz)
      hz).1
  · refine le_antisymm (span_singleton_le_of_mul_eq hf
      ((TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp hb))
      (fun z hz => ?_)
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hbb).mpr (hkey' z (Submodule.mem_sup_right
      hz) hz).1

/-! ### The extension lemma: closures of matched left ideals are isomorphic -/

/-- **The substitute for injectivity.**

Let `e`, `f`, `g` be idempotents such that right multiplication by `e` and by `f` are both
*injective* on `R g`, and both *hit* `R e` resp. `R f` (`e ∈ R g e`, `f ∈ R g f`).  Then
`R e ≅ R f` as left `R`-modules, elementwise: there are `a ∈ e R f` and `b ∈ f R e` with
`a b = e` and `b a = f`.

In the application `R g` is the essential closure of the "sum graph" `{x + σ x}` of a matching
`σ` between two disjoint left ideals `A ≤ R e` and `A' ≤ R f`; the two projections of `R g` are
then the two closures, and this lemma is what Goodearl gets from extending `σ` to injective
hulls. -/
theorem exists_partial_isometry {e f g : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hg : IsIdempotentElem g)
    (hinj1 : ∀ x : R, x * g = x → x * e = 0 → x = 0)
    (hinj2 : ∀ x : R, x * g = x → x * f = 0 → x = 0)
    (hsurj1 : e ∈ (Ideal.span {g * e} : Ideal R))
    (hsurj2 : f ∈ (Ideal.span {g * f} : Ideal R)) :
    ∃ a b : R, e * a = a ∧ a * f = a ∧ f * b = b ∧ b * e = b ∧ a * b = e ∧ b * a = f := by
  obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_singleton'.mp hsurj1
  obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton'.mp hsurj2
  -- the two "inverse" elements
  set c : R := e * c₀ * g with hcdef
  set c' : R := f * c₁ * g with hc'def
  have hcg : c * g = c := by rw [hcdef, mul_assoc, hg.eq]
  have hc'g : c' * g = c' := by rw [hc'def, mul_assoc, hg.eq]
  have hec : e * c = c := by rw [hcdef, ← mul_assoc, ← mul_assoc, he.eq]
  have hfc' : f * c' = c' := by rw [hc'def, ← mul_assoc, ← mul_assoc, hf.eq]
  have hce : c * e = e := by
    calc c * e = e * (c₀ * (g * e)) := by rw [hcdef]; noncomm_ring
      _ = e * e := by rw [hc₀]
      _ = e := he.eq
  have hc'f : c' * f = f := by
    calc c' * f = f * (c₁ * (g * f)) := by rw [hc'def]; noncomm_ring
      _ = f * f := by rw [hc₁]
      _ = f := hf.eq
  -- right multiplication by `e` followed by `· * c` is the identity on `R g`
  have hkey1 : ∀ x : R, x * g = x → x * e * c = x := by
    intro x hx
    have h1 : (x - x * e * c) * g = x - x * e * c := by
      rw [sub_mul, hx, mul_assoc (x * e) c g, hcg]
    have h2 : (x - x * e * c) * e = 0 := by
      rw [sub_mul, mul_assoc (x * e) c e, hce, mul_assoc x e e, he.eq, sub_self]
    have := hinj1 _ h1 h2
    rw [sub_eq_zero] at this
    exact this.symm
  have hkey2 : ∀ x : R, x * g = x → x * f * c' = x := by
    intro x hx
    have h1 : (x - x * f * c') * g = x - x * f * c' := by
      rw [sub_mul, hx, mul_assoc (x * f) c' g, hc'g]
    have h2 : (x - x * f * c') * f = 0 := by
      rw [sub_mul, mul_assoc (x * f) c' f, hc'f, mul_assoc x f f, hf.eq, sub_self]
    have := hinj2 _ h1 h2
    rw [sub_eq_zero] at this
    exact this.symm
  refine ⟨c * f, c' * e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, hec]
  · rw [mul_assoc, hf.eq]
  · rw [← mul_assoc, hfc']
  · rw [mul_assoc, he.eq]
  · calc c * f * (c' * e) = c * f * c' * e := by noncomm_ring
      _ = c * e := by rw [hkey2 c hcg]
      _ = e := hce
  · calc c' * e * (c * f) = c' * e * c * f := by noncomm_ring
      _ = c' * f := by rw [hkey1 c' hc'g]
      _ = f := hc'f

/-! ### Matchings and their exhaustion -/

/-- A **matching** with halves in `P` and `Q`, encoded as a graph: a submodule `G ≤ R × R` on
which both projections are injective is exactly an isomorphism between the two projected left
ideals `π₁ G ≤ P` and `π₂ G ≤ Q`, and `sep` says the two projections are disjoint.

Encoding a partial isomorphism by its graph is what makes Zorn painless: all five conditions are
*elementwise*, so they survive directed unions with no coherence bookkeeping. -/
structure Good (P Q : Ideal R) (G : Submodule R (R × R)) : Prop where
  inj1 : ∀ x ∈ G, x.1 = 0 → x = 0
  inj2 : ∀ x ∈ G, x.2 = 0 → x = 0
  sep : ∀ x ∈ G, ∀ y ∈ G, x.1 = y.2 → x.1 = 0
  mem1 : ∀ x ∈ G, x.1 ∈ P
  mem2 : ∀ x ∈ G, x.2 ∈ Q

theorem good_bot (P Q : Ideal R) : Good P Q (⊥ : Submodule R (R × R)) where
  inj1 x hx _ := by simpa using hx
  inj2 x hx _ := by simpa using hx
  sep x hx _ _ _ := by simp_all
  mem1 x hx := by have : x = 0 := by simpa using hx
                  rw [this]; exact P.zero_mem
  mem2 x hx := by have : x = 0 := by simpa using hx
                  rw [this]; exact Q.zero_mem

/-- **Zorn**: a maximal matching exists.  (Every condition in `Good` is elementwise, so the
supremum of a chain is again a matching.) -/
theorem exists_maximal_good (P Q : Ideal R) :
    ∃ G : Submodule R (R × R), Maximal (Good P Q) G := by
  obtain ⟨G, -, hmax⟩ : ∃ G, (⊥ : Submodule R (R × R)) ≤ G ∧
      Maximal (· ∈ {G : Submodule R (R × R) | Good P Q G}) G := by
    refine zorn_le_nonempty₀ _ (fun ch hchsub hchain y hy => ?_) ⊥ (good_bot P Q)
    refine ⟨sSup ch, ?_, fun z hz => le_sSup hz⟩
    have hdir := hchain.directedOn
    have hmem : ∀ x ∈ sSup ch, ∃ J ∈ ch, x ∈ J := fun x hx =>
      (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hdir).1 hx
    rw [Set.mem_ofPred_eq]
    refine ⟨fun x hx hx1 => ?_, fun x hx hx2 => ?_, fun x hx z hz hxz => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨J, hJ, hxJ⟩ := hmem x hx
      exact (hchsub hJ).inj1 x hxJ hx1
    · obtain ⟨J, hJ, hxJ⟩ := hmem x hx
      exact (hchsub hJ).inj2 x hxJ hx2
    · obtain ⟨J₁, hJ₁, hxJ⟩ := hmem x hx
      obtain ⟨J₂, hJ₂, hzJ⟩ := hmem z hz
      rcases hchain.total hJ₁ hJ₂ with hle | hle
      · exact (hchsub hJ₂).sep x (hle hxJ) z hzJ hxz
      · exact (hchsub hJ₁).sep x hxJ z (hle hzJ) hxz
    · obtain ⟨J, hJ, hxJ⟩ := hmem x hx
      exact (hchsub hJ).mem1 x hxJ
    · obtain ⟨J, hJ, hxJ⟩ := hmem x hx
      exact (hchsub hJ).mem2 x hxJ
  exact ⟨G, hmax⟩

/-! ### The two projections of a matching, and their closures -/

/-- The left ideal of first components of a matching. -/
def proj1 (G : Submodule R (R × R)) : Ideal R := G.map (LinearMap.fst R R R)

/-- The left ideal of second components of a matching. -/
def proj2 (G : Submodule R (R × R)) : Ideal R := G.map (LinearMap.snd R R R)

/-- The **sum graph** `{x₁ + x₂ | x ∈ G}`: the copy of `G` inside `R` itself, which is where the
closure argument happens. -/
def sumIdeal (G : Submodule R (R × R)) : Ideal R :=
  G.map (LinearMap.fst R R R + LinearMap.snd R R R)

theorem mem_proj1 {G : Submodule R (R × R)} {z : R} : z ∈ proj1 G ↔ ∃ x ∈ G, x.1 = z := by
  simp [proj1, Submodule.mem_map]

theorem mem_proj2 {G : Submodule R (R × R)} {z : R} : z ∈ proj2 G ↔ ∃ x ∈ G, x.2 = z := by
  simp [proj2, Submodule.mem_map]

theorem mem_sumIdeal {G : Submodule R (R × R)} {z : R} :
    z ∈ sumIdeal G ↔ ∃ x ∈ G, x.1 + x.2 = z := by
  simp [sumIdeal, Submodule.mem_map]

theorem disjoint_proj (P Q : Ideal R) {G : Submodule R (R × R)} (hG : Good P Q G) :
    Disjoint (proj1 G) (proj2 G) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro z ⟨hz1, hz2⟩
  simp only [SetLike.mem_coe] at hz1 hz2
  obtain ⟨x, hx, rfl⟩ := mem_proj1.mp hz1
  obtain ⟨y, hy, hy2⟩ := mem_proj2.mp hz2
  rw [Submodule.mem_bot]
  exact hG.sep x hx y hy hy2.symm

/-- **Closing up a matching.**  The two projections of a matching sit essentially inside a pair of
*orthogonal* idempotents lying under `u` and `v` respectively. -/
theorem exists_closure_pair (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R) {u v : R} (hu : IsIdempotentElem u) (hv : IsIdempotentElem v)
    {G : Submodule R (R × R)} (hG : Good (Ideal.span {u}) (Ideal.span {v}) G) :
    ∃ e₁ e₂ : R, IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧ e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧
      e₁ * u = e₁ ∧ e₂ * v = e₂ ∧
      IsEssentialIn (proj1 G) (Ideal.span {e₁}) ∧ IsEssentialIn (proj2 G) (Ideal.span {e₂}) := by
  obtain ⟨d₁, hd₁, hess₁⟩ := exists_idem_isEssentialIn hcs (proj1 G)
  obtain ⟨d₂, hd₂, hess₂⟩ := exists_idem_isEssentialIn hcs (proj2 G)
  have hdisj : Disjoint (Ideal.span {d₁} : Ideal R) (Ideal.span {d₂}) :=
    disjoint_of_isEssentialIn hess₁ hess₂ (disjoint_proj _ _ hG)
  obtain ⟨a, b, ha, hb, hab, hba, hspa, hspb⟩ := exists_orthogonal_of_disjoint hreg hd₁ hd₂ hdisj
  refine ⟨a, b, ha, hb, hab, hba, ?_, ?_, ?_, ?_⟩
  · refine (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp ?_
    refine le_span_of_isEssentialIn hns hess₁ hu ?_ ?_
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_proj1.mp hz
      exact hG.mem1 x hx
    · rw [← hspa]; exact Ideal.mem_span_singleton_self _
  · refine (TauCeti.mem_span_singleton_iff_mul_eq_self hv).mp ?_
    refine le_span_of_isEssentialIn hns hess₂ hv ?_ ?_
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_proj2.mp hz
      exact hG.mem2 x hx
    · rw [← hspb]; exact Ideal.mem_span_singleton_self _
  · rw [hspa]; exact hess₁
  · rw [hspb]; exact hess₂

/-- **A matching between essentially closed left ideals is an isomorphism of the closures.**

This is Goodearl 13.15's `I ≅ J` (and, at the second exhaustion, its `K ≲ I`), obtained from the
CS condition and left nonsingularity instead of from self-injectivity.  The closure `R g` of the
sum graph `{x₁ + x₂}` projects injectively onto — and onto all of — each of `R e₁`, `R e₂`, and
`exists_partial_isometry` converts that into the partial isometry. -/
theorem exists_partial_isometry_of_matching (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R) {P Q : Ideal R} {G : Submodule R (R × R)}
    (hG : Good P Q G) {e₁ e₂ : R} (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0)
    (hess1 : IsEssentialIn (proj1 G) (Ideal.span {e₁}))
    (hess2 : IsEssentialIn (proj2 G) (Ideal.span {e₂})) :
    ∃ a b : R, e₁ * a = a ∧ a * e₂ = a ∧ e₂ * b = b ∧ b * e₁ = b ∧ a * b = e₁ ∧ b * a = e₂ := by
  obtain ⟨g, hg, hessG⟩ := exists_idem_isEssentialIn hcs (sumIdeal G)
  -- the sum graph reproduces the two components on multiplying by `e₁`, `e₂`
  have hcomp1 : ∀ x ∈ G, (x.1 + x.2) * e₁ = x.1 := by
    intro x hx
    have h1 : x.1 * e₁ = x.1 :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mp (hess1.le (mem_proj1.mpr ⟨x, hx, rfl⟩))
    have h2 : x.2 * e₂ = x.2 :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self he₂).mp (hess2.le (mem_proj2.mpr ⟨x, hx, rfl⟩))
    rw [add_mul, h1, ← h2, mul_assoc, h21, mul_zero, add_zero]
  have hcomp2 : ∀ x ∈ G, (x.1 + x.2) * e₂ = x.2 := by
    intro x hx
    have h1 : x.1 * e₁ = x.1 :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mp (hess1.le (mem_proj1.mpr ⟨x, hx, rfl⟩))
    have h2 : x.2 * e₂ = x.2 :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self he₂).mp (hess2.le (mem_proj2.mpr ⟨x, hx, rfl⟩))
    rw [add_mul, h2, ← h1, mul_assoc, h12, mul_zero, zero_add]
  have hsumg : ∀ x ∈ G, (x.1 + x.2) * g = x.1 + x.2 := fun x hx =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp (hessG.le (mem_sumIdeal.mpr ⟨x, hx, rfl⟩))
  -- injectivity of right multiplication by `e₁` (resp. `e₂`) on the closure `R g`
  have hinj : ∀ (c : R), (∀ x ∈ G, (x.1 + x.2) * c = 0 → x = 0) →
      ∀ x : R, x * g = x → x * c = 0 → x = 0 := by
    intro c hc x hxg hxc
    by_contra hx0
    have hK : (Ideal.span {x} : Ideal R) ≤ Ideal.span {g} := span_singleton_le_of_mul_eq hg hxg
    have hKne : (Ideal.span {x} : Ideal R) ≠ ⊥ := by
      intro hcon
      exact hx0 (by simpa [hcon] using (Ideal.mem_span_singleton_self x : x ∈ Ideal.span {x}))
    obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ :=
      (Submodule.ne_bot_iff _).mp (hessG.2 (Ideal.span {x}) hK hKne)
    obtain ⟨y, hy, hyz⟩ := mem_sumIdeal.mp hz1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz2
    have hzc : z * c = 0 := by rw [← hr, mul_assoc, hxc, mul_zero]
    have hy0 : y = 0 := hc y hy (by rw [hyz]; exact hzc)
    exact hz0 (by rw [← hyz, hy0]; simp)
  have hinj1 : ∀ x : R, x * g = x → x * e₁ = 0 → x = 0 := by
    refine hinj e₁ (fun x hx hx1 => hG.inj1 x hx ?_)
    rw [← hcomp1 x hx]; exact hx1
  have hinj2 : ∀ x : R, x * g = x → x * e₂ = 0 → x = 0 := by
    refine hinj e₂ (fun x hx hx2 => hG.inj2 x hx ?_)
    rw [← hcomp2 x hx]; exact hx2
  -- surjectivity: `R g e₁ = R e₁` because it contains `π₁ G`, which is essential in `R e₁`
  have hsurj : ∀ (c : R), IsIdempotentElem c → (∀ x ∈ G, (x.1 + x.2) * c = x.1) →
      IsEssentialIn (proj1 G) (Ideal.span {c}) → c ∈ (Ideal.span {g * c} : Ideal R) := by
    intro c hc hcomp hess
    obtain ⟨h, hh, -, -, hspan⟩ := exists_isIdempotentElem_span_singleton_eq hreg (g * c)
    have hle : (Ideal.span {h} : Ideal R) ≤ Ideal.span {c} := by
      rw [← hspan]
      exact span_singleton_le_of_mul_eq hc (by rw [mul_assoc, hc.eq])
    have hsub : proj1 G ≤ Ideal.span {h} := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_proj1.mp ha
      rw [← hspan]
      refine Ideal.mem_span_singleton'.mpr ⟨x.1 + x.2, ?_⟩
      rw [← mul_assoc, hsumg x hx]
      exact hcomp x hx
    have hheq : (Ideal.span {h} : Ideal R) = Ideal.span {c} :=
      span_eq_of_isEssentialIn hns hess hh hsub hle
    rw [hspan, hheq]
    exact Ideal.mem_span_singleton_self _
  have hsurj1 : e₁ ∈ (Ideal.span {g * e₁} : Ideal R) := hsurj e₁ he₁ hcomp1 hess1
  have hsurj2 : e₂ ∈ (Ideal.span {g * e₂} : Ideal R) := by
    -- the same argument with the roles of the two projections exchanged
    obtain ⟨h, hh, -, -, hspan⟩ := exists_isIdempotentElem_span_singleton_eq hreg (g * e₂)
    have hle : (Ideal.span {h} : Ideal R) ≤ Ideal.span {e₂} := by
      rw [← hspan]
      exact span_singleton_le_of_mul_eq he₂ (by rw [mul_assoc, he₂.eq])
    have hsub : proj2 G ≤ Ideal.span {h} := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_proj2.mp ha
      rw [← hspan]
      refine Ideal.mem_span_singleton'.mpr ⟨x.1 + x.2, ?_⟩
      rw [← mul_assoc, hsumg x hx]
      exact hcomp2 x hx
    have hheq : (Ideal.span {h} : Ideal R) = Ideal.span {e₂} :=
      span_eq_of_isEssentialIn hns hess2 hh hsub hle
    rw [hspan, hheq]
    exact Ideal.mem_span_singleton_self _
  exact exists_partial_isometry he₁ he₂ hg hinj1 hinj2 hsurj1 hsurj2

/-! ### Where `hno` enters: square-zero elements are everywhere -/

/-- `(1 - e) y e` always squares to zero. -/
theorem sqZero_peirce {e : R} (he : IsIdempotentElem e) (y : R) :
    ((1 - e) * y * e) * ((1 - e) * y * e) = 0 := by
  have hz : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  calc ((1 - e) * y * e) * ((1 - e) * y * e)
      = (1 - e) * y * (e * (1 - e)) * y * e := by noncomm_ring
    _ = 0 := by rw [hz]; noncomm_ring

/-- **An idempotent with no square-zero elements below it is central.**

If `(1 - e) y e = 0` for every `y` then `y e = e y e`, and then `e y (1 - e)` is killed by
semiprimeness: `[e y (1-e)] r [e y (1-e)] = e y [(1-e) r e] y (1-e) = 0`. -/
theorem mem_center_of_forall_peirce_eq_zero
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    {e : R} (h : ∀ y : R, (1 - e) * y * e = 0) :
    e ∈ Set.center R := by
  have hlow : ∀ y : R, y * e = e * y * e := by
    intro y
    have := h y
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at this
    exact this
  have hup : ∀ y : R, e * y * (1 - e) = 0 := by
    intro y
    refine hsemi _ fun r => ?_
    calc e * y * (1 - e) * r * (e * y * (1 - e))
        = e * y * ((1 - e) * r * e) * y * (1 - e) := by noncomm_ring
      _ = 0 := by rw [h r]; noncomm_ring
  rw [Semigroup.mem_center_iff]
  intro y
  have h1 := hup y
  rw [mul_sub, mul_one, sub_eq_zero] at h1
  rw [hlow y, ← h1]

/-- **Every nonzero left ideal under `w` contains a nonzero square-zero element.**

This is the only place the hypothesis `hno` ("no nonzero abelian central idempotent under `w`")
is used, and it is Goodearl's opening move in 13.15: a nonzero left ideal contains a nonzero
idempotent `ε`; if `ε` is not central, `(1 - ε) y ε` is the square-zero element wanted; if it *is*
central then it is not abelian, so some idempotent `δ ≤ ε` is not central, and `(1 - δ) y δ`
serves instead — and it still lies in the left ideal, because `R δ ≤ R ε`. -/
theorem exists_sqZero_mem (hreg : IsVonNeumannRegular R)
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    {w : R} (hw : IsIdempotentElem w)
    (hno : ∀ v : R, IsIdempotentElem v → v ∈ Set.center R → v * w = v → IsAbelianAt v → v = 0)
    {M : Ideal R} (hM : M ≤ Ideal.span {w}) (hM0 : M ≠ ⊥) :
    ∃ p : R, p ∈ M ∧ p ≠ 0 ∧ p * p = 0 := by
  classical
  obtain ⟨x, hxM, hx0⟩ := (Submodule.ne_bot_iff M).mp hM0
  obtain ⟨ε, hε, hxε, hεmem, hspan⟩ := exists_isIdempotentElem_span_singleton_eq hreg x
  have hspanle : (Ideal.span {x} : Ideal R) ≤ M := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hxM
  have hεM : ε ∈ M := hspanle hεmem
  have hε0 : ε ≠ 0 := by
    intro hcon
    exact hx0 (by rw [← hxε, hcon, mul_zero])
  -- the element whose square-zero part we take: `ε` if it is not central, else some `δ ≤ ε`
  obtain ⟨δ, hδ, hδle, hδ0⟩ : ∃ δ : R, IsIdempotentElem δ ∧ (Ideal.span {δ} : Ideal R) ≤ M ∧
      ∃ y : R, (1 - δ) * y * δ ≠ 0 := by
    by_cases hcase : ∃ y : R, (1 - ε) * y * ε ≠ 0
    · exact ⟨ε, hε, by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hεM, hcase⟩
    · push Not at hcase
      have hεc : ε ∈ Set.center R := mem_center_of_forall_peirce_eq_zero hsemi hcase
      have hεw : ε * w = ε := (TauCeti.mem_span_singleton_iff_mul_eq_self hw).mp (hM hεM)
      have hnab : ¬ IsAbelianAt ε := fun hab => hε0 (hno ε hε hεc hεw hab)
      rw [IsAbelianAt] at hnab
      push Not at hnab
      obtain ⟨δ, hδ, hδε, hδc⟩ := hnab
      refine ⟨δ, hδ, ?_, ?_⟩
      · refine le_trans (span_singleton_le_of_mul_eq hε hδε) ?_
        rw [Ideal.span_le, Set.singleton_subset_iff]; exact hεM
      · by_contra hcon
        push Not at hcon
        exact hδc (mem_center_of_forall_peirce_eq_zero hsemi hcon)
  obtain ⟨y, hy⟩ := hδ0
  refine ⟨(1 - δ) * y * δ, hδle ?_, hy, sqZero_peirce hδ y⟩
  exact Ideal.mem_span_singleton'.mpr ⟨(1 - δ) * y, rfl⟩

/-! ### Matchings built by right multiplication -/

/-- The graph of right multiplication by `m` on the left ideal `R u`. -/
def mulGraph (u m : R) : Submodule R (R × R) where
  carrier := {z : R × R | z.1 * u = z.1 ∧ z.2 = z.1 * m}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun {x y} hx hy =>
    ⟨by simp only [Prod.fst_add, add_mul, hx.1, hy.1],
     by simp only [Prod.snd_add, Prod.fst_add, add_mul, hx.2, hy.2]⟩
  smul_mem' := fun r x hx =>
    ⟨by simp only [Prod.smul_fst, smul_eq_mul, mul_assoc, hx.1],
     by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_assoc, hx.2]⟩

theorem mem_mulGraph {u m : R} {z : R × R} :
    z ∈ mulGraph u m ↔ z.1 * u = z.1 ∧ z.2 = z.1 * m := Iff.rfl

theorem proj1_mulGraph {u m : R} (hu : IsIdempotentElem u) :
    proj1 (mulGraph u m) = Ideal.span {u} := by
  refine le_antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_proj1.mp hz
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mpr hx.1
  · exact mem_proj1.mpr ⟨(z, z * m), ⟨(TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp hz, rfl⟩,
      rfl⟩

theorem mulGraph_ne_bot {u m : R} (hu : IsIdempotentElem u) (hu0 : u ≠ 0) :
    mulGraph u m ≠ ⊥ := by
  intro hcon
  refine hu0 ?_
  have : (u, u * m) ∈ mulGraph u m := ⟨hu.eq, rfl⟩
  rw [hcon] at this
  simpa using congrArg Prod.fst (by simpa using this : (u, u * m) = (0, 0))

/-- The graph of right multiplication is a matching as soon as it is injective and lands in the
right place. -/
theorem good_mulGraph {u m : R} (hu : IsIdempotentElem u) {P Q : Ideal R}
    (hinj : ∀ z : R, z * u = z → z * m = 0 → z = 0)
    (hP : (Ideal.span {u} : Ideal R) ≤ P)
    (hQ : ∀ z : R, z * u = z → z * m ∈ Q)
    (hsep : ∀ z z' : R, z * u = z → z' * u = z' → z = z' * m → z = 0) :
    Good P Q (mulGraph u m) where
  inj1 x hx hx1 := Prod.ext hx1 (by simp [hx.2, hx1])
  inj2 x hx hx2 := by
    have h0 : x.1 = 0 := hinj x.1 hx.1 (by rw [← hx.2, hx2])
    exact Prod.ext h0 (by simp [hx2])
  sep x hx y hy hxy := hsep x.1 y.1 hx.1 hy.1 (by rw [hxy, hy.2])
  mem1 x hx := hP ((TauCeti.mem_span_singleton_iff_mul_eq_self hu).mpr hx.1)
  mem2 x hx := by rw [hx.2]; exact hQ x.1 hx.1

/-! ### The second exhaustion: matching `R e₃` into `R e₁` -/

/-- **The second exhaustion with the square-zero input abstracted.** Instead of "no abelian
central idempotent under a *central* `w`", it takes, for each nonzero `M ≤ R e₃`, a nonzero
square-zero `p ∈ M` with a quasi-inverse `p'` such that `p p'` lies in `R w`.  This is what lets
the decomposition run under a non-central idempotent `w`; `exists_good_into_of_ne_bot` is the
central case. -/
theorem exists_good_into_of_ne_bot' (hreg : IsVonNeumannRegular R)
    {w : R} {e₁ e₂ e₃ : R} (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (he₃ : IsIdempotentElem e₃) (he₁₃ : e₁ * e₃ = 0)
    (hsplit : ∀ z : R, z * w = z → z * e₁ + z * e₂ + z * e₃ = z)
    {a b : R} (hb1 : b * e₁ = b) (hba : b * a = e₂)
    (hnogood : ∀ H : Submodule R (R × R),
      Good (Ideal.span {e₃}) (Ideal.span {e₃}) H → H = ⊥)
    (hsq : ∀ M : Ideal R, M ≤ Ideal.span {e₃} → M ≠ ⊥ →
      ∃ p p' : R, p ∈ M ∧ p ≠ 0 ∧ p * p = 0 ∧ p * p' * p = p ∧ p * p' * w = p * p')
    {M : Ideal R} (hM : M ≤ Ideal.span {e₃}) (hM0 : M ≠ ⊥) :
    ∃ H : Submodule R (R × R),
      Good (Ideal.span {e₃}) (Ideal.span {e₁}) H ∧ H ≠ ⊥ ∧ proj1 H ≤ M := by
  classical
  obtain ⟨p, p', hpM, hp0, hp2, hppp, hγw0⟩ := hsq M hM hM0
  set γ : R := p * p' with hγdef
  set ε : R := p' * p with hεdef
  have hγ : IsIdempotentElem γ := by
    change γ * γ = γ
    rw [hγdef]
    calc p * p' * (p * p') = (p * p' * p) * p' := by noncomm_ring
      _ = p * p' := by rw [hppp]
  have hε : IsIdempotentElem ε := by
    change ε * ε = ε
    rw [hεdef]
    calc p' * p * (p' * p) = p' * (p * p' * p) := by noncomm_ring
      _ = p' * p := by rw [hppp]
  have hγp : γ * p = p := by rw [hγdef, hppp]
  have hpε : p * ε = p := by rw [hεdef, ← mul_assoc, hppp]
  have hεγ : ε * γ = 0 := by
    rw [hεdef, hγdef]
    calc p' * p * (p * p') = p' * (p * p) * p' := by noncomm_ring
      _ = 0 := by rw [hp2]; noncomm_ring
  have hγ0 : γ ≠ 0 := by
    intro hcon
    exact hp0 (by rw [← hγp, hcon, zero_mul])
  have hγw : γ * w = γ := hγw0
  -- the matching between `R γ` and `R p ≤ M`: it cannot live entirely inside `R e₃`
  have hnotle : ¬ ((Ideal.span {γ} : Ideal R) ≤ Ideal.span {e₃}) := by
    intro hle
    have hgood : Good (Ideal.span {e₃}) (Ideal.span {e₃}) (mulGraph γ p) := by
      refine good_mulGraph hγ (fun x hx hxp => ?_) hle (fun x hx => ?_) (fun x x' hx hx' hxx' => ?_)
      · calc x = x * γ := hx.symm
          _ = x * p * p' := by rw [hγdef, mul_assoc]
          _ = 0 := by rw [hxp, zero_mul]
      · refine hM ?_
        simpa [smul_eq_mul] using M.smul_mem x hpM
      · have hxε : x * ε = x := by rw [hxx', mul_assoc, hpε]
        calc x = x * γ := hx.symm
          _ = x * ε * γ := by rw [hxε]
          _ = x * (ε * γ) := by noncomm_ring
          _ = 0 := by rw [hεγ, mul_zero]
    exact mulGraph_ne_bot hγ hγ0 (hnogood _ hgood)
  obtain ⟨z, hzγ, hze₃⟩ : ∃ z : R, z * γ = z ∧ z * e₃ ≠ z := by
    by_contra hcon
    push Not at hcon
    exact hnotle fun x hx =>
      (TauCeti.mem_span_singleton_iff_mul_eq_self he₃).mpr (hcon x
        ((TauCeti.mem_span_singleton_iff_mul_eq_self hγ).mp hx))
  have hzw : z * w = z := by rw [← hzγ, mul_assoc, hγw]
  have hz12 : z * e₁ ≠ 0 ∨ z * e₂ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := hsplit z hzw
    rw [hcon.1, hcon.2] at this
    exact hze₃ (by simpa using this)
  -- the multiplier realising the nonzero component inside `R e₁`
  obtain ⟨m, hmQ, hmne⟩ : ∃ m : R,
      (∀ y : R, y * ε = y → y * m ∈ (Ideal.span {e₁} : Ideal R)) ∧ z * p * m ≠ 0 := by
    rcases hz12 with h1 | h2
    · refine ⟨p' * e₁, fun y _ => (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mpr ?_, ?_⟩
      · rw [mul_assoc, mul_assoc, he₁.eq]
      · rw [show z * p * (p' * e₁) = z * (p * p') * e₁ by noncomm_ring, ← hγdef, hzγ]
        exact h1
    · refine ⟨p' * e₂ * b, fun y _ => (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mpr ?_, ?_⟩
      · rw [mul_assoc y (p' * e₂ * b) e₁, mul_assoc (p' * e₂) b e₁, hb1]
      · intro hcon
        refine h2 ?_
        have h0 : z * e₂ * b = 0 := by
          rw [show z * e₂ * b = z * (p * p') * e₂ * b by rw [← hγdef, hzγ]]
          rw [show z * (p * p') * e₂ * b = z * p * (p' * e₂ * b) by noncomm_ring]
          exact hcon
        calc z * e₂ = z * e₂ * e₂ := by rw [mul_assoc, he₂.eq]
          _ = z * e₂ * (b * a) := by rw [hba]
          _ = z * e₂ * b * a := by noncomm_ring
          _ = 0 := by rw [h0, zero_mul]
  -- cut down to the support so that right multiplication by `m` becomes injective
  set y₀ : R := z * p with hy₀def
  have hy₀ε : y₀ * ε = y₀ := by rw [hy₀def, mul_assoc, hpε]
  have hy₀M : y₀ ∈ M := by simpa [hy₀def, smul_eq_mul] using M.smul_mem z hpM
  set n : R := y₀ * m with hndef
  have hn0 : n ≠ 0 := hmne
  obtain ⟨v, hv⟩ := hreg n
  have hnvn : n * v * n = n := hv.symm
  set hh : R := n * v with hhdef
  have hhidem : IsIdempotentElem hh := by
    change hh * hh = hh
    rw [hhdef]
    calc n * v * (n * v) = n * v * n * v := by noncomm_ring
      _ = n * v := by rw [hnvn]
  have hhn : hh * n = n := by rw [hhdef, hnvn]
  obtain ⟨k, hk, -, -, hkspan⟩ := exists_isIdempotentElem_span_singleton_eq hreg (hh * y₀)
  have hy0m : hh * y₀ * m = n := by rw [mul_assoc, ← hndef, hhn]
  have hhy0 : hh * y₀ ≠ 0 := fun hc => hn0 (by rw [← hy0m, hc, zero_mul])
  have hkspanM : (Ideal.span {k} : Ideal R) ≤ M := by
    rw [← hkspan, Ideal.span_le, Set.singleton_subset_iff]
    simpa [smul_eq_mul] using M.smul_mem hh hy₀M
  have hk0 : k ≠ 0 := by
    intro hcon
    refine hhy0 ?_
    have : hh * y₀ ∈ (Ideal.span {k} : Ideal R) := by
      rw [← hkspan]; exact Ideal.mem_span_singleton_self _
    simpa [hcon] using this
  -- everything in `R k` is of the form `r (hh y₀)`, which makes both conditions computations
  have hkrep : ∀ x : R, x * k = x → ∃ r : R, r * (hh * y₀) = x := by
    intro x hx
    refine Ideal.mem_span_singleton'.mp ?_
    rw [hkspan]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hk).mpr hx
  have hkε : ∀ x : R, x * k = x → x * ε = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := hkrep x hx
    calc r * (hh * y₀) * ε = r * (hh * (y₀ * ε)) := by noncomm_ring
      _ = r * (hh * y₀) := by rw [hy₀ε]
  refine ⟨mulGraph k m, ?_, mulGraph_ne_bot hk hk0, ?_⟩
  · refine good_mulGraph hk (fun x hx hxm => ?_) (hkspanM.trans hM) (fun x hx => hmQ x (hkε x hx))
      (fun x x' hx hx' hxx' => ?_)
    · obtain ⟨r, rfl⟩ := hkrep x hx
      have hrn : r * n = 0 := by
        rw [← hy0m, show r * (hh * y₀ * m) = r * (hh * y₀) * m by noncomm_ring]
        exact hxm
      have hrh : r * hh = 0 := by
        rw [hhdef, show r * (n * v) = r * n * v by noncomm_ring, hrn, zero_mul]
      rw [show r * (hh * y₀) = r * hh * y₀ by noncomm_ring, hrh, zero_mul]
    · have hx3 : x * e₃ = x :=
        (TauCeti.mem_span_singleton_iff_mul_eq_self he₃).mp (hM (hkspanM
          ((TauCeti.mem_span_singleton_iff_mul_eq_self hk).mpr hx)))
      have hx1 : x * e₁ = x := by
        have := hmQ x' (hkε x' hx')
        rw [← hxx'] at this
        exact (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mp this
      calc x = x * e₃ := hx3.symm
        _ = x * e₁ * e₃ := by rw [hx1]
        _ = x * (e₁ * e₃) := by noncomm_ring
        _ = 0 := by rw [he₁₃, mul_zero]
  · rw [proj1_mulGraph hk]; exact hkspanM

/-- **Every nonzero left ideal of `R e₃` matches into `R e₁`.**

This is Goodearl 13.15's "every nonzero submodule of `K` contains a nonzero `F ≲ I`", and it is
where the maximality of the *first* exhaustion is spent: a nonzero square-zero `p ∈ M` (which
exists by `exists_sqZero_mem`) gives a matching between `R (p p')` and `R p ≤ M`, and if `R (p p')`
also lay inside `R e₃` that matching would contradict `hnogood`.  So `R (p p')` has a nonzero
component along `R e₁ ⊕ R e₂`, and composing with `R e₂ ≅ R e₁` and cutting down to the support
gives the required matching. -/
theorem exists_good_into_of_ne_bot (hreg : IsVonNeumannRegular R)
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    {w : R} (hw : IsIdempotentElem w) (hwc : w ∈ Set.center R)
    (hno : ∀ v : R, IsIdempotentElem v → v ∈ Set.center R → v * w = v → IsAbelianAt v → v = 0)
    {e₁ e₂ e₃ : R} (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (he₃ : IsIdempotentElem e₃) (he₁₃ : e₁ * e₃ = 0)
    (he₃w : e₃ * w = e₃) (hsplit : ∀ z : R, z * w = z → z * e₁ + z * e₂ + z * e₃ = z)
    {a b : R} (hb1 : b * e₁ = b) (hba : b * a = e₂)
    (hnogood : ∀ H : Submodule R (R × R),
      Good (Ideal.span {e₃}) (Ideal.span {e₃}) H → H = ⊥)
    {M : Ideal R} (hM : M ≤ Ideal.span {e₃}) (hM0 : M ≠ ⊥) :
    ∃ H : Submodule R (R × R),
      Good (Ideal.span {e₃}) (Ideal.span {e₁}) H ∧ H ≠ ⊥ ∧ proj1 H ≤ M := by
  refine exists_good_into_of_ne_bot' hreg he₁ he₂ he₃ he₁₃ hsplit hb1 hba hnogood
    (fun M' hM' hM'0 => ?_) hM hM0
  obtain ⟨p, hpM, hp0, hp2⟩ := exists_sqZero_mem hreg hsemi hw hno
    (hM'.trans (span_singleton_le_of_mul_eq hw he₃w)) hM'0
  obtain ⟨p', hp'⟩ := hreg p
  have hpw : p * w = p := (TauCeti.mem_span_singleton_iff_mul_eq_self hw).mp
    (hM'.trans (span_singleton_le_of_mul_eq hw he₃w) hpM)
  refine ⟨p, p', hpM, hp0, hp2, hp'.symm, ?_⟩
  calc p * p' * w = p * (w * p') := by rw [mul_assoc, Semigroup.mem_center_iff.mp hwc p']
    _ = p * p' := by rw [← mul_assoc, hpw]

/-! ### The fibre product of two matchings -/

/-- The **fibre product** of two matchings over their second components: `(u, v)` with `u`
matched to `t` by `H` and `v` matched to the same `t` by `H'`.

If the two matchings had overlapping images, this is the matching between the two *domains* that
`no_good_inside` forbids — which is precisely why the second exhaustion never gets stuck. -/
def fibreProd (H H' : Submodule R (R × R)) : Submodule R (R × R) where
  carrier := {q : R × R | ∃ t : R, ((q.1, t) ∈ H) ∧ ((q.2, t) ∈ H')}
  zero_mem' := ⟨0, H.zero_mem, H'.zero_mem⟩
  add_mem' := by
    rintro x y ⟨t, ht, ht'⟩ ⟨s, hs, hs'⟩
    exact ⟨t + s, H.add_mem ht hs, H'.add_mem ht' hs'⟩
  smul_mem' := by
    rintro r x ⟨t, ht, ht'⟩
    exact ⟨r • t, H.smul_mem r ht, H'.smul_mem r ht'⟩

theorem mem_fibreProd {H H' : Submodule R (R × R)} {q : R × R} :
    q ∈ fibreProd H H' ↔ ∃ t : R, ((q.1, t) ∈ H) ∧ ((q.2, t) ∈ H') := Iff.rfl

/-! ### The first exhaustion: no matching survives inside `R e₃` -/

/-- **Maximality of the first exhaustion**: once `R e₁ ⊕ R e₂` is the closure of a maximal
matching, the complementary summand `R e₃` contains no nonzero matching at all — otherwise it
could be added to `G`. -/
theorem no_good_inside {G : Submodule R (R × R)} {w e₁ e₂ e₃ : R}
    (hGmax : Maximal (Good (Ideal.span {w}) (Ideal.span {w})) G)
    (h1 : proj1 G ≤ Ideal.span {e₁}) (h2 : proj2 G ≤ Ideal.span {e₂})
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) (he₃ : IsIdempotentElem e₃)
    (hw : IsIdempotentElem w)
    (h31 : e₃ * e₁ = 0) (h32 : e₃ * e₂ = 0) (h13 : e₁ * e₃ = 0) (h23 : e₂ * e₃ = 0)
    (h21 : e₂ * e₁ = 0) (h3w : e₃ * w = e₃)
    (H : Submodule R (R × R)) (hH : Good (Ideal.span {e₃}) (Ideal.span {e₃}) H) : H = ⊥ := by
  have hGe1 : ∀ x ∈ G, x.1 * e₁ = x.1 := fun x hx =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mp (h1 (mem_proj1.mpr ⟨x, hx, rfl⟩))
  have hGe2 : ∀ x ∈ G, x.2 * e₂ = x.2 := fun x hx =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self he₂).mp (h2 (mem_proj2.mpr ⟨x, hx, rfl⟩))
  have hHe1 : ∀ x ∈ H, x.1 * e₃ = x.1 := fun x hx =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self he₃).mp (hH.mem1 x hx)
  have hHe2 : ∀ x ∈ H, x.2 * e₃ = x.2 := fun x hx =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self he₃).mp (hH.mem2 x hx)
  have he₃w' : (Ideal.span {e₃} : Ideal R) ≤ Ideal.span {w} :=
    span_singleton_le_of_mul_eq hw h3w
  have hgood : Good (Ideal.span {w}) (Ideal.span {w}) (G ⊔ H) := by
    refine ⟨fun x hx hx1 => ?_, fun x hx hx2 => ?_, fun x hx y hy hxy => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      have hsum : y.1 + z.1 = 0 := by simpa using hx1
      have hy1 : y.1 = 0 := by
        have hyz : y.1 = -z.1 := eq_neg_of_add_eq_zero_left hsum
        rw [← hGe1 y hy, hyz, neg_mul, ← hHe1 z hz, mul_assoc, h31, mul_zero, neg_zero]
      have hz1 : z.1 = 0 := by rw [hy1, zero_add] at hsum; exact hsum
      rw [hGmax.1.inj1 y hy hy1, hH.inj1 z hz hz1, add_zero]
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      have hsum : y.2 + z.2 = 0 := by simpa using hx2
      have hy2 : y.2 = 0 := by
        have hyz : y.2 = -z.2 := eq_neg_of_add_eq_zero_left hsum
        rw [← hGe2 y hy, hyz, neg_mul, ← hHe2 z hz, mul_assoc, h32, mul_zero, neg_zero]
      have hz2 : z.2 = 0 := by rw [hy2, zero_add] at hsum; exact hsum
      rw [hGmax.1.inj2 y hy hy2, hH.inj2 z hz hz2, add_zero]
    · obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hy
      have heq : u₁.1 + v₁.1 = u₂.2 + v₂.2 := by simpa using hxy
      -- multiplying by `e₁` kills everything but `u₁.1`
      have hy1 : u₁.1 = 0 := by
        have hmul := congrArg (fun t : R => t * e₁) heq
        simp only [add_mul] at hmul
        rw [hGe1 u₁ hu₁, ← hHe1 v₁ hv₁, mul_assoc, h31, mul_zero, add_zero,
          ← hGe2 u₂ hu₂, mul_assoc, h21, mul_zero, ← hHe2 v₂ hv₂, mul_assoc, h31, mul_zero,
          add_zero] at hmul
        exact hmul
      -- multiplying by `e₃` identifies the two `H`-components
      have hz1 : v₁.1 = v₂.2 := by
        have hmul := congrArg (fun t : R => t * e₃) heq
        simp only [add_mul] at hmul
        rw [hHe1 v₁ hv₁, hHe2 v₂ hv₂, ← hGe1 u₁ hu₁, mul_assoc, h13, mul_zero, zero_add,
          ← hGe2 u₂ hu₂, mul_assoc, h23, mul_zero, zero_add] at hmul
        exact hmul
      have hv0 := hH.sep v₁ hv₁ v₂ hv₂ hz1
      change u₁.1 + v₁.1 = 0
      rw [hy1, hv0, add_zero]
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      have : (y + z).1 = y.1 + z.1 := rfl
      rw [this]
      exact Submodule.add_mem _ (hGmax.1.mem1 y hy) (he₃w' (hH.mem1 z hz))
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      have : (y + z).2 = y.2 + z.2 := rfl
      rw [this]
      exact Submodule.add_mem _ (hGmax.1.mem2 y hy) (he₃w' (hH.mem2 z hz))
  have hHG : H ≤ G := le_sup_right.trans (hGmax.2 hgood le_sup_left)
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  refine hH.inj1 x hx ?_
  have hx1 : x.1 * e₁ = x.1 := hGe1 x (hHG hx)
  rw [← hx1, ← hHe1 x hx, mul_assoc, h31, mul_zero]

/-! ### The second exhaustion is essential -/

/-- **Maximality of the second exhaustion**: a maximal matching of `R e₃` into `R e₁` has
*essential* domain.

If some nonzero `K ≤ R e₃` missed the domain, `exists_good_into_of_ne_bot` would supply a further
matching `H'` there; the only thing that could stop `H ⊔ H'` from being a matching is an overlap
of the two images, and an overlap gives a matching *inside* `R e₃` (the fibre product), which
`no_good_inside` forbids. -/
theorem isEssentialIn_proj1_of_maximal {H : Submodule R (R × R)} {e₁ e₃ : R}
    (hHmax : Maximal (Good (Ideal.span {e₃}) (Ideal.span {e₁})) H)
    (he₁ : IsIdempotentElem e₁) (he₃ : IsIdempotentElem e₃) (h13 : e₁ * e₃ = 0)
    (hstep : ∀ M : Ideal R, M ≤ Ideal.span {e₃} → M ≠ ⊥ →
      ∃ H' : Submodule R (R × R),
        Good (Ideal.span {e₃}) (Ideal.span {e₁}) H' ∧ H' ≠ ⊥ ∧ proj1 H' ≤ M)
    (hnogood : ∀ J : Submodule R (R × R),
      Good (Ideal.span {e₃}) (Ideal.span {e₃}) J → J = ⊥) :
    IsEssentialIn (proj1 H) (Ideal.span {e₃}) := by
  refine ⟨fun z hz => ?_, fun K hK hK0 hcon => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_proj1.mp hz
    exact hHmax.1.mem1 x hx
  obtain ⟨H', hH', hH'0, hH'K⟩ := hstep K hK hK0
  -- an overlap of the two images would be a matching inside `R e₃`
  have hJ : fibreProd H H' = ⊥ := by
    refine hnogood _ ⟨fun q hq hq1 => ?_, fun q hq hq2 => ?_, fun q hq q' hq' hqq' => ?_,
      fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨t, ht, ht'⟩ := mem_fibreProd.mp hq
      rw [hq1] at ht
      have ht0 : t = 0 := by
        have := hHmax.1.inj1 (0, t) ht rfl
        simpa using congrArg Prod.snd this
      rw [ht0] at ht'
      have : q.2 = 0 := by
        have := hH'.inj2 (q.2, 0) ht' rfl
        simpa using congrArg Prod.fst this
      exact Prod.ext (by simpa using hq1) (by simpa using this)
    · obtain ⟨t, ht, ht'⟩ := mem_fibreProd.mp hq
      rw [hq2] at ht'
      have ht0 : t = 0 := by
        have := hH'.inj1 (0, t) ht' rfl
        simpa using congrArg Prod.snd this
      rw [ht0] at ht
      have : q.1 = 0 := by
        have := hHmax.1.inj2 (q.1, 0) ht rfl
        simpa using congrArg Prod.fst this
      exact Prod.ext (by simpa using this) (by simpa using hq2)
    · obtain ⟨t, ht, -⟩ := mem_fibreProd.mp hq
      obtain ⟨t', -, ht'⟩ := mem_fibreProd.mp hq'
      have hmem : q.1 ∈ proj1 H ⊓ K :=
        ⟨mem_proj1.mpr ⟨(q.1, t), ht, rfl⟩, hqq' ▸ hH'K (mem_proj1.mpr ⟨(q'.2, t'), ht', rfl⟩)⟩
      simpa [hcon] using hmem
    · obtain ⟨t, ht, -⟩ := mem_fibreProd.mp hq
      exact hHmax.1.mem1 (q.1, t) ht
    · obtain ⟨t, -, ht'⟩ := mem_fibreProd.mp hq
      exact hK (hH'K (mem_proj1.mpr ⟨(q.2, t), ht', rfl⟩))
  -- hence `H ⊔ H'` is again a matching, contradicting maximality
  have hgood : Good (Ideal.span {e₃}) (Ideal.span {e₁}) (H ⊔ H') := by
    refine ⟨fun x hx hx1 => ?_, fun x hx hx2 => ?_, fun x hx y hy hxy => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      have hsum : y.1 + z.1 = 0 := by simpa using hx1
      have hy1 : y.1 = 0 := by
        have hmem : y.1 ∈ proj1 H ⊓ K := by
          refine ⟨mem_proj1.mpr ⟨y, hy, rfl⟩, ?_⟩
          rw [eq_neg_of_add_eq_zero_left hsum]
          exact Submodule.neg_mem _ (hH'K (mem_proj1.mpr ⟨z, hz, rfl⟩))
        simpa [hcon] using hmem
      have hz1 : z.1 = 0 := by rw [hy1, zero_add] at hsum; exact hsum
      rw [hHmax.1.inj1 y hy hy1, hH'.inj1 z hz hz1, add_zero]
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      have hsum : y.2 + z.2 = 0 := by simpa using hx2
      have hy0 : y = 0 := by
        have hq : ((y.1, y.2) : R × R) ∈ H := by simpa using hy
        have hq' : ((-z).1, y.2) ∈ H' := by
          have hneg : (-z).2 = y.2 := by
            simp only [Prod.snd_neg]
            exact (eq_neg_of_add_eq_zero_left hsum).symm
          rw [← hneg]
          exact H'.neg_mem hz
        have : ((y.1, (-z).1) : R × R) ∈ fibreProd H H' := ⟨y.2, hq, hq'⟩
        rw [hJ] at this
        have hpair : y.1 = 0 ∧ z.1 = 0 := by simpa using this
        exact hHmax.1.inj1 y hy hpair.1
      have hz0 : z = 0 := by
        refine hH'.inj2 z hz ?_
        have hy2 : y.2 = 0 := by rw [hy0]; rfl
        rw [hy2, zero_add] at hsum
        exact hsum
      rw [hy0, hz0, add_zero]
    · -- the two sides live in `R e₃` and `R e₁`, which are disjoint
      have hx3 : x.1 * e₃ = x.1 := by
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
        have h1 : y.1 * e₃ = y.1 := (TauCeti.mem_span_singleton_iff_mul_eq_self he₃).mp
          (hHmax.1.mem1 y hy)
        have h2 : z.1 * e₃ = z.1 := (TauCeti.mem_span_singleton_iff_mul_eq_self he₃).mp (hH'.mem1
          z hz)
        change (y.1 + z.1) * e₃ = y.1 + z.1
        rw [add_mul, h1, h2]
      have hx1 : x.1 * e₁ = x.1 := by
        obtain ⟨y', hy', z', hz', rfl⟩ := Submodule.mem_sup.mp hy
        have h1 : y'.2 * e₁ = y'.2 := (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mp
          (hHmax.1.mem2 y' hy')
        have h2 : z'.2 * e₁ = z'.2 := (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mp
          (hH'.mem2 z' hz')
        rw [hxy]
        change (y'.2 + z'.2) * e₁ = y'.2 + z'.2
        rw [add_mul, h1, h2]
      rw [← hx3, ← hx1, mul_assoc, h13, mul_zero]
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      have : (y + z).1 = y.1 + z.1 := rfl
      rw [this]
      exact Submodule.add_mem _ (hHmax.1.mem1 y hy) (hH'.mem1 z hz)
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      have : (y + z).2 = y.2 + z.2 := rfl
      rw [this]
      exact Submodule.add_mem _ (hHmax.1.mem2 y hy) (hH'.mem2 z hz)
  refine hH'0 ((Submodule.eq_bot_iff _).mpr fun x hx => ?_)
  have hH'H : H' ≤ H := le_sup_right.trans (hHmax.2 hgood le_sup_left)
  refine hH'.inj1 x hx ?_
  have hmem : x.1 ∈ proj1 H ⊓ K :=
    ⟨mem_proj1.mpr ⟨x, hH'H hx, rfl⟩, hH'K (mem_proj1.mpr ⟨x, hx, rfl⟩)⟩
  simpa [hcon] using hmem

/-! ### Goodearl 13.15 + 13.16 for a regular left CS ring -/

/-- **The residue of `LOG_000369`**: a von Neumann regular left CS ring with no nonzero abelian
central idempotent under the central idempotent `w` has `w` inside the two-sided ideal generated
by the square-zero elements of `R w`.

This is Goodearl, *Von Neumann Regular Rings*, **13.15** + **13.16**, proved here for a
*continuous* regular ring directly — no maximal quotient ring, no injective hull, no
self-injectivity, and no appeal to Utumi's annihilator splitting.

The proof produces exactly Goodearl's decomposition `w = e₁ + e₂ + e₃` with `R e₁ ≅ R e₂` and
`R e₃ ≲ R e₁`, and hands it to `exists_sqZero_sum_of_halving`. -/
theorem exists_sqZero_sum_of_no_abelian_central_summand (hreg : IsVonNeumannRegular R)
    (hcs : IsCSRing R) (hns : IsLeftNonsingular R)
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    {w : R} (hw : IsIdempotentElem w) (hwc : w ∈ Set.center R)
    (hno : ∀ v : R, IsIdempotentElem v → v ∈ Set.center R → v * w = v → IsAbelianAt v → v = 0) :
    ∃ (m : ℕ) (t a b : Fin m → R), (∀ i, t i * w = t i) ∧ (∀ i, t i * t i = 0) ∧
      ∑ i, a i * t i * b i = w := by
  classical
  have hcomm := Semigroup.mem_center_iff.mp hwc
  -- **First exhaustion**: a maximal matching of `R w` with itself, i.e. Goodearl's `I ≅ J`.
  obtain ⟨G, hGmax⟩ := exists_maximal_good (Ideal.span {w} : Ideal R) (Ideal.span {w})
  obtain ⟨e₁, e₂, he₁, he₂, h12, h21, he₁w, he₂w, hess1, hess2⟩ :=
    exists_closure_pair hreg hcs hns hw hw hGmax.1
  obtain ⟨a, b, hea, haf, hfb, hbe, hab, hba⟩ :=
    exists_partial_isometry_of_matching hreg hcs hns hGmax.1 he₁ he₂ h12 h21 hess1 hess2
  have hwe₁ : w * e₁ = e₁ := (hcomm e₁).symm.trans he₁w
  have hwe₂ : w * e₂ = e₂ := (hcomm e₂).symm.trans he₂w
  -- **The complementary summand** `R e₃`.
  set e₃ : R := w - e₁ - e₂ with he₃def
  have he₃ : IsIdempotentElem e₃ := by
    change e₃ * e₃ = e₃
    rw [he₃def, show (w - e₁ - e₂) * (w - e₁ - e₂)
        = w * w - w * e₁ - w * e₂ - e₁ * w + e₁ * e₁ + e₁ * e₂ - e₂ * w + e₂ * e₁ + e₂ * e₂ by
      noncomm_ring, hw.eq, hwe₁, hwe₂, he₁w, he₂w, he₁.eq, he₂.eq, h12, h21]
    abel
  have h31 : e₃ * e₁ = 0 := by
    rw [he₃def, show (w - e₁ - e₂) * e₁ = w * e₁ - e₁ * e₁ - e₂ * e₁ by noncomm_ring,
      hwe₁, he₁.eq, h21]
    abel
  have h32 : e₃ * e₂ = 0 := by
    rw [he₃def, show (w - e₁ - e₂) * e₂ = w * e₂ - e₁ * e₂ - e₂ * e₂ by noncomm_ring,
      hwe₂, he₂.eq, h12]
    abel
  have h13 : e₁ * e₃ = 0 := by
    rw [he₃def, show e₁ * (w - e₁ - e₂) = e₁ * w - e₁ * e₁ - e₁ * e₂ by noncomm_ring,
      he₁w, he₁.eq, h12]
    abel
  have h23 : e₂ * e₃ = 0 := by
    rw [he₃def, show e₂ * (w - e₁ - e₂) = e₂ * w - e₂ * e₁ - e₂ * e₂ by noncomm_ring,
      he₂w, he₂.eq, h21]
    abel
  have h3w : e₃ * w = e₃ := by
    rw [he₃def, show (w - e₁ - e₂) * w = w * w - e₁ * w - e₂ * w by noncomm_ring,
      hw.eq, he₁w, he₂w]
  have hsplit : ∀ z : R, z * w = z → z * e₁ + z * e₂ + z * e₃ = z := by
    intro z hz
    rw [he₃def, show z * e₁ + z * e₂ + z * (w - e₁ - e₂) = z * w by noncomm_ring, hz]
  -- Maximality of the first exhaustion: `R e₃` carries no matching at all.
  have hnogood : ∀ H : Submodule R (R × R),
      Good (Ideal.span {e₃}) (Ideal.span {e₃}) H → H = ⊥ :=
    no_good_inside hGmax hess1.le hess2.le he₁ he₂ he₃ hw h31 h32 h13 h23 h21 h3w
  -- **Second exhaustion**: match `R e₃` into `R e₁`, i.e. Goodearl's `K ≲ I`.
  have hstep : ∀ M : Ideal R, M ≤ Ideal.span {e₃} → M ≠ ⊥ →
      ∃ H' : Submodule R (R × R),
        Good (Ideal.span {e₃}) (Ideal.span {e₁}) H' ∧ H' ≠ ⊥ ∧ proj1 H' ≤ M :=
    fun M hM hM0 => exists_good_into_of_ne_bot hreg hsemi hw hwc hno he₁ he₂ he₃ h13 h3w
      hsplit hbe hba hnogood hM hM0
  obtain ⟨H, hHmax⟩ := exists_maximal_good (Ideal.span {e₃} : Ideal R) (Ideal.span {e₁})
  have hessH : IsEssentialIn (proj1 H) (Ideal.span {e₃}) :=
    isEssentialIn_proj1_of_maximal hHmax he₁ he₃ h13 hstep hnogood
  obtain ⟨f₁, f₂, -, hf₂, -, -, -, hf₂e₁, -, hessf2⟩ :=
    exists_closure_pair hreg hcs hns he₃ he₁ hHmax.1
  -- shift the second closure off `R e₃` so that the two are orthogonal
  have hf₂e₃ : f₂ * e₃ = 0 := by rw [← hf₂e₁, mul_assoc, h13, mul_zero]
  set f : R := (1 - e₃) * f₂ with hfdef
  have hff₂ : f * f₂ = f := by
    rw [hfdef, show (1 - e₃) * f₂ * f₂ = (1 - e₃) * (f₂ * f₂) by noncomm_ring, hf₂.eq]
  have hf₂f : f₂ * f = f₂ := by
    rw [hfdef, show f₂ * ((1 - e₃) * f₂) = f₂ * f₂ - f₂ * e₃ * f₂ by noncomm_ring, hf₂e₃,
      hf₂.eq, zero_mul, sub_zero]
  have hf : IsIdempotentElem f := by
    change f * f = f
    nth_rewrite 1 [hfdef]
    rw [show (1 - e₃) * f₂ * f = (1 - e₃) * (f₂ * f) by noncomm_ring, hf₂f, ← hfdef]
  have hspanf : (Ideal.span {f} : Ideal R) = Ideal.span {f₂} :=
    le_antisymm (span_singleton_le_of_mul_eq hf₂ hff₂) (span_singleton_le_of_mul_eq hf hf₂f)
  have h3f : e₃ * f = 0 := by
    rw [hfdef, show e₃ * ((1 - e₃) * f₂) = (e₃ - e₃ * e₃) * f₂ by noncomm_ring, he₃.eq,
      sub_self, zero_mul]
  have hf3 : f * e₃ = 0 := by
    rw [hfdef, show (1 - e₃) * f₂ * e₃ = (1 - e₃) * (f₂ * e₃) by noncomm_ring, hf₂e₃, mul_zero]
  have hfe₁ : f * e₁ = f := by
    nth_rewrite 1 [hfdef]
    rw [show (1 - e₃) * f₂ * e₁ = (1 - e₃) * (f₂ * e₁) by noncomm_ring, hf₂e₁, ← hfdef]
  have hfw : f * w = f := by rw [← hfe₁, mul_assoc, he₁w, hfe₁]
  have hessf : IsEssentialIn (proj2 H) (Ideal.span {f}) := by rw [hspanf]; exact hessf2
  obtain ⟨a₃, b₃, h3a, h3af, -, -, h3ab, -⟩ :=
    exists_partial_isometry_of_matching hreg hcs hns hHmax.1 he₃ hf h3f hf3 hessH hessf
  -- **Assembly**: `w = e₁ + e₂ + e₃` with each summand subisomorphic to its complement.
  refine exists_sqZero_sum_of_halving (u := w) (m := 3) (g := ![e₁, e₂, e₃])
    (p := ![a, b, a₃]) (q := ![b, a, b₃]) ?_ ?_ ?_ ?_ ?_
  · rw [Fin.sum_univ_three]
    change e₁ + e₂ + e₃ = w
    rw [he₃def]; abel
  · intro i
    fin_cases i
    · exact hea
    · exact hfb
    · exact h3a
  · intro i
    fin_cases i
    · change a * e₁ = 0
      rw [← haf, mul_assoc, h21, mul_zero]
    · change b * e₂ = 0
      rw [← hbe, mul_assoc, h12, mul_zero]
    · change a₃ * e₃ = 0
      rw [← h3af, mul_assoc, hf3, mul_zero]
  · intro i
    fin_cases i
    · exact hab
    · exact hba
    · exact h3ab
  · intro i
    fin_cases i
    · change a * w = a
      rw [← haf, mul_assoc, he₂w, haf]
    · change b * w = b
      rw [← hbe, mul_assoc, he₁w, hbe]
    · change a₃ * w = a₃
      rw [← h3af, mul_assoc, hfw, h3af]

end DartLean
