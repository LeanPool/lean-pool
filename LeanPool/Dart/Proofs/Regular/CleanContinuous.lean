/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.CSContinuous.Continuous
public import LeanPool.Dart.Proofs.Regular.StableRange

/-! # Camillo–Khurana–Lam–Nicholson–Zhou: a regular left CS ring is clean

This file formalizes, for the left module `_R R`, the main technical theorem of

> V. P. Camillo, D. Khurana, T. Y. Lam, W. K. Nicholson, Y. Zhou,
> *Continuous modules are clean*, J. Algebra **304** (2006) 94–111,

namely **Theorem 3.7**: for `f ∈ End(M)` with `M` a *nonsingular continuous* module, every
element `(W, e)` of the Zorn family `E_f` is bounded by a maximal one, and every maximal one has
`W = M`; hence `M` is clean.  Specialised to `M = _R R` this says:

> a von Neumann regular (hence nonsingular, hence C2) left CS ring is clean,

which is exactly the residual goal of `RingTheorems/T137` after Utumi's reduction.

## The `E_f` family, spelled out with left ideals only

`M = _R R` makes every `R`-linear endomorphism of `M` right multiplication by a ring element, so
`f = ·a` for the element `a` being decomposed.  The family `E_f` of the paper consists of pairs
`(W, e)` with `W` an `f`-invariant submodule and `e = e² ∈ End(W)` such that `f|_W - e` is a unit
of `End(W)`.  Writing `A = Ker e`, `B = Im e` (so `W = A ⊕ B`) and using
Lemma 2.1 of the paper (`u = f - e` carries `A` isomorphically onto `f(A) = A·a` and `B`
isomorphically onto `(f - 1)(B) = B·(a-1)`), such a pair is *the same thing* as a pair of left
ideals `A`, `B` with

* `A ⊓ B = ⊥`,
* right multiplication by `a` is injective on `A`, and by `a - 1` injective on `B`,
* `A·a ⊓ B·(a-1) = ⊥`, and
* `A·a ⊔ B·(a-1) = A ⊔ B`.

That is `IsCleanPair a A B` below — no module endomorphisms of left ideals occur anywhere, and
the partial order of the paper becomes componentwise inclusion. -/

@[expose] public section

namespace DartLean

universe u



namespace CleanContinuous

variable {R : Type u} [Ring R]

/-! ### Right multiplication on left ideals -/

/-- `rmul I a` is `I · a`, the image of the left ideal `I` under right multiplication by `a`
(an `R`-linear endomorphism of `_R R`). -/
def rmul (I : Ideal R) (a : R) : Ideal R := Submodule.map (LinearMap.mulRight R a) I

theorem mem_rmul {I : Ideal R} {a x : R} : x ∈ rmul I a ↔ ∃ y ∈ I, y * a = x := by
  simp [rmul, Submodule.mem_map]

theorem mem_rmul_of_mem {I : Ideal R} {a y : R} (hy : y ∈ I) : y * a ∈ rmul I a :=
  mem_rmul.mpr ⟨y, hy, rfl⟩

theorem rmul_le_iff {I J : Ideal R} {a : R} : rmul I a ≤ J ↔ ∀ x ∈ I, x * a ∈ J := by
  constructor
  · exact fun h x hx => h (mem_rmul_of_mem hx)
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hx
    exact h y hy

theorem rmul_mono {I J : Ideal R} (h : I ≤ J) (a : R) : rmul I a ≤ rmul J a := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hx
  exact mem_rmul_of_mem (h hy)

theorem rmul_bot (a : R) : rmul (⊥ : Ideal R) a = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hx
  rw [(Submodule.mem_bot _).mp hy, zero_mul]
  exact Submodule.zero_mem _

theorem rmul_sup (I J : Ideal R) (a : R) : rmul (I ⊔ J) a = rmul I a ⊔ rmul J a := by
  refine le_antisymm ?_ (sup_le (rmul_mono le_sup_left a) (rmul_mono le_sup_right a))
  rw [rmul_le_iff]
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [add_mul]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (mem_rmul_of_mem hy))
    (Submodule.mem_sup_right (mem_rmul_of_mem hz))

/-! ### Decompositions of `_R R` -/

/-- **The projection idempotent of a decomposition `_R R = A ⊕ B`.**  Every `R`-linear
endomorphism of `_R R` is right multiplication by an element; for the projection onto `A` along
`B` that element is the idempotent `d` produced here. -/
theorem exists_proj_of_isCompl {A B : Ideal R} (h : IsCompl A B) :
    ∃ d : R, IsIdempotentElem d ∧ d ∈ A ∧ (∀ x ∈ A, x * d = x) ∧ (∀ x ∈ B, x * d = 0) := by
  have h1 : (1 : R) ∈ A ⊔ B := by rw [h.sup_eq_top]; trivial
  obtain ⟨d, hd, d', hd', hsum⟩ := Submodule.mem_sup.mp h1
  have key : ∀ {C D : Ideal R}, IsCompl C D → ∀ {c c' : R}, c ∈ C → c' ∈ D → c + c' = 1 →
      ∀ x ∈ C, x * c = x := by
    intro C D hCD c c' hc hc' hcc' x hx
    have hxc : x * c ∈ C := by simpa [smul_eq_mul] using C.smul_mem x hc
    have hxc' : x * c' ∈ D := by simpa [smul_eq_mul] using D.smul_mem x hc'
    have hx1 : x * c + x * c' = x := by rw [← mul_add, hcc', mul_one]
    have hmem : x - x * c ∈ C ⊓ D := ⟨C.sub_mem hx hxc, by
      have : x - x * c = x * c' := (eq_sub_of_add_eq' hx1).symm
      rw [this]; exact hxc'⟩
    rw [hCD.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem.symm
  have hA : ∀ x ∈ A, x * d = x := key h hd hd' hsum
  have hB' : ∀ x ∈ B, x * d' = x := key h.symm hd' hd (by rw [add_comm]; exact hsum)
  refine ⟨d, hA d hd, hd, hA, fun x hx => ?_⟩
  have : d = 1 - d' := by rw [← hsum]; abel
  rw [this, mul_sub, mul_one, hB' x hx, sub_self]

/-! ### `IsCleanPair` -/

/-- The paper's family `E_f` at `M = _R R`, `f = ·a`, transcribed into left ideals: `A` is the
kernel and `B` the image of the idempotent `e ∈ End(W)`, `W = A ⊕ B`.  The last two fields say
that `u = f - e`, which is `·a` on `A` and `·(a-1)` on `B`, maps `W` *onto* `W`; the two
injectivity fields say it is injective on `W`.  So `IsCleanPair a A B` is exactly
"`(A ⊕ B, e) ∈ E_{·a}`". -/
structure IsCleanPair (a : R) (A B : Ideal R) : Prop where
  disjoint : Disjoint A B
  injA : ∀ x ∈ A, x * a = 0 → x = 0
  injB : ∀ x ∈ B, x * (a - 1) = 0 → x = 0
  disjoint_image : Disjoint (rmul A a) (rmul B (a - 1))
  sup_image : rmul A a ⊔ rmul B (a - 1) = A ⊔ B

/-- The bottom element `(0, 0)` of `E_f`. -/
theorem isCleanPair_bot (a : R) : IsCleanPair a (⊥ : Ideal R) ⊥ where
  disjoint := disjoint_bot_left
  injA := by simp
  injB := by simp
  disjoint_image := by simp [rmul_bot]
  sup_image := by simp [rmul_bot]

/-- `u = f - e` is injective on `W = A ⊕ B`. -/
theorem IsCleanPair.inj {a : R} {A B : Ideal R} (h : IsCleanPair a A B) {x y : R}
    (hx : x ∈ A) (hy : y ∈ B) (hxy : x * a + y * (a - 1) = 0) : x = 0 ∧ y = 0 := by
  have hmem : x * a ∈ rmul A a ⊓ rmul B (a - 1) := by
    refine ⟨mem_rmul_of_mem hx, ?_⟩
    have : x * a = (-y) * (a - 1) := by
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left hxy
    exact this ▸ mem_rmul_of_mem (B.neg_mem hy)
  rw [h.disjoint_image.eq_bot, Submodule.mem_bot] at hmem
  have hx0 : x = 0 := h.injA x hx hmem
  refine ⟨hx0, h.injB y hy ?_⟩
  rw [hmem, zero_add] at hxy
  exact hxy

/-- `W = A ⊕ B` is `f`-invariant: `W · a ≤ W`. -/
theorem IsCleanPair.rmul_le {a : R} {A B : Ideal R} (h : IsCleanPair a A B) :
    rmul (A ⊔ B) a ≤ A ⊔ B := by
  rw [rmul_sup]
  refine sup_le ?_ ?_
  · exact le_sup_left.trans h.sup_image.le
  · rw [rmul_le_iff]
    intro x hx
    have h1 : x * (a - 1) ∈ A ⊔ B := by
      rw [← h.sup_image]
      exact Submodule.mem_sup_right (mem_rmul_of_mem hx)
    have : x * a = x * (a - 1) + x := by noncomm_ring
    rw [this]
    exact Submodule.add_mem _ h1 (Submodule.mem_sup_right hx)

/-- **A clean pair spanning all of `R` decomposes `a`.**  This is Lemma 2.1 of the paper read
backwards: `e` is right multiplication by the idempotent `1 - d`, and `u = ·(a - (1-d))` is
bijective, hence `a - (1 - d)` is a unit. -/
theorem isClean_of_isCleanPair_top {a : R} {A B : Ideal R} (h : IsCleanPair a A B)
    (htop : A ⊔ B = ⊤) : ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u := by
  have hcompl : IsCompl A B := ⟨h.disjoint, codisjoint_iff.mpr htop⟩
  obtain ⟨d, hdid, hdA, hAd, hBd⟩ := exists_proj_of_isCompl hcompl
  -- decomposition of an arbitrary element
  have hdecomp : ∀ x : R, x * d ∈ A ∧ x * (1 - d) ∈ B ∧ x * d + x * (1 - d) = x := by
    intro x
    have hx : x ∈ A ⊔ B := htop ▸ Submodule.mem_top
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨?_, ?_, by rw [← mul_add]; simp⟩
    · rw [add_mul, hAd x₁ hx₁, hBd x₂ hx₂, add_zero]; exact hx₁
    · rw [mul_sub, mul_one, add_mul, hAd x₁ hx₁, hBd x₂ hx₂, add_zero]
      simpa using hx₂
  have hmulkey : ∀ x : R, x * (a - (1 - d)) = (x * d) * a + (x * (1 - d)) * (a - 1) := by
    intro x
    have h1 := (hdecomp x).2.2
    have h2 : (x * d) * a + (x * (1 - d)) * (a - 1) = (x * d + x * (1 - d)) * a - x * (1 - d) := by
      noncomm_ring
    rw [h2, h1]
    noncomm_ring
  -- injectivity
  have hinj : ∀ x : R, x * (a - (1 - d)) = 0 → x = 0 := by
    intro x hx
    rw [hmulkey x] at hx
    obtain ⟨h1, h2⟩ := h.inj (hdecomp x).1 (hdecomp x).2.1 hx
    have := (hdecomp x).2.2
    rw [h1, h2, add_zero] at this
    exact this.symm
  -- surjectivity
  have hsurj : ∀ w : R, ∃ x : R, x * (a - (1 - d)) = w := by
    intro w
    have hw : w ∈ rmul A a ⊔ rmul B (a - 1) := by rw [h.sup_image, htop]; trivial
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨x₁, hx₁, rfl⟩ := mem_rmul.mp hz₁
    obtain ⟨x₂, hx₂, rfl⟩ := mem_rmul.mp hz₂
    refine ⟨x₁ + x₂, ?_⟩
    have e₁ : (x₁ + x₂) * d = x₁ := by
      rw [add_mul, hAd x₁ hx₁, hBd x₂ hx₂, add_zero]
    have e₂ : (x₁ + x₂) * (1 - d) = x₂ := by
      rw [mul_sub, mul_one, e₁]; abel
    rw [hmulkey, e₁, e₂]
  obtain ⟨v, hv⟩ := hsurj 1
  refine ⟨1 - d, a - (1 - d), ?_, ?_, by abel⟩
  · have hd : d * d = d := hdid
    change (1 - d) * (1 - d) = 1 - d
    calc (1 - d) * (1 - d) = 1 - d - d + d * d := by noncomm_ring
      _ = 1 - d := by rw [hd]; abel
  · refine ⟨⟨a - (1 - d), v, ?_, hv⟩, rfl⟩
    have : ((a - (1 - d)) * v - 1) * (a - (1 - d)) = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hv, mul_one, sub_self]
    exact sub_eq_zero.mp (hinj _ this)

/-! ### Zorn: `E_f` has maximal elements -/

/-- **Remark 3.4 of the paper**: `E_f` is inductive, so it has maximal elements.  Chains are
bounded by the componentwise supremum; every condition of `IsCleanPair` is elementwise, so it is
inherited by directed unions. -/
theorem exists_maximal_isCleanPair (a : R) :
    ∃ p : Ideal R × Ideal R, Maximal (fun q : Ideal R × Ideal R => IsCleanPair a q.1 q.2) p := by
  apply zorn_le₀ {q : Ideal R × Ideal R | IsCleanPair a q.1 q.2}
  intro c hc hchain
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact ⟨(⊥, ⊥), isCleanPair_bot a, by simp⟩
  have hpair : ∀ p ∈ c, ∀ q ∈ c, ∃ r ∈ c, p ≤ r ∧ q ≤ r := by
    intro p hp q hq
    rcases eq_or_ne p q with rfl | hne2
    · exact ⟨p, hp, le_refl _, le_refl _⟩
    · rcases hchain hp hq hne2 with h | h
      · exact ⟨q, hq, h, le_refl _⟩
      · exact ⟨p, hp, le_refl _, h⟩
  set A : Ideal R := sSup (Prod.fst '' c) with hA
  set B : Ideal R := sSup (Prod.snd '' c) with hB
  have hdirA : DirectedOn (· ≤ ·) (Prod.fst '' c) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, hpr, hqr⟩ := hpair p hp q hq
    exact ⟨r.1, ⟨r, hr, rfl⟩, hpr.1, hqr.1⟩
  have hdirB : DirectedOn (· ≤ ·) (Prod.snd '' c) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, hpr, hqr⟩ := hpair p hp q hq
    exact ⟨r.2, ⟨r, hr, rfl⟩, hpr.2, hqr.2⟩
  have hmemA : ∀ x : R, x ∈ A ↔ ∃ p ∈ c, x ∈ p.1 := by
    intro x
    rw [hA, Submodule.mem_sSup_of_directed (hne.image _) hdirA]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩; exact ⟨p, hp, hx⟩
    · rintro ⟨p, hp, hx⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, hx⟩
  have hmemB : ∀ x : R, x ∈ B ↔ ∃ p ∈ c, x ∈ p.2 := by
    intro x
    rw [hB, Submodule.mem_sSup_of_directed (hne.image _) hdirB]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩; exact ⟨p, hp, hx⟩
    · rintro ⟨p, hp, hx⟩; exact ⟨p.2, ⟨p, hp, rfl⟩, hx⟩
  have hle : ∀ p ∈ c, p ≤ (A, B) := by
    intro p hp
    exact ⟨fun x hx => (hmemA x).mpr ⟨p, hp, hx⟩, fun x hx => (hmemB x).mpr ⟨p, hp, hx⟩⟩
  refine ⟨(A, B), ⟨?_, ?_, ?_, ?_, ?_⟩, hle⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨p, hp, hxp⟩ := (hmemA x).mp hx
    obtain ⟨q, hq, hxq⟩ := (hmemB x).mp hx'
    obtain ⟨r, hr, hpr, hqr⟩ := hpair p hp q hq
    exact (Submodule.disjoint_def.mp (hc hr).disjoint) x (hpr.1 hxp) (hqr.2 hxq)
  · intro x hx hxa
    obtain ⟨p, hp, hxp⟩ := (hmemA x).mp hx
    exact (hc hp).injA x hxp hxa
  · intro x hx hxa
    obtain ⟨p, hp, hxp⟩ := (hmemB x).mp hx
    exact (hc hp).injB x hxp hxa
  · rw [Submodule.disjoint_def]
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := mem_rmul.mp hz
    obtain ⟨y, hy, hxy⟩ := mem_rmul.mp hz'
    obtain ⟨p, hp, hxp⟩ := (hmemA x).mp hx
    obtain ⟨q, hq, hyq⟩ := (hmemB y).mp hy
    obtain ⟨r, hr, hpr, hqr⟩ := hpair p hp q hq
    refine (Submodule.disjoint_def.mp (hc hr).disjoint_image) (x * a)
      (mem_rmul_of_mem (hpr.1 hxp)) ?_
    exact hxy ▸ mem_rmul_of_mem (hqr.2 hyq)
  · refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [rmul_le_iff]
      intro x hx
      obtain ⟨p, hp, hxp⟩ := (hmemA x).mp hx
      have := (hc hp).sup_image.le (Submodule.mem_sup_left (mem_rmul_of_mem hxp))
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp this
      exact huw ▸ Submodule.add_mem _
        (Submodule.mem_sup_left ((hmemA u).mpr ⟨p, hp, hu⟩))
        (Submodule.mem_sup_right ((hmemB w).mpr ⟨p, hp, hw⟩))
    · rw [rmul_le_iff]
      intro x hx
      obtain ⟨p, hp, hxp⟩ := (hmemB x).mp hx
      have := (hc hp).sup_image.le (Submodule.mem_sup_right (mem_rmul_of_mem hxp))
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp this
      exact huw ▸ Submodule.add_mem _
        (Submodule.mem_sup_left ((hmemA u).mpr ⟨p, hp, hu⟩))
        (Submodule.mem_sup_right ((hmemB w).mpr ⟨p, hp, hw⟩))
    · refine sup_le (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨p, hp, hxp⟩ := (hmemA x).mp hx
        have hxmem : x ∈ rmul p.1 a ⊔ rmul p.2 (a - 1) := by
          rw [(hc hp).sup_image]; exact Submodule.mem_sup_left hxp
        obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hxmem
        obtain ⟨u', hu', rfl⟩ := mem_rmul.mp hu
        obtain ⟨w', hw', rfl⟩ := mem_rmul.mp hw
        exact huw ▸ Submodule.add_mem _
          (Submodule.mem_sup_left (mem_rmul_of_mem ((hmemA u').mpr ⟨p, hp, hu'⟩)))
          (Submodule.mem_sup_right (mem_rmul_of_mem ((hmemB w').mpr ⟨p, hp, hw'⟩)))
      · obtain ⟨p, hp, hxp⟩ := (hmemB x).mp hx
        have hxmem : x ∈ rmul p.1 a ⊔ rmul p.2 (a - 1) := by
          rw [(hc hp).sup_image]; exact Submodule.mem_sup_right hxp
        obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hxmem
        obtain ⟨u', hu', rfl⟩ := mem_rmul.mp hu
        obtain ⟨w', hw', rfl⟩ := mem_rmul.mp hw
        exact huw ▸ Submodule.add_mem _
          (Submodule.mem_sup_left (mem_rmul_of_mem ((hmemA u').mpr ⟨p, hp, hu'⟩)))
          (Submodule.mem_sup_right (mem_rmul_of_mem ((hmemB w').mpr ⟨p, hp, hw'⟩)))

/-! ### Two facts about von Neumann regular rings -/

/-- In a von Neumann regular ring every finitely generated left ideal is a direct summand. -/
theorem exists_isCompl_of_fg (hreg : IsVonNeumannRegular R) {I : Ideal R} (hI : I.FG) :
    ∃ I' : Ideal R, IsCompl I I' := by
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_fg hreg I hI
  exact ⟨_, isCompl_span_singleton_idempotent he⟩

/-- A direct summand of `_R R` is finitely generated (it is `R ∙ e`). -/
theorem fg_of_isCompl {I I' : Ideal R} (h : IsCompl I I') : I.FG := by
  obtain ⟨e, -, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl h
  exact Submodule.fg_span_singleton e

/-- **A von Neumann regular ring is left nonsingular.**  For `x = x * y * x` the left annihilator
of `x` is disjoint from `R ∙ (x * y)`, so an essential `l(x)` forces `x * y = 0`, hence `x = 0`. -/
theorem isLeftNonsingular_of_isVonNeumannRegular (hreg : IsVonNeumannRegular R) :
    IsLeftNonsingular R := by
  intro x hx
  obtain ⟨y, hy⟩ := hreg x
  by_cases hg : x * y = 0
  · have hx0 : x = 0 := by rw [hy, hg, zero_mul]
    exact hx0
  · have hne : (Ideal.span {x * y} : Ideal R) ≠ ⊥ := by
      simpa [Submodule.span_singleton_eq_bot] using hg
    obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hx _ hne)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz2
    rw [smul_eq_mul] at hz1 hz0
    have hz1 : r * (x * y) * x = 0 := by simpa using hz1
    have hrx : r * x = 0 := by
      have : r * (x * y) * x = r * x := by rw [mul_assoc, mul_assoc, ← mul_assoc x y x, ← hy]
      rw [← this, hz1]
    exact absurd (by rw [← mul_assoc, hrx, zero_mul] : r * (x * y) = 0) hz0

/-! ### Step 1 of Theorem 3.7: a clean pair is dominated by one spanning a summand -/

/-- **Step 1 of the paper's Theorem 3.7.**  Any clean pair `(A, B)` is dominated by a clean pair
`(A', B')` whose span is a *direct summand* of `_R R`.

`A'`, `B'` are essential closures of `A`, `B` supplied by C1; they stay disjoint
(`disjoint_of_isEssentialIn`) and their sum is a summand because a finitely generated left ideal
of a regular ring is one.  Injectivity of `u = f - e` transfers from `A ⊕ B` to `A' ⊕ B'` by
essentiality; `u(A' ⊕ B') ⊆ A' ⊕ B'` is the place where left *nonsingularity* is used (the
paper's `f(E) ⊆ E`); and `u` is *onto* `A' ⊕ B'` because its image contains `A ⊕ B`, hence is
essential in `A' ⊕ B'`, while being isomorphic to the summand `A' ⊕ B'` it is a summand by C2 —
and an essential summand is everything. -/
theorem exists_isCleanPair_isCompl (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    {a : R} {A B : Ideal R} (h : IsCleanPair a A B) :
    ∃ A' B' : Ideal R, A ≤ A' ∧ B ≤ B' ∧ IsCleanPair a A' B' ∧
      ∃ Y : Ideal R, IsCompl (A' ⊔ B') Y := by
  obtain ⟨A', ⟨A'', hA'c⟩, hAess⟩ := hcs A
  obtain ⟨B', ⟨B'', hB'c⟩, hBess⟩ := hcs B
  have hdisj : Disjoint A' B' := disjoint_of_isEssentialIn hAess hBess h.disjoint
  have hfg : (A' ⊔ B').FG := Submodule.FG.sup (fg_of_isCompl hA'c) (fg_of_isCompl hB'c)
  obtain ⟨X, hX⟩ := exists_isCompl_of_fg hreg hfg
  have hess : IsEssentialIn (A ⊔ B) (A' ⊔ B') := hAess.sup_disjoint hBess hdisj
  -- injectivity of `u` on `A' ⊕ B'`
  have key : ∀ x ∈ A', ∀ y ∈ B', x * a + y * (a - 1) = 0 → x = 0 ∧ y = 0 := by
    intro x hx y hy hxy
    have hz : x + y = 0 := by
      by_contra hz0
      have hzD : x + y ∈ A' ⊔ B' :=
        Submodule.add_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
      obtain ⟨r, hr0, hrW⟩ := exists_smul_mem_of_isEssentialIn hess hzD hz0
      rw [smul_eq_mul] at hr0 hrW
      obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.mp hrW
      have hrxA : r * x ∈ A' := by simpa [smul_eq_mul] using A'.smul_mem r hx
      have hryB : r * y ∈ B' := by simpa [smul_eq_mul] using B'.smul_mem r hy
      have hdiff : r * x - α = β - r * y := by
        have : r * x + r * y = α + β := by rw [← mul_add]; exact hαβ.symm ▸ rfl
        linear_combination (norm := noncomm_ring) this
      have hmem : r * x - α ∈ A' ⊓ B' := by
        refine ⟨A'.sub_mem hrxA (hAess.le hα), ?_⟩
        rw [hdiff]
        exact B'.sub_mem (hBess.le hβ) hryB
      rw [hdisj.eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
      have hrx : r * x ∈ A := hmem ▸ hα
      have hry : r * y ∈ B := by
        have : r * y = β := by
          have : r * x + r * y = α + β := by rw [← mul_add]; exact hαβ.symm ▸ rfl
          rw [hmem] at this
          exact add_left_cancel this
        exact this ▸ hβ
      have hzero : (r * x) * a + (r * y) * (a - 1) = 0 := by
        rw [mul_assoc, mul_assoc, ← mul_add, hxy, mul_zero]
      obtain ⟨e1, e2⟩ := h.inj hrx hry hzero
      exact hr0 (by rw [mul_add, e1, e2, add_zero])
    have hxmem : x ∈ A' ⊓ B' := ⟨hx, by
      have : x = -y := by rw [eq_neg_iff_add_eq_zero]; exact hz
      rw [this]; exact B'.neg_mem hy⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at hxmem
    refine ⟨hxmem, ?_⟩
    rw [hxmem, zero_add] at hz
    exact hz
  -- `A' ⊕ B'` is `a`-invariant: this is where nonsingularity enters
  have hns : IsLeftNonsingular R := isLeftNonsingular_of_isVonNeumannRegular hreg
  obtain ⟨ε, -, hεD, hεself, hεX⟩ := exists_proj_of_isCompl hX
  have hinvar : ∀ y ∈ A' ⊔ B', y * a ∈ A' ⊔ B' := by
    intro y hy
    have hIess : IsEssential (Submodule.comap (LinearMap.mulRight R y) (A ⊔ B)) := by
      refine isEssential_comap_of_isEssentialIn (LinearMap.mulRight R y) hess (fun r => ?_)
      simpa [smul_eq_mul] using (A' ⊔ B').smul_mem r hy
    have hsub : Submodule.comap (LinearMap.mulRight R y) (A ⊔ B) ≤
        leftAnnihilator {y * a - y * a * ε} := by
      intro r hr
      simp only [Submodule.mem_comap, LinearMap.mulRight_apply] at hr
      have h1 : r * y * a ∈ A ⊔ B := h.rmul_le (mem_rmul_of_mem hr)
      have h2 : r * y * a ∈ A' ⊔ B' := hess.le h1
      have h3 : r * (y * a - y * a * ε) = r * y * a - r * y * a * ε := by noncomm_ring
      simp only [mem_leftAnnihilator_singleton, h3]
      rw [hεself _ h2, sub_self]
    have hz0 := hns _ (IsEssential.mono hsub hIess)
    have : y * a = y * a * ε := by
      have := hz0
      rw [sub_eq_zero] at this
      exact this
    rw [this]
    simpa [smul_eq_mul] using (A' ⊔ B').smul_mem (y * a) hεD
  -- the image of `u`
  have himg_le : rmul A' a ⊔ rmul B' (a - 1) ≤ A' ⊔ B' := by
    refine sup_le ?_ ?_
    · rw [rmul_le_iff]
      exact fun x hx => hinvar x (Submodule.mem_sup_left hx)
    · rw [rmul_le_iff]
      intro x hx
      have h1 : x * (a - 1) = x * a - x := by noncomm_ring
      rw [h1]
      exact Submodule.sub_mem _ (hinvar x (Submodule.mem_sup_right hx))
        (Submodule.mem_sup_right hx)
  have himg_ge : A ⊔ B ≤ rmul A' a ⊔ rmul B' (a - 1) := by
    rw [← h.sup_image]
    exact sup_le_sup (rmul_mono hAess.le a) (rmul_mono hBess.le (a - 1))
  have hessimg : IsEssentialIn (rmul A' a ⊔ rmul B' (a - 1)) (A' ⊔ B') :=
    hess.mono_left himg_ge himg_le
  -- the two projections of `_R R = A' ⊕ B' ⊕ X`
  have hsplit : ∀ P Q : Ideal R, Disjoint P Q → P ⊔ Q = A' ⊔ B' → IsCompl P (Q ⊔ X) := by
    intro P Q hPQ hPQD
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxP hxQX
      obtain ⟨b, hb, n, hn, rfl⟩ := Submodule.mem_sup.mp hxQX
      have hbD : b ∈ A' ⊔ B' := hPQD ▸ Submodule.mem_sup_right hb
      have hxD : b + n ∈ A' ⊔ B' := hPQD ▸ Submodule.mem_sup_left hxP
      have hnD : n ∈ A' ⊔ B' := by
        have := (A' ⊔ B').sub_mem hxD hbD
        simpa using this
      have hn0 : n = 0 := (Submodule.disjoint_def.mp hX.disjoint) n hnD hn
      rw [hn0, add_zero] at hxP ⊢
      exact (Submodule.disjoint_def.mp hPQ) b hxP hb
    · rw [codisjoint_iff, ← sup_assoc, hPQD]
      exact hX.sup_eq_top
  obtain ⟨δ₁, -, -, hδ₁self, hδ₁zero⟩ := exists_proj_of_isCompl (hsplit A' B' hdisj rfl)
  obtain ⟨δ₂, -, -, hδ₂self, hδ₂zero⟩ :=
    exists_proj_of_isCompl (hsplit B' A' hdisj.symm (by rw [sup_comm]))
  have hproj : ∀ x ∈ A' ⊔ B', x * δ₁ ∈ A' ∧ x * δ₂ ∈ B' ∧ x * δ₁ + x * δ₂ = x := by
    intro x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    have e1 : (x₁ + x₂) * δ₁ = x₁ := by
      rw [add_mul, hδ₁self x₁ hx₁, hδ₁zero x₂ (Submodule.mem_sup_left hx₂), add_zero]
    have e2 : (x₁ + x₂) * δ₂ = x₂ := by
      rw [add_mul, hδ₂zero x₁ (Submodule.mem_sup_left hx₁), hδ₂self x₂ hx₂, zero_add]
    exact ⟨by rw [e1]; exact hx₁, by rw [e2]; exact hx₂, by rw [e1, e2]⟩
  have hcapp : ∀ x : R, x * (δ₁ * a + δ₂ * (a - 1)) = (x * δ₁) * a + (x * δ₂) * (a - 1) := by
    intro x; noncomm_ring
  have hinjc : ∀ x ∈ A' ⊔ B', x * (δ₁ * a + δ₂ * (a - 1)) = 0 → x = 0 := by
    intro x hx hxc
    obtain ⟨h1, h2, h3⟩ := hproj x hx
    rw [hcapp x] at hxc
    obtain ⟨e1, e2⟩ := key _ h1 _ h2 hxc
    rw [← h3, e1, e2, add_zero]
  have hrange : rmul (A' ⊔ B') (δ₁ * a + δ₂ * (a - 1)) = rmul A' a ⊔ rmul B' (a - 1) := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rw [rmul_le_iff]
      intro x hx
      obtain ⟨h1, h2, -⟩ := hproj x hx
      rw [hcapp x]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (mem_rmul_of_mem h1))
        (Submodule.mem_sup_right (mem_rmul_of_mem h2))
    · rw [rmul_le_iff]
      intro x hx
      have hxD : x ∈ A' ⊔ B' := Submodule.mem_sup_left hx
      have : x * (δ₁ * a + δ₂ * (a - 1)) = x * a := by
        rw [hcapp x, hδ₁self x hx, hδ₂zero x (Submodule.mem_sup_left hx), zero_mul, add_zero]
      rw [← this]
      exact mem_rmul_of_mem hxD
    · rw [rmul_le_iff]
      intro x hx
      have hxD : x ∈ A' ⊔ B' := Submodule.mem_sup_right hx
      have : x * (δ₁ * a + δ₂ * (a - 1)) = x * (a - 1) := by
        rw [hcapp x, hδ₂self x hx, hδ₁zero x (Submodule.mem_sup_left hx), zero_mul, zero_add]
      rw [← this]
      exact mem_rmul_of_mem hxD
  -- C2: the image is a summand, and an essential summand is everything
  have hiso : Nonempty (↥(rmul A' a ⊔ rmul B' (a - 1)) ≃ₗ[R] ↥(A' ⊔ B' : Ideal R)) := by
    set g : ↥(A' ⊔ B' : Ideal R) →ₗ[R] R :=
      (LinearMap.mulRight R (δ₁ * a + δ₂ * (a - 1))).domRestrict (A' ⊔ B') with hg
    have hginj : Function.Injective g := by
      intro u v huv
      have huv' : (u : R) * (δ₁ * a + δ₂ * (a - 1)) = (v : R) * (δ₁ * a + δ₂ * (a - 1)) := huv
      have hd : ((u : R) - v) * (δ₁ * a + δ₂ * (a - 1)) = 0 := by
        rw [sub_mul, huv', sub_self]
      exact Subtype.ext (sub_eq_zero.mp (hinjc _ ((A' ⊔ B').sub_mem u.property v.property) hd))
    have hrg : LinearMap.range g = rmul A' a ⊔ rmul B' (a - 1) := by
      rw [hg, LinearMap.range_domRestrict]
      exact hrange
    exact ⟨(LinearEquiv.ofEq _ _ hrg.symm).trans (LinearEquiv.ofInjective g hginj).symm⟩
  obtain ⟨Y, hY⟩ :=
    isC2Ring_of_isVonNeumannRegular hreg (rmul A' a ⊔ rmul B' (a - 1)) (A' ⊔ B') ⟨X, hX⟩ hiso
  have hImD : rmul A' a ⊔ rmul B' (a - 1) = A' ⊔ B' := by
    have h1 : Y ⊓ (A' ⊔ B') = ⊥ := by
      by_contra h0
      refine hessimg.2 (Y ⊓ (A' ⊔ B')) inf_le_right h0 ?_
      have hle2 : (rmul A' a ⊔ rmul B' (a - 1)) ⊓ (Y ⊓ (A' ⊔ B')) ≤
          (rmul A' a ⊔ rmul B' (a - 1)) ⊓ Y := inf_le_inf_left _ inf_le_left
      rw [hY.inf_eq_bot] at hle2
      exact le_bot_iff.mp hle2
    have h2 := sup_inf_assoc_of_le (α := Ideal R) Y himg_le
    rw [hY.sup_eq_top, top_inf_eq, h1, sup_bot_eq] at h2
    exact h2.symm
  refine ⟨A', B', hAess.le, hBess.le, ⟨hdisj, ?_, ?_, ?_, hImD⟩, X, hX⟩
  · intro x hx hxa
    exact (key x hx 0 (Submodule.zero_mem _) (by rw [hxa, zero_mul, add_zero])).1
  · intro y hy hya
    exact (key 0 (Submodule.zero_mem _) y hy (by rw [hya, zero_mul, zero_add])).2
  · rw [Submodule.disjoint_def]
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := mem_rmul.mp hz
    obtain ⟨y, hy, hxy⟩ := mem_rmul.mp hz'
    have hzero : x * a + (-y) * (a - 1) = 0 := by
      rw [neg_mul, hxy]; abel
    obtain ⟨e1, -⟩ := key x hx (-y) (B'.neg_mem hy) hzero
    rw [e1, zero_mul]

/-! ### Coefficient calculus for the shift construction

Step 3 of the paper builds, inside `R`, a copy of the module `L = ⊕ᵢ V` on which `·a` acts as the
forward shift, and splits it using the paper's Lemma 3.1.  We do this with explicit coefficient
sequences: an element of `L` is `∑ₘ (pₘ · v a²ᵐ + qₘ · v a²ᵐ⁺¹)`, with the even and odd
coefficients kept apart because the idempotent of Lemma 3.1 is defined by parity. -/

section Shift

variable {R : Type u} [Ring R]

/-- A coefficient sequence shifted up by one index. -/
def shiftSeq (q : ℕ → R) : ℕ → R
  | 0 => 0
  | (m + 1) => q m

/-- The discrete difference of a coefficient sequence; `diffSeq q` is the even half of the
coefficient sequence of the paper's idempotent kernel (`Ker e`). -/
def diffSeq (q : ℕ → R) : ℕ → R
  | 0 => q 0
  | (m + 1) => q (m + 1) - q m

@[simp] theorem shiftSeq_zero (q : ℕ → R) : shiftSeq q 0 = 0 := rfl
@[simp] theorem shiftSeq_succ (q : ℕ → R) (m : ℕ) : shiftSeq q (m + 1) = q m := rfl
@[simp] theorem diffSeq_zero (q : ℕ → R) : diffSeq q 0 = q 0 := rfl
@[simp] theorem diffSeq_succ (q : ℕ → R) (m : ℕ) : diffSeq q (m + 1) = q (m + 1) - q m := rfl

/-- `shiftSum v a p q n = ∑_{m<n} (pₘ · v a²ᵐ + qₘ · v a²ᵐ⁺¹)`. -/
def shiftSum (v a : R) (p q : ℕ → R) (n : ℕ) : R :=
  ∑ m ∈ Finset.range n, (p m * (v * a ^ (2 * m)) + q m * (v * a ^ (2 * m + 1)))

variable (v a : R)

@[simp] theorem shiftSum_zero (p q : ℕ → R) : shiftSum v a p q 0 = 0 := by simp [shiftSum]

theorem shiftSum_succ (p q : ℕ → R) (n : ℕ) :
    shiftSum v a p q (n + 1)
      = shiftSum v a p q n + (p n * (v * a ^ (2 * n)) + q n * (v * a ^ (2 * n + 1))) := by
  simp [shiftSum, Finset.sum_range_succ]

theorem shiftSum_pad {p q : ℕ → R} {n : ℕ} (hp : ∀ i, n ≤ i → p i = 0)
    (hq : ∀ i, n ≤ i → q i = 0) : ∀ N, n ≤ N → shiftSum v a p q N = shiftSum v a p q n := by
  intro N
  induction N with
  | zero => intro h; have : n = 0 := Nat.le_zero.mp h; rw [this]
  | succ k ih =>
    intro h
    rcases Nat.lt_or_ge k n with hk | hk
    · have : n = k + 1 := by omega
      rw [this]
    · rw [shiftSum_succ, hp k hk, hq k hk, ih hk]
      simp

theorem shiftSum_congr {p q p' q' : ℕ → R} (hp : ∀ m, p m = p' m) (hq : ∀ m, q m = q' m)
    (n : ℕ) : shiftSum v a p q n = shiftSum v a p' q' n := by
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hp m, hq m]

theorem shiftSum_add {p q p' q' P Q : ℕ → R} (hP : ∀ m, P m = p m + p' m)
    (hQ : ∀ m, Q m = q m + q' m) (n : ℕ) :
    shiftSum v a P Q n = shiftSum v a p q n + shiftSum v a p' q' n := by
  simp only [shiftSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hP m, hQ m]
  noncomm_ring

theorem shiftSum_smul (r : R) {p q P Q : ℕ → R} (hP : ∀ m, P m = r * p m)
    (hQ : ∀ m, Q m = r * q m) (n : ℕ) :
    shiftSum v a P Q n = r * shiftSum v a p q n := by
  simp only [shiftSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hP m, hQ m]
  noncomm_ring

theorem shiftSum_eq_zero {p q : ℕ → R} (hp : ∀ m, p m * v = 0) (hq : ∀ m, q m * v = 0)
    (n : ℕ) : shiftSum v a p q n = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  have h1 : p m * (v * a ^ (2 * m)) = p m * v * a ^ (2 * m) := by rw [mul_assoc]
  have h2 : q m * (v * a ^ (2 * m + 1)) = q m * v * a ^ (2 * m + 1) := by rw [mul_assoc]
  rw [h1, h2, hp m, hq m, zero_mul, zero_mul, add_zero]

/-- Peeling the lowest two coefficients off a shift sum: everything above them is divisible by
`a²`. -/
theorem shiftSum_peel (p q : ℕ → R) (n : ℕ) :
    shiftSum v a p q (n + 1)
      = shiftSum v a (fun i => p (i + 1)) (fun i => q (i + 1)) n * (a * a)
        + p 0 * v + q 0 * (v * a) := by
  have hterm : ∀ m : ℕ, p (m + 1) * (v * a ^ (2 * (m + 1)))
      + q (m + 1) * (v * a ^ (2 * (m + 1) + 1))
      = (p (m + 1) * (v * a ^ (2 * m)) + q (m + 1) * (v * a ^ (2 * m + 1))) * (a * a) := by
    intro m
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [h1]
    simp only [pow_succ]
    noncomm_ring
  rw [shiftSum, Finset.sum_range_succ']
  rw [Finset.sum_congr rfl (fun m _ => hterm m), ← Finset.sum_mul]
  simp only [Nat.mul_zero, pow_zero, mul_one, Nat.zero_add, pow_one, shiftSum]
  noncomm_ring

/-- Right multiplication by `a` shifts the coefficient sequence: `(∑ pₘ v a²ᵐ + qₘ v a²ᵐ⁺¹)·a`
has even coefficients `shiftSeq q` and odd coefficients `p`. -/
theorem shiftSum_mul_a (p q : ℕ → R) (n : ℕ) :
    shiftSum v a p q n * a + p n * (v * a ^ (2 * n + 1))
      = shiftSum v a (shiftSeq q) p (n + 1) := by
  induction n with
  | zero => simp [shiftSum]
  | succ k ih =>
    rw [shiftSum_succ v a p q k, add_mul, add_mul]
    rw [shiftSum_succ v a (shiftSeq q) p (k + 1)]
    have e1 : p k * (v * a ^ (2 * k)) * a = p k * (v * a ^ (2 * k + 1)) := by
      rw [pow_succ]; noncomm_ring
    have e2 : q k * (v * a ^ (2 * k + 1)) * a = q k * (v * a ^ (2 * (k + 1))) := by
      have : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      rw [this, pow_succ]; noncomm_ring
    rw [e1, e2]
    rw [← ih]
    simp only [shiftSeq_succ]
    abel

/-- **Claim 1 of Step 3 (independence).**  If a finite shift sum lies in `W`, every coefficient
kills `v` — so the sum is `0`.  The proof peels the two lowest coefficients (`shiftSum_peel`),
uses disjointness of `R ∙ v` from `W ⊕ X·a` twice and divides twice by `a` with Lemma 3.5(B). -/
theorem shiftSum_coeff_mul_eq_zero {v a : R} {W N : Ideal R}
    (hWN : W ≤ N) (hRaN : ∀ m : R, m * a ∈ N) (hv : ∀ r : R, r * v ∈ N → r * v = 0)
    (hWa : ∀ m : R, m * a ∈ W → m ∈ W) :
    ∀ (n : ℕ) (p q : ℕ → R), (∀ i, n ≤ i → p i = 0) → (∀ i, n ≤ i → q i = 0) →
      shiftSum v a p q n ∈ W → ∀ m, p m * v = 0 ∧ q m * v = 0 := by
  intro n
  induction n with
  | zero =>
    intro p q hp hq _ m
    rw [hp m (Nat.zero_le m), hq m (Nat.zero_le m), zero_mul]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro p q hp hq hmem m
    set T := shiftSum v a (fun i => p (i + 1)) (fun i => q (i + 1)) k with hT
    have hpeel : shiftSum v a p q (k + 1) = (T * a + q 0 * v) * a + p 0 * v := by
      rw [hT, shiftSum_peel]
      noncomm_ring
    have hp0 : p 0 * v = 0 := by
      refine hv _ ?_
      have h1 : p 0 * v = shiftSum v a p q (k + 1) - (T * a + q 0 * v) * a := by
        rw [hpeel]; abel
      rw [h1]
      exact N.sub_mem (hWN hmem) (hRaN _)
    have hTW : T * a + q 0 * v ∈ W := by
      refine hWa _ ?_
      have h2 : (T * a + q 0 * v) * a = shiftSum v a p q (k + 1) := by
        rw [hpeel, hp0, add_zero]
      rw [h2]; exact hmem
    have hq0 : q 0 * v = 0 := by
      refine hv _ ?_
      have h3 : q 0 * v = (T * a + q 0 * v) - T * a := by abel
      rw [h3]
      exact N.sub_mem (hWN hTW) (hRaN _)
    have hTW' : T ∈ W := by
      refine hWa _ ?_
      have h4 : T * a = T * a + q 0 * v := by rw [hq0, add_zero]
      rw [h4]; exact hTW
    have hrec := ih (fun i => p (i + 1)) (fun i => q (i + 1))
      (fun i hi => hp (i + 1) (by omega)) (fun i hi => hq (i + 1) (by omega)) hTW'
    cases m with
    | zero => exact ⟨hp0, hq0⟩
    | succ j => exact hrec j

/-! ### The two halves of the shift module -/

theorem diffSeq_add (q q' : ℕ → R) (m : ℕ) :
    diffSeq (fun i => q i + q' i) m = diffSeq q m + diffSeq q' m := by
  cases m with
  | zero => simp
  | succ j => simp only [diffSeq_succ]; abel

theorem diffSeq_smul (c : R) (q : ℕ → R) (m : ℕ) :
    diffSeq (fun i => c * q i) m = c * diffSeq q m := by
  cases m with
  | zero => simp
  | succ j => simp only [diffSeq_succ, mul_sub]

theorem diffSeq_zero_fun (m : ℕ) : diffSeq (0 : ℕ → R) m = 0 := by
  cases m with
  | zero => rfl
  | succ j => simp

theorem diffSeq_vanish {q : ℕ → R} {n : ℕ} (hq : ∀ i, n ≤ i → q i = 0) :
    ∀ i, n + 1 ≤ i → diffSeq q i = 0 := by
  intro i hi
  cases i with
  | zero => omega
  | succ j =>
    rw [diffSeq_succ, hq (j + 1) (by omega), hq j (by omega), sub_zero]

/-- The **even half** `B_L` of the shift module: all `∑ₘ pₘ · v a²ᵐ`.  In the paper's Lemma 3.1
this is the image of the idempotent `e`. -/
def shiftIdealB (v a : R) : Ideal R where
  carrier := {x | ∃ (n : ℕ) (p : ℕ → R), (∀ i, n ≤ i → p i = 0) ∧ x = shiftSum v a p 0 n}
  zero_mem' := ⟨0, 0, fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨n, p, hp, rfl⟩ ⟨n', p', hp', rfl⟩
    refine ⟨max n n', fun m => p m + p' m, fun i hi => ?_, ?_⟩
    · change p i + p' i = 0
      rw [hp i (le_trans (le_max_left _ _) hi), hp' i (le_trans (le_max_right _ _) hi), add_zero]
    · rw [shiftSum_add v a (p := p) (q := 0) (p' := p') (q' := 0) (fun m => rfl)
        (fun m => by simp) (max n n'),
        shiftSum_pad v a (p := p) (q := 0) hp (fun i _ => rfl) _ (le_max_left n n'),
        shiftSum_pad v a (p := p') (q := 0) hp' (fun i _ => rfl) _ (le_max_right n n')]
  smul_mem' := by
    rintro c x ⟨n, p, hp, rfl⟩
    refine ⟨n, fun m => c * p m, fun i hi => ?_, ?_⟩
    · change c * p i = 0
      rw [hp i hi, mul_zero]
    · rw [shiftSum_smul v a c (p := p) (q := 0) (fun m => rfl) (fun m => by simp) n]
      rfl

/-- The **alternating half** `A_L` of the shift module: the elements whose even coefficients are
the discrete differences of the odd ones.  In the paper's Lemma 3.1 this is the kernel of the
idempotent `e`, spanned by `v a²ᵐ (1 + a - a²)`. -/
def shiftIdealA (v a : R) : Ideal R where
  carrier := {x | ∃ (n : ℕ) (q : ℕ → R), (∀ i, n ≤ i → q i = 0) ∧
      x = shiftSum v a (diffSeq q) q (n + 1)}
  zero_mem' := ⟨0, 0, fun _ _ => rfl, by
    rw [shiftSum_congr v a (p' := 0) (q' := 0) diffSeq_zero_fun (fun m => rfl)]
    exact (shiftSum_eq_zero v a (fun m => by simp) (fun m => by simp) 1).symm⟩
  add_mem' := by
    rintro x y ⟨n, q, hq, rfl⟩ ⟨n', q', hq', rfl⟩
    refine ⟨max n n', fun m => q m + q' m, fun i hi => ?_, ?_⟩
    · change q i + q' i = 0
      rw [hq i (le_trans (le_max_left _ _) hi), hq' i (le_trans (le_max_right _ _) hi), add_zero]
    · rw [shiftSum_add v a (p := diffSeq q) (q := q) (p' := diffSeq q') (q' := q')
        (fun m => diffSeq_add q q' m) (fun m => rfl) (max n n' + 1),
        shiftSum_pad v a (p := diffSeq q) (q := q) (diffSeq_vanish hq)
          (fun i hi => hq i (by omega)) (max n n' + 1) (by omega),
        shiftSum_pad v a (p := diffSeq q') (q := q') (diffSeq_vanish hq')
          (fun i hi => hq' i (by omega)) (max n n' + 1) (by omega)]
  smul_mem' := by
    rintro c x ⟨n, q, hq, rfl⟩
    refine ⟨n, fun m => c * q m, fun i hi => ?_, ?_⟩
    · change c * q i = 0
      rw [hq i hi, mul_zero]
    · rw [shiftSum_smul v a c (p := diffSeq q) (q := q) (fun m => diffSeq_smul c q m)
        (fun m => rfl) (n + 1)]
      rfl

theorem shiftSum_sub {p q p' q' P Q : ℕ → R} (hP : ∀ m, P m = p m - p' m)
    (hQ : ∀ m, Q m = q m - q' m) (n : ℕ) :
    shiftSum v a P Q n = shiftSum v a p q n - shiftSum v a p' q' n := by
  simp only [shiftSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hP m, hQ m]
  noncomm_ring

theorem shiftSum_mul_a' {p q : ℕ → R} {n : ℕ} (hp : ∀ i, n ≤ i → p i = 0) :
    shiftSum v a p q n * a = shiftSum v a (shiftSeq q) p (n + 1) := by
  have h := shiftSum_mul_a v a p q n
  rw [hp n (le_refl n), zero_mul, add_zero] at h
  exact h

theorem shiftSum_mul_sub_one {p q : ℕ → R} {n : ℕ} (hp : ∀ i, n ≤ i → p i = 0)
    (hq : ∀ i, n ≤ i → q i = 0) :
    shiftSum v a p q n * (a - 1)
      = shiftSum v a (fun m => shiftSeq q m - p m) (fun m => p m - q m) (n + 1) := by
  rw [mul_sub, mul_one, shiftSum_mul_a' v a hp,
    shiftSum_sub v a (p := shiftSeq q) (q := p) (p' := p) (q' := q) (fun m => rfl)
      (fun m => rfl) (n + 1),
    shiftSum_pad v a hp hq (n + 1) (by omega)]

/-- **Every shift sum splits into its `A_L` and `B_L` parts** — the paper's decomposition
`L = Ker e ⊕ Im e`. -/
theorem shiftSum_mem_sup {p q : ℕ → R} {n : ℕ} (hp : ∀ i, n ≤ i → p i = 0)
    (hq : ∀ i, n ≤ i → q i = 0) :
    shiftSum v a p q n ∈ shiftIdealA v a ⊔ shiftIdealB v a := by
  have hmemA : shiftSum v a (diffSeq q) q (n + 1) ∈ shiftIdealA v a := ⟨n, q, hq, rfl⟩
  have hmemB : shiftSum v a (fun m => p m - diffSeq q m) 0 (n + 1) ∈ shiftIdealB v a :=
    ⟨n + 1, fun m => p m - diffSeq q m, fun i hi => by
      change p i - diffSeq q i = 0
      rw [hp i (by omega), diffSeq_vanish hq i hi, sub_zero], rfl⟩
  have hsum : shiftSum v a p q n
      = shiftSum v a (diffSeq q) q (n + 1)
        + shiftSum v a (fun m => p m - diffSeq q m) 0 (n + 1) := by
    rw [← shiftSum_add v a (p := diffSeq q) (q := q) (p' := fun m => p m - diffSeq q m)
      (q' := 0) (P := p) (Q := q) (fun m => by abel) (fun m => by simp) (n + 1),
      shiftSum_pad v a hp hq (n + 1) (by omega)]
  rw [hsum]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hmemA) (Submodule.mem_sup_right hmemB)

/-- Conversely every element of `A_L ⊕ B_L` is a shift sum. -/
theorem exists_shiftSum_of_mem_sup {x : R} (hx : x ∈ shiftIdealA v a ⊔ shiftIdealB v a) :
    ∃ (n : ℕ) (p q : ℕ → R), (∀ i, n ≤ i → p i = 0) ∧ (∀ i, n ≤ i → q i = 0) ∧
      x = shiftSum v a p q n := by
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨n₁, q, hq, rfl⟩ := hx₁
  obtain ⟨n₂, p, hp, rfl⟩ := hx₂
  refine ⟨max (n₁ + 1) n₂, fun m => diffSeq q m + p m, q, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · change diffSeq q i + p i = 0
    rw [diffSeq_vanish hq i (le_trans (le_max_left _ _) hi),
      hp i (le_trans (le_max_right _ _) hi), add_zero]
  · exact hq i (by omega)
  · rw [shiftSum_add v a (p := diffSeq q) (q := q) (p' := p) (q' := 0) (fun m => rfl)
      (fun m => by simp) (max (n₁ + 1) n₂),
    shiftSum_pad v a (p := diffSeq q) (q := q) (diffSeq_vanish hq)
      (fun i hi => hq i (by omega)) _ (le_max_left (n₁ + 1) n₂),
    shiftSum_pad v a (p := p) (q := 0) hp (fun i _ => rfl) _ (le_max_right (n₁ + 1) n₂)]

theorem mem_shiftIdealB_iff {v a x : R} :
    x ∈ shiftIdealB v a ↔ ∃ (n : ℕ) (p : ℕ → R), (∀ i, n ≤ i → p i = 0) ∧
      x = shiftSum v a p 0 n := Iff.rfl

theorem mem_shiftIdealA_iff {v a x : R} :
    x ∈ shiftIdealA v a ↔ ∃ (n : ℕ) (q : ℕ → R), (∀ i, n ≤ i → q i = 0) ∧
      x = shiftSum v a (diffSeq q) q (n + 1) := Iff.rfl

theorem shiftSeq_zero_fun (m : ℕ) : shiftSeq (0 : ℕ → R) m = 0 := by
  cases m with
  | zero => rfl
  | succ j => rfl

theorem shiftSeq_vanish {q : ℕ → R} {n : ℕ} (hq : ∀ i, n ≤ i → q i = 0) :
    ∀ i, n + 1 ≤ i → shiftSeq q i = 0 := by
  intro i hi
  cases i with
  | zero => omega
  | succ j => rw [shiftSeq_succ]; exact hq j (by omega)

/-- The independence property of the shift family `v aⁱ` over the left ideal `W`. -/
def ShiftIndep (v a : R) (W : Ideal R) : Prop :=
  ∀ (n : ℕ) (p q : ℕ → R), (∀ i, n ≤ i → p i = 0) → (∀ i, n ≤ i → q i = 0) →
    shiftSum v a p q n ∈ W → ∀ m, p m * v = 0 ∧ q m * v = 0

variable {W : Ideal R}

/-- `W` meets the shift module trivially. -/
theorem shift_eq_zero_of_mem_W (hind : ShiftIndep v a W) {x : R} (hxW : x ∈ W)
    (hx : x ∈ shiftIdealA v a ⊔ shiftIdealB v a) : x = 0 := by
  obtain ⟨n, p, q, hp, hq, rfl⟩ := exists_shiftSum_of_mem_sup v a hx
  have h := hind n p q hp hq hxW
  exact shiftSum_eq_zero v a (fun m => (h m).1) (fun m => (h m).2) n

/-- `A_L ⊓ B_L = ⊥`. -/
theorem shiftIdeal_disjoint (hind : ShiftIndep v a W) :
    Disjoint (shiftIdealA v a) (shiftIdealB v a) := by
  rw [Submodule.disjoint_def]
  rintro x ⟨n, q, hq, rfl⟩ ⟨n', p, hp, hx⟩
  set N := max (n + 1) n' with hN
  have hdvan : ∀ i, N ≤ i → diffSeq q i - p i = 0 := fun i hi => by
    rw [diffSeq_vanish hq i (le_trans (le_max_left _ _) hi),
      hp i (le_trans (le_max_right _ _) hi), sub_zero]
  have hqvan : ∀ i, N ≤ i → q i - (0 : ℕ → R) i = 0 := fun i hi => by
    rw [hq i (by omega)]; simp
  have hzero : shiftSum v a (fun m => diffSeq q m - p m) (fun m => q m - (0 : ℕ → R) m) N = 0 := by
    rw [shiftSum_sub v a (p := diffSeq q) (q := q) (p' := p) (q' := 0) (fun m => rfl)
      (fun m => rfl) N,
      shiftSum_pad v a (p := diffSeq q) (q := q) (diffSeq_vanish hq)
        (fun i hi => hq i (by omega)) N (le_max_left _ _),
      shiftSum_pad v a (p := p) (q := 0) hp (fun i _ => rfl) N (le_max_right _ _), ← hx, sub_self]
  have h := hind N _ _ hdvan hqvan (by rw [hzero]; exact W.zero_mem)
  have hqv : ∀ m, q m * v = 0 := by
    intro m
    have := (h m).2
    simpa using this
  refine shiftSum_eq_zero v a (fun m => ?_) hqv (n + 1)
  cases m with
  | zero => rw [diffSeq_zero]; exact hqv 0
  | succ j => rw [diffSeq_succ, sub_mul, hqv (j + 1), hqv j, sub_zero]

/-- `·a` is injective on `A_L`. -/
theorem shiftIdealA_mul_inj (hind : ShiftIndep v a W) {x : R} (hx : x ∈ shiftIdealA v a)
    (hxa : x * a = 0) : x = 0 := by
  obtain ⟨n, q, hq, rfl⟩ := hx
  rw [shiftSum_mul_a' v a (diffSeq_vanish hq)] at hxa
  have h := hind (n + 2) (shiftSeq q) (diffSeq q) ((fun i hi => shiftSeq_vanish hq i (by omega)))
    (fun i hi => diffSeq_vanish hq i (by omega)) (by rw [hxa]; exact W.zero_mem)
  refine shiftSum_eq_zero v a (fun m => (h m).2) (fun m => ?_) (n + 1)
  have := (h (m + 1)).1
  rwa [shiftSeq_succ] at this

/-- `·(a-1)` is injective on `B_L`. -/
theorem shiftIdealB_mul_inj (hind : ShiftIndep v a W) {x : R} (hx : x ∈ shiftIdealB v a)
    (hxa : x * (a - 1) = 0) : x = 0 := by
  obtain ⟨n, p, hp, rfl⟩ := hx
  rw [shiftSum_mul_sub_one v a (q := 0) hp (fun i _ => rfl)] at hxa
  have h := hind (n + 1) (fun m => shiftSeq (0 : ℕ → R) m - p m)
    (fun m => p m - (0 : ℕ → R) m)
    (fun i hi => by
      rw [shiftSeq_zero_fun, hp i (by omega), sub_zero])
    (fun i hi => by
      rw [hp i (by omega)]; simp)
    (by rw [hxa]; exact W.zero_mem)
  refine shiftSum_eq_zero v a (fun m => ?_) (fun m => by simp) n
  have h2 := (h m).2
  change (p m - (0 : ℕ → R) m) * v = 0 at h2
  simpa using h2

/-- `A_L·a ⊓ B_L·(a-1) = ⊥`. -/
theorem shiftIdeal_disjoint_image (hind : ShiftIndep v a W) :
    Disjoint (rmul (shiftIdealA v a) a) (rmul (shiftIdealB v a) (a - 1)) := by
  rw [Submodule.disjoint_def]
  intro z hz hz'
  obtain ⟨x, hxA, rfl⟩ := mem_rmul.mp hz
  obtain ⟨y, hyB, hyz⟩ := mem_rmul.mp hz'
  obtain ⟨n, q, hq, rfl⟩ := hxA
  obtain ⟨n', p, hp, rfl⟩ := hyB
  rw [shiftSum_mul_a' v a (diffSeq_vanish hq)]
  rw [shiftSum_mul_a' v a (diffSeq_vanish hq)] at hyz
  rw [shiftSum_mul_sub_one v a (q := 0) hp (fun i _ => rfl)] at hyz
  set N := max (n + 2) (n' + 1) with hN
  have hvan1 : ∀ i, N ≤ i → shiftSeq q i - (shiftSeq (0 : ℕ → R) i - p i) = 0 := by
    intro i hi
    rw [(fun i hi => shiftSeq_vanish hq i (by omega)) i (by omega), shiftSeq_zero_fun,
      hp i (by omega)]
    simp
  have hvan2 : ∀ i, N ≤ i → diffSeq q i - (p i - (0 : ℕ → R) i) = 0 := by
    intro i hi
    rw [diffSeq_vanish hq i (by omega), hp i (by omega)]
    simp
  have hzero : shiftSum v a (fun m => shiftSeq q m - (shiftSeq (0 : ℕ → R) m - p m))
      (fun m => diffSeq q m - (p m - (0 : ℕ → R) m)) N = 0 := by
    rw [shiftSum_sub v a (p := shiftSeq q) (q := diffSeq q)
      (p' := fun m => shiftSeq (0 : ℕ → R) m - p m) (q' := fun m => p m - (0 : ℕ → R) m)
      (fun m => rfl) (fun m => rfl) N,
      shiftSum_pad v a (p := shiftSeq q) (q := diffSeq q)
        ((fun i hi => shiftSeq_vanish hq i (by omega))) (fun i hi => diffSeq_vanish hq i (by
          omega)) N
        (le_max_left _ _),
      shiftSum_pad v a (p := fun m => shiftSeq (0 : ℕ → R) m - p m)
        (q := fun m => p m - (0 : ℕ → R) m)
        (fun i hi => by rw [shiftSeq_zero_fun, hp i (by omega)]; simp)
        (fun i hi => by rw [hp i (by omega)]; simp) N (le_max_right _ _), ← hyz, sub_self]
  have h := hind N _ _ hvan1 hvan2 (by rw [hzero]; exact W.zero_mem)
  have key : ∀ m, q m * v = 0 ∧ p m * v = 0 := by
    intro m
    induction m with
    | zero =>
      have h1 := (h 0).1
      have h2 := (h 0).2
      rw [shiftSeq_zero, shiftSeq_zero_fun] at h1
      have hp0 : p 0 * v = 0 := by
        have : (0 - (0 - p 0)) * v = 0 := h1
        simpa using this
      rw [diffSeq_zero] at h2
      have hq0 : q 0 * v = 0 := by
        have h3 : (q 0 - (p 0 - 0)) * v = 0 := h2
        rw [sub_zero, sub_mul, hp0, sub_zero] at h3
        exact h3
      exact ⟨hq0, hp0⟩
    | succ j ih =>
      have h1 := (h (j + 1)).1
      have h2 := (h (j + 1)).2
      rw [shiftSeq_succ, shiftSeq_zero_fun] at h1
      have hpj : p (j + 1) * v = 0 := by
        have h3 : (q j - (0 - p (j + 1))) * v = 0 := h1
        rw [zero_sub, sub_neg_eq_add, add_mul, ih.1, zero_add] at h3
        exact h3
      rw [diffSeq_succ] at h2
      have hqj : q (j + 1) * v = 0 := by
        have h4 : (q (j + 1) - q j - (p (j + 1) - 0)) * v = 0 := h2
        rw [sub_zero, sub_mul, sub_mul, ih.1, hpj, sub_zero, sub_zero] at h4
        exact h4
      exact ⟨hqj, hpj⟩
  have hxzero : shiftSum v a (shiftSeq q) (diffSeq q) (n + 2) = 0 := by
    refine shiftSum_eq_zero v a (fun m => ?_) (fun m => ?_) (n + 2)
    · cases m with
      | zero => rw [shiftSeq_zero, zero_mul]
      | succ j => rw [shiftSeq_succ]; exact (key j).1
    · cases m with
      | zero => rw [diffSeq_zero]; exact (key 0).1
      | succ j => rw [diffSeq_succ, sub_mul, (key (j + 1)).1, (key j).1, sub_zero]
  exact hxzero

/-- `A_L·a ⊕ B_L·(a-1) = A_L ⊕ B_L`: the paper's `u = f - e` is *onto* the shift module. -/
theorem shiftIdeal_sup_image :
    rmul (shiftIdealA v a) a ⊔ rmul (shiftIdealB v a) (a - 1)
      = shiftIdealA v a ⊔ shiftIdealB v a := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [rmul_le_iff]
    rintro x ⟨n, q, hq, rfl⟩
    rw [shiftSum_mul_a' v a (diffSeq_vanish hq)]
    exact shiftSum_mem_sup v a ((fun i hi => shiftSeq_vanish hq i (by omega)))
      (fun i hi => diffSeq_vanish hq i (by omega))
  · rw [rmul_le_iff]
    rintro x ⟨n, p, hp, rfl⟩
    rw [shiftSum_mul_sub_one v a (q := 0) hp (fun i _ => rfl)]
    exact shiftSum_mem_sup v a
      (fun i hi => by rw [shiftSeq_zero_fun, hp i (by omega)]; simp)
      (fun i hi => by rw [hp i (by omega)]; simp)
  · intro x hx
    obtain ⟨N, P, Q, hP, hQ, rfl⟩ := exists_shiftSum_of_mem_sup v a hx
    set d : ℕ → R := fun m => P m + Q m with hd
    set e : ℕ → R := fun m => shiftSeq d m - P m with he
    have hdvan : ∀ i, N ≤ i → d i = 0 := fun i hi => by
      change P i + Q i = 0
      rw [hP i hi, hQ i hi, add_zero]
    have hevan : ∀ i, N + 1 ≤ i → e i = 0 := fun i hi => by
      change shiftSeq d i - P i = 0
      rw [shiftSeq_vanish hdvan i hi, hP i (by omega), sub_zero]
    have hxA : shiftSum v a (diffSeq d) d (N + 1) ∈ shiftIdealA v a := ⟨N, d, hdvan, rfl⟩
    have hyB : shiftSum v a e 0 (N + 1) ∈ shiftIdealB v a := ⟨N + 1, e, hevan, rfl⟩
    have h1 : shiftSum v a (diffSeq d) d (N + 1) * a
        = shiftSum v a (shiftSeq d) (diffSeq d) (N + 2) :=
      shiftSum_mul_a' v a (diffSeq_vanish hdvan)
    have h2 : shiftSum v a e 0 (N + 1) * (a - 1)
        = shiftSum v a (fun m => shiftSeq (0 : ℕ → R) m - e m) (fun m => e m - (0 : ℕ → R) m)
            (N + 2) :=
      shiftSum_mul_sub_one v a (q := 0) hevan (fun i _ => rfl)
    have hP' : ∀ m, P m = shiftSeq d m + (shiftSeq (0 : ℕ → R) m - e m) := by
      intro m
      rw [shiftSeq_zero_fun, he]
      simp
    have hQ' : ∀ m, Q m = diffSeq d m + (e m - (0 : ℕ → R) m) := by
      intro m
      cases m with
      | zero =>
        rw [diffSeq_zero, he]
        change Q 0 = d 0 + (shiftSeq d 0 - P 0 - 0)
        rw [shiftSeq_zero, hd]
        change Q 0 = P 0 + Q 0 + (0 - P 0 - 0)
        abel
      | succ j =>
        rw [diffSeq_succ, he]
        change Q (j + 1) = d (j + 1) - d j + (shiftSeq d (j + 1) - P (j + 1) - 0)
        rw [shiftSeq_succ, hd]
        change Q (j + 1) = P (j + 1) + Q (j + 1) - (P j + Q j)
          + ((P j + Q j) - P (j + 1) - 0)
        abel
    have h3 : shiftSum v a P Q N
        = shiftSum v a (diffSeq d) d (N + 1) * a + shiftSum v a e 0 (N + 1) * (a - 1) := by
      rw [h1, h2, ← shiftSum_add v a (p := shiftSeq d) (q := diffSeq d)
        (p' := fun m => shiftSeq (0 : ℕ → R) m - e m) (q' := fun m => e m - (0 : ℕ → R) m)
        hP' hQ' (N + 2), shiftSum_pad v a hP hQ (N + 2) (by omega)]
    rw [h3]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (mem_rmul_of_mem hxA))
      (Submodule.mem_sup_right (mem_rmul_of_mem hyB))

end Shift

/-! ### Steps 2 and 3 of Theorem 3.7 -/

/-- **Lemma 3.5(A) of the paper**, at `M = _R R`.  If `(A, B)` is a *maximal* clean pair whose
span `W = A ⊕ B` is a summand with complement `X`, then `f = ·a` is injective on `X` *modulo*
`W`: no nonzero `x ∈ X` has `x * a ∈ W`.  The proof adjoins `R ∙ x` to the `B`-part and checks
that the result is again a clean pair, contradicting maximality. -/
theorem eq_zero_of_mem_of_mul_mem (a : R) {A B X : Ideal R}
    (hmax : Maximal (fun q : Ideal R × Ideal R => IsCleanPair a q.1 q.2) (A, B))
    (hX : IsCompl (A ⊔ B) X) {x : R} (hxX : x ∈ X) (hxa : x * a ∈ A ⊔ B) : x = 0 := by
  have h : IsCleanPair a A B := hmax.prop
  have hspan : ∀ y ∈ (Ideal.span {x} : Ideal R), ∃ r : R, r * x = y := by
    intro y hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨r, rfl⟩
  have hspanX : (Ideal.span {x} : Ideal R) ≤ X := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hxX
  have hWX : ∀ z ∈ A ⊔ B, z ∈ X → z = 0 := Submodule.disjoint_def.mp hX.disjoint
  -- the enlarged pair
  have hpair : IsCleanPair a A (B ⊔ Ideal.span {x}) := by
    refine ⟨?_, h.injA, ?_, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro z hzA hz
      obtain ⟨β, hβ, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      have hyW : y ∈ A ⊔ B := by
        have : y = (β + y) - β := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hzA) (Submodule.mem_sup_right hβ)
      have hy0 : y = 0 := hWX y hyW (hspanX hy)
      rw [hy0, add_zero] at hzA ⊢
      exact (Submodule.disjoint_def.mp h.disjoint) β hzA hβ
    · intro z hz hza
      obtain ⟨β, hβ, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨r, rfl⟩ := hspan y hy
      have hrxW : r * x ∈ A ⊔ B := by
        have h1 : β * (a - 1) ∈ A ⊔ B := h.sup_image.le (Submodule.mem_sup_right
          (mem_rmul_of_mem hβ))
        have h2 : r * (x * a) ∈ A ⊔ B := by
          simpa [smul_eq_mul] using (A ⊔ B).smul_mem r hxa
        have h3 : r * x = β * (a - 1) + r * (x * a) - (β + r * x) * (a - 1) := by noncomm_ring
        rw [h3, hza, sub_zero]
        exact Submodule.add_mem _ h1 h2
      have hrx0 : r * x = 0 := hWX _ hrxW (hspanX hy)
      rw [hrx0, add_zero] at hza ⊢
      exact h.injB β hβ hza
    · rw [Submodule.disjoint_def]
      intro z hz hz'
      obtain ⟨α, hα, rfl⟩ := mem_rmul.mp hz
      obtain ⟨w, hw, hwz⟩ := mem_rmul.mp hz'
      obtain ⟨β, hβ, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨r, rfl⟩ := hspan y hy
      have hαW : α * a ∈ A ⊔ B := h.rmul_le (mem_rmul_of_mem (Submodule.mem_sup_left hα))
      have hrxW : r * x ∈ A ⊔ B := by
        have h1 : β * (a - 1) ∈ A ⊔ B := h.sup_image.le (Submodule.mem_sup_right
          (mem_rmul_of_mem hβ))
        have h2 : r * (x * a) ∈ A ⊔ B := by
          simpa [smul_eq_mul] using (A ⊔ B).smul_mem r hxa
        have h3 : r * x = β * (a - 1) + r * (x * a) - (β + r * x) * (a - 1) := by noncomm_ring
        rw [h3, hwz]
        exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) hαW
      have hrx0 : r * x = 0 := hWX _ hrxW (hspanX hy)
      rw [hrx0, add_zero] at hwz
      exact (Submodule.disjoint_def.mp h.disjoint_image) (α * a) (mem_rmul_of_mem hα)
        (hwz ▸ mem_rmul_of_mem hβ)
    · have hmono : A ⊔ B ≤ rmul A a ⊔ rmul (B ⊔ Ideal.span {x}) (a - 1) := by
        rw [← h.sup_image]
        exact sup_le_sup_left (rmul_mono le_sup_left _) _
      refine le_antisymm (sup_le ?_ ?_) ?_
      · exact le_trans (le_sup_left.trans h.sup_image.le) (sup_le_sup_left le_sup_left _)
      · rw [rmul_le_iff]
        intro z hz
        obtain ⟨β, hβ, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
        obtain ⟨r, rfl⟩ := hspan y hy
        have h1 : β * (a - 1) ∈ A ⊔ B := h.sup_image.le (Submodule.mem_sup_right
          (mem_rmul_of_mem hβ))
        have h2 : r * (x * a) ∈ A ⊔ B := by
          simpa [smul_eq_mul] using (A ⊔ B).smul_mem r hxa
        have h3 : (β + r * x) * (a - 1) = β * (a - 1) + r * (x * a) - r * x := by noncomm_ring
        rw [h3]
        refine Submodule.sub_mem _ ?_ ?_
        · exact (sup_le_sup_left (le_sup_left) A) (Submodule.add_mem _ h1 h2)
        · exact Submodule.mem_sup_right (Submodule.mem_sup_right hy)
      · refine sup_le ?_ (sup_le ?_ ?_)
        · exact le_trans le_sup_left hmono
        · exact le_trans le_sup_right hmono
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          -- `x` itself is hit: `x = α * a + (β - x) * (a - 1)` for the decomposition of `x * a`
          obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp (h.sup_image.ge hxa)
          obtain ⟨α, hα, rfl⟩ := mem_rmul.mp hu
          obtain ⟨β, hβ, rfl⟩ := mem_rmul.mp hw
          have hxeq : x = α * a + (β - x) * (a - 1) := by
            have h4 : α * a + (β - x) * (a - 1) = (α * a + β * (a - 1)) - x * a + x := by
              noncomm_ring
            rw [h4, huw]
            abel
          have hmem : α * a + (β - x) * (a - 1) ∈
              rmul A a ⊔ rmul (B ⊔ Ideal.span {x}) (a - 1) := by
            refine Submodule.add_mem _ (Submodule.mem_sup_left (mem_rmul_of_mem hα)) ?_
            refine Submodule.mem_sup_right (mem_rmul_of_mem ?_)
            exact Submodule.sub_mem _ (Submodule.mem_sup_left hβ)
              (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
          rw [← hxeq] at hmem
          exact hmem
  -- maximality
  have hle : (A, B) ≤ (A, B ⊔ Ideal.span {x}) := ⟨le_refl _, le_sup_left⟩
  have hback := hmax.2 hpair hle
  have hxW : x ∈ A ⊔ B :=
    Submodule.mem_sup_right (hback.2 (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self x)))
  exact hWX x hxW hxX

/-- **Lemma 3.5(B)**: with the same hypotheses, `m * a ∈ W` forces `m ∈ W`. -/
theorem mem_of_mul_mem (a : R) {A B X : Ideal R}
    (hmax : Maximal (fun q : Ideal R × Ideal R => IsCleanPair a q.1 q.2) (A, B))
    (hX : IsCompl (A ⊔ B) X) {m : R} (hma : m * a ∈ A ⊔ B) : m ∈ A ⊔ B := by
  obtain ⟨ω, -, hωW, hωself, hωX⟩ := exists_proj_of_isCompl hX
  obtain ⟨ξ, -, hξX, hξself, hξW⟩ := exists_proj_of_isCompl hX.symm
  have hsplit : m * ω + m * ξ = m := by
    have h1 : (1 : R) * ω + (1 : R) * ξ = 1 := by
      have h2 : (1 : R) ∈ (A ⊔ B) ⊔ X := by rw [hX.sup_eq_top]; trivial
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp h2
      rw [← huw, add_mul, add_mul, hωself u hu, hωX w hw, hξW u hu, hξself w hw]
      abel
    calc m * ω + m * ξ = m * (1 * ω + 1 * ξ) := by noncomm_ring
      _ = m := by rw [h1, mul_one]
  have hmωW : m * ω ∈ A ⊔ B := by
    simpa [smul_eq_mul] using (A ⊔ B).smul_mem m hωW
  have hmξX : m * ξ ∈ X := by
    simpa [smul_eq_mul] using X.smul_mem m hξX
  have hmξa : m * ξ * a ∈ A ⊔ B := by
    have heq : m * ξ * a = m * a - m * ω * a := by
      calc m * ξ * a = (m * ω + m * ξ) * a - m * ω * a := by noncomm_ring
        _ = m * a - m * ω * a := by rw [hsplit]
    rw [heq]
    exact Submodule.sub_mem _ hma ((hmax.prop).rmul_le (mem_rmul_of_mem hmωW))
  have := eq_zero_of_mem_of_mul_mem a hmax hX hmξX hmξa
  rw [← hsplit, this, add_zero]
  exact hmωW

/-- **Step 3 of Theorem 3.7 (the shift construction).**  If, for a maximal clean pair with
`W = A ⊕ B` a summand with complement `X`, the sum `W ⊕ X·a` is *not* everything, then a nonzero
`v` disjoint from it generates a free "shift module" `L = ⊕ᵢ R v aⁱ` on which `·a` is the forward
shift operator, and the paper's Lemma 3.1 splits `L` into a clean pair — enlarging `(A, B)` past
`v` and so contradicting maximality.

This is the arbitrary-dimension form of the Nicholson–Varadarajan theorem and is the only step
of the proof that is not elementary. -/
theorem exists_isCleanPair_shift (a : R) {A B X : Ideal R}
    (hmax : Maximal (fun q : Ideal R × Ideal R => IsCleanPair a q.1 q.2) (A, B))
    (hX : IsCompl (A ⊔ B) X) {v : R}
    (hv : ∀ r : R, r * v ∈ (A ⊔ B) ⊔ rmul X a → r * v = 0) :
    ∃ A₁ B₁ : Ideal R, A ≤ A₁ ∧ B ≤ B₁ ∧ IsCleanPair a A₁ B₁ ∧ v ∈ A₁ ⊔ B₁ := by
  have h : IsCleanPair a A B := hmax.prop
  have hWa : ∀ m : R, m * a ∈ A ⊔ B → m ∈ A ⊔ B := fun m hm => mem_of_mul_mem a hmax hX hm
  have hRaN : ∀ m : R, m * a ∈ (A ⊔ B) ⊔ rmul X a := by
    intro m
    have hm : m ∈ (A ⊔ B) ⊔ X := by rw [hX.sup_eq_top]; trivial
    obtain ⟨w, hw, x, hx, rfl⟩ := Submodule.mem_sup.mp hm
    rw [add_mul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (h.rmul_le (mem_rmul_of_mem hw)))
      (Submodule.mem_sup_right (mem_rmul_of_mem hx))
  have hind : ShiftIndep v a (A ⊔ B) :=
    shiftSum_coeff_mul_eq_zero le_sup_left hRaN hv hWa
  have hWL : ∀ x : R, x ∈ A ⊔ B → x ∈ shiftIdealA v a ⊔ shiftIdealB v a → x = 0 :=
    fun x hx hx' => shift_eq_zero_of_mem_W v a hind hx hx'
  have hAl : rmul (shiftIdealA v a) a ≤ shiftIdealA v a ⊔ shiftIdealB v a := by
    rw [← shiftIdeal_sup_image v a]; exact le_sup_left
  have hBl : rmul (shiftIdealB v a) (a - 1) ≤ shiftIdealA v a ⊔ shiftIdealB v a := by
    rw [← shiftIdeal_sup_image v a]; exact le_sup_right
  have hWA : ∀ α ∈ A, α * a ∈ A ⊔ B := fun α hα =>
    h.rmul_le (mem_rmul_of_mem (Submodule.mem_sup_left hα))
  have hWB : ∀ β ∈ B, β * (a - 1) ∈ A ⊔ B := fun β hβ =>
    h.sup_image.le (Submodule.mem_sup_right (mem_rmul_of_mem hβ))
  refine ⟨A ⊔ shiftIdealA v a, B ⊔ shiftIdealB v a, le_sup_left, le_sup_left,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- disjointness
    rw [Submodule.disjoint_def]
    intro z hz hz'
    obtain ⟨α, hα, x, hx, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨β, hβ, y, hy, hEq⟩ := Submodule.mem_sup.mp hz'
    have hd : α - β = y - x := by
      have : β + y = α + x := hEq
      linear_combination (norm := abel) -this
    have h1 : α - β ∈ A ⊔ B :=
      Submodule.sub_mem _ (Submodule.mem_sup_left hα) (Submodule.mem_sup_right hβ)
    have h2 : α - β ∈ shiftIdealA v a ⊔ shiftIdealB v a := by
      rw [hd]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hy) (Submodule.mem_sup_left hx)
    have h3 : α = β := sub_eq_zero.mp (hWL _ h1 h2)
    have hα0 : α = 0 := (Submodule.disjoint_def.mp h.disjoint) α hα (by rw [h3]; exact hβ)
    have hxy : x = y := by
      have hd' : y - x = 0 := by rw [← hd, h3, sub_self]
      exact (sub_eq_zero.mp hd').symm
    have hx0 : x = 0 :=
      (Submodule.disjoint_def.mp (shiftIdeal_disjoint v a hind)) x hx (by rw [hxy]; exact hy)
    rw [hα0, hx0, add_zero]
  · -- `·a` injective on `A ⊔ A_L`
    intro z hz hza
    obtain ⟨α, hα, x, hx, rfl⟩ := Submodule.mem_sup.mp hz
    rw [add_mul] at hza
    have h1 : α * a ∈ A ⊔ B := hWA α hα
    have h2 : α * a ∈ shiftIdealA v a ⊔ shiftIdealB v a := by
      have : α * a = -(x * a) := by
        rw [eq_neg_iff_add_eq_zero]; exact hza
      rw [this]
      exact Submodule.neg_mem _ (hAl (mem_rmul_of_mem hx))
    have hα0 : α * a = 0 := hWL _ h1 h2
    have hx0 : x * a = 0 := by
      rw [hα0, zero_add] at hza; exact hza
    rw [h.injA α hα hα0, shiftIdealA_mul_inj v a hind hx hx0, add_zero]
  · -- `·(a-1)` injective on `B ⊔ B_L`
    intro z hz hza
    obtain ⟨β, hβ, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    rw [add_mul] at hza
    have h1 : β * (a - 1) ∈ A ⊔ B := hWB β hβ
    have h2 : β * (a - 1) ∈ shiftIdealA v a ⊔ shiftIdealB v a := by
      have : β * (a - 1) = -(y * (a - 1)) := by
        rw [eq_neg_iff_add_eq_zero]; exact hza
      rw [this]
      exact Submodule.neg_mem _ (hBl (mem_rmul_of_mem hy))
    have hβ0 : β * (a - 1) = 0 := hWL _ h1 h2
    have hy0 : y * (a - 1) = 0 := by
      rw [hβ0, zero_add] at hza; exact hza
    rw [h.injB β hβ hβ0, shiftIdealB_mul_inj v a hind hy hy0, add_zero]
  · -- disjointness of the images
    rw [Submodule.disjoint_def]
    intro z hz hz'
    obtain ⟨u, hu, rfl⟩ := mem_rmul.mp hz
    obtain ⟨w, hw, hwz⟩ := mem_rmul.mp hz'
    obtain ⟨α, hα, x, hx, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨β, hβ, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    rw [add_mul] at hwz ⊢
    rw [add_mul] at hwz
    have hd : α * a - β * (a - 1) = y * (a - 1) - x * a := by
      linear_combination (norm := abel) -hwz
    have h1 : α * a - β * (a - 1) ∈ A ⊔ B := Submodule.sub_mem _ (hWA α hα) (hWB β hβ)
    have h2 : α * a - β * (a - 1) ∈ shiftIdealA v a ⊔ shiftIdealB v a := by
      rw [hd]
      exact Submodule.sub_mem _ (hBl (mem_rmul_of_mem hy)) (hAl (mem_rmul_of_mem hx))
    have h3 : α * a = β * (a - 1) := sub_eq_zero.mp (hWL _ h1 h2)
    have hα0 : α * a = 0 :=
      (Submodule.disjoint_def.mp h.disjoint_image) (α * a) (mem_rmul_of_mem hα)
        (by rw [h3]; exact mem_rmul_of_mem hβ)
    have hxy : x * a = y * (a - 1) := by
      have h4 : y * (a - 1) - x * a = 0 := by rw [← hd, h3, sub_self]
      exact (sub_eq_zero.mp h4).symm
    have hx0 : x * a = 0 :=
      (Submodule.disjoint_def.mp (shiftIdeal_disjoint_image v a hind)) (x * a)
        (mem_rmul_of_mem hx) (by rw [hxy]; exact mem_rmul_of_mem hy)
    rw [hα0, hx0, add_zero]
  · -- the image is everything
    rw [rmul_sup, rmul_sup, sup_sup_sup_comm, h.sup_image, shiftIdeal_sup_image,
      sup_sup_sup_comm]
  · -- `v` lies in the new pair
    refine Submodule.mem_sup_right (Submodule.mem_sup_right ?_)
    refine ⟨1, fun m => if m = 0 then 1 else 0, fun i hi => ?_, ?_⟩
    · change (if i = 0 then (1 : R) else 0) = 0
      rw [ite_eq_right (by omega)]
    · simp [shiftSum]

/-! ### The theorem -/

/-- **Camillo–Khurana–Lam–Nicholson–Zhou, Theorem 3.7 at `M = _R R`**: a von Neumann regular
left CS ring is clean.  (Regularity supplies both nonsingularity and C2, so `_R R` is a
nonsingular continuous module.) -/
theorem isClean_of_isVonNeumannRegular_of_isCSRing (hreg : IsVonNeumannRegular R)
    (hcs : IsCSRing R) : IsClean R := by
  intro a
  obtain ⟨⟨A, B⟩, hmax⟩ := exists_maximal_isCleanPair a
  obtain ⟨A', B', hAA, hBB, hpair', X, hX⟩ := exists_isCleanPair_isCompl hreg hcs hmax.prop
  have hle' : ((A, B) : Ideal R × Ideal R) ≤ (A', B') := ⟨hAA, hBB⟩
  have hback := hmax.2 hpair' hle'
  have hA : A' = A := le_antisymm hback.1 hAA
  have hB : B' = B := le_antisymm hback.2 hBB
  rw [hA, hB] at hX
  have h : IsCleanPair a A B := hmax.prop
  by_cases hcase : (A ⊔ B) ⊔ rmul X a = ⊤
  · -- Step 2: `W ⊕ f(X) = R`, so `(A ⊔ X, B)` is a clean pair spanning `R`
    have hWX : ∀ z ∈ A ⊔ B, z ∈ X → z = 0 := Submodule.disjoint_def.mp hX.disjoint
    have h35 : ∀ x ∈ X, x * a ∈ A ⊔ B → x = 0 := fun x hx hxa =>
      eq_zero_of_mem_of_mul_mem a hmax hX hx hxa
    refine isClean_of_isCleanPair_top (a := a) (A := A ⊔ X) (B := B) ⟨?_, ?_, h.injB, ?_, ?_⟩ ?_
    · rw [Submodule.disjoint_def]
      intro z hz hzB
      obtain ⟨α, hα, x, hx, rfl⟩ := Submodule.mem_sup.mp hz
      have hxW : x ∈ A ⊔ B := by
        have : x = (α + x) - α := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right hzB) (Submodule.mem_sup_left hα)
      have hx0 : x = 0 := hWX x hxW hx
      rw [hx0, add_zero] at hzB ⊢
      exact (Submodule.disjoint_def.mp h.disjoint) α hα hzB
    · intro z hz hza
      obtain ⟨α, hα, x, hx, rfl⟩ := Submodule.mem_sup.mp hz
      have hαa : α * a ∈ A ⊔ B := h.rmul_le (mem_rmul_of_mem (Submodule.mem_sup_left hα))
      have hxa : x * a ∈ A ⊔ B := by
        have : x * a = (α + x) * a - α * a := by noncomm_ring
        rw [this, hza, zero_sub]
        exact Submodule.neg_mem _ hαa
      have hx0 : x = 0 := h35 x hx hxa
      rw [hx0, add_zero] at hza ⊢
      exact h.injA α hα hza
    · rw [Submodule.disjoint_def]
      intro z hz hz'
      obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz
      obtain ⟨β, hβ, hβz⟩ := mem_rmul.mp hz'
      obtain ⟨α, hα, x, hx, rfl⟩ := Submodule.mem_sup.mp hw
      have hβW : β * (a - 1) ∈ A ⊔ B :=
        h.sup_image.le (Submodule.mem_sup_right (mem_rmul_of_mem hβ))
      have hαa : α * a ∈ A ⊔ B := h.rmul_le (mem_rmul_of_mem (Submodule.mem_sup_left hα))
      have hxa : x * a ∈ A ⊔ B := by
        have hxa' : x * a = (α + x) * a - α * a := by noncomm_ring
        rw [hxa', ← hβz]
        exact Submodule.sub_mem _ hβW hαa
      have hx0 : x = 0 := h35 x hx hxa
      rw [hx0, add_zero] at hβz ⊢
      exact (Submodule.disjoint_def.mp h.disjoint_image) (α * a) (mem_rmul_of_mem hα)
        (hβz ▸ mem_rmul_of_mem hβ)
    · rw [rmul_sup, sup_right_comm, h.sup_image, hcase, sup_right_comm, hX.sup_eq_top]
    · rw [sup_right_comm, hX.sup_eq_top]
  · -- Step 3: otherwise the shift construction contradicts maximality
    exfalso
    have hfg : ((A ⊔ B) ⊔ rmul X a).FG := by
      have h1 : (A ⊔ B).FG := fg_of_isCompl hX
      have h2 : (rmul X a).FG := by
        obtain ⟨e, -, hXe⟩ := exists_isIdempotentElem_span_eq_of_isCompl hX.symm
        refine ⟨{e * a}, ?_⟩
        rw [Finset.coe_singleton, hXe]
        refine le_antisymm ?_ ?_
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          exact mem_rmul_of_mem (Ideal.mem_span_singleton_self e)
        · rw [rmul_le_iff]
          intro y hy
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [smul_eq_mul, mul_assoc]
          exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self (e * a))
      exact Submodule.FG.sup h1 h2
    obtain ⟨Y, hY⟩ := exists_isCompl_of_fg hreg hfg
    have hYne : Y ≠ ⊥ := by
      intro hY0
      exact hcase (by simpa [hY0] using hY.sup_eq_top)
    obtain ⟨v, hvY, hv0⟩ := (Submodule.ne_bot_iff Y).mp hYne
    have hv : ∀ r : R, r * v ∈ (A ⊔ B) ⊔ rmul X a → r * v = 0 := by
      intro r hr
      refine (Submodule.disjoint_def.mp hY.disjoint) (r * v) hr ?_
      simpa [smul_eq_mul] using Y.smul_mem r hvY
    obtain ⟨A₁, B₁, hA1, hB1, hpair1, hvmem⟩ := exists_isCleanPair_shift a hmax hX hv
    have hle1 : ((A, B) : Ideal R × Ideal R) ≤ (A₁, B₁) := ⟨hA1, hB1⟩
    have hback1 := hmax.2 hpair1 hle1
    have hvW : v ∈ A ⊔ B := by
      obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hvmem
      exact hpq ▸ Submodule.add_mem _ (Submodule.mem_sup_left (hback1.1 hp))
        (Submodule.mem_sup_right (hback1.2 hq))
    refine hv0 ?_
    have h1v : (1 : R) * v ∈ (A ⊔ B) ⊔ rmul X a := by
      rw [one_mul]; exact Submodule.mem_sup_left hvW
    simpa using hv 1 h1v


/-! ### Towards Utumi's theorem, second half

`T137` still needs `R ⧸ J(R)` to be left CS (Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem
1.25(2)/1.26).  The two ingredients below are the first steps of that proof. -/

/-- **`J(R) ⊆ Z(_R R)` for a left CS + C2 ring** (Utumi: `Z_r = J`; Nicholson–Yousif, Theorem
1.25(1) at `M = R_R`).  With `singularIdeal_le_jacobson_of_isC2` (the reverse inclusion, already
in `Continuous.lean`) this says `J(R) = Z(_R R)`.

If `l(a)` were not essential, a nonzero left ideal `K` misses it; its C1-closure `D = R ∙ e` then
misses it too, so `·a` is injective on `D` and `D·a` is a summand by C2 — but `D·a ⊆ R a ⊆ J`, and
an idempotent generator of a left ideal inside `J` is `0`.  So `D·a = 0`, i.e. `D ⊆ l(a)`, forcing
`D = 0` and `K = 0`. -/
theorem isEssential_leftAnnihilator_of_mem_jacobson_of_isCS (hcs : IsCSRing R) (hC2 : IsC2Ring R)
    {a : R} (ha : a ∈ Ring.jacobson R) : IsEssential (leftAnnihilator {a}) := by
  intro K hK hcon
  have hKa : ∀ x ∈ K, x * a = 0 → x = 0 := by
    intro x hx hxa
    have : x ∈ leftAnnihilator {a} ⊓ K := ⟨by simpa using hxa, hx⟩
    rw [hcon, Submodule.mem_bot] at this
    exact this
  obtain ⟨D, ⟨D', hD⟩, hess⟩ := hcs K
  obtain ⟨e, he, hDe⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hDself : ∀ x ∈ D, x * e = x := by
    intro x hx
    rw [hDe] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul, mul_assoc, he.eq]
  -- `·a` is injective on `D`
  have hDinj : ∀ x ∈ D, x * a = 0 → x = 0 := by
    intro x hx hxa
    by_contra hx0
    have hspan : Submodule.span R {x} ≤ D :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hne : Submodule.span R {x} ≠ ⊥ := by
      simpa [Submodule.span_singleton_eq_bot] using hx0
    obtain ⟨y, ⟨hyK, hyx⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hess.2 _ hspan hne)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyx
    rw [smul_eq_mul] at hyK hy0
    exact hy0 (hKa _ hyK (by rw [mul_assoc, hxa, mul_zero]))
  -- so `D·a` is a summand of `R` by C2
  have hiso : Nonempty (↥(rmul D a) ≃ₗ[R] ↥D) := by
    set g : ↥D →ₗ[R] R := (LinearMap.mulRight R a).domRestrict D with hg
    have hginj : Function.Injective g := by
      intro u v huv
      have huv' : (u : R) * a = (v : R) * a := huv
      have hd : ((u : R) - v) * a = 0 := by rw [sub_mul, huv', sub_self]
      exact Subtype.ext (sub_eq_zero.mp (hDinj _ (D.sub_mem u.property v.property) hd))
    have hrg : LinearMap.range g = rmul D a := by
      rw [hg, LinearMap.range_domRestrict]; rfl
    exact ⟨(LinearEquiv.ofEq _ _ hrg.symm).trans (LinearEquiv.ofInjective g hginj).symm⟩
  obtain ⟨Y, hY⟩ := hC2 (rmul D a) D ⟨D', hD⟩ hiso
  obtain ⟨g, hg, hgspan⟩ := exists_isIdempotentElem_span_eq_of_isCompl hY
  -- the generator lies in `J`, hence is `0`
  have hgJ : g ∈ Ring.jacobson R := by
    have : g ∈ rmul D a := by rw [hgspan]; exact Ideal.mem_span_singleton_self g
    obtain ⟨y, -, rfl⟩ := mem_rmul.mp this
    exact Ideal.mul_mem_left _ y ha
  have hg0 : g = 0 := by
    have hu : IsUnit (1 - g) := isUnit_one_sub_of_mem_jacobson hgJ
    obtain ⟨u, hu'⟩ := hu
    have hzero : (1 - g) * g = 0 := by
      have := hg.eq
      rw [sub_mul, one_mul, this, sub_self]
    have : g = 0 := by
      have h1 : (u⁻¹ : Rˣ) * ((1 - g) * g) = 0 := by rw [hzero, mul_zero]
      rw [← hu', ← mul_assoc] at h1
      simpa using h1
    exact this
  -- so `D ⊆ l(a)`, and `D` misses `l(a)`; hence `D = 0` and `K = 0`
  have hDa : ∀ x ∈ D, x * a = 0 := by
    intro x hx
    have : x * a ∈ rmul D a := mem_rmul_of_mem hx
    rw [hgspan, hg0] at this
    simpa using this
  have hD0 : D = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    exact Submodule.mem_bot _ |>.mpr (hDinj x hx (hDa x hx))
  exact hK (le_antisymm (le_trans hess.le hD0.le) bot_le)

/-- **C2 ⟹ C3** (Mohamed–Müller, *Continuous and Discrete Modules*, Proposition 2.2, at
`M = _R R`): the sum of two disjoint direct summands of `_R R` is again a direct summand.

Project `B` into the complement `R ∙ (1 - e)` of `A = R ∙ e`; the projection is injective on `B`
because `A ⊓ B = ⊥`, so `C = B · (1 - e)` is a summand by C2, and `A ⊔ B = A ⊔ C = R ∙ h` for the
pasted idempotent `h = e + f - e f`. -/
theorem exists_isCompl_sup_of_isC2 (hC2 : IsC2Ring R) {A B : Ideal R}
    (hA : ∃ A', IsCompl A A') (hB : ∃ B', IsCompl B B') (hAB : Disjoint A B) :
    ∃ P : Ideal R, IsCompl (A ⊔ B) P := by
  obtain ⟨e, he, hAe⟩ := exists_isIdempotentElem_span_eq_of_isCompl hA.choose_spec
  have hAself : ∀ x ∈ A, x * e = x := by
    intro x hx
    rw [hAe] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul, mul_assoc, he.eq]
  have hAmem : ∀ x : R, x * e ∈ A := by
    intro x
    rw [hAe]
    exact Submodule.mem_span_singleton.mpr ⟨x, rfl⟩
  -- `·(1-e)` is injective on `B`
  have hBinj : ∀ x ∈ B, x * (1 - e) = 0 → x = 0 := by
    intro x hx hxe
    have hxA : x ∈ A := by
      have : x = x * e := by
        have : x * e = x - x * (1 - e) := by noncomm_ring
        rw [this, hxe, sub_zero]
      rw [this]; exact hAmem x
    exact (Submodule.disjoint_def.mp hAB) x hxA hx
  -- so `C = B·(1-e)` is a summand
  have hiso : Nonempty (↥(rmul B (1 - e)) ≃ₗ[R] ↥B) := by
    set g : ↥B →ₗ[R] R := (LinearMap.mulRight R (1 - e)).domRestrict B with hg
    have hginj : Function.Injective g := by
      intro u v huv
      have huv' : (u : R) * (1 - e) = (v : R) * (1 - e) := huv
      have hd : ((u : R) - v) * (1 - e) = 0 := by rw [sub_mul, huv', sub_self]
      exact Subtype.ext (sub_eq_zero.mp (hBinj _ (B.sub_mem u.property v.property) hd))
    have hrg : LinearMap.range g = rmul B (1 - e) := by
      rw [hg, LinearMap.range_domRestrict]; rfl
    exact ⟨(LinearEquiv.ofEq _ _ hrg.symm).trans (LinearEquiv.ofInjective g hginj).symm⟩
  obtain ⟨Y, hY⟩ := hC2 (rmul B (1 - e)) B hB hiso
  obtain ⟨f, hf, hCf⟩ := exists_isIdempotentElem_span_eq_of_isCompl hY
  have hfe : f * e = 0 := by
    have hfC : f ∈ rmul B (1 - e) := by rw [hCf]; exact Ideal.mem_span_singleton_self f
    obtain ⟨b, -, rfl⟩ := mem_rmul.mp hfC
    noncomm_ring
    rw [he.eq]
    abel
  have hCself : ∀ x ∈ rmul B (1 - e), x * f = x := by
    intro x hx
    rw [hCf] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul, mul_assoc, hf.eq]
  -- `A ⊔ B = A ⊔ C`
  have hACB : A ⊔ rmul B (1 - e) = A ⊔ B := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [rmul_le_iff]
      intro x hx
      have : x * (1 - e) = x - x * e := by noncomm_ring
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hx)
        (Submodule.mem_sup_left (hAmem x))
    · intro x hx
      have hsplit : x = x * e + x * (1 - e) := by noncomm_ring
      rw [hsplit]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hAmem x))
        (Submodule.mem_sup_right (mem_rmul_of_mem hx))
  -- paste the idempotents
  set h : R := e + f - e * f with hh
  have hhmem : h ∈ A ⊔ rmul B (1 - e) := by
    have h1 : e ∈ A := by rw [hAe]; exact Ideal.mem_span_singleton_self e
    have h2 : f - e * f ∈ rmul B (1 - e) := by
      have : f - e * f = (1 - e) * f := by noncomm_ring
      rw [this, hCf]
      exact Submodule.mem_span_singleton.mpr ⟨1 - e, by rw [smul_eq_mul]⟩
    have : h = e + (f - e * f) := by rw [hh]; abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  have hhself : ∀ x ∈ A ⊔ rmul B (1 - e), x * h = x := by
    intro x hx
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    have hu' : u * h = u := by
      rw [hh, mul_sub, mul_add, hAself u hu, ← mul_assoc, hAself u hu]
      abel
    have hw' : w * h = w := by
      have hwe : w * e = 0 := by
        obtain ⟨b, -, rfl⟩ := mem_rmul.mp hw
        noncomm_ring
        rw [he.eq]
        abel
      rw [hh, mul_sub, mul_add, hwe, ← mul_assoc, hwe, zero_mul, zero_add, sub_zero,
        hCself w hw]
    rw [add_mul, hu', hw']
  have hspan : A ⊔ rmul B (1 - e) = Ideal.span {h} := by
    refine le_antisymm (fun x hx => ?_) ?_
    · exact Submodule.mem_span_singleton.mpr ⟨x, by rw [smul_eq_mul, hhself x hx]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hhmem
  have hhid : IsIdempotentElem h := hhself h hhmem
  refine ⟨Ideal.span {1 - h}, ?_⟩
  rw [← hACB, hspan]
  exact isCompl_span_singleton_idempotent hhid

/-- **Nicholson–Yousif, Lemma 1.24(1)** at `M = _R R`: disjointness of principal summands
*descends* from `R ⧸ J(R)`.  If the images of two idempotents generate disjoint left ideals of
`R ⧸ J(R)`, then already `R ∙ π ⊓ R ∙ τ = ⊥`.

The adjustment step of the proof ("we may assume `πBar τBar = 0`") is done by choosing the
idempotent
`ηBar` of `RBar` projecting onto `RBarτBar` along a complement containing `RBarπBar` — possible
because
`RBarπBar ⊕ RBarτBar` is finitely generated, hence a summand of the regular ring `RBar` — and
replacing `τ` by
`γ = τ + (1 - τ) η τ`, which is idempotent, generates the same left ideal as `τ`, and reduces to
`ηBar`.  Then `π γ ∈ J = Z(_R R)`, so `K = l(πγ)` is essential, `K·π ≤ₑ R ∙ π`, `K·π ⊆ l(γ)` and
`l(γ) ⊓ R ∙ γ = ⊥`. -/
theorem disjoint_span_of_disjoint_quotient (hcs : IsCSRing R) (hC2 : IsC2Ring R)
    {π τ : R} (hπ : IsIdempotentElem π) (hτ : IsIdempotentElem τ)
    (hdisj : Disjoint (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π})
      (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) τ})) :
    Disjoint (Ideal.span {π} : Ideal R) (Ideal.span {τ}) := by
  set J : Ideal R := Ring.jacobson R with hJ
  set mk : R →+* R ⧸ J := Ideal.Quotient.mk J with hmk
  have hsemi : IsSemiregularRing R := isSemiregularRing_of_isCSRing_of_isC2 hcs hC2
  have hreg : IsVonNeumannRegular (R ⧸ J) := isVonNeumannRegular_quotient_of_isSemiregularRing hsemi
  -- the projection idempotent `ηBar` of `RBar = RBarτBar ⊕ (RBarπBar ⊕ T)`
  obtain ⟨T, hT⟩ : ∃ T : Ideal (R ⧸ J),
      IsCompl (Ideal.span {mk π} ⊔ Ideal.span {mk τ}) T :=
    exists_isCompl_of_fg hreg (Submodule.FG.sup (Submodule.fg_span_singleton _)
      (Submodule.fg_span_singleton _))
  have hcompl : IsCompl (Ideal.span {mk τ}) (Ideal.span {mk π} ⊔ T) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      obtain ⟨b, hb, n, hn, rfl⟩ := Submodule.mem_sup.mp hx'
      have hbS : b ∈ Ideal.span {mk π} ⊔ Ideal.span {mk τ} := Submodule.mem_sup_left hb
      have hxS : b + n ∈ Ideal.span {mk π} ⊔ Ideal.span {mk τ} := Submodule.mem_sup_right hx
      have hnS : n ∈ Ideal.span {mk π} ⊔ Ideal.span {mk τ} := by
        have := (Ideal.span {mk π} ⊔ Ideal.span {mk τ}).sub_mem hxS hbS
        simpa using this
      have hn0 : n = 0 := (Submodule.disjoint_def.mp hT.disjoint) n hnS hn
      rw [hn0, add_zero] at hx ⊢
      exact (Submodule.disjoint_def.mp hdisj) b hb hx
    · rw [codisjoint_iff, ← sup_assoc, sup_comm (Ideal.span {mk τ}) (Ideal.span {mk π})]
      exact hT.sup_eq_top
  obtain ⟨ηb, hηid, hηmem, hηself, hηzero⟩ := exists_proj_of_isCompl hcompl
  have hτη : mk τ * ηb = mk τ := hηself _ (Ideal.mem_span_singleton_self _)
  have hητ : ηb * mk τ = ηb := by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hηmem
    rw [← hr, smul_eq_mul, mul_assoc]
    have : mk τ * mk τ = mk τ := by rw [← map_mul, hτ.eq]
    rw [this]
  have hπη : mk π * ηb = 0 := hηzero _ (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
  -- lift `ηBar` and correct `τ`
  obtain ⟨η, rfl⟩ := Ideal.Quotient.mk_surjective ηb
  set γ : R := τ + (1 - τ) * η * τ with hγ
  have hγτ : γ * τ = γ := by
    have h2 : (1 - τ) * η * τ * τ = (1 - τ) * η * τ := by
      rw [mul_assoc ((1 - τ) * η) τ τ, hτ.eq]
    calc γ * τ = (τ + (1 - τ) * η * τ) * τ := by rw [← hγ]
      _ = τ * τ + (1 - τ) * η * τ * τ := by rw [add_mul]
      _ = τ + (1 - τ) * η * τ := by rw [hτ.eq, h2]
      _ = γ := by rw [← hγ]
  have hτγ : τ * γ = τ := by
    have h0 : τ * (1 - τ) = 0 := by rw [mul_sub, mul_one, hτ.eq, sub_self]
    have h1 : τ * ((1 - τ) * η * τ) = 0 := by
      rw [← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]
    calc τ * γ = τ * (τ + (1 - τ) * η * τ) := by rw [← hγ]
      _ = τ * τ + τ * ((1 - τ) * η * τ) := by rw [mul_add]
      _ = τ := by rw [hτ.eq, h1, add_zero]
  have hγid : IsIdempotentElem γ := by
    have h1 : γ * (1 - τ) = 0 := by rw [mul_sub, mul_one, hγτ, sub_self]
    have h2 : γ * ((1 - τ) * η * τ) = 0 := by
      rw [← mul_assoc, ← mul_assoc, h1, zero_mul, zero_mul]
    change γ * γ = γ
    calc γ * γ = γ * (τ + (1 - τ) * η * τ) := by rw [← hγ]
      _ = γ * τ + γ * ((1 - τ) * η * τ) := by rw [mul_add]
      _ = γ := by rw [hγτ, h2, add_zero]
  have hγmk : mk γ = mk η := by
    have e1 : mk γ = mk τ + (1 - mk τ) * (mk η * mk τ) := by
      rw [hγ]
      simp only [map_add, map_mul, map_sub, map_one, mul_assoc]
    rw [e1, hητ, sub_mul, one_mul, hτη]
    abel
  -- `π γ ∈ J`
  have hπγ : π * γ ∈ J := by
    have : mk (π * γ) = 0 := by rw [map_mul, hγmk, hπη]
    rwa [hmk, Ideal.Quotient.eq_zero_iff_mem] at this
  have hKess : IsEssential (leftAnnihilator {π * γ}) :=
    isEssential_leftAnnihilator_of_mem_jacobson_of_isCS hcs hC2 hπγ
  -- `K·π` is essential in `R ∙ π`, sits inside `l(γ)`, and `l(γ) ⊓ R ∙ γ = ⊥`
  have hspanπ : ∀ x ∈ (Ideal.span {π} : Ideal R), x * π = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul, mul_assoc, hπ.eq]
  have hspanγ : ∀ x ∈ (Ideal.span {γ} : Ideal R), x * γ = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul, mul_assoc, hγid.eq]
  have hess : ∀ X : Ideal R, X ≤ Ideal.span {π} → X ≠ ⊥ →
      ∃ w ∈ X, w ≠ 0 ∧ w ∈ rmul (leftAnnihilator {π * γ}) π := by
    intro X hX hX0
    obtain ⟨x, hxX, hx0⟩ := (Submodule.ne_bot_iff X).mp hX0
    have hspan : Submodule.span R {x} ≠ ⊥ := by
      simpa [Submodule.span_singleton_eq_bot] using hx0
    obtain ⟨y, ⟨hyK, hyx⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hKess _ hspan)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyx
    rw [smul_eq_mul] at hyK hy0
    refine ⟨r * x, by simpa [smul_eq_mul] using X.smul_mem r hxX, hy0, ?_⟩
    have hfix : r * x * π = r * x := by
      rw [mul_assoc, hspanπ x (hX hxX)]
    rw [← hfix]
    exact mem_rmul_of_mem hyK
  -- put it together
  rw [Submodule.disjoint_def]
  intro z hzπ hzτ
  by_contra hz0
  have hRz : (Submodule.span R {z} : Ideal R) ≤ Ideal.span {π} :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzπ)
  have hRz0 : (Submodule.span R {z} : Ideal R) ≠ ⊥ := by
    simpa [Submodule.span_singleton_eq_bot] using hz0
  obtain ⟨w, hwz, hw0, hwK⟩ := hess _ hRz hRz0
  -- `w ∈ l(γ)`
  obtain ⟨k, hk, rfl⟩ := mem_rmul.mp hwK
  have hkγ : k * (π * γ) = 0 := by simpa using hk
  have hwγ : k * π * γ = 0 := by rw [mul_assoc]; exact hkγ
  -- but `w ∈ R ∙ z ≤ R ∙ τ = R ∙ γ`, so `w * γ = w`
  have hspanτγ : (Ideal.span {τ} : Ideal R) = Ideal.span {γ} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Submodule.mem_span_singleton.mpr ⟨τ, by rw [smul_eq_mul, hτγ]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Submodule.mem_span_singleton.mpr ⟨γ, by rw [smul_eq_mul, hγτ]⟩
  have hwτ : k * π ∈ (Ideal.span {γ} : Ideal R) := by
    rw [← hspanτγ]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hwz
    rw [← hr, smul_eq_mul]
    exact Submodule.smul_mem _ r hzτ
  exact hw0 (by rw [← hspanγ _ hwτ, hwγ])

/-- The image of a maximal directed family of idempotent summands is essential in the
desired quotient ideal. A missed summand would lift to a strictly larger family. -/
private theorem directed_image_essential
    (hC2 : IsC2Ring R) (hsemi : IsSemiregularRing R)
    {Tq Timg : Ideal (R ⧸ Ring.jacobson R)} {T' : Ideal R} {S : Set R}
    (hSmax : Maximal (fun S : Set R => (0 : R) ∈ S ∧
      (∀ g ∈ S, IsIdempotentElem g ∧
        (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) g} : Ideal (R ⧸ Ring.jacobson R)) ≤ Tq) ∧
      DirectedOn (fun g h : R => (Ideal.span {g} : Ideal R) ≤ Ideal.span {h}) S) S)
    (hmemT' : ∀ x : R, x ∈ T' ↔ ∃ g ∈ S, x ∈ (Ideal.span {g} : Ideal R))
    (hTimg_le : Timg ≤ Tq)
    (hlift_disj : ∀ η : R, IsIdempotentElem η →
      Disjoint (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) η}) Timg →
      Disjoint (Ideal.span {η} : Ideal R) T')
    (hidem : ∀ K : Ideal (R ⧸ Ring.jacobson R), K ≠ ⊥ →
      ∃ e : R ⧸ Ring.jacobson R, IsIdempotentElem e ∧ e ≠ 0 ∧ Ideal.span {e} ≤ K) :
    IsEssentialIn Timg Tq := by
  classical
  obtain ⟨h0S, hSid, hSdir⟩ := hSmax.prop
  have hmksurj : Function.Surjective (Ideal.Quotient.mk (Ring.jacobson R)) :=
    Ideal.Quotient.mk_surjective
  refine ⟨hTimg_le, fun K hK hK0 hcon => ?_⟩
  obtain ⟨e, he, he0, heK⟩ := hidem K hK0
  -- lift `e` to an idempotent of `R`
  obtain ⟨y, hy⟩ := hmksurj e
  obtain ⟨η, hη, hηe⟩ := liftRad_of_isSemiregularRing hsemi y (by rw [hy]; exact he)
  rw [hy] at hηe
  have hdisjimg : Disjoint (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) η}) Timg := by
    rw [hηe, disjoint_comm, disjoint_iff]
    refine le_antisymm (fun x hx => ?_) bot_le
    have : x ∈ Timg ⊓ K := ⟨hx.1, heK hx.2⟩
    rw [hcon] at this
    exact this
  -- so `S ∪ {η} ∪ {g ⊔ η}` is a strictly larger admissible set
  have hdisjT' : Disjoint (Ideal.span {η} : Ideal R) T' := hlift_disj η hη hdisjimg
  -- pick, for each `g ∈ S`, an idempotent generating `R∙g ⊔ R∙η`
  have hpick : ∀ g ∈ S, ∃ k : R, IsIdempotentElem k ∧
      (Ideal.span {g} : Ideal R) ⊔ Ideal.span {η} = Ideal.span {k} := by
    intro g hg
    have hdg : Disjoint (Ideal.span {g} : Ideal R) (Ideal.span {η}) := by
      refine Disjoint.mono_left ?_ hdisjT'.symm
      exact fun x hx => (hmemT' x).mpr ⟨g, hg, hx⟩
    obtain ⟨P, hP⟩ := exists_isCompl_sup_of_isC2 hC2
      ⟨_, isCompl_span_singleton_idempotent (hSid g hg).1⟩
      ⟨_, isCompl_span_singleton_idempotent hη⟩ hdg
    obtain ⟨k, hk, hkspan⟩ := exists_isIdempotentElem_span_eq_of_isCompl hP
    exact ⟨k, hk, hkspan⟩
  choose! pick hpickid hpickspan using hpick
  set S' : Set R := S ∪ (pick '' S) ∪ {η} with hS'
  have hS'mem : S ⊆ S' := fun x hx => Or.inl (Or.inl hx)
  have hgen : ∀ x ∈ S', IsIdempotentElem x ∧
      (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) x} :
        Ideal (R ⧸ Ring.jacobson R)) ≤ Tq := by
    have hηTq : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) η} :
        Ideal (R ⧸ Ring.jacobson R)) ≤ Tq := by
      rw [hηe]
      exact le_trans heK hK
    rintro x ((hx | ⟨g, hg, rfl⟩) | hx)
    · exact hSid x hx
    · refine ⟨hpickid g hg, ?_⟩
      have : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) (pick g)} :
          Ideal (R ⧸ Ring.jacobson R))
          = Ideal.map (Ideal.Quotient.mk (Ring.jacobson R)) (Ideal.span {pick g}) := by
        rw [Ideal.map_span, Set.image_singleton]
      rw [this, ← hpickspan g hg, Ideal.map_sup, Ideal.map_span, Ideal.map_span]
      simp only [Set.image_singleton]
      exact sup_le ((hSid g hg).2) hηTq
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨hη, hηTq⟩
  have hS'dir : DirectedOn (fun g h : R => (Ideal.span {g} : Ideal R) ≤ Ideal.span {h}) S' := by
    have hle_pick : ∀ g ∈ S, (Ideal.span {g} : Ideal R) ≤ Ideal.span {pick g} ∧
        (Ideal.span {η} : Ideal R) ≤ Ideal.span {pick g} := by
      intro g hg
      rw [← hpickspan g hg]
      exact ⟨le_sup_left, le_sup_right⟩
    have hmono : ∀ g ∈ S, ∀ g' ∈ S, (Ideal.span {g} : Ideal R) ≤ Ideal.span {g'} →
        (Ideal.span {pick g} : Ideal R) ≤ Ideal.span {pick g'} := by
      intro g hg g' hg' hle
      rw [← hpickspan g hg]
      exact sup_le (le_trans hle (hle_pick g' hg').1) (hle_pick g' hg').2
    -- reduce every element of `S'` to a `pick g`
    have hcover : ∀ x ∈ S', ∃ g ∈ S, (Ideal.span {x} : Ideal R) ≤ Ideal.span {pick g} := by
      rintro x ((hx | ⟨g, hg, rfl⟩) | hx)
      · exact ⟨x, hx, (hle_pick x hx).1⟩
      · exact ⟨g, hg, le_refl _⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨0, h0S, (hle_pick 0 h0S).2⟩
    intro x hx y hy
    obtain ⟨g, hg, hxg⟩ := hcover x hx
    obtain ⟨g', hg', hyg'⟩ := hcover y hy
    obtain ⟨g'', hg'', h1, h2⟩ := hSdir g hg g' hg'
    refine ⟨pick g'', Or.inl (Or.inr ⟨g'', hg'', rfl⟩), ?_, ?_⟩
    · exact le_trans hxg (hmono g hg g'' hg'' h1)
    · exact le_trans hyg' (hmono g' hg' g'' hg'' h2)
  have hS'mem𝒟 : (0 : R) ∈ S' ∧ (∀ g ∈ S', IsIdempotentElem g ∧
      (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) g} :
        Ideal (R ⧸ Ring.jacobson R)) ≤ Tq) ∧
      DirectedOn (fun g h : R => (Ideal.span {g} : Ideal R) ≤ Ideal.span {h}) S' :=
    ⟨hS'mem h0S, hgen, hS'dir⟩
  have hSS' : S' ⊆ S := hSmax.2 hS'mem𝒟 hS'mem
  -- but `η ∈ S'`, so `R∙η ≤ T'`, contradicting disjointness
  have hηS : η ∈ S := hSS' (Or.inr rfl)
  have hηT' : η ∈ T' := (hmemT' η).mpr ⟨η, hηS, Ideal.mem_span_singleton_self η⟩
  have hη0 : η = 0 := (Submodule.disjoint_def.mp hdisjT') η
    (Ideal.mem_span_singleton_self η) hηT'
  rw [hη0] at hηe
  simp only [map_zero] at hηe
  exact he0 hηe.symm

/-- **Utumi's theorem, second half** (Y. Utumi, Trans. Amer. Math. Soc. **118** (1965) 158–173;
Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 1.25(2)/1.26 at `M = R_R`):

> the quotient of a left continuous ring by its Jacobson radical is again left **CS**.

Essentiality does *not* transport along `R → R ⧸ J` (in `ℤ⧸4` the essential ideal `2R` maps to
`0`), so the closure has to be built downstairs and lifted.  Zorn provides a maximal *directed*
set `S` of idempotents of `R` whose images generate left ideals inside `T`; `T' = ⨆_{g ∈ S} R∙g`
is then a directed union of summands, so `R∙η ⊓ T' = ⊥` follows from
`disjoint_span_of_disjoint_quotient` whenever `RBarηBar` misses the image of `T'`.  C1 upstairs
closes
`T' ≤ₑ R ∙ π`; maximality makes the image of `T'` essential in `T`; and the two remaining steps —
image of `T'` essential in `RBarπBar`, and `T ⊆ RBarπBar` — use `J = Z(_R R)` and the
nonsingularity of the
regular ring `R ⧸ J` respectively. -/
theorem isCSRing_quotient_jacobson (hcs : IsCSRing R) (hC2 : IsC2Ring R) :
    IsCSRing (R ⧸ Ring.jacobson R) := by
  classical
  have hsemi : IsSemiregularRing R := isSemiregularRing_of_isCSRing_of_isC2 hcs hC2
  have hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
    isVonNeumannRegular_quotient_of_isSemiregularRing hsemi
  have hns : IsLeftNonsingular (R ⧸ Ring.jacobson R) :=
    isLeftNonsingular_of_isVonNeumannRegular hreg
  have hmksurj : Function.Surjective (Ideal.Quotient.mk (Ring.jacobson R)) :=
    Ideal.Quotient.mk_surjective
  intro Tq
  -- a maximal directed set of idempotents whose images sit inside `Tq`
  obtain ⟨S, hSmax⟩ : ∃ S : Set R, Maximal (fun S : Set R => (0 : R) ∈ S ∧
      (∀ g ∈ S, IsIdempotentElem g ∧
        (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) g} : Ideal (R ⧸ Ring.jacobson R)) ≤ Tq) ∧
      DirectedOn (fun g h : R => (Ideal.span {g} : Ideal R) ≤ Ideal.span {h}) S) S := by
    apply zorn_subset (Set.ofPred _)
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨{0}, ⟨rfl, ?_, ?_⟩, by simp⟩
      · intro g hg
        rw [Set.mem_singleton_iff] at hg
        subst hg
        refine ⟨by change (0 : R) * 0 = 0; rw [mul_zero], ?_⟩
        simp
      · intro g hg h hh
        exact ⟨g, hg, le_refl _, by rw [Set.mem_singleton_iff.mp hg, Set.mem_singleton_iff.mp hh]⟩
    · refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · obtain ⟨s, hs⟩ := hne
        exact ⟨s, hs, (hc hs).1⟩
      · rintro g ⟨s, hs, hgs⟩
        exact (hc hs).2.1 g hgs
      · rintro g ⟨s, hs, hgs⟩ h ⟨t, ht, hht⟩
        rcases eq_or_ne s t with rfl | hne2
        · obtain ⟨k, hk, h1, h2⟩ := (hc hs).2.2 g hgs h hht
          exact ⟨k, ⟨s, hs, hk⟩, h1, h2⟩
        · rcases hchain hs ht hne2 with hst | hts
          · obtain ⟨k, hk, h1, h2⟩ := (hc ht).2.2 g (hst hgs) h hht
            exact ⟨k, ⟨t, ht, hk⟩, h1, h2⟩
          · obtain ⟨k, hk, h1, h2⟩ := (hc hs).2.2 g hgs h (hts hht)
            exact ⟨k, ⟨s, hs, hk⟩, h1, h2⟩
  obtain ⟨h0S, hSid, hSdir⟩ := hSmax.prop
  -- the directed union `T'` and its image
  set T' : Ideal R := sSup ((fun g : R => (Ideal.span {g} : Ideal R)) '' S) with hT'def
  have hdirSet : DirectedOn (· ≤ ·) ((fun g : R => (Ideal.span {g} : Ideal R)) '' S) := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    obtain ⟨k, hk, hgk, hhk⟩ := hSdir g hg h hh
    exact ⟨Ideal.span {k}, ⟨k, hk, rfl⟩, hgk, hhk⟩
  have hne_img : ((fun g : R => (Ideal.span {g} : Ideal R)) '' S).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ h0S⟩
  have hmemT' : ∀ x : R, x ∈ T' ↔ ∃ g ∈ S, x ∈ (Ideal.span {g} : Ideal R) := by
    intro x
    rw [hT'def, Submodule.mem_sSup_of_directed hne_img hdirSet]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hx⟩
      exact ⟨g, hg, hx⟩
    · rintro ⟨g, hg, hx⟩
      exact ⟨Ideal.span {g}, ⟨g, hg, rfl⟩, hx⟩
  set Timg : Ideal (R ⧸ Ring.jacobson R) :=
    Ideal.map (Ideal.Quotient.mk (Ring.jacobson R)) T' with hTimgdef
  have hTimg_le : Timg ≤ Tq := by
    rw [hTimgdef, Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨g, hg, hxg⟩ := (hmemT' x).mp hx
    exact (hSid g hg).2 (by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxg
      rw [smul_eq_mul, map_mul]
      exact Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self _))
  -- disjointness lifts: this is where directedness of `S` is used
  have hlift_disj : ∀ η : R, IsIdempotentElem η →
      Disjoint (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) η}) Timg →
      Disjoint (Ideal.span {η} : Ideal R) T' := by
    intro η hη hdisj
    rw [Submodule.disjoint_def]
    intro z hzη hzT
    obtain ⟨g, hg, hzg⟩ := (hmemT' z).mp hzT
    have hgimg : (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) g} :
        Ideal (R ⧸ Ring.jacobson R)) ≤ Timg := by
      rw [Ideal.span_le, Set.singleton_subset_iff, hTimgdef]
      exact Ideal.mem_map_of_mem _ ((hmemT' g).mpr ⟨g, hg, Ideal.mem_span_singleton_self g⟩)
    have := disjoint_span_of_disjoint_quotient hcs hC2 hη (hSid g hg).1
      (hdisj.mono_right hgimg)
    exact (Submodule.disjoint_def.mp this) z hzη hzg
  -- C1 upstairs
  obtain ⟨D, ⟨D', hD⟩, hDess⟩ := hcs T'
  obtain ⟨π, hπ, hDπ⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  rw [hDπ] at hDess
  have hπq : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) π) := by
    change _ * _ = _
    rw [← map_mul, hπ.eq]
  -- every nonzero left ideal of the regular ring `R ⧸ J` contains a nonzero principal summand
  have hidem : ∀ K : Ideal (R ⧸ Ring.jacobson R), K ≠ ⊥ →
      ∃ e : R ⧸ Ring.jacobson R, IsIdempotentElem e ∧ e ≠ 0 ∧ Ideal.span {e} ≤ K := by
    intro K hK
    obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK
    obtain ⟨e, he, -, -, hspan⟩ := exists_isIdempotentElem_span_singleton_eq hreg x
    refine ⟨e, he, ?_, ?_⟩
    · intro h0
      rw [h0] at hspan
      have hbot : (Ideal.span {x} : Ideal (R ⧸ Ring.jacobson R)) = ⊥ := by
        rw [hspan]
        simp
      exact hx0 (Ideal.span_singleton_eq_bot.mp hbot)
    · rw [← hspan, Ideal.span_le, Set.singleton_subset_iff]
      exact hxK
  have hTimg_ess : IsEssentialIn Timg Tq :=
    directed_image_essential hC2 hsemi hSmax hmemT' hTimg_le hlift_disj hidem
  -- the image of `T'` is essential in `RBar ∙ πBar`
  have hTimg_le_π : Timg ≤ Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π} := by
    rw [hTimgdef, Ideal.map_le_iff_le_comap]
    intro x hx
    have : x ∈ (Ideal.span {π} : Ideal R) := hDess.le hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp this
    rw [smul_eq_mul]
    simp only [Ideal.mem_comap, map_mul]
    exact Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self _)
  have hTimg_ess_π : IsEssentialIn Timg
      (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π}) := by
    refine ⟨hTimg_le_π, fun K hK hK0 hcon => ?_⟩
    obtain ⟨e, he, he0, heK⟩ := hidem K hK0
    obtain ⟨y, hy⟩ := hmksurj e
    obtain ⟨η, hη, hηe⟩ := liftRad_of_isSemiregularRing hsemi y (by rw [hy]; exact he)
    rw [hy] at hηe
    have hdisjimg : Disjoint (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) η}) Timg := by
      rw [hηe, disjoint_comm, disjoint_iff]
      refine le_antisymm (fun x hx => ?_) bot_le
      have : x ∈ Timg ⊓ K := ⟨hx.1, heK hx.2⟩
      rw [hcon] at this
      exact this
    have hdisjT' : Disjoint (Ideal.span {η} : Ideal R) T' := hlift_disj η hη hdisjimg
    -- `ηBar πBar = ηBar`, so `η π - η ∈ J` and `l(η π - η)` is essential
    have hηπ : Ideal.Quotient.mk (Ring.jacobson R) (η * π - η) = 0 := by
      have hmem : Ideal.Quotient.mk (Ring.jacobson R) η ∈
          Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π} := by
        rw [hηe]
        exact hK (heK (Ideal.mem_span_singleton_self e))
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
      simp only [map_sub, map_mul]
      rw [← hr, smul_eq_mul, mul_assoc, hπq.eq, sub_self]
    have hJmem : η * π - η ∈ Ring.jacobson R := by
      rwa [Ideal.Quotient.eq_zero_iff_mem] at hηπ
    have hKess : IsEssential (leftAnnihilator {η * π - η}) :=
      isEssential_leftAnnihilator_of_mem_jacobson_of_isCS hcs hC2 hJmem
    -- `K·η ≤ R∙π`, misses `T'`, hence is `0`
    have hsub : rmul (leftAnnihilator {η * π - η}) η ≤ (Ideal.span {π} : Ideal R) := by
      rw [rmul_le_iff]
      intro k hk
      have hk' : k * (η * π - η) = 0 := by simpa using hk
      have : k * η = k * η * π := by
        have := hk'
        rw [mul_sub, sub_eq_zero] at this
        rw [← mul_assoc] at this
        exact this.symm
      rw [this]
      exact Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self π)
    have hmiss : Disjoint (rmul (leftAnnihilator {η * π - η}) η) T' := by
      refine Disjoint.mono_left ?_ hdisjT'
      rw [rmul_le_iff]
      intro k _
      exact Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self η)
    have hzero : rmul (leftAnnihilator {η * π - η}) η = ⊥ := by
      by_contra hne
      exact hDess.2 _ hsub hne (disjoint_iff.mp hmiss.symm)
    -- so `l(η)` is essential and `η ∈ J`
    have hlη : leftAnnihilator {η * π - η} ≤ leftAnnihilator {η} := by
      intro k hk
      have : k * η ∈ rmul (leftAnnihilator {η * π - η}) η := mem_rmul_of_mem hk
      rw [hzero, Submodule.mem_bot] at this
      simpa using this
    have hηJ : η ∈ Ring.jacobson R :=
      mem_jacobson_of_isEssential_leftAnnihilator_of_isC2 hC2 (IsEssential.mono hlη hKess)
    have : Ideal.Quotient.mk (Ring.jacobson R) η = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hηJ
    rw [hηe] at this
    exact he0 this
  -- `Tq ⊆ RBar ∙ πBar`, by nonsingularity of the regular ring `R ⧸ J`
  have hTq_le : Tq ≤ Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π} := by
    intro t ht
    have h1 : IsEssentialIn (Ideal.span {t} ⊓ Timg) (Ideal.span {t}) :=
      hTimg_ess.inf_of_le (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact ht)
    have h2 : IsEssentialIn (Ideal.span {t} ⊓
        Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π}) (Ideal.span {t}) :=
      h1.mono_left (inf_le_inf_left _ hTimg_le_π) inf_le_left
    -- `l(t * (1 - πBar))` is essential
    have hess : IsEssential (leftAnnihilator
        {t * (1 - Ideal.Quotient.mk (Ring.jacobson R) π)}) := by
      refine IsEssential.mono ?_ (isEssential_comap_of_isEssentialIn
        (LinearMap.mulRight (R ⧸ Ring.jacobson R) t) h2
        (fun x => Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self t)))
      intro r hr
      simp only [Submodule.mem_comap, LinearMap.mulRight_apply] at hr
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hr.2
      simp only [mem_leftAnnihilator_singleton]
      rw [← mul_assoc, ← hs, smul_eq_mul, mul_assoc, mul_sub, mul_one, hπq.eq, sub_self,
        mul_zero]
    have := hns _ hess
    have ht' : t = t * Ideal.Quotient.mk (Ring.jacobson R) π := by
      rw [mul_sub, mul_one, sub_eq_zero] at this
      exact this
    rw [ht']
    exact Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self _)
  exact ⟨Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) π},
    ⟨_, isCompl_span_singleton_idempotent hπq⟩,
    hTimg_ess_π.mono_left hTimg_ess.le hTq_le⟩

end CleanContinuous

end DartLean
