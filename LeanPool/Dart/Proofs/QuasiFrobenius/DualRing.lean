/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.Semiregular
public import LeanPool.Dart.Proofs.Modules.Superfluous
public import LeanPool.Dart.Proofs.ChainConditions.UniformDimension
public import LeanPool.Dart.Proofs.RingProperties.P91.Def

/-! # Dual rings

A ring `R` is a **dual ring** (Kaplansky; Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003,
§6.4, p. 142) when the two one-sided annihilators

* `l(T) = {x | ∀ t ∈ T, x * t = 0}` of a right ideal `T`, and
* `r(L) = {y | ∀ a ∈ L, a * y = 0}` of a left ideal `L`

are mutually inverse: `l(r(L)) = L` for every left ideal `L` and `r(l(T)) = T` for every right
ideal `T`.  That is exactly DART's `PROP_000091` taken on both sides
(`P91.left R ∧ P91.right R`); `isLeftDualRing_iff` and `isRightDualRing_iff` are the bridges.

`l` and `r` are then inclusion-reversing bijections between the lattice of left ideals and the
lattice of right ideals, so they turn intersections into sums (`lAnn_inf`, `rAnn_inf`) — the
"dictionary" that drives everything below.

The two consequences developed here are the ones DART's `LOG_000200` and `LOG_000323` need:

* `exists_isCompl_of_isClosedSubmodule` / `isCSRing`: every closed left ideal of a dual ring is a
  direct summand, i.e. `R` is a **CS ring** (condition C1 of continuity).  This is
  Nicholson–Yousif Theorem 6.19(3), p. 143, proved here by the self-contained route that avoids
  semiperfectness: a closed left ideal is `l` of a *supplement* right ideal (`isSupplement_rAnn`),
  and a supplement of a supplement is a direct summand in a projective module
  (`isCompl_of_isSupplement`, N&Y Lemmas B.23–B.24).
* `exists_isIdempotentElem_of_dual`: `_R R` is a **lifting module** — every left ideal `A`
  contains an idempotent-generated summand `R e` with `a * (1 - e) ∈ J(R)` for all `a ∈ A` — from
  which both halves of "semiperfect" follow (`isArtinianRing_quotient_jacobson` and
  `exists_isIdempotentElem_sub_mem_jacobson`).  This is N&Y Proposition 6.17(2), p. 142.

Reference: W. K. Nicholson & M. F. Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in
Mathematics 158, CUP 2003, §6.4 and Appendix B.
-/

@[expose] public section

namespace DartLean

universe u v



/-! ### Supplements in an arbitrary module

Everything in this section is general module theory over an arbitrary ring: it is the
"supplement" counterpart of `DartLean/Slop/Injectivity/Essential.lean`'s complement theory, and
the only
non-formal input is the projectivity argument in `isCompl_of_isSupplement`.
-/

section Supplement

variable {S : Type u} [Ring S] {M : Type v} [AddCommGroup M] [Module S M]

/-- `C` is a **supplement** of `B` in `M`: it is minimal among the submodules `C'` with
`C' ⊔ B = ⊤`.  Nicholson–Yousif, *Quasi-Frobenius Rings*, p. 263. -/
abbrev IsSupplement (C B : Submodule S M) : Prop := Minimal (fun C' => C' ⊔ B = ⊤) C

theorem IsSupplement.sup_eq_top {C B : Submodule S M} (h : IsSupplement C B) : C ⊔ B = ⊤ := h.1

/-- The defining smallness property of a supplement: `C ⊓ B` is superfluous in `C`. -/
theorem IsSupplement.isSuperfluousIn {C B : Submodule S M} (h : IsSupplement C B) :
    IsSuperfluousIn (C ⊓ B) C := by
  refine ⟨inf_le_left, fun K hKC hK => ?_⟩
  have h2 : ((C ⊓ B) ⊔ K) ⊔ B = ⊤ := by rw [hK]; exact h.1
  rw [sup_assoc, sup_eq_right.mpr (inf_le_right.trans le_sup_right)] at h2
  exact le_antisymm hKC (h.2 h2 hKC)

/-- The smallness property, in the ambient module. -/
theorem IsSupplement.isSuperfluous {C B : Submodule S M} (h : IsSupplement C B) :
    TauCeti.IsSuperfluous (C ⊓ B) := h.isSuperfluousIn.isSuperfluous

/-- **A supplement of a supplement is a direct summand of a projective module.**
Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemmas B.23 and B.24, pp. 264–265.

Given `T ⊔ U = ⊤` with `T ⊓ U` superfluous *in `T`* and `U` minimal with `U ⊔ T = ⊤`, split the
epimorphism `T × U ↠ M` by projectivity to get `α + β = id` with `α` into `T` and `β` into `U`.
Then `α(T) = T` (smallness in `T`), `ker α = U` (minimality of `U`), and `T ⊓ U = 0`. -/
theorem isCompl_of_isSupplement [Module.Projective S M] {T U : Submodule S M}
    (hTU : T ⊔ U = ⊤) (hsmall : IsSuperfluousIn (T ⊓ U) T) (hU : IsSupplement U T) :
    IsCompl T U := by
  obtain ⟨α, β, hid, hαT, hβU⟩ :
      ∃ α β : M →ₗ[S] M, (∀ m, α m + β m = m) ∧ (∀ m, α m ∈ T) ∧ (∀ m, β m ∈ U) := by
    set f : (↥T × ↥U) →ₗ[S] M :=
      T.subtype.comp (LinearMap.fst S ↥T ↥U) + U.subtype.comp (LinearMap.snd S ↥T ↥U) with hf
    have hfsurj : Function.Surjective f := by
      intro m
      have hm : m ∈ T ⊔ U := hTU ▸ Submodule.mem_top
      obtain ⟨t, ht, u, hu, rfl⟩ := Submodule.mem_sup.mp hm
      exact ⟨(⟨t, ht⟩, ⟨u, hu⟩), rfl⟩
    obtain ⟨h, hh⟩ := Module.projective_lifting_property f LinearMap.id hfsurj
    refine ⟨T.subtype.comp ((LinearMap.fst S ↥T ↥U).comp h),
      U.subtype.comp ((LinearMap.snd S ↥T ↥U).comp h), fun m => ?_,
      fun m => ((h m).1).property, fun m => ((h m).2).property⟩
    have hm := congrArg (fun g => g m) hh
    simpa [hf] using hm
  -- (1) `α (T) = T`, because `T ⊓ U` is superfluous in `T`.
  have hmapT : Submodule.map α T = T := by
    refine hsmall.2 _ ?_ ?_
    · rintro _ ⟨t, -, rfl⟩; exact hαT t
    · refine le_antisymm (sup_le inf_le_left ?_) fun s hs => ?_
      · rintro _ ⟨t, -, rfl⟩; exact hαT t
      · have hβs : β s ∈ T ⊓ U := by
          refine ⟨?_, hβU s⟩
          have hb : β s = s - α s := by rw [eq_sub_iff_add_eq, add_comm]; exact hid s
          rw [hb]; exact T.sub_mem hs (hαT s)
        have hmem : β s + α s ∈ (T ⊓ U) ⊔ Submodule.map α T :=
          Submodule.add_mem_sup hβs ⟨s, hs, rfl⟩
        have hsum : β s + α s = s := by rw [add_comm]; exact hid s
        rwa [hsum] at hmem
  -- (2) `T ⊔ ker α = ⊤`
  have hkersup : LinearMap.ker α ⊔ T = ⊤ := by
    refine eq_top_iff.mpr fun m _ => ?_
    obtain ⟨s, hs, hsm⟩ : α m ∈ Submodule.map α T := hmapT.ge (hαT m)
    have hmem : m - s ∈ LinearMap.ker α := by
      simp only [LinearMap.mem_ker, map_sub, hsm, sub_self]
    have : m = (m - s) + s := by abel
    rw [this]
    exact Submodule.add_mem_sup hmem hs
  -- (3) `ker α ≤ U`, hence `= U` by minimality of `U`.
  have hkerU : LinearMap.ker α ≤ U := fun m hm => by
    have h1 := hid m
    rw [LinearMap.mem_ker.mp hm, zero_add] at h1
    rw [← h1]; exact hβU m
  have hkereq : LinearMap.ker α = U := le_antisymm hkerU (hU.2 hkersup hkerU)
  refine ⟨?_, codisjoint_iff.mpr hTU⟩
  rw [disjoint_iff_inf_le]
  rintro x ⟨hxT, hxU⟩
  obtain ⟨y, hy, hxy⟩ : x ∈ Submodule.map α T := hmapT.ge hxT
  have hαx : α x = 0 := LinearMap.mem_ker.mp (hkereq ▸ hxU)
  have hαβy : α (β y) = 0 := LinearMap.mem_ker.mp (hkereq ▸ hβU y)
  have hzero : α y = 0 := by
    conv_lhs => rw [← hid y]
    rw [map_add, hαβy, add_zero, hxy, hαx]
  rw [Submodule.mem_bot, ← hxy, hzero]

/-- **A supplement of a supplement is a summand**, packaged for the way it is used below: if `P`
is a supplement of `B` and `U` is a supplement of `P`, then `P ⊕ U = M`. -/
theorem isCompl_of_isSupplement_isSupplement [Module.Projective S M] {B P U : Submodule S M}
    (hP : IsSupplement P B) (hU : IsSupplement U P) : IsCompl P U := by
  have hPU : P ⊔ U = ⊤ := by rw [sup_comm]; exact hU.1
  refine isCompl_of_isSupplement hPU ?_ hU
  -- `P ⊓ U` is superfluous in `M` (it is superfluous in `U`), hence superfluous in `P` by
  -- minimality of `P` over `B`.
  have hsmall : TauCeti.IsSuperfluous (P ⊓ U) := by
    have := hU.isSuperfluous
    rwa [inf_comm] at this
  refine ⟨inf_le_left, fun K hKP hK => ?_⟩
  have hKB : K ⊔ B = ⊤ := by
    refine hsmall.eq_top_of_sup_eq_top ?_
    rw [← sup_assoc, hK]
    exact hP.1
  exact le_antisymm hKP (hP.2 hKB hKP)

end Supplement

/-! ### Idempotents from complementary left ideals -/

section Idempotent

variable {R : Type u} [Ring R]

/-- A complementary pair of left ideals is a pair `R e`, `R (1 - e)` for an idempotent `e`. -/
theorem exists_isIdempotentElem_of_isCompl {T U : Ideal R} (h : IsCompl T U) :
    ∃ e : R, IsIdempotentElem e ∧ T = Ideal.span {e} ∧ U = Ideal.span {1 - e} := by
  have h1 : (1 : R) ∈ T ⊔ U := h.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  have hfe : f = 1 - e := by rw [← hef]; abel
  subst hfe
  -- every element of `T` is fixed by right multiplication by `e`
  have hkey : ∀ t ∈ T, t * e = t := by
    intro t ht
    have hsum : t * e + t * (1 - e) = t := by rw [← mul_add]; simp
    have h1' : t * (1 - e) ∈ T := by
      have : t * (1 - e) = t - t * e := by rw [mul_sub, mul_one]
      rw [this]; exact T.sub_mem ht (T.smul_mem t he)
    have h2' : t * (1 - e) ∈ U := U.smul_mem t hf
    have : t * (1 - e) = 0 := by
      have hmem : t * (1 - e) ∈ T ⊓ U := ⟨h1', h2'⟩
      rwa [h.inf_eq_bot, Submodule.mem_bot] at hmem
    rw [this, add_zero] at hsum
    exact hsum
  have hkey' : ∀ u ∈ U, u * (1 - e) = u := by
    intro u hu
    have hsum : u * e + u * (1 - e) = u := by rw [← mul_add]; simp
    have h1' : u * e ∈ T := T.smul_mem u he
    have h2' : u * e ∈ U := by
      have : u * e = u - u * (1 - e) := by rw [mul_sub, mul_one]; abel
      rw [this]; exact U.sub_mem hu (U.smul_mem u hf)
    have : u * e = 0 := by
      have hmem : u * e ∈ T ⊓ U := ⟨h1', h2'⟩
      rwa [h.inf_eq_bot, Submodule.mem_bot] at hmem
    rw [this, zero_add] at hsum
    exact hsum
  refine ⟨e, hkey e he, ?_, ?_⟩
  · refine le_antisymm (fun t ht => ?_) ?_
    · exact Submodule.mem_span_singleton.mpr ⟨t, by rw [smul_eq_mul, hkey t ht]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact he
  · refine le_antisymm (fun u hu => ?_) ?_
    · exact Submodule.mem_span_singleton.mpr ⟨u, by rw [smul_eq_mul, hkey' u hu]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hf

/-- Elements of `R e` are killed by `1 - e` on the right, for an idempotent `e`. -/
theorem mul_one_sub_eq_zero_of_mem_span {e : R} (he : IsIdempotentElem e) {p : R}
    (hp : p ∈ Ideal.span ({e} : Set R)) : p * (1 - e) = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hp
  rw [smul_eq_mul, mul_assoc, mul_sub, mul_one, he, sub_self, mul_zero]

end Idempotent

/-! ### The annihilator dictionary -/

section Ann

variable {R : Type u} [Ring R]

/-- The **left annihilator** `l(T)` of a right ideal `T`, as a left ideal. -/
def lAnn (T : Submodule Rᵐᵒᵖ R) : Ideal R := leftAnnihilator (T : Set R)

/-- The **right annihilator** `r(L)` of a left ideal `L`, as a right ideal. -/
def rAnn (L : Ideal R) : Submodule Rᵐᵒᵖ R := rightAnnihilator (L : Set R)

@[simp] theorem mem_lAnn {T : Submodule Rᵐᵒᵖ R} {x : R} :
    x ∈ lAnn T ↔ ∀ t ∈ T, x * t = 0 := Iff.rfl

@[simp] theorem mem_rAnn {L : Ideal R} {y : R} :
    y ∈ rAnn L ↔ ∀ a ∈ L, a * y = 0 := Iff.rfl

theorem lAnn_antitone {T T' : Submodule Rᵐᵒᵖ R} (h : T ≤ T') : lAnn T' ≤ lAnn T :=
  fun _ hx t ht => hx t (h ht)

theorem rAnn_antitone {L L' : Ideal R} (h : L ≤ L') : rAnn L' ≤ rAnn L :=
  fun _ hy a ha => hy a (h ha)

theorem le_lAnn_rAnn (L : Ideal R) : L ≤ lAnn (rAnn L) := fun _ ha _ hy => hy _ ha

theorem le_rAnn_lAnn (T : Submodule Rᵐᵒᵖ R) : T ≤ rAnn (lAnn T) := fun _ ht _ hx => hx _ ht

@[simp] theorem rAnn_bot : rAnn (⊥ : Ideal R) = ⊤ := by
  refine eq_top_iff.mpr fun y _ a ha => ?_
  simp only [SetLike.mem_coe, Submodule.mem_bot] at ha
  rw [ha, zero_mul]

@[simp] theorem lAnn_bot : lAnn (⊥ : Submodule Rᵐᵒᵖ R) = ⊤ := by
  refine eq_top_iff.mpr fun x _ t ht => ?_
  simp only [SetLike.mem_coe, Submodule.mem_bot] at ht
  rw [ht, mul_zero]

@[simp] theorem rAnn_top : rAnn (⊤ : Ideal R) = ⊥ := by
  refine eq_bot_iff.mpr fun y hy => ?_
  have := hy 1 Submodule.mem_top
  rw [one_mul] at this
  exact this

@[simp] theorem lAnn_top : lAnn (⊤ : Submodule Rᵐᵒᵖ R) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  have := hx 1 Submodule.mem_top
  rw [mul_one] at this
  exact this

theorem rAnn_sup (L L' : Ideal R) : rAnn (L ⊔ L') = rAnn L ⊓ rAnn L' := by
  refine le_antisymm (le_inf (rAnn_antitone le_sup_left) (rAnn_antitone le_sup_right))
    fun y hy a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp ha
  rw [add_mul, hy.1 b hb, hy.2 c hc, add_zero]

theorem lAnn_sup (T T' : Submodule Rᵐᵒᵖ R) : lAnn (T ⊔ T') = lAnn T ⊓ lAnn T' := by
  refine le_antisymm (le_inf (lAnn_antitone le_sup_left) (lAnn_antitone le_sup_right))
    fun x hx t ht => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp ht
  rw [mul_add, hx.1 b hb, hx.2 c hc, add_zero]

/-- `R` is a **left dual ring**: `l(r(L)) = L` for every left ideal `L`.  This is `P91.left R`
(`isLeftDualRing_iff`). -/
def IsLeftDualRing (R : Type u) [Ring R] : Prop := ∀ L : Ideal R, lAnn (rAnn L) = L

/-- `R` is a **right dual ring**: `r(l(T)) = T` for every right ideal `T`.  This is `P91.right R`
(`isRightDualRing_iff`). -/
def IsRightDualRing (R : Type u) [Ring R] : Prop := ∀ T : Submodule Rᵐᵒᵖ R, rAnn (lAnn T) = T

theorem isLeftDualRing_iff : P91.left R ↔ IsLeftDualRing R :=
  ⟨fun h L => SetLike.coe_injective (h L), fun h L => SetLike.ext'_iff.mp (h L)⟩

/-- A right ideal of `R`, read as a left ideal of `Rᵐᵒᵖ`. -/
def opIdeal (T : Submodule Rᵐᵒᵖ R) : Ideal Rᵐᵒᵖ where
  carrier := {x : Rᵐᵒᵖ | x.unop ∈ T}
  zero_mem' := T.zero_mem
  add_mem' ha hb := T.add_mem ha hb
  smul_mem' c _a ha := T.smul_mem c ha

@[simp] theorem mem_opIdeal {T : Submodule Rᵐᵒᵖ R} {x : Rᵐᵒᵖ} :
    x ∈ opIdeal T ↔ x.unop ∈ T := Iff.rfl

theorem isRightDualRing_of_P91 (h : P91.right R) : IsRightDualRing R := by
  intro T
  have hT := h (opIdeal T)
  refine le_antisymm (fun y hy => ?_) (le_rAnn_lAnn T)
  have hmem : MulOpposite.op y ∈ opIdeal T := by
    rw [← SetLike.mem_coe, ← hT]
    intro z hz
    -- `hz` says `z` right-annihilates `op T` in `Rᵐᵒᵖ`, i.e. `z.unop ∈ l(T)`
    have hz' : z.unop ∈ lAnn T := by
      intro t ht
      have hzt := hz (MulOpposite.op t) (by simpa using ht)
      simpa using congrArg MulOpposite.unop hzt
    have h0 : z.unop * y = 0 := hy _ hz'
    change MulOpposite.op y * z = 0
    have hop : MulOpposite.op y * z = MulOpposite.op (z.unop * y) := rfl
    rw [hop, h0, MulOpposite.op_zero]
  simpa using hmem

/-- A left ideal of `Rᵐᵒᵖ`, read as a right ideal of `R` — the inverse of `opIdeal`. -/
def unopIdeal (B : Ideal Rᵐᵒᵖ) : Submodule Rᵐᵒᵖ R where
  carrier := {x : R | MulOpposite.op x ∈ B}
  zero_mem' := by simp [B.zero_mem]
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, MulOpposite.op_add] at *
    exact B.add_mem ha hb
  smul_mem' c _a ha := by
    simp only [Set.mem_ofPred_eq] at *
    have : MulOpposite.op (c • _a) = c * MulOpposite.op _a := rfl
    rw [this]
    exact B.smul_mem c ha

@[simp] theorem mem_unopIdeal {B : Ideal Rᵐᵒᵖ} {x : R} :
    x ∈ unopIdeal B ↔ MulOpposite.op x ∈ B := Iff.rfl

theorem p91_right_of_isRightDualRing (h : IsRightDualRing R) : P91.right R := by
  intro B
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hx
    -- `x.unop` right-annihilates `l(unopIdeal B)`, hence lies in `unopIdeal B`
    have hmem : x.unop ∈ rAnn (lAnn (unopIdeal B)) := by
      intro z hz
      have hz' : MulOpposite.op z ∈ ({y : Rᵐᵒᵖ | ∀ b ∈ B, b * y = 0} : Set Rᵐᵒᵖ) := by
        intro b hb
        have hb' : b.unop ∈ unopIdeal B := by simpa using hb
        have := hz _ hb'
        exact congrArg MulOpposite.op this
      have := hx (MulOpposite.op z) hz'
      simpa using congrArg MulOpposite.unop this
    rw [h (unopIdeal B)] at hmem
    simpa using hmem
  · intro hx y hy
    exact hy x hx

theorem isRightDualRing_iff : P91.right R ↔ IsRightDualRing R :=
  ⟨isRightDualRing_of_P91, p91_right_of_isRightDualRing⟩

/-- **The key dictionary entry.**  In a dual ring the annihilators turn intersections of right
ideals into sums of left ideals.  Nicholson–Yousif, Proposition 6.17(1), p. 142. -/
theorem lAnn_inf (hl : IsLeftDualRing R) (hr : IsRightDualRing R) (T T' : Submodule Rᵐᵒᵖ R) :
    lAnn (T ⊓ T') = lAnn T ⊔ lAnn T' := by
  conv_lhs => rw [← hr T, ← hr T', ← rAnn_sup, hl]

/-- Mirror of `lAnn_inf`. -/
theorem rAnn_inf (hl : IsLeftDualRing R) (hr : IsRightDualRing R) (L L' : Ideal R) :
    rAnn (L ⊓ L') = rAnn L ⊔ rAnn L' := by
  conv_lhs => rw [← hl L, ← hl L', ← lAnn_sup, hr]

/-- `unop` as an `Rᵐᵒᵖ`-linear equivalence: `R` is free of rank one over `Rᵐᵒᵖ`, so the right
ideals of `R` are submodules of a projective module. -/
def unopLinearEquiv (R : Type u) [Ring R] : Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] R where
  toFun := MulOpposite.unop
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := MulOpposite.op
  left_inv _ := rfl
  right_inv _ := rfl

instance : Module.Projective Rᵐᵒᵖ R := Module.Projective.of_equiv' (unopLinearEquiv R)

end Ann

/-! ### Supplements in a dual ring -/

section DualRing

variable {R : Type u} [Ring R]

/-- **Complements go to supplements.**  If `L` is maximal among the left ideals disjoint from
`X`, then `r(L)` is a supplement of `r(X)` in `R_R`.

This is the engine of Nicholson–Yousif's Proposition 6.17(2), p. 142, and (with `X` running over
the complements of a closed left ideal) of Theorem 6.19(3), p. 143. -/
theorem isSupplement_rAnn (hl : IsLeftDualRing R) (hr : IsRightDualRing R) {X L : Ideal R}
    (hmax : Maximal (fun N => Disjoint X N) L) : IsSupplement (rAnn L) (rAnn X) := by
  constructor
  · have h1 : lAnn (rAnn L ⊔ rAnn X) = ⊥ := by
      rw [lAnn_sup, hl, hl, inf_comm]
      exact disjoint_iff.mp hmax.1
    have := congrArg rAnn h1
    rwa [hr, rAnn_bot] at this
  · intro T' hT' hle
    have h1 : L ≤ lAnn T' := by
      rw [← hl L]; exact lAnn_antitone hle
    have h2 : Disjoint X (lAnn T') := by
      rw [disjoint_iff, inf_comm, ← hl X, ← lAnn_sup, hT', lAnn_top]
    have h3 : lAnn T' = L := le_antisymm (hmax.2 h2 h1) h1
    have : rAnn (lAnn T') = rAnn L := by rw [h3]
    rw [hr] at this
    exact this.ge

/-- **Ample supplements.**  In a dual ring, if `A ⊔ B = ⊤` then `A` already contains a supplement
of `B`.  (Take `A = ⊤` for the plain existence of supplements.)

The proof is the mirror of `isSupplement_rAnn`, run in the lattice of right ideals: choose (Zorn)
a right ideal `c ⊇ r(A)` maximal with `c ⊓ r(B) = 0`; then `l(c)` is the required supplement. -/
theorem exists_isSupplement_le (hl : IsLeftDualRing R) (hr : IsRightDualRing R) {A B : Ideal R}
    (hAB : A ⊔ B = ⊤) : ∃ C : Ideal R, C ≤ A ∧ IsSupplement C B := by
  have hdisj : Disjoint (rAnn B) (rAnn A) := by
    rw [disjoint_iff, inf_comm, ← rAnn_sup, hAB, rAnn_top]
  obtain ⟨c, hac, hmax⟩ := exists_maximal_disjoint_of_le hdisj
  refine ⟨lAnn c, ?_, ?_, ?_⟩
  · rw [← hl A]; exact lAnn_antitone hac
  · change lAnn c ⊔ B = ⊤
    have hcb : lAnn c ⊔ B = lAnn (c ⊓ rAnn B) := by
      rw [lAnn_inf hl hr, hl]
    rw [hcb, disjoint_iff.mp hmax.1.symm, lAnn_bot]
  · intro C' hC' hle
    have h1 : c ≤ rAnn C' := by
      rw [← hr c]; exact rAnn_antitone hle
    have h2 : Disjoint (rAnn B) (rAnn C') := by
      rw [disjoint_iff, inf_comm, ← rAnn_sup, hC', rAnn_top]
    have h3 : rAnn C' = c := le_antisymm (hmax.2 h2 h1) h1
    have h4 : lAnn (rAnn C') = lAnn c := by rw [h3]
    rw [hl] at h4
    exact h4.ge

/-- **`_R R` is a lifting module.**  Every left ideal `A` of a dual ring contains an idempotent
`e` with `a * (1 - e) ∈ J(R)` for all `a ∈ A`; equivalently `A = R e ⊕ (A ∩ R(1-e))` with the
second summand inside the radical.

Nicholson–Yousif, Proposition 6.17(2), p. 142 (their conclusion is "`R` is semiperfect", which is
`isArtinianRing_quotient_jacobson` and `exists_isIdempotentElem_sub_mem_jacobson` below). -/
theorem exists_isIdempotentElem_of_dual (hl : IsLeftDualRing R) (hr : IsRightDualRing R)
    (A : Ideal R) :
    ∃ e : R, IsIdempotentElem e ∧ e ∈ A ∧ ∀ a ∈ A, a * (1 - e) ∈ Ring.jacobson R := by
  -- a supplement `B` of `A`, a supplement `P ≤ A` of `B`, and a supplement `U` of `P`
  obtain ⟨B, -, hB⟩ := exists_isSupplement_le hl hr (A := ⊤) (B := A) (by simp)
  obtain ⟨P, hPA, hP⟩ := exists_isSupplement_le hl hr (A := A) (B := B)
    (by rw [sup_comm]; exact hB.1)
  obtain ⟨U, -, hU⟩ := exists_isSupplement_le hl hr (A := ⊤) (B := P) (by simp)
  obtain ⟨e, he, hPe, -⟩ :=
    exists_isIdempotentElem_of_isCompl (isCompl_of_isSupplement_isSupplement hP hU)
  have heA : e ∈ A := hPA (hPe ▸ Ideal.subset_span rfl)
  refine ⟨e, he, heA, fun a ha => ?_⟩
  -- `A = P ⊔ (B ⊓ A)` by modularity, and `B ⊓ A` is superfluous, hence inside `J(R)`
  have hAeq : A = P ⊔ (B ⊓ A) := by
    have hmod := sup_inf_assoc_of_le (α := Ideal R) B hPA
    rw [hP.1, top_inf_eq] at hmod
    exact hmod
  have hBA : B ⊓ A ≤ Ring.jacobson R := hB.isSuperfluous.le_jacobson
  rw [hAeq] at ha
  obtain ⟨p, hp, j, hj, rfl⟩ := Submodule.mem_sup.mp ha
  rw [add_mul, mul_one_sub_eq_zero_of_mem_span he (hPe ▸ hp), zero_add]
  exact Ideal.mul_mem_right _ _ (hBA hj)

end DualRing

/-! ### Semiperfectness of a dual ring -/

section Semiperfect

variable {R : Type u} [Ring R]

/-- **Idempotents lift modulo `J(R)` in a dual ring.**

`exists_isIdempotentElem_of_dual` applied to the left ideal `R x` supplies exactly the input of
Nicholson's lifting step `exists_isIdempotentElem_sub_mem_jacobson_of_lift`
(`DartLean/Slop/Regular/Semiregular.lean`): an idempotent `e ∈ R x` with `x * (1 - e) ∈ J(R)`.

Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003, Proposition 6.17(2), p. 142. -/
theorem exists_isIdempotentElem_sub_mem_jacobson (hl : IsLeftDualRing R) (hr : IsRightDualRing R)
    (x : R) (hx : x * x - x ∈ Ring.jacobson R) :
    ∃ e : R, IsIdempotentElem e ∧ e - x ∈ Ring.jacobson R := by
  obtain ⟨e, he, heA, hsmall⟩ :=
    exists_isIdempotentElem_of_dual hl hr (Ideal.span ({x} : Set R))
  exact exists_isIdempotentElem_sub_mem_jacobson_of_lift he heA
    (hsmall x (Ideal.subset_span rfl)) hx

/-- **A dual ring is semilocal**: `R ⧸ J(R)` is Artinian.

The submodule lattice of `R ⧸ J(R)` is complemented: a left ideal `L ⊇ J(R)` is `R e + J(R)` for
an idempotent `e` supplied by `exists_isIdempotentElem_of_dual`, and the image of `R (1 - e)` is a
complement.  A complemented lattice is a semisimple module, and a cyclic semisimple module is
Artinian. -/
theorem isArtinianRing_quotient_jacobson (hl : IsLeftDualRing R) (hr : IsRightDualRing R) :
    IsArtinianRing (R ⧸ Ring.jacobson R) := by
  have hcompl : ComplementedLattice (Submodule R (R ⧸ Ring.jacobson R)) := by
    set J : Ideal R := Ring.jacobson R with hJ
    rw [complementedLattice_iff]
    intro N
    set L : Ideal R := N.comap J.mkQ with hL
    obtain ⟨e, he, heL, hsmall⟩ := exists_isIdempotentElem_of_dual hl hr L
    refine ⟨Submodule.map J.mkQ (Ideal.span ({1 - e} : Set R)), ?_, ?_⟩
    · -- disjointness
      rw [disjoint_iff_inf_le]
      rintro z ⟨hzN, hzM⟩
      obtain ⟨s, hs, hsz⟩ := hzM
      obtain ⟨a, rfl⟩ := J.mkQ_surjective z
      have haL : a ∈ L := hzN
      have hd : a - s ∈ J := by
        have h0 : J.mkQ (a - s) = 0 := by rw [map_sub, hsz, sub_self]
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      have hse : s * e = 0 := by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hs
        rw [smul_eq_mul, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero]
      have hae : a * e ∈ J := by
        have : a * e = (a - s) * e + s * e := by rw [sub_mul]; abel
        rw [this, hse, add_zero]
        exact Ideal.mul_mem_right _ _ hd
      have : a ∈ J := by
        have hsum : a = a * e + a * (1 - e) := by rw [mul_sub, mul_one]; abel
        rw [hsum]
        exact J.add_mem hae (hsmall a haL)
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact this
    · -- codisjointness
      rw [codisjoint_iff, eq_top_iff]
      intro z _
      obtain ⟨a, rfl⟩ := J.mkQ_surjective z
      have h1 : a = a * e + a * (1 - e) := by rw [mul_sub, mul_one]; abel
      have hae : J.mkQ (a * e) ∈ N := by
        have : a * e ∈ L := L.smul_mem a heL
        exact this
      have hrest : J.mkQ (a * (1 - e)) ∈
          Submodule.map J.mkQ (Ideal.span ({1 - e} : Set R)) :=
        ⟨a * (1 - e), Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, rfl⟩
      rw [h1, map_add]
      exact Submodule.add_mem_sup hae hrest
  have hss : IsSemisimpleModule R (R ⧸ Ring.jacobson R) :=
    (isSemisimpleModule_iff R (R ⧸ Ring.jacobson R)).mpr hcompl
  have hfin : Module.Finite R (R ⧸ Ring.jacobson R) :=
    Module.Finite.of_surjective (Ring.jacobson R).mkQ (Submodule.mkQ_surjective _)
  have hart : IsArtinian R (R ⧸ Ring.jacobson R) := inferInstance
  exact isArtinian_of_tower R hart

end Semiperfect

/-! ### The CS condition -/

section CS

variable {R : Type u} [Ring R]

/-- **Every closed left ideal of a dual ring is a direct summand.**

`L` closed makes it maximal among the left ideals disjoint from some `X`, so `r(L)` is a
supplement of `r(X)` (`isSupplement_rAnn`); a supplement of `r(L)` exists by the same lemma
applied to a complement of `L`; and a supplement of a supplement is a summand of the projective
right module `R_R` (`isCompl_of_isSupplement_isSupplement`).  Transporting the resulting
`IsCompl (r L) U` back with `lAnn_inf` makes `l(U)` a complement of `L = l(r(L))`. -/
theorem exists_isCompl_of_isClosedSubmodule (hl : IsLeftDualRing R) (hr : IsRightDualRing R)
    {L : Ideal R} (hL : IsClosedSubmodule L) : ∃ L' : Ideal R, IsCompl L L' := by
  obtain ⟨X, hX⟩ := hL.exists_maximal_disjoint
  have hT : IsSupplement (rAnn L) (rAnn X) := isSupplement_rAnn hl hr hX
  obtain ⟨V, hV⟩ := exists_maximal_disjoint (M := R) L
  have hU : IsSupplement (rAnn V) (rAnn L) := isSupplement_rAnn hl hr hV
  have hcompl : IsCompl (rAnn L) (rAnn V) := isCompl_of_isSupplement_isSupplement hT hU
  refine ⟨lAnn (rAnn V), ?_, ?_⟩
  · rw [disjoint_iff, ← hl L, ← lAnn_sup, codisjoint_iff.mp hcompl.codisjoint, lAnn_top]
  · rw [codisjoint_iff, ← hl L, ← lAnn_inf hl hr, disjoint_iff.mp hcompl.disjoint, lAnn_bot]

/-- **A dual ring is a CS ring** (condition C1 of continuity): every left ideal is essential in a
direct summand.  Nicholson–Yousif, Theorem 6.19(3), p. 143. -/
theorem isCSRing_of_dual (hl : IsLeftDualRing R) (hr : IsRightDualRing R) : IsCSRing R := by
  intro N
  obtain ⟨D, hND, hD⟩ := exists_isEssentialIn_isClosedSubmodule N
  exact ⟨D, exists_isCompl_of_isClosedSubmodule hl hr hD, hND⟩

end CS

end DartLean
