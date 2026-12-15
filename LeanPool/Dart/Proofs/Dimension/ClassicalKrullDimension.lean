/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P34.Def
public import LeanPool.Dart.Proofs.Radicals.SimpleRing
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.RingTheory.Artinian.Module

/-! # Classical Krull dimension of a (possibly noncommutative) ring

DART's `DIM_000001` is *"the supremum of lengths of chains of prime ideals in the ring"*, and
DART records it for noncommutative rings too (`RING_000015`, `RING_000140`, `RING_000156`, …).
Mathlib's `ringKrullDim` is defined only for commutative rings (it is
`Order.krullDim (PrimeSpectrum R)`), so this file supplies

* `ringClassicalKrullDim R` — `Order.krullDim` of the poset of **prime two-sided ideals**
  (`IsPrimeIdeal` of `Slop/RingProperties/P34/Def.lean`: `P ≠ ⊤` and `a R b ⊆ P → a ∈ P ∨ b ∈ P`,
  the correct noncommutative notion — Lam, *A First Course in Noncommutative Rings*, Thm 10.2);
* `ringClassicalKrullDim_eq_ringKrullDim` — **it agrees with Mathlib's `ringKrullDim` on
  commutative rings**, so nothing is lost by using it uniformly;
* `ringClassicalKrullDim_eq_zero_of_isSimpleRing` — a simple ring has dimension `0` (its only
  prime is `⊥`).  Division rings and simple Artinian rings are covered by this.
-/

@[expose] public section

namespace DartLean



section Defs

variable (R : Type*) [Ring R]

/-- The **classical Krull dimension** of a ring: the supremum of the lengths of chains of prime
two-sided ideals.  This is DART's `DIM_000001`, stated for arbitrary (possibly noncommutative)
rings; `ringClassicalKrullDim_eq_ringKrullDim` identifies it with Mathlib's `ringKrullDim` in the
commutative case. -/
noncomputable def ringClassicalKrullDim : WithBot ℕ∞ :=
  Order.krullDim {P : TwoSidedIdeal R // IsPrimeIdeal P}

end Defs

section Comm

variable {R : Type*} [CommRing R]

/-- Over a commutative ring the noncommutative primeness condition `a R b ⊆ P` collapses to
`a b ∈ P`, so `IsPrimeIdeal` is Mathlib's `Ideal.IsPrime` on the underlying ideal. -/
theorem isPrimeIdeal_iff_asIdeal_isPrime {P : TwoSidedIdeal R} :
    IsPrimeIdeal P ↔ P.asIdeal.IsPrime := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨(asIdeal_ne_top_iff P).mpr hne, fun {a b} hab => ?_⟩
    refine h a b fun r => ?_
    have : a * r * b = r * (a * b) := by ring
    rw [this]
    exact P.asIdeal.mul_mem_left r hab
  · rintro ⟨hne, h⟩
    refine ⟨(asIdeal_ne_top_iff P).mp hne, fun a b hab => ?_⟩
    simpa using h (by simpa using hab 1)

/-- The prime two-sided ideals of a commutative ring are its prime spectrum. -/
def primeTwoSidedOrderIso : {P : TwoSidedIdeal R // IsPrimeIdeal P} ≃o PrimeSpectrum R where
  toFun P := ⟨P.val.asIdeal, isPrimeIdeal_iff_asIdeal_isPrime.mp P.property⟩
  invFun I := ⟨TwoSidedIdeal.orderIsoIdeal.symm I.asIdeal,
    isPrimeIdeal_iff_asIdeal_isPrime.mpr (by
      have := TwoSidedIdeal.orderIsoIdeal.apply_symm_apply I.asIdeal
      rw [show (TwoSidedIdeal.orderIsoIdeal.symm I.asIdeal).asIdeal
          = TwoSidedIdeal.orderIsoIdeal (TwoSidedIdeal.orderIsoIdeal.symm I.asIdeal) from rfl,
        this]
      exact I.isPrime)⟩
  left_inv P := Subtype.ext (TwoSidedIdeal.orderIsoIdeal.symm_apply_apply P.val)
  right_inv I := PrimeSpectrum.ext (TwoSidedIdeal.orderIsoIdeal.apply_symm_apply I.asIdeal)
  map_rel_iff' {P Q} := (TwoSidedIdeal.orderIsoIdeal (R := R)).map_rel_iff (a := P.val) (b := Q.val)

/-- **On a commutative ring `ringClassicalKrullDim` is Mathlib's `ringKrullDim`.** -/
theorem ringClassicalKrullDim_eq_ringKrullDim (R : Type*) [CommRing R] :
    ringClassicalKrullDim R = ringKrullDim R :=
  Order.krullDim_eq_of_orderIso primeTwoSidedOrderIso

end Comm

section Simple

variable {R : Type*} [Ring R]

/-- In a simple ring `⊥` is a prime two-sided ideal: if `a ≠ 0` then `1 = ∑ sᵢ a tᵢ`
(`SimpleRing.exists_sum_mul_mul_eq_one`), so `a R b = 0` forces `b = ∑ sᵢ (a tᵢ b) = 0`. -/
theorem isPrimeIdeal_bot_of_isSimpleRing [IsSimpleRing R] [Nontrivial R] :
    IsPrimeIdeal (⊥ : TwoSidedIdeal R) := by
  refine ⟨bot_ne_top, fun a b hab => ?_⟩
  by_cases ha : a = 0
  · exact Or.inl (show a = 0 from ha)
  obtain ⟨n, s, t, hst⟩ := SimpleRing.exists_sum_mul_mul_eq_one ha
  have hz : ∀ r : R, a * r * b = 0 := fun r => hab r
  refine Or.inr (show b = 0 from ?_)
  calc b = (∑ i, s i * a * t i) * b := by rw [hst, one_mul]
    _ = ∑ i, s i * (a * t i * b) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hz (t i), mul_zero]

/-- In a simple ring `⊥` is the *only* prime two-sided ideal. -/
theorem eq_bot_of_isPrimeIdeal_of_isSimpleRing [IsSimpleRing R] {P : TwoSidedIdeal R}
    (hP : IsPrimeIdeal P) : P = ⊥ :=
  (IsSimpleOrder.eq_bot_or_eq_top P).resolve_right hP.1

/-- **A simple ring has classical Krull dimension `0`** — in particular every division ring and
every simple Artinian ring does. -/
theorem ringClassicalKrullDim_eq_zero_of_isSimpleRing (R : Type*) [Ring R] [IsSimpleRing R]
    [Nontrivial R] : ringClassicalKrullDim R = 0 := by
  have : Nonempty {P : TwoSidedIdeal R // IsPrimeIdeal P} := ⟨⊥, isPrimeIdeal_bot_of_isSimpleRing⟩
  have : Subsingleton {P : TwoSidedIdeal R // IsPrimeIdeal P} :=
    ⟨fun P Q => Subtype.ext ((eq_bot_of_isPrimeIdeal_of_isSimpleRing P.property).trans
      (eq_bot_of_isPrimeIdeal_of_isSimpleRing Q.property).symm)⟩
  exact Order.krullDim_eq_zero

end Simple

section Op

variable {R : Type*} [Ring R]

/-- The prime two-sided ideals of `Rᵐᵒᵖ` are the prime two-sided ideals of `R`: the two lattices
of two-sided ideals are identified by `TwoSidedIdeal.opOrderIso`, and the primeness condition
`a * r * b ∈ P` is carried to itself with `a` and `b` interchanged (`isPrimeIdeal_op`). -/
def primeOpOrderIso : {P : TwoSidedIdeal R // IsPrimeIdeal P} ≃o
    {P : TwoSidedIdeal Rᵐᵒᵖ // IsPrimeIdeal P} where
  toFun P := ⟨P.val.op, (isPrimeIdeal_op P.val).mpr P.property⟩
  invFun P := ⟨P.val.unop, (isPrimeIdeal_op P.val.unop).mp (by
    have : P.val.unop.op = P.val := by ext x; simp
    rw [this]; exact P.property)⟩
  left_inv P := Subtype.ext (by ext x; simp)
  right_inv P := Subtype.ext (by ext x; simp)
  map_rel_iff' {P Q} := TwoSidedIdeal.opOrderIso.map_rel_iff (a := P.val) (b := Q.val)

/-- **The classical Krull dimension is left/right symmetric.**  DART's `DIM_000001` therefore
takes the same value on `R` and on `Rᵐᵒᵖ`, which is what lets a "left or right" hypothesis
(side code `4`) be discharged by treating only the left case. -/
theorem ringClassicalKrullDim_op (R : Type*) [Ring R] :
    ringClassicalKrullDim Rᵐᵒᵖ = ringClassicalKrullDim R :=
  (Order.krullDim_eq_of_orderIso (primeOpOrderIso (R := R))).symm

end Op

section Existence

variable {R : Type*} [Ring R]

/-- The **core** of a left ideal `m`: the largest two-sided ideal contained in it,
`{a | a * R ⊆ m}`.  (For `m` maximal this is the annihilator of the simple module `R ⧸ m`, i.e.
a *primitive* ideal.) -/
def coreIdeal (m : Ideal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {a : R | ∀ r : R, a * r ∈ m}
    (fun r => by simp)
    (fun hx hy r => by simpa [add_mul] using m.add_mem (hx r) (hy r))
    (fun hx r => by simpa [neg_mul] using m.neg_mem (hx r))
    (fun {x _} hy r => by simpa [mul_assoc] using m.mul_mem_left x (hy r))
    (fun {_ y} hx r => by simpa [mul_assoc] using hx (y * r))

theorem mem_coreIdeal {m : Ideal R} {a : R} : a ∈ coreIdeal m ↔ ∀ r : R, a * r ∈ m := by
  rw [coreIdeal, TwoSidedIdeal.mem_mk']; rfl

/-- **The core of a maximal left ideal is a prime two-sided ideal.**  (This is the standard fact
that a primitive ideal is prime — Lam, *A First Course in Noncommutative Rings*, Prop. 11.1 —
written out elementwise so that no module theory is needed.) -/
theorem isPrimeIdeal_coreIdeal {m : Ideal R} (hm : m.IsMaximal) : IsPrimeIdeal (coreIdeal m) := by
  refine ⟨?_, fun a b hab => ?_⟩
  · rw [ne_eq, ← TwoSidedIdeal.one_mem_iff, mem_coreIdeal]
    intro h
    exact hm.ne_top (Ideal.eq_top_iff_one m |>.mpr (by simpa using h 1))
  · by_cases hb : b ∈ coreIdeal m
    · exact Or.inr hb
    rw [mem_coreIdeal] at hb
    obtain ⟨s, hs⟩ := not_forall.mp hb
    have htop : m ⊔ Ideal.span {b * s} = ⊤ := by
      by_contra hne
      exact hs (hm.eq_of_le hne le_sup_left ▸ (le_sup_right :
        Ideal.span {b * s} ≤ m ⊔ Ideal.span {b * s}) (Ideal.subset_span rfl))
    have h1 : (1 : R) ∈ m ⊔ Ideal.span {b * s} := htop ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine Or.inl (mem_coreIdeal.mpr fun r => ?_)
    have hexp : (a * r) * u + (a * (r * t) * b) * s = a * r := by
      have hd : (a * r) * u + (a * (r * t) * b) * s = (a * r) * (u + t * (b * s)) := by
        simp [mul_add, mul_assoc]
      have huv' : u + t * (b * s) = 1 := by simpa [smul_eq_mul] using huv
      rw [hd, huv', mul_one]
    have key : (a * r) * u + (a * (r * t) * b) * s ∈ m :=
      m.add_mem (m.mul_mem_left _ hu) (mem_coreIdeal.mp (hab (r * t)) s)
    rwa [hexp] at key

/-- **Every nontrivial ring has a prime two-sided ideal**: the core of any maximal left ideal
(which exists by Krull's theorem, `Ideal.exists_maximal`). -/
theorem exists_isPrimeIdeal (R : Type*) [Ring R] [Nontrivial R] :
    ∃ P : TwoSidedIdeal R, IsPrimeIdeal P :=
  let ⟨m, hm⟩ := Ideal.exists_maximal R
  ⟨coreIdeal m, isPrimeIdeal_coreIdeal hm⟩

instance nonempty_isPrimeIdeal (R : Type*) [Ring R] [Nontrivial R] :
    Nonempty {P : TwoSidedIdeal R // IsPrimeIdeal P} :=
  let ⟨P, hP⟩ := exists_isPrimeIdeal R
  ⟨⟨P, hP⟩⟩

end Existence

section Artinian

variable {R : Type*} [Ring R]

/-- If some power of a two-sided ideal `I` lies in a prime two-sided ideal `P`, then `I ≤ P`.
(Only the elementwise form of primeness is used: `a ∈ I ^ n` and `b ∈ I` give
`a * r * b ∈ I ^ n * I = I ^ (n+1) ≤ P` for every `r`.) -/
theorem le_of_pow_le_of_isPrimeIdeal {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) (I : Ideal R)
    [I.IsTwoSided] : ∀ n : ℕ, I ^ n ≤ P.asIdeal → I ≤ P.asIdeal := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [Submodule.pow_zero, Ideal.one_eq_top] at h
    exact absurd (top_le_iff.mp h) ((asIdeal_ne_top_iff P).mpr hP.1)
  | succ n ih =>
    intro h
    by_cases hn : I ^ n ≤ P.asIdeal
    · exact ih hn
    obtain ⟨a, haI, haP⟩ := IsConcreteLE.not_le_iff_exists.mp hn
    intro b hb
    have key : ∀ r : R, a * r * b ∈ P := fun r => by
      have hm : a * r * b ∈ I ^ n * I := Ideal.mul_mem_mul (Ideal.mul_mem_right r _ haI) hb
      exact h (by rwa [Submodule.pow_succ])
    exact (hP.2 a b key).resolve_left haP

/-- The `R`-module `R ⧸ Ring.jacobson R` is semisimple whenever `R` is semiprimary — the
statement `IsSemiprimaryRing.isSemisimpleRing` gives semisimplicity over the *quotient* ring, and
this restricts the scalars back to `R` along the surjection `R ↠ R ⧸ Ring.jacobson R`. -/
theorem isSemisimpleModule_quotient_jacobson_of_semiprimary (R : Type*) [Ring R]
    [IsSemiprimaryRing R] :
    IsSemisimpleModule R (R ⧸ Ring.jacobson R) := by
  have hsurj : RingHomSurjective (Ideal.Quotient.mk (Ring.jacobson R)) :=
    ⟨Ideal.Quotient.mk_surjective⟩
  let l : (R ⧸ Ring.jacobson R) →ₛₗ[Ideal.Quotient.mk (Ring.jacobson R)] (R ⧸ Ring.jacobson R) :=
    { AddMonoidHom.id _ with
      map_smul' := fun r m => by
        induction m using Quotient.inductionOn with
        | h x => rfl }
  exact (l.isSemisimpleModule_iff_of_bijective Function.bijective_id).mpr
    IsSemiprimaryRing.isSemisimpleRing

/-- **In a left Artinian ring every prime two-sided ideal is maximal among two-sided ideals.**

Let `J = Ring.jacobson R`.  `R` is semiprimary, so `J` is nilpotent — hence `J ≤ P` by
`le_of_pow_le_of_isPrimeIdeal` — and the `R`-module `R ⧸ J` is semisimple.  Choosing an
`R`-module complement `L` of the image of `Q` in `R ⧸ J` and splitting `1 = e + (1 - e)` with
`e ∈ Q`, every `x ∈ Q` satisfies `x * (1 - e) ∈ J ≤ P` (its class lies in both the image of `Q`
and in `L`).  Applying that to `x * r` gives `x * r * (1 - e) ∈ P` for every `r`, so primeness of
`P` forces `x ∈ P` or `1 - e ∈ P`; the latter would put `1 = (1 - e) + e` in `Q`, contradicting
`Q ≠ ⊤`.  So `Q ≤ P`.

No Artin–Wedderburn theory is needed: only the complemented lattice of submodules of `R ⧸ J`. -/
theorem le_of_isPrimeIdeal_of_isArtinianRing [IsArtinianRing R] {P Q : TwoSidedIdeal R}
    (hP : IsPrimeIdeal P) (hQ : Q ≠ ⊤) (hPQ : P ≤ Q) : Q ≤ P := by
  classical
  set J : Ideal R := Ring.jacobson R with hJdef
  -- `J` is nilpotent, hence contained in `P`.
  obtain ⟨n, hn⟩ : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  have hJP : J ≤ P.asIdeal :=
    le_of_pow_le_of_isPrimeIdeal hP J n (by rw [hn]; exact bot_le)
  -- `R ⧸ J` is a semisimple `R`-module, so the image of `Q` has a complement.
  have := isSemisimpleModule_quotient_jacobson_of_semiprimary R
  obtain ⟨L, hL⟩ := exists_isCompl (Submodule.map J.mkQ Q.asIdeal)
  have h1 : J.mkQ 1 ∈ Submodule.map J.mkQ Q.asIdeal ⊔ L := by
    rw [hL.sup_eq_top]; trivial
  obtain ⟨q, hq, l, hl, hql⟩ := Submodule.mem_sup.mp h1
  obtain ⟨e, heQ, hqe⟩ := Submodule.mem_map.mp hq
  have hle : l = J.mkQ (1 - e) := by
    have h2 : J.mkQ (1 - e) = J.mkQ 1 - J.mkQ e := by simp
    rw [h2, hqe, ← hql, add_sub_cancel_left]
  -- every `x ∈ Q` has `x * (1 - e) ∈ J`
  have hkey : ∀ x ∈ Q.asIdeal, x * (1 - e) ∈ J := by
    intro x hx
    have hmem1 : J.mkQ (x * (1 - e)) ∈ Submodule.map J.mkQ Q.asIdeal :=
      Submodule.mem_map_of_mem (Ideal.mul_mem_right _ _ hx)
    have hxl : J.mkQ (x * (1 - e)) = x • l := by
      rw [hle, ← smul_eq_mul, LinearMap.map_smul]
    have hmem2 : J.mkQ (x * (1 - e)) ∈ L := by rw [hxl]; exact L.smul_mem x hl
    have hzero : J.mkQ (x * (1 - e)) = 0 := by
      have hmem : J.mkQ (x * (1 - e)) ∈ Submodule.map J.mkQ Q.asIdeal ⊓ L := ⟨hmem1, hmem2⟩
      rwa [hL.inf_eq_bot, Submodule.mem_bot] at hmem
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
  -- `1 - e ∉ P`, else `1 ∈ Q`
  have hne : (1 - e) ∉ P := by
    intro h
    refine hQ ?_
    rw [← TwoSidedIdeal.one_mem_iff]
    have h1e : (1 : R) = (1 - e) + e := by abel
    rw [h1e]
    exact Q.add_mem (hPQ h) heQ
  intro x hx
  refine (hP.2 x (1 - e) fun r => ?_).resolve_right hne
  exact hJP (hkey (x * r) (Ideal.mul_mem_right r _ hx))

/-- **A nontrivial left Artinian ring has classical Krull dimension `0`.**  This is the content of
DART's `LOG_000544`. -/
theorem ringClassicalKrullDim_eq_zero_of_isArtinianRing (R : Type*) [Ring R] [Nontrivial R]
    [IsArtinianRing R] : ringClassicalKrullDim R = 0 := by
  have hmax : ∀ P : {P : TwoSidedIdeal R // IsPrimeIdeal P}, IsMax P := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ hPQ
    exact le_of_isPrimeIdeal_of_isArtinianRing hP hQ.1 hPQ
  exact le_antisymm (Order.krullDim_nonpos_iff_forall_isMax.mpr hmax) Order.krullDim_nonneg

end Artinian

end DartLean
