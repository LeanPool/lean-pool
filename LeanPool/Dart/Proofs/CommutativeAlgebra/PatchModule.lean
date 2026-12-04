/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Valuation.AlmostMaximal
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Shores–Wiegand, Theorem 5.1 (= Brandal, LNM 723, Theorem 8.1)

> **Theorem (T. Shores and R. Wiegand, *Rings whose finitely generated modules are direct sums of
> cyclics*, J. Algebra **32** (1974) 152–172, Thm. 5.1).**  Suppose `spec R` contains three pairwise
> disjoint Zariski-open sets `U₁, U₂, U₃` whose *patch* closures have a common point.  Then `R` has
> a two-generator module that is not a direct sum of cyclic modules; in particular `R` is not FGC.

The module is `A = (R ⊕ R)/T` with `T = {(a₁ + a₃, a₂ + a₃) : aᵢ ∈ Aᵢ}`, where `Uᵢ = D(Aᵢ)`.
At the common point `z` the three subspaces `Eᵢ ⊆ A(z) = A_z / z A_z` spanned by (fractions of)
elements vanishing on `Uᵢ` are **three distinct lines** in the two-dimensional `κ(z)`-vector space
`A(z)`; if `A = ⊕ⱼ R aⱼ` then every `Eᵢ` would have to contain some `aⱼ(z) ≠ 0`, and the three
indices `j` so obtained are forced to be distinct, which contradicts the direct-sum decomposition.

## What is assumed about the patch topology

Nothing.  The only thing the proof uses about "`z` lies in the patch closure of `U`" is that every
*basic* patch-neighbourhood `D(t) ∩ V(p₁) ∩ … ∩ V(pₙ)` of `z` meets `U`; that is taken here as the
**definition** `IsPatchAdherent`, a purely ideal-theoretic statement.  Constructing the patch
topology on `PrimeSpectrum R` and identifying `IsPatchAdherent U z` with
`z ∈ closure U` in it is done separately, in `DartLean/Slop/CommutativeAlgebra/PatchTopology.lean`
(`PatchModule.mem_patchClosure_iff`).

## Contents

* `VanishesAt a p` — `a` dies in `M_p / p M_p`, spelled without any localisation.
* `IsPatchAdherent V z` — `z` is in the patch closure of `V`.
* `internalProj` — the coordinate projections of an internal direct sum, and the two facts about
  them used below.
* `ShoresWiegand.Setup` — the data of Theorem 5.1.
* `ShoresWiegand.Setup.not_isFGCRing` / `not_isFGCRing_of_patchAdherent_three_opens` — the theorem.
-/

@[expose] public section

universe u v

namespace DartLean

open PrimeSpectrum



/-! ## Vanishing at a prime, without localisation -/

section Vanishing

variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- `a` **vanishes at** the prime `p` when its image in `M_p / p M_p` is zero, spelled without
localisation: some `s ∉ p` has `s • a ∈ p • M`.  (For `M` arbitrary this is exactly the image of
`a` in `M_p` lying in `p M_p`, since `(p • M)_p = p M_p`.) -/
def VanishesAt (a : M) (p : PrimeSpectrum R) : Prop :=
  ∃ s ∉ p.asIdeal, s • a ∈ p.asIdeal • (⊤ : Submodule R M)

theorem VanishesAt.zero (p : PrimeSpectrum R) : VanishesAt (0 : M) p :=
  ⟨1, fun h => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), by simp⟩

theorem VanishesAt.smul {a : M} {p : PrimeSpectrum R} (h : VanishesAt a p) (r : R) :
    VanishesAt (r • a) p := by
  obtain ⟨s, hs, hmem⟩ := h
  exact ⟨s, hs, by rw [smul_comm]; exact Submodule.smul_mem _ r hmem⟩

theorem VanishesAt.add {a b : M} {p : PrimeSpectrum R} (ha : VanishesAt a p)
    (hb : VanishesAt b p) : VanishesAt (a + b) p := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, htb⟩ := hb
  refine ⟨s * t, fun h => ?_, ?_⟩
  · rcases p.isPrime.mem_or_mem h with h | h
    exacts [hs h, ht h]
  · have : (s * t) • (a + b) = t • (s • a) + s • (t • b) := by
      rw [smul_add, ← mul_smul, ← mul_smul, mul_comm t s]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ t hsa) (Submodule.smul_mem _ s htb)

/-- A linear self-map preserves `I • ⊤`. -/
theorem map_mem_smul_top {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (I : Ideal R) {w : M} (hw : w ∈ I • (⊤ : Submodule R M)) :
    f w ∈ I • (⊤ : Submodule R N) := by
  refine Submodule.smul_induction_on hw ?_ ?_
  · intro r hr x _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

end Vanishing

/-! ## Patch adherence -/

section Patch

variable {R : Type u} [CommRing R]

/-- `D(I) = {p ∈ spec R | I ⊄ p}`, the Zariski-open complement of `V(I)`. -/
def dOpen (I : Ideal R) : Set (PrimeSpectrum R) := (zeroLocus (I : Set R))ᶜ

theorem mem_dOpen {I : Ideal R} {M : PrimeSpectrum R} : M ∈ dOpen I ↔ ¬ I ≤ M.asIdeal := by
  simp [dOpen, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]

theorem isOpen_dOpen (I : Ideal R) : IsOpen (dOpen I) := (isClosed_zeroLocus _).isOpen_compl

/-- `z` is **adherent to `V` in the patch (constructible) topology**: every basic patch
neighbourhood `D(t) ∩ V(F)` of `z` (with `t ∉ z` and `F ⊆ z` finite) meets `V`.

This is exactly `z ∈ closure V` for the patch topology, whose basic opens are the sets
`D(t) ∩ V(p₁) ∩ … ∩ V(pₙ)`; it is stated here as a bare ideal-theoretic condition so that
Theorem 5.1 needs no topology at all. -/
def IsPatchAdherent (V : Set (PrimeSpectrum R)) (z : PrimeSpectrum R) : Prop :=
  ∀ t : R, t ∉ z.asIdeal → ∀ F : Set R, F.Finite → (∀ p ∈ F, p ∈ z.asIdeal) →
    ∃ M ∈ V, t ∉ M.asIdeal ∧ ∀ p ∈ F, p ∈ M.asIdeal

theorem IsPatchAdherent.exists_of_notMem {V : Set (PrimeSpectrum R)} {z : PrimeSpectrum R}
    (h : IsPatchAdherent V z) {t : R} (ht : t ∉ z.asIdeal) :
    ∃ M ∈ V, t ∉ M.asIdeal := by
  obtain ⟨M, hM, htM, -⟩ := h t ht ∅ Set.finite_empty (by simp)
  exact ⟨M, hM, htM⟩

theorem IsPatchAdherent.exists_pair {V : Set (PrimeSpectrum R)} {z : PrimeSpectrum R}
    (h : IsPatchAdherent V z) {t p q : R} (ht : t ∉ z.asIdeal) (hp : p ∈ z.asIdeal)
    (hq : q ∈ z.asIdeal) :
    ∃ M ∈ V, t ∉ M.asIdeal ∧ p ∈ M.asIdeal ∧ q ∈ M.asIdeal := by
  obtain ⟨M, hM, htM, hF⟩ := h t ht {p, q} (Set.toFinite _) (by
    rintro x (rfl | rfl) <;> assumption)
  exact ⟨M, hM, htM, hF p (by simp), hF q (by simp)⟩


theorem isPatchAdherent_of_mem {V : Set (PrimeSpectrum R)} {z : PrimeSpectrum R} (hz : z ∈ V) :
    IsPatchAdherent V z := fun _ ht _ _ hF => ⟨z, hz, ht, hF⟩

theorem IsPatchAdherent.mono {V W : Set (PrimeSpectrum R)} {z : PrimeSpectrum R}
    (h : IsPatchAdherent V z) (hVW : V ⊆ W) : IsPatchAdherent W z := by
  intro t ht F hF hFz
  obtain ⟨M, hM, h1, h2⟩ := h t ht F hF hFz
  exact ⟨M, hVW hM, h1, h2⟩

end Patch

section PatchComap

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- **Shores–Wiegand 5.3, the relativisation step**, in its algebraic form: patch adherence
descends along a surjective ring map.  Applied to `R ↠ R ⧸ J` this says that a configuration of
three opens with a common patch-adherent point inside the closed set `V(J)` is a configuration of
the same shape for the ring `R ⧸ J`. -/
theorem IsPatchAdherent.of_comap (f : R →+* S) (hf : Function.Surjective f)
    {V : Set (PrimeSpectrum S)} {z : PrimeSpectrum S}
    (h : IsPatchAdherent (PrimeSpectrum.comap f '' V) (PrimeSpectrum.comap f z)) :
    IsPatchAdherent V z := by
  obtain ⟨σ, hσ⟩ := hf.hasRightInverse
  intro t' ht' F' hF' hF'z
  obtain ⟨t, rfl⟩ := hf t'
  obtain ⟨M, ⟨M', hM', rfl⟩, htM, hFM⟩ :=
    h t (fun hc => ht' (Ideal.mem_comap.1 hc)) (σ '' F') (hF'.image σ) (by
      rintro _ ⟨x, hx, rfl⟩
      exact Ideal.mem_comap.2 (by rw [hσ x]; exact hF'z x hx))
  refine ⟨M', hM', fun hc => htM (Ideal.mem_comap.2 hc), fun p hp => ?_⟩
  have := hFM (σ p) ⟨p, hp, rfl⟩
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hσ p] at this
  exact this

end PatchComap

/-! ## Coordinate projections of an internal direct sum -/

section Internal

variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [DecidableEq ι] {C : ι → Submodule R M}

/-- The `i`-th coordinate projection attached to an internal direct sum decomposition. -/
noncomputable def internalProj (h : DirectSum.IsInternal C) (i : ι) : M →ₗ[R] M :=
  (C i).subtype ∘ₗ (DirectSum.component R ι (fun j => (C j : Submodule R M)) i) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap C) h).symm.toLinearMap

theorem internalProj_mem (h : DirectSum.IsInternal C) (i : ι) (a : M) :
    internalProj h i a ∈ C i := SetLike.coe_mem _

theorem internalProj_eq_self (h : DirectSum.IsInternal C) {i : ι} {a : M} (ha : a ∈ C i) :
    internalProj h i a = a := by
  change ((LinearEquiv.ofBijective (DirectSum.coeLinearMap C) h).symm a i : M) = a
  rw [h.ofBijective_coeLinearMap_of_mem ha]

theorem internalProj_eq_zero (h : DirectSum.IsInternal C) {i j : ι} {a : M} (ha : a ∈ C j)
    (hij : j ≠ i) : internalProj h i a = 0 := by
  change ((LinearEquiv.ofBijective (DirectSum.coeLinearMap C) h).symm a i : M) = 0
  rw [h.ofBijective_coeLinearMap_of_mem_ne hij ha]
  rfl

/-- Every element is the (finite) sum of its coordinates. -/
theorem exists_finset_sum_internalProj (h : DirectSum.IsInternal C) (a : M) :
    ∃ s : Finset ι, a = ∑ i ∈ s, internalProj h i a := by
  have hmem : a ∈ ⨆ i, C i := by rw [h.submodule_iSup_eq_top]; trivial
  obtain ⟨s, hs⟩ := Submodule.exists_finset_of_mem_iSup C hmem
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum C a).1 hs
  refine ⟨s, ?_⟩
  have key : ∀ j ∈ s, internalProj h j a = (μ j : M) := by
    intro j hj
    rw [← hμ, map_sum]
    rw [Finset.sum_eq_single j]
    · exact internalProj_eq_self h (μ j).property
    · intro i _ hij
      exact internalProj_eq_zero h (μ i).property hij
    · intro hj'; exact absurd hj hj'
  rw [Finset.sum_congr rfl key, hμ]

theorem VanishesAt.internalProj_of (h : DirectSum.IsInternal C) {a : M} {p : PrimeSpectrum R}
    (ha : VanishesAt a p) (i : ι) : VanishesAt (internalProj h i a) p := by
  obtain ⟨s, hs, hmem⟩ := ha
  refine ⟨s, hs, ?_⟩
  rw [← map_smul]
  exact map_mem_smul_top _ _ hmem

end Internal

/-! ## The Shores–Wiegand module -/

namespace ShoresWiegand

variable {R : Type u} [CommRing R]

/-- `T = {(a₁ + a₃, a₂ + a₃) : aᵢ ∈ Iᵢ} ⊆ R ⊕ R`. -/
def relSub (I₁ I₂ I₃ : Ideal R) : Submodule R (R × R) where
  carrier := {v | ∃ a ∈ I₁, ∃ b ∈ I₂, ∃ c ∈ I₃, v = (a + c, b + c)}
  add_mem' := by
    rintro x y ⟨a, ha, b, hb, c, hc, rfl⟩ ⟨a', ha', b', hb', c', hc', rfl⟩
    refine ⟨a + a', I₁.add_mem ha ha', b + b', I₂.add_mem hb hb', c + c', I₃.add_mem hc hc', ?_⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  zero_mem' := ⟨0, I₁.zero_mem, 0, I₂.zero_mem, 0, I₃.zero_mem, by simp [Prod.ext_iff]⟩
  smul_mem' := by
    rintro r x ⟨a, ha, b, hb, c, hc, rfl⟩
    refine ⟨r * a, I₁.mul_mem_left _ ha, r * b, I₂.mul_mem_left _ hb,
      r * c, I₃.mul_mem_left _ hc, ?_⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    constructor <;> ring

theorem mem_relSub {I₁ I₂ I₃ : Ideal R} {v : R × R} :
    v ∈ relSub I₁ I₂ I₃ ↔ ∃ a ∈ I₁, ∃ b ∈ I₂, ∃ c ∈ I₃, v = (a + c, b + c) := Iff.rfl

/-- The data of Shores–Wiegand Theorem 5.1: three ideals whose basic opens `D(Iᵢ)` are pairwise
disjoint, together with a prime `z` adherent to all three in the patch topology. -/
structure Setup (R : Type u) [CommRing R] where
  /-- the first ideal -/
  I₁ : Ideal R
  /-- the second ideal -/
  I₂ : Ideal R
  /-- the third ideal -/
  I₃ : Ideal R
  /-- the common patch-adherent point -/
  z : PrimeSpectrum R
  /-- `z` is adherent to `D(I₁)` -/
  adh₁ : IsPatchAdherent (dOpen I₁) z
  /-- `z` is adherent to `D(I₂)` -/
  adh₂ : IsPatchAdherent (dOpen I₂) z
  /-- `z` is adherent to `D(I₃)` -/
  adh₃ : IsPatchAdherent (dOpen I₃) z
  /-- `D(I₁)` and `D(I₂)` are disjoint -/
  disj₁₂ : Disjoint (dOpen I₁) (dOpen I₂)
  /-- `D(I₁)` and `D(I₃)` are disjoint -/
  disj₁₃ : Disjoint (dOpen I₁) (dOpen I₃)
  /-- `D(I₂)` and `D(I₃)` are disjoint -/
  disj₂₃ : Disjoint (dOpen I₂) (dOpen I₃)

namespace Setup

variable (S : Setup R)

/-! ### Elementary consequences of disjointness and adherence -/

private theorem le_of_disj {I J : Ideal R} (hdisj : Disjoint (dOpen I) (dOpen J))
    (h : IsPatchAdherent (dOpen J) S.z) : I ≤ S.z.asIdeal := by
  by_contra hle
  obtain ⟨t, htI, htz⟩ := IsConcreteLE.not_le_iff_exists.1 hle
  obtain ⟨M, hM, htM⟩ := h.exists_of_notMem htz
  exact Set.disjoint_left.1 hdisj (mem_dOpen.2 fun hc => htM (hc htI)) hM

theorem I₁_le : S.I₁ ≤ S.z.asIdeal := S.le_of_disj S.disj₁₂ S.adh₂
theorem I₂_le : S.I₂ ≤ S.z.asIdeal := S.le_of_disj S.disj₁₂.symm S.adh₁
theorem I₃_le : S.I₃ ≤ S.z.asIdeal := S.le_of_disj S.disj₁₃.symm S.adh₁

private theorem le_of_mem_dOpen {I J : Ideal R} (hdisj : Disjoint (dOpen I) (dOpen J))
    {M : PrimeSpectrum R} (hM : M ∈ dOpen I) : J ≤ M.asIdeal := by
  by_contra hle
  exact Set.disjoint_left.1 hdisj hM (mem_dOpen.2 hle)

/-! ### The module `A = (R ⊕ R)/T` -/

/-- The two-generator module `A = (R ⊕ R)/T` of Shores–Wiegand 5.1. -/
abbrev Mod : Type u := (R × R) ⧸ relSub S.I₁ S.I₂ S.I₃

/-- The image of `(x, y)` in `A`. -/
abbrev q (v : R × R) : S.Mod := Submodule.Quotient.mk v

/-- The first generator `(1,0) + T`. -/
abbrev b₁ : S.Mod := S.q (1, 0)

/-- The second generator `(0,1) + T`. -/
abbrev b₂ : S.Mod := S.q (0, 1)

theorem q_eq_iff {v w : R × R} : S.q v = S.q w ↔ v - w ∈ relSub S.I₁ S.I₂ S.I₃ :=
  Submodule.Quotient.eq _

theorem q_smul (r : R) (v : R × R) : S.q (r • v) = r • S.q v := rfl

theorem q_add (v w : R × R) : S.q (v + w) = S.q v + S.q w := rfl

theorem q_surjective : Function.Surjective S.q := Submodule.Quotient.mk_surjective _

theorem q_eq_smul (x y : R) : S.q (x, y) = x • S.b₁ + y • S.b₂ := by
  rw [← S.q_smul, ← S.q_smul, ← S.q_add]
  norm_num

instance : Module.Finite R S.Mod :=
  Module.Finite.of_surjective (relSub S.I₁ S.I₂ S.I₃).mkQ (Submodule.mkQ_surjective _)

/-- Membership in `J • A` is visible on representatives. -/
theorem mem_smul_top {J : Ideal R} {w : S.Mod} :
    w ∈ J • (⊤ : Submodule R S.Mod) ↔ ∃ x ∈ J, ∃ y ∈ J, w = S.q (x, y) := by
  constructor
  · intro hw
    refine Submodule.smul_induction_on hw ?_ ?_
    · rintro r hr x -
      obtain ⟨⟨p, q⟩, rfl⟩ := S.q_surjective x
      exact ⟨r * p, J.mul_mem_right _ hr, r * q, J.mul_mem_right _ hr, rfl⟩
    · rintro x y ⟨p, hp, q, hq, rfl⟩ ⟨p', hp', q', hq', rfl⟩
      exact ⟨p + p', J.add_mem hp hp', q + q', J.add_mem hq hq', (S.q_add _ _).symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [S.q_eq_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem_smul hx Submodule.mem_top)
      (Submodule.smul_mem_smul hy Submodule.mem_top)

/-! ### The residue field at `z` and the evaluation map -/

/-- The residue field `κ(z) = R_z / z R_z`. -/
abbrev Res : Type u := S.z.asIdeal.ResidueField

theorem algebraMap_eq_zero_iff {x : R} : algebraMap R S.Res x = 0 ↔ x ∈ S.z.asIdeal :=
  Ideal.algebraMap_residueField_eq_zero

theorem algebraMap_ne_zero {x : R} (hx : x ∉ S.z.asIdeal) : algebraMap R S.Res x ≠ 0 :=
  fun h => hx (S.algebraMap_eq_zero_iff.1 h)

/-- Every element of `κ(z)` is a fraction of elements of `R`. -/
theorem exists_frac (c : S.Res) : ∃ x u : R, u ∉ S.z.asIdeal ∧
    c * algebraMap R S.Res u = algebraMap R S.Res x := by
  obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (M := nonZeroDivisors (R ⧸ S.z.asIdeal)) c
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (b : R ⧸ S.z.asIdeal)
  refine ⟨x, u, ?_, ?_⟩
  · intro hmem
    have hb0 : (b : R ⧸ S.z.asIdeal) = 0 := by
      rw [← hu, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
    have := b.property
    rw [hb0] at this
    exact zero_notMem_nonZeroDivisors this
  · rw [← hu] at hb
    simpa using hb

/-- Scalars from `R` act on `κ(z) × κ(z)` through `algebraMap`. -/
theorem smul_res (r : R) (v : S.Res × S.Res) : r • v = (algebraMap R S.Res r) • v := by
  ext <;> simp [Algebra.smul_def]

/-- The evaluation `A → A(z) = κ(z) ⊕ κ(z)`.  It is an isomorphism onto `κ(z)²` because the
three ideals are contained in `z`. -/
noncomputable def ev : S.Mod →ₗ[R] (S.Res × S.Res) :=
  (relSub S.I₁ S.I₂ S.I₃).liftQ ((Algebra.linearMap R S.Res).prodMap (Algebra.linearMap R S.Res))
    (by
      rintro v ⟨a, ha, b, hb, c, hc, rfl⟩
      have ha' : a + c ∈ S.z.asIdeal := S.z.asIdeal.add_mem (S.I₁_le ha) (S.I₃_le hc)
      have hb' : b + c ∈ S.z.asIdeal := S.z.asIdeal.add_mem (S.I₂_le hb) (S.I₃_le hc)
      simp only [LinearMap.mem_ker, LinearMap.prodMap_apply, Algebra.linearMap_apply,
        Prod.mk_eq_zero]
      exact ⟨S.algebraMap_eq_zero_iff.2 ha', S.algebraMap_eq_zero_iff.2 hb'⟩)

@[simp] theorem ev_mk (x y : R) :
    S.ev (S.q (x, y)) = (algebraMap R S.Res x, algebraMap R S.Res y) := rfl

theorem ev_b₁ : S.ev S.b₁ = (1, 0) := by simp

theorem ev_b₂ : S.ev S.b₂ = (0, 1) := by simp

theorem ev_eq_zero_iff {w : S.Mod} : S.ev w = 0 ↔ w ∈ S.z.asIdeal • (⊤ : Submodule R S.Mod) := by
  constructor
  · intro hw
    obtain ⟨⟨x, y⟩, rfl⟩ := S.q_surjective w
    rw [ev_mk, Prod.mk_eq_zero] at hw
    exact S.mem_smul_top.2 ⟨x, S.algebraMap_eq_zero_iff.1 hw.1, y,
      S.algebraMap_eq_zero_iff.1 hw.2, rfl⟩
  · intro hw
    obtain ⟨x, hx, y, hy, rfl⟩ := S.mem_smul_top.1 hw
    rw [ev_mk, S.algebraMap_eq_zero_iff.2 hx, S.algebraMap_eq_zero_iff.2 hy]
    rfl

theorem ev_smul (r : R) (a : S.Mod) : S.ev (r • a) = (algebraMap R S.Res r) • S.ev a := by
  rw [map_smul, S.smul_res]

/-! ### The generators vanish on their opens -/

theorem vanishesAt_b₁ {M : PrimeSpectrum R} (hM : M ∈ dOpen S.I₁) : VanishesAt S.b₁ M := by
  obtain ⟨r, hr, hrM⟩ := IsConcreteLE.not_le_iff_exists.1 (mem_dOpen.1 hM)
  refine ⟨r, hrM, ?_⟩
  have : r • S.b₁ = 0 := by
    rw [← S.q_smul]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    exact ⟨r, hr, 0, S.I₂.zero_mem, 0, S.I₃.zero_mem, by simp⟩
  rw [this]
  exact Submodule.zero_mem _

theorem vanishesAt_b₂ {M : PrimeSpectrum R} (hM : M ∈ dOpen S.I₂) : VanishesAt S.b₂ M := by
  obtain ⟨r, hr, hrM⟩ := IsConcreteLE.not_le_iff_exists.1 (mem_dOpen.1 hM)
  refine ⟨r, hrM, ?_⟩
  have : r • S.b₂ = 0 := by
    rw [← S.q_smul]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    exact ⟨0, S.I₁.zero_mem, r, hr, 0, S.I₃.zero_mem, by simp⟩
  rw [this]
  exact Submodule.zero_mem _

theorem vanishesAt_b₁_add_b₂ {M : PrimeSpectrum R} (hM : M ∈ dOpen S.I₃) :
    VanishesAt (S.b₁ + S.b₂) M := by
  obtain ⟨r, hr, hrM⟩ := IsConcreteLE.not_le_iff_exists.1 (mem_dOpen.1 hM)
  refine ⟨r, hrM, ?_⟩
  have : r • (S.b₁ + S.b₂) = 0 := by
    rw [smul_add, ← S.q_smul, ← S.q_smul, ← S.q_add]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    exact ⟨0, S.I₁.zero_mem, 0, S.I₂.zero_mem, r, hr, by simp⟩
  rw [this]
  exact Submodule.zero_mem _

/-! ### The subspaces `Eᵢ` -/

/-- `E V ⊆ A(z)` is the `κ(z)`-span of the images of the elements of `A` that vanish on `V`.
For `V = Uᵢ` this is Shores–Wiegand's `Eᵢ`. -/
def E (V : Set (PrimeSpectrum R)) : Submodule S.Res (S.Res × S.Res) where
  carrier := {v | ∃ (a : S.Mod) (s : R), s ∉ S.z.asIdeal ∧ (∀ M ∈ V, VanishesAt a M) ∧
    (algebraMap R S.Res s) • v = S.ev a}
  zero_mem' :=
    ⟨0, 1, fun h => S.z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),
      fun M _ => VanishesAt.zero M, by simp⟩
  add_mem' := by
    rintro v w ⟨a, s, hs, hav, hva⟩ ⟨b, t, ht, hbv, hvb⟩
    refine ⟨t • a + s • b, s * t, ?_, ?_, ?_⟩
    · intro h; rcases S.z.isPrime.mem_or_mem h with h | h; exacts [hs h, ht h]
    · intro M hM
      exact ((hav M hM).smul t).add ((hbv M hM).smul s)
    · rw [map_add, S.ev_smul, S.ev_smul, ← hva, ← hvb, map_mul]
      module
  smul_mem' := by
    rintro c v ⟨a, s, hs, hav, hva⟩
    obtain ⟨x, u, hu, hxu⟩ := S.exists_frac c
    refine ⟨x • a, s * u, ?_, ?_, ?_⟩
    · intro h; rcases S.z.isPrime.mem_or_mem h with h | h; exacts [hs h, hu h]
    · intro M hM; exact (hav M hM).smul x
    · rw [S.ev_smul, ← hva, map_mul, smul_smul, smul_smul, ← hxu]
      ring_nf

theorem mem_E {V : Set (PrimeSpectrum R)} {v : S.Res × S.Res} :
    v ∈ S.E V ↔ ∃ (a : S.Mod) (s : R), s ∉ S.z.asIdeal ∧ (∀ M ∈ V, VanishesAt a M) ∧
      (algebraMap R S.Res s) • v = S.ev a := Iff.rfl

theorem ev_mem_E {V : Set (PrimeSpectrum R)} {a : S.Mod} (ha : ∀ M ∈ V, VanishesAt a M) :
    S.ev a ∈ S.E V :=
  ⟨a, 1, fun h => S.z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), ha, by simp⟩

/-- **Shores–Wiegand 5.2 / Brandal's first claim.**  If the class of `a` lies in `E U` and `z` is
patch-adherent to `U`, then `a` actually vanishes at some point of `U`. -/
theorem exists_vanishesAt_of_mem_E {V : Set (PrimeSpectrum R)} (hV : IsPatchAdherent V S.z)
    {a : S.Mod} (ha : S.ev a ∈ S.E V) : ∃ M ∈ V, VanishesAt a M := by
  obtain ⟨a', t, ht, ha'v, hta⟩ := ha
  -- `t • a - a'` has zero image, hence is `mk (p₁, p₂)` with `p₁, p₂ ∈ z`.
  have hzero : S.ev (t • a - a') = 0 := by
    rw [map_sub, S.ev_smul, hta, sub_self]
  obtain ⟨p, hp, q, hq, hpq⟩ := S.mem_smul_top.1 (S.ev_eq_zero_iff.1 hzero)
  obtain ⟨M, hM, htM, hpM, hqM⟩ := hV.exists_pair ht hp hq
  obtain ⟨s, hs, hs'⟩ := ha'v M hM
  refine ⟨M, hM, s * t, ?_, ?_⟩
  · intro h; rcases M.isPrime.mem_or_mem h with h | h; exacts [hs h, htM h]
  · have hta' : t • a = a' + S.q (p, q) := by
      rw [← hpq]; abel
    have : (s * t) • a = s • a' + S.q (s * p, s * q) := by
      rw [mul_smul, hta', smul_add]
      congr 1
    rw [this]
    exact Submodule.add_mem _ hs'
      (S.mem_smul_top.2 ⟨s * p, M.asIdeal.mul_mem_left _ hpM, s * q,
        M.asIdeal.mul_mem_left _ hqM, rfl⟩)

/-! ### The three lines -/

theorem ev_b₂_notMem_E₁ : S.ev S.b₂ ∉ S.E (dOpen S.I₁) := by
  intro hmem
  obtain ⟨M, hM, s, hs, hsmem⟩ := S.exists_vanishesAt_of_mem_E S.adh₁ hmem
  -- `s • b₂ = mk (0, s) ∈ M • A`
  have h : S.q (0, s) ∈ M.asIdeal • (⊤ : Submodule R S.Mod) := by
    have : S.q (0, s) = s • S.b₂ := by rw [← S.q_smul]; norm_num
    rw [this]; exact hsmem
  obtain ⟨m₁, hm₁, m₂, hm₂, hmk⟩ := S.mem_smul_top.1 h
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, heq⟩ := S.q_eq_iff.1 hmk
  have h2 : s - m₂ = r₂ + r₃ := congrArg Prod.snd heq
  have : s ∈ M.asIdeal := by
    have hI₂ : S.I₂ ≤ M.asIdeal := le_of_mem_dOpen S.disj₁₂ hM
    have hI₃ : S.I₃ ≤ M.asIdeal := le_of_mem_dOpen S.disj₁₃ hM
    have : s = m₂ + (r₂ + r₃) := by linear_combination h2
    rw [this]
    exact M.asIdeal.add_mem hm₂ (M.asIdeal.add_mem (hI₂ hr₂) (hI₃ hr₃))
  exact hs this

theorem ev_b₁_notMem_E₂ : S.ev S.b₁ ∉ S.E (dOpen S.I₂) := by
  intro hmem
  obtain ⟨M, hM, s, hs, hsmem⟩ := S.exists_vanishesAt_of_mem_E S.adh₂ hmem
  have h : S.q (s, 0) ∈ M.asIdeal • (⊤ : Submodule R S.Mod) := by
    have : S.q (s, 0) = s • S.b₁ := by rw [← S.q_smul]; norm_num
    rw [this]; exact hsmem
  obtain ⟨m₁, hm₁, m₂, hm₂, hmk⟩ := S.mem_smul_top.1 h
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, heq⟩ := S.q_eq_iff.1 hmk
  have h1 : s - m₁ = r₁ + r₃ := congrArg Prod.fst heq
  have : s ∈ M.asIdeal := by
    have hI₁ : S.I₁ ≤ M.asIdeal := le_of_mem_dOpen S.disj₁₂.symm hM
    have hI₃ : S.I₃ ≤ M.asIdeal := le_of_mem_dOpen S.disj₂₃ hM
    have : s = m₁ + (r₁ + r₃) := by linear_combination h1
    rw [this]
    exact M.asIdeal.add_mem hm₁ (M.asIdeal.add_mem (hI₁ hr₁) (hI₃ hr₃))
  exact hs this

theorem ev_b₁_notMem_E₃ : S.ev S.b₁ ∉ S.E (dOpen S.I₃) := by
  intro hmem
  obtain ⟨M, hM, s, hs, hsmem⟩ := S.exists_vanishesAt_of_mem_E S.adh₃ hmem
  have h : S.q (s, 0) ∈ M.asIdeal • (⊤ : Submodule R S.Mod) := by
    have : S.q (s, 0) = s • S.b₁ := by rw [← S.q_smul]; norm_num
    rw [this]; exact hsmem
  obtain ⟨m₁, hm₁, m₂, hm₂, hmk⟩ := S.mem_smul_top.1 h
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, heq⟩ := S.q_eq_iff.1 hmk
  have h1 : s - m₁ = r₁ + r₃ := congrArg Prod.fst heq
  have h2 : (0 : R) - m₂ = r₂ + r₃ := congrArg Prod.snd heq
  have : s ∈ M.asIdeal := by
    have hI₁ : S.I₁ ≤ M.asIdeal := le_of_mem_dOpen S.disj₁₃.symm hM
    have hI₂ : S.I₂ ≤ M.asIdeal := le_of_mem_dOpen S.disj₂₃.symm hM
    have hs' : s = m₁ + r₁ + (-m₂ - r₂) := by linear_combination h1 - h2
    rw [hs']
    exact M.asIdeal.add_mem (M.asIdeal.add_mem hm₁ (hI₁ hr₁))
      (M.asIdeal.sub_mem (M.asIdeal.neg_mem hm₂) (hI₂ hr₂))
  exact hs this

theorem ev_b₂_notMem_E₃ : S.ev S.b₂ ∉ S.E (dOpen S.I₃) := by
  intro hmem
  refine S.ev_b₁_notMem_E₃ ?_
  have h : S.ev (S.b₁ + S.b₂) ∈ S.E (dOpen S.I₃) :=
    S.ev_mem_E fun M hM => S.vanishesAt_b₁_add_b₂ hM
  rw [map_add] at h
  simpa using Submodule.sub_mem _ h hmem

/-- `E₁` is contained in the line `κ(z) · (1,0)`. -/
theorem E₁_snd_eq_zero {v : S.Res × S.Res} (hv : v ∈ S.E (dOpen S.I₁)) : v.2 = 0 := by
  by_contra hne
  refine S.ev_b₂_notMem_E₁ ?_
  have h1 : S.ev S.b₁ ∈ S.E (dOpen S.I₁) := S.ev_mem_E fun M hM => S.vanishesAt_b₁ hM
  have : (v.2)⁻¹ • (v - v.1 • S.ev S.b₁) ∈ S.E (dOpen S.I₁) :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ h1))
  rwa [show (v.2)⁻¹ • (v - v.1 • S.ev S.b₁) = S.ev S.b₂ by
    rw [ev_b₁, ev_b₂]
    ext <;> simp [Prod.smul_def, inv_mul_cancel₀ hne]] at this

/-- `E₂` is contained in the line `κ(z) · (0,1)`. -/
theorem E₂_fst_eq_zero {v : S.Res × S.Res} (hv : v ∈ S.E (dOpen S.I₂)) : v.1 = 0 := by
  by_contra hne
  refine S.ev_b₁_notMem_E₂ ?_
  have h2 : S.ev S.b₂ ∈ S.E (dOpen S.I₂) := S.ev_mem_E fun M hM => S.vanishesAt_b₂ hM
  have : (v.1)⁻¹ • (v - v.2 • S.ev S.b₂) ∈ S.E (dOpen S.I₂) :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ h2))
  rwa [show (v.1)⁻¹ • (v - v.2 • S.ev S.b₂) = S.ev S.b₁ by
    rw [ev_b₁, ev_b₂]
    ext <;> simp [Prod.smul_def, inv_mul_cancel₀ hne]] at this

/-- `E₃` is contained in the line `κ(z) · (1,1)`. -/
theorem E₃_fst_eq_snd {v : S.Res × S.Res} (hv : v ∈ S.E (dOpen S.I₃)) : v.1 = v.2 := by
  by_contra hne
  have hne' : v.1 - v.2 ≠ 0 := sub_ne_zero.2 hne
  refine S.ev_b₁_notMem_E₃ ?_
  have h3 : S.ev (S.b₁ + S.b₂) ∈ S.E (dOpen S.I₃) :=
    S.ev_mem_E fun M hM => S.vanishesAt_b₁_add_b₂ hM
  have : (v.1 - v.2)⁻¹ • (v - v.2 • S.ev (S.b₁ + S.b₂)) ∈ S.E (dOpen S.I₃) :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ h3))
  rwa [show (v.1 - v.2)⁻¹ • (v - v.2 • S.ev (S.b₁ + S.b₂)) = S.ev S.b₁ by
    rw [map_add, ev_b₁, ev_b₂]
    ext <;> simp [Prod.smul_def, inv_mul_cancel₀ hne']] at this


/-! ### The endgame: `A` is not a direct sum of cyclic modules -/

include S in
/-- **Shores–Wiegand, Theorem 5.1** (= Brandal LNM 723, Theorem 8.1).

If three pairwise disjoint basic opens `D(I₁), D(I₂), D(I₃)` of `spec R` have a common
patch-adherent point, then the two-generator module `A = (R ⊕ R)/T` is not a direct sum of cyclic
submodules; in particular `R` is not an FGC ring. -/
theorem not_isFGCRing : ¬ IsFGCRing R := by
  intro hR
  obtain ⟨ι, C, hint, hprin⟩ := hR S.Mod inferInstance
  let _ := Classical.decEq ι
  have hgen : ∀ j, ∃ a, C j = Submodule.span R {a} := fun j => by
    have := hprin j
    exact Submodule.IsPrincipal.principal (C j)
  choose g hg using hgen
  have hgmem : ∀ j, g j ∈ C j := fun j => by
    rw [hg j]; exact Submodule.mem_span_singleton_self _
  -- For every open `V` and every `a` vanishing on `V` with `a(z) ≠ 0`, some generator of the
  -- decomposition has nonzero image lying in `E V`.
  have key : ∀ (V : Set (PrimeSpectrum R)) (a : S.Mod), (∀ M ∈ V, VanishesAt a M) →
      S.ev a ≠ 0 → ∃ j : ι, S.ev (g j) ≠ 0 ∧ S.ev (g j) ∈ S.E V := by
    intro V a hav hne
    obtain ⟨s, hs⟩ := exists_finset_sum_internalProj hint a
    have hcoord : ∀ j, ∀ M ∈ V, VanishesAt (internalProj hint j a) M := fun j M hM =>
      (hav M hM).internalProj_of hint j
    have hsum : S.ev a = ∑ j ∈ s, S.ev (internalProj hint j a) := by
      conv_lhs => rw [hs]
      rw [map_sum]
    obtain ⟨j, hjs, hjne⟩ : ∃ j ∈ s, S.ev (internalProj hint j a) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (by rw [hsum, Finset.sum_eq_zero hcon])
    obtain ⟨c, hc⟩ : ∃ c : R, c • g j = internalProj hint j a := by
      have := internalProj_mem hint j a
      rw [hg j, Submodule.mem_span_singleton] at this
      exact this
    have hcne : algebraMap R S.Res c ≠ 0 := by
      intro h0
      exact hjne (by rw [← hc, S.ev_smul, h0, zero_smul])
    refine ⟨j, fun h0 => hjne (by rw [← hc, S.ev_smul, h0, smul_zero]), ?_⟩
    have hmem : S.ev (internalProj hint j a) ∈ S.E V := S.ev_mem_E (hcoord j)
    have : (algebraMap R S.Res c)⁻¹ • S.ev (internalProj hint j a) ∈ S.E V :=
      Submodule.smul_mem _ _ hmem
    rwa [← hc, S.ev_smul, smul_smul, inv_mul_cancel₀ hcne, one_smul] at this
  obtain ⟨j₁, hj₁ne, hj₁E⟩ := key (dOpen S.I₁) S.b₁ (fun M hM => S.vanishesAt_b₁ hM) (by
    rw [ev_b₁]; simp)
  obtain ⟨j₂, hj₂ne, hj₂E⟩ := key (dOpen S.I₂) S.b₂ (fun M hM => S.vanishesAt_b₂ hM) (by
    rw [ev_b₂]; simp)
  obtain ⟨j₃, hj₃ne, hj₃E⟩ := key (dOpen S.I₃) (S.b₁ + S.b₂)
    (fun M hM => S.vanishesAt_b₁_add_b₂ hM) (by rw [map_add, ev_b₁, ev_b₂]; simp)
  -- The three images lie on the three distinct lines, so the three indices are distinct.
  have hl₁ : (S.ev (g j₁)).2 = 0 := S.E₁_snd_eq_zero hj₁E
  have hl₂ : (S.ev (g j₂)).1 = 0 := S.E₂_fst_eq_zero hj₂E
  have hl₃ : (S.ev (g j₃)).1 = (S.ev (g j₃)).2 := S.E₃_fst_eq_snd hj₃E
  have hc₁ : (S.ev (g j₁)).1 ≠ 0 := fun h => hj₁ne (Prod.ext h hl₁)
  have hc₂ : (S.ev (g j₂)).2 ≠ 0 := fun h => hj₂ne (Prod.ext hl₂ h)
  have hc₃ : (S.ev (g j₃)).1 ≠ 0 := fun h => hj₃ne (Prod.ext h (hl₃ ▸ h))
  have h₁₃ : j₁ ≠ j₃ := by
    rintro rfl; exact hc₃ (hl₃.trans hl₁)
  have h₂₃ : j₂ ≠ j₃ := by
    rintro rfl; exact hc₃ hl₂
  -- Clear denominators: `u • g j₃ = x₁ • g j₁ + x₂ • g j₂` modulo `z`.
  obtain ⟨y₁, u₁, hu₁, hy₁⟩ := S.exists_frac ((S.ev (g j₃)).1 * (S.ev (g j₁)).1⁻¹)
  obtain ⟨y₂, u₂, hu₂, hy₂⟩ := S.exists_frac ((S.ev (g j₃)).1 * (S.ev (g j₂)).2⁻¹)
  have hune : algebraMap R S.Res (u₁ * u₂) ≠ 0 :=
    S.algebraMap_ne_zero (fun h => by
      rcases S.z.isPrime.mem_or_mem h with h | h; exacts [hu₁ h, hu₂ h])
  have hzero : S.ev ((u₁ * u₂) • g j₃ - (y₁ * u₂) • g j₁ - (y₂ * u₁) • g j₂) = 0 := by
    rw [map_sub, map_sub, S.ev_smul, S.ev_smul, S.ev_smul]
    have hρ₁ : algebraMap R S.Res (y₁ * u₂) * (S.ev (g j₁)).1
        = algebraMap R S.Res (u₁ * u₂) * (S.ev (g j₃)).1 := by
      rw [map_mul, map_mul, ← hy₁]
      field_simp
    have hρ₂ : algebraMap R S.Res (y₂ * u₁) * (S.ev (g j₂)).2
        = algebraMap R S.Res (u₁ * u₂) * (S.ev (g j₃)).1 := by
      rw [map_mul, map_mul, ← hy₂]
      field_simp
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      rw [hl₂, hρ₁]
      ring
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
      rw [hl₁, ← hl₃, hρ₂]
      ring
  have hmem := S.ev_eq_zero_iff.1 hzero
  have hproj := map_mem_smul_top (internalProj hint j₃) S.z.asIdeal hmem
  rw [map_sub, map_sub, map_smul, map_smul, map_smul,
    internalProj_eq_self hint (hgmem j₃), internalProj_eq_zero hint (hgmem j₁) h₁₃,
    internalProj_eq_zero hint (hgmem j₂) h₂₃, smul_zero, smul_zero, sub_zero, sub_zero] at hproj
  have := S.ev_eq_zero_iff.2 hproj
  rw [S.ev_smul, smul_eq_zero] at this
  rcases this with h | h
  · exact hune h
  · exact hj₃ne h

end Setup

/-- **Shores–Wiegand, Theorem 5.1**, packaged for arbitrary Zariski-open sets.

If `U₁, U₂, U₃` are pairwise disjoint open subsets of `spec R` and some prime `z` is adherent to
all three in the patch topology (`IsPatchAdherent`), then `R` is not an FGC ring. -/
theorem not_isFGCRing_of_patchAdherent_three_opens {R : Type u} [CommRing R]
    (U₁ U₂ U₃ : Set (PrimeSpectrum R)) (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂) (ho₃ : IsOpen U₃)
    (hd₁₂ : Disjoint U₁ U₂) (hd₁₃ : Disjoint U₁ U₃) (hd₂₃ : Disjoint U₂ U₃)
    (z : PrimeSpectrum R) (ha₁ : IsPatchAdherent U₁ z) (ha₂ : IsPatchAdherent U₂ z)
    (ha₃ : IsPatchAdherent U₃ z) : ¬ IsFGCRing R := by
  have hrep : ∀ U : Set (PrimeSpectrum R), IsOpen U → ∃ I : Ideal R, U = dOpen I := by
    intro U hU
    obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff U).1 hU
    exact ⟨Ideal.span s, by rw [dOpen, PrimeSpectrum.zeroLocus_span, ← hs, compl_compl]⟩
  obtain ⟨I₁, rfl⟩ := hrep U₁ ho₁
  obtain ⟨I₂, rfl⟩ := hrep U₂ ho₂
  obtain ⟨I₃, rfl⟩ := hrep U₃ ho₃
  exact Setup.not_isFGCRing
    ({ I₁ := I₁, I₂ := I₂, I₃ := I₃, z := z, adh₁ := ha₁, adh₂ := ha₂, adh₃ := ha₃,
       disj₁₂ := hd₁₂, disj₁₃ := hd₁₃, disj₂₃ := hd₂₃ } : Setup R)

end ShoresWiegand

end DartLean
