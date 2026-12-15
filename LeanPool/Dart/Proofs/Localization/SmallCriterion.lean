/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.ReducedRank
public import LeanPool.Dart.Proofs.Radicals.PrimeRadical
public import LeanPool.Dart.Proofs.Radicals.Levitzki
public import Mathlib.RingTheory.Noetherian.Basic

/-! # Reduced rank modulo a nilpotent ideal, and Small's Ore criterion

This file is **stage 2** of the chain leading to Small's theorem that a left Noetherian, left
hereditary ring has a classical left quotient ring (L. W. Small, *Hereditary rings*, Proc. Nat.
Acad. Sci. U.S.A. **55** (1966), 25–27, **Theorem 2, p. 26**; Small's note gives no proof, so the
argument followed here is McConnell–Robson, *Noncommutative Noetherian Rings*, **§4.1, pp.
98–100**, together with §5.4.2 for stage 3).  MR works on the right; everything below is the
mirrored **left-handed** reading, this repo's convention: `Ideal R = Submodule R R` is
the lattice of *left* ideals, `IsNoetherianRing R` is *left* Noetherian, and `nonZeroDivisors R`
is Mathlib's genuinely two-sided condition, which is MR's set `C(0)` of regular elements.

Stage 1 (`DartLean/Slop/ChainConditions/ReducedRank.lean`) built the reduced rank `ρ₀` over a
    **semiprime left
Goldie** ring, culminating in `reducedRank_add`.  This file extends it to a ring with a
**nilpotent** two-sided ideal `N` such that `R ⧸ N` is Goldie, proves MR 4.1.2 (existence and
additivity of the general reduced rank `ρ`), MR 4.1.3(i) and (ii), and the direction of MR 4.1.4
that Small's criterion needs.

## How the `R ⧸ N`-theory is carried out on `R`-modules

Stage 1's results live over the ring `S = R ⧸ N`, and the modules `ρ` is applied to are
`R`-modules killed by `N`.  Rather than equip each of them with an `S`-module structure (which
would mean carrying `Module.IsTorsionBySet.module` instances through every statement, and
transporting `udim`/`IsEssential`/`HasIndepChain` along the resulting submodule-lattice
bijection), the whole development is redone **on the `R` side** for the multiplicative set

  `regMod N = C(N) = {c : R | c is regular modulo N}`,

which is legitimate because:

* the left Ore condition of `S` pulls back to `R` as `exists_ore_regMod`
  (`u * r ≡ v * c  mod N`), and that plus `KilledBy N M` is exactly what makes the set of
  `C(N)`-torsion elements a submodule (`torsionSubOf`);
* Goldie's condition at `S` gives `exists_mem_regMod_smul_mem` — an element of an essential
  extension is pushed into the small module by some `c ∈ C(N)` — via `Ideal.map`/`Ideal.comap`
  along the surjection `R ↠ S`, with **no** submodule-lattice transfer.

Everything else (`udim`, `IsEssential`, `IsClosedSubmodule`, `HasFiniteUniformDimension`) is then
literally stage 1's `R`-side lattice theory, reused unchanged.

## MR 4.1.2 and why additivity is *not* proved by refinement

`ρ` is defined along the **canonical** Loewy filtration `loewyFil N A B i = N^i • A ⊔ B` of a
subquotient `A / B`, so that isomorphism invariance (`rho_congr`) is free, and the whole Loewy
bookkeeping happens inside the single lattice `Submodule R M` (`rhoSub`, `rhoK`).  The value is
independent of the length used past the nilpotency point (`rhoK_eq_of_le`).

MR 4.1.2(i) proves that `ρ` is independent of the chosen Loewy series using the **Schreier
refinement theorem**, and reads additivity off a common refinement.  That is not formalized here,
and neither is the "telescoping through hybrid Loewy series" shortcut, because **the shortcut is
false**: for Loewy series `{Mᵢ} ⊆ {M'ᵢ}` of the same length, the hybrid taking `Mᵢ` for `i ≤ m`
and `M'ᵢ` for `i > m` need not be a *descending chain* (take `M` killed by `N`, `k = 3`,
`{M, 0, 0, 0} ⊆ {M, M, M, 0}`: the hybrid at `m = 1` is `M ⊇ 0 ⊆ M ⊇ 0`), while the opposite
hybrid — `M'ᵢ` below the cut, `Mᵢ` above — need not satisfy `N • Hᵢ ⊆ Hᵢ₊₁` (take `N² M = 0 ≠
N M`, `k = 3`, `{M, NM, 0, 0} ⊆ {M, M, NM, 0}`: the hybrid at `m = 1` is `M ⊇ M ⊇ 0 ⊇ 0`, and
`N • M ≠ 0`).

Instead, `rhoK_add` is proved **directly, by induction on the nilpotency length `k`**, from

* the Loewy recursion `rhoK_succ`: `ρ_{k+1}(A/B) = ρ₀(A/(N A + B)) + ρ_k((N A + B)/B)`;
* stage 1's `rho0_add`, in the form `rhoSub_add`;
* the second isomorphism theorem (`rhoSub_sup_inf`, `rhoSub_sup_eq`, `rhoK_sup`).

No refinement theorem, and no independence-of-series statement, is needed anywhere.

## MR 4.1.3 and 4.1.4

* `rhoK_eq_zero_iff` / `rho_eq_zero_iff` — **MR 4.1.3(i)**: `ρ(A/B) = 0` iff every element of `A`
  is carried into `B` by some `c ∈ C(N)`.
* `exists_regMod_mul_eq` — **MR 4.1.3(ii)**, the *pseudo-Ore condition*: for `a : R` and regular
  `c` there are `a₁` and `c₁ ∈ C(N)` with `c₁ * a = a₁ * c`.  (`R ≅ R c` as left `R`-modules, so
  `ρ(R c) = ρ(R)`; additivity forces `ρ(R / R c) = 0`.)
* `isLeftOreRing_of_regMod_le` / `isLeftOreRing_of_regMod_nilRad_le` — **MR 4.1.4, `(f)`**: if
  `C(N) ⊆ C(0)` then `R` satisfies the left Ore condition, in exactly stage 1's
  `IsLeftOreRing` spelling.

**MR 4.1.3(iii) (`C(0) ⊆ C(N)`) is deliberately absent.**  It is needed only for the *converse*
of Small's criterion, which this project never uses; and in the left-handed mirror its proof
would need "zero **right** annihilator ⟹ regular" in a semiprime **left** Goldie ring, the
wrong-handed form of Lam (11.14)(a), which `DartLean/Slop/ChainConditions/Goldie.lean` does not
    have.

## The prime radical

`nilRad R = (primeRadical R).asIdeal` is nilpotent over a left Noetherian ring
(`exists_pow_nilRad_eq_bot`, from `DartLean/Slop/Radicals/PrimeRadical.lean`'s nil-ness plus
    Levitzki), and
`R ⧸ nilRad R` is semiprime (`semiprime_quotient_nilRad`) and left Noetherian, so stage 1's
bridges supply `IsLeftOreRing` and `EssentialContainsRegular` there.  This packages into
`isLeftOreRing_of_regMod_nilRad_le`, the statement stage 3 chains onto.
-/

@[expose] public section

namespace DartLean

universe u

namespace Small



variable {R : Type u} [Ring R]

/-! ## `C(N)` and modules killed by `N` -/

section Setup

variable (N : Ideal R) [N.IsTwoSided]

/-- `C(N)`, the elements of `R` that are **regular modulo `N`**. -/
def regMod : Submonoid R :=
  (nonZeroDivisors (R ⧸ N)).comap (Ideal.Quotient.mk N : R →+* R ⧸ N)

@[simp] theorem mem_regMod {c : R} :
    c ∈ regMod N ↔ (Ideal.Quotient.mk N c) ∈ nonZeroDivisors (R ⧸ N) := Iff.rfl

theorem isUnit_mem_regMod {c : R} (hc : IsUnit c) : c ∈ regMod N :=
  (mem_regMod N).mpr (hc.map (Ideal.Quotient.mk N)).mem_nonZeroDivisors

theorem one_mem_regMod : (1 : R) ∈ regMod N := (regMod N).one_mem

theorem mul_mem_regMod {c d : R} (hc : c ∈ regMod N) (hd : d ∈ regMod N) :
    c * d ∈ regMod N := (regMod N).mul_mem hc hd

end Setup

section Killed

/-- `M` is **killed by `N`**: `N • M = 0`, i.e. `M` is really a module over `R ⧸ N`. -/
def KilledBy (N : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ n ∈ N, ∀ m : M, n • m = 0

variable {N : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

theorem KilledBy.smul_eq_zero (h : KilledBy N M) {n : R} (hn : n ∈ N) (m : M) : n • m = 0 :=
  h n hn m

/-- If `x - y ∈ N` then `x` and `y` act the same on a module killed by `N`. -/
theorem KilledBy.smul_congr (h : KilledBy N M) {x y : R} (hxy : x - y ∈ N) (m : M) :
    x • m = y • m := by
  have := h _ hxy m
  rwa [sub_smul, sub_eq_zero] at this

theorem KilledBy.submodule (h : KilledBy N M) (A : Submodule R M) : KilledBy N ↥A :=
  fun n hn m => Subtype.ext (h n hn (m : M))

theorem KilledBy.quotient (h : KilledBy N M) (A : Submodule R M) : KilledBy N (M ⧸ A) := by
  intro n hn m
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, h n hn x]
  simp

theorem KilledBy.of_equiv {M' : Type*} [AddCommGroup M'] [Module R M'] (e : M' ≃ₗ[R] M)
    (h : KilledBy N M) : KilledBy N M' := by
  intro n hn m
  have : e (n • m) = 0 := by rw [map_smul, h n hn (e m)]
  simpa using e.map_eq_zero_iff.mp this

end Killed

/-! ## The Ore condition modulo `N`, and the `C(N)`-torsion submodule -/

section Torsion

variable {N : Ideal R} [N.IsTwoSided] {M : Type*} [AddCommGroup M] [Module R M]
  {M' : Type*} [AddCommGroup M'] [Module R M']

/-- **The left Ore condition of `R ⧸ N`, pulled back to `R`**: for `r : R` and `c ∈ C(N)` there
are `u ∈ C(N)` and `v : R` with `u * r ≡ v * c` modulo `N`. -/
theorem exists_ore_regMod (hore : IsLeftOreRing (R ⧸ N)) (r : R) {c : R} (hc : c ∈ regMod N) :
    ∃ u ∈ regMod N, ∃ v : R, u * r - v * c ∈ N := by
  obtain ⟨u', v', hu', huv⟩ := hore (Ideal.Quotient.mk N r) (Ideal.Quotient.mk N c) hc
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u'
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v'
  refine ⟨u, hu', v, Ideal.Quotient.eq.mp ?_⟩
  rw [map_mul, map_mul]
  exact huv

/-- The set of elements killed by some element of `C(N)`. -/
def torsionSet (N : Ideal R) [N.IsTwoSided] (M : Type*) [AddCommGroup M] [Module R M] : Set M :=
  {m | ∃ c ∈ regMod N, c • m = 0}

/-- Over a module **killed by `N`**, the `C(N)`-torsion elements form a submodule; this is the
left Ore condition of `R ⧸ N` (MR 2.1.17, p. 50), pulled back along `R ↠ R ⧸ N`. -/
def torsionSubOf (hore : IsLeftOreRing (R ⧸ N)) (hM : KilledBy N M) : Submodule R M where
  carrier := torsionSet N M
  add_mem' := by
    rintro a b ⟨c, hc, hca⟩ ⟨d, hd, hdb⟩
    obtain ⟨u, hu, v, huv⟩ := exists_ore_regMod hore c hd
    refine ⟨u * c, mul_mem_regMod N hu hc, ?_⟩
    have h1 : (u * c) • a = 0 := by rw [mul_smul, hca, smul_zero]
    have h2 : (u * c) • b = 0 := by
      rw [hM.smul_congr huv b, mul_smul, hdb, smul_zero]
    rw [smul_add, h1, h2, add_zero]
  zero_mem' := ⟨1, one_mem_regMod N, smul_zero 1⟩
  smul_mem' := by
    rintro r a ⟨c, hc, hca⟩
    obtain ⟨u, hu, v, huv⟩ := exists_ore_regMod hore r hc
    refine ⟨u, hu, ?_⟩
    rw [← mul_smul, hM.smul_congr huv a, mul_smul, hca, smul_zero]

/-- **The `C(N)`-torsion submodule** of `M`.  Defined as a span so that it needs no hypotheses;
for a module killed by `N` it is exactly `torsionSet` (`mem_torsionN`). -/
def torsionN (N : Ideal R) [N.IsTwoSided] (M : Type*) [AddCommGroup M] [Module R M] :
    Submodule R M := Submodule.span R (torsionSet N M)

theorem torsionN_eq (hore : IsLeftOreRing (R ⧸ N)) (hM : KilledBy N M) :
    torsionN N M = torsionSubOf hore hM :=
  Submodule.span_eq (torsionSubOf hore hM)

theorem mem_torsionN (hore : IsLeftOreRing (R ⧸ N)) (hM : KilledBy N M) {m : M} :
    m ∈ torsionN N M ↔ ∃ c ∈ regMod N, c • m = 0 := by
  rw [torsionN_eq hore hM]; exact Iff.rfl

end Torsion

/-! ## Torsion, saturation and closed submodules modulo `N` -/

section TorsionLattice

variable {N : Ideal R} [N.IsTwoSided] {M : Type*} [AddCommGroup M] [Module R M]
  {M' : Type*} [AddCommGroup M'] [Module R M']

/-- **`t(A) = A ⊓ t(M)`** for the `C(N)`-torsion. -/
theorem torsionN_comap_subtype (hore : IsLeftOreRing (R ⧸ N)) (hM : KilledBy N M)
    (A : Submodule R M) :
    torsionN N ↥A = (torsionN N M).comap A.subtype := by
  ext x
  rw [mem_torsionN hore (hM.submodule A), Submodule.mem_comap, mem_torsionN hore hM]
  simp [Subtype.ext_iff]

/-- **`M / t(M)` is `C(N)`-torsion free.** -/
theorem torsionN_quotient_eq_bot (hore : IsLeftOreRing (R ⧸ N)) (hM : KilledBy N M) :
    torsionN N (M ⧸ torsionN N M) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc, hcm⟩ := (mem_torsionN hore (hM.quotient _)).mp hx
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcm
  obtain ⟨d, hd, hdcm⟩ := (mem_torsionN hore hM).mp hcm
  refine (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
  refine (mem_torsionN hore hM).mpr ⟨d * c, mul_mem_regMod N hd hc, ?_⟩
  rw [mul_smul, hdcm]

/-- Transport of `C(N)`-torsion-freeness along a linear equivalence. -/
theorem torsionN_eq_bot_of_equiv (hore : IsLeftOreRing (R ⧸ N)) (hM : KilledBy N M)
    (e : M' ≃ₗ[R] M) (h : torsionN N M = ⊥) : torsionN N M' = ⊥ := by
  have hM' : KilledBy N M' := hM.of_equiv e
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨c, hc, hcx⟩ := (mem_torsionN hore hM').mp hx
  have hmem : e x ∈ torsionN N M :=
    (mem_torsionN hore hM).mpr ⟨c, hc, by rw [← map_smul, hcx, map_zero]⟩
  rw [h, Submodule.mem_bot] at hmem
  have hx0 : x = 0 := e.map_eq_zero_iff.mp hmem
  simp [hx0]

/-- The **`C(N)`-saturation** of `A` in `M`: the preimage of the `C(N)`-torsion of `M / A`. -/
def saturationN (N : Ideal R) [N.IsTwoSided] {M : Type*} [AddCommGroup M] [Module R M]
    (A : Submodule R M) : Submodule R M :=
  (torsionN N (M ⧸ A)).comap A.mkQ

theorem mem_saturationN (hore : IsLeftOreRing (R ⧸ N)) (hM : KilledBy N M)
    {A : Submodule R M} {m : M} :
    m ∈ saturationN N A ↔ ∃ c ∈ regMod N, c • m ∈ A := by
  rw [saturationN, Submodule.mem_comap, Submodule.mkQ_apply,
    mem_torsionN hore (hM.quotient A)]
  simp [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

theorem le_saturationN (hore : IsLeftOreRing (R ⧸ N)) (hM : KilledBy N M) (A : Submodule R M) :
    A ≤ saturationN N A :=
  fun a ha => (mem_saturationN hore hM).mpr ⟨1, one_mem_regMod N, by simpa using ha⟩

theorem torsionN_le_saturationN (hore : IsLeftOreRing (R ⧸ N)) (hM : KilledBy N M)
    (A : Submodule R M) : torsionN N M ≤ saturationN N A := by
  intro m hm
  obtain ⟨c, hc, hcm⟩ := (mem_torsionN hore hM).mp hm
  exact (mem_saturationN hore hM).mpr ⟨c, hc, by rw [hcm]; exact A.zero_mem⟩

/-- **The quotient by a saturation is `C(N)`-torsion free.** -/
theorem torsionN_quotient_saturationN_eq_bot (hore : IsLeftOreRing (R ⧸ N)) (hM : KilledBy N M)
    (A : Submodule R M) : torsionN N (M ⧸ saturationN N A) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc, hcm⟩ := (mem_torsionN hore (hM.quotient _)).mp hx
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcm
  obtain ⟨d, hd, hdcm⟩ := (mem_saturationN hore hM).mp hcm
  refine (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
  exact (mem_saturationN hore hM).mpr
    ⟨d * c, mul_mem_regMod N hd hc, by rw [mul_smul]; exact hdcm⟩

end TorsionLattice

/-! ## Essential submodules and `C(N)` -/

section EssentialCN

variable {N : Ideal R} [N.IsTwoSided] {M : Type*} [AddCommGroup M] [Module R M]

/-- **An element of an essential extension is pushed into the small module by an element of
`C(N)`** (MR 4.1.1, mirrored to `C(N)`).

`I = {r : R | r • d ∈ Y}` is a left ideal of `R` containing `N`, and its image `Ī` in `R ⧸ N` is
an **essential** left ideal: a nonzero `KBar ≤ R ⧸ N` either kills `d` into `Y` outright (and then
`KBar ≤ Ī`), or `K' • d` is a nonzero submodule of `D`, which meets `Y`; the witness `y` cannot lie
in `N` because `N` kills `M`.  Goldie's condition at `R ⧸ N` then produces a regular element of
`Ī`, and any lift of it lies in `I ∩ C(N)`. -/
theorem exists_mem_regMod_smul_mem (hreg : EssentialContainsRegular (R ⧸ N))
    (hM : KilledBy N M) {Y D : Submodule R M} (hYD : IsEssentialIn Y D) {d : M} (hd : d ∈ D) :
    ∃ c ∈ regMod N, c • d ∈ Y := by
  set f : R →ₗ[R] M := LinearMap.toSpanSingleton R M d with hf
  set I : Ideal R := Y.comap f with hI
  have hfapp : ∀ r : R, f r = r • d := fun r => rfl
  have hIess : IsEssential (Ideal.map (Ideal.Quotient.mk N) I) := by
    intro K hK0 hcon
    set K' : Ideal R := Ideal.comap (Ideal.Quotient.mk N) K with hK'
    by_cases hKd : ∀ y ∈ K', y • d ∈ Y
    · have hle : K ≤ Ideal.map (Ideal.Quotient.mk N) I := by
        conv_lhs => rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk N)
          Ideal.Quotient.mk_surjective K]
        exact Ideal.map_mono (fun y hy => by simpa [hI, hfapp] using hKd y hy)
      exact hK0 (le_bot_iff.mp (hcon ▸ le_inf hle le_rfl))
    · push Not at hKd
      obtain ⟨y₀, hy₀K, hy₀Y⟩ := hKd
      have hsub : Submodule.map f K' ≤ D := by
        rintro _ ⟨y, -, rfl⟩
        rw [hfapp]
        exact D.smul_mem y hd
      have hne : Submodule.map f K' ≠ ⊥ := by
        intro h
        refine hy₀Y ?_
        have : f y₀ ∈ Submodule.map f K' := ⟨y₀, hy₀K, rfl⟩
        rw [h, Submodule.mem_bot] at this
        rw [hfapp] at this
        rw [this]
        exact Y.zero_mem
      obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp (hYD.2 _ hsub hne)
      rw [Submodule.mem_inf] at hz
      obtain ⟨hzY, y, hyK', hyz⟩ := hz
      have hyI : y ∈ I := by rw [hI, Submodule.mem_comap, hyz]; exact hzY
      have hyN : y ∉ N := by
        intro hyN
        exact hz0 (by rw [← hyz, hfapp, hM.smul_eq_zero hyN])
      refine hz0 ?_
      have hmem : (Ideal.Quotient.mk N y) ∈ Ideal.map (Ideal.Quotient.mk N) I ⊓ K :=
        ⟨Ideal.mem_map_of_mem _ hyI, hyK'⟩
      rw [hcon, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
      exact absurd hmem hyN
  obtain ⟨c', hc'mem, hc'reg⟩ := hreg _ hIess
  obtain ⟨c, hcI, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hc'mem
  exact ⟨c, hc'reg, by simpa [hI, hfapp] using hcI⟩

/-- **An essential submodule has `C(N)`-torsion quotient.** -/
theorem torsionN_eq_top_of_isEssential (hore : IsLeftOreRing (R ⧸ N))
    (hreg : EssentialContainsRegular (R ⧸ N)) (hM : KilledBy N M) {Y : Submodule R M}
    (hY : IsEssential Y) : torsionN N (M ⧸ Y) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc, hcm⟩ := exists_mem_regMod_smul_mem hreg hM
    (isEssentialIn_top_iff.mpr hY) (Submodule.mem_top (x := m))
  exact (mem_torsionN hore (hM.quotient Y)).mpr
    ⟨c, hc, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hcm⟩

/-- **A `C(N)`-torsion-free quotient makes the submodule closed.** -/
theorem isClosedSubmodule_of_torsionN_quotient_eq_bot (hore : IsLeftOreRing (R ⧸ N))
    (hreg : EssentialContainsRegular (R ⧸ N)) (hM : KilledBy N M) {Y : Submodule R M}
    (h : torsionN N (M ⧸ Y) = ⊥) : IsClosedSubmodule Y := by
  intro D hD
  refine le_antisymm (fun d hd => ?_) hD.le
  obtain ⟨c, hc, hcd⟩ := exists_mem_regMod_smul_mem hreg hM hD hd
  have hmem : (Submodule.Quotient.mk d : M ⧸ Y) ∈ torsionN N (M ⧸ Y) :=
    (mem_torsionN hore (hM.quotient Y)).mpr
      ⟨c, hc, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hcd⟩
  rw [h, Submodule.mem_bot] at hmem
  exact (Submodule.Quotient.mk_eq_zero _).mp hmem

/-- **The `C(N)`-torsion submodule is closed.** -/
theorem isClosedSubmodule_torsionN (hore : IsLeftOreRing (R ⧸ N))
    (hreg : EssentialContainsRegular (R ⧸ N)) (hM : KilledBy N M) :
    IsClosedSubmodule (torsionN N M) :=
  isClosedSubmodule_of_torsionN_quotient_eq_bot hore hreg hM (torsionN_quotient_eq_bot hore hM)

end EssentialCN

/-! ## The reduced rank of a module killed by `N` -/

section Rho0

variable {N : Ideal R} [N.IsTwoSided] {M : Type*} [AddCommGroup M] [Module R M]
  {M' : Type*} [AddCommGroup M'] [Module R M']

/-- **The reduced rank over `R ⧸ N`** of an `R`-module killed by `N`: `u.dim (M / t_{C(N)}(M))`.

For a module *not* killed by `N` the definition still typechecks but is meaningless; every lemma
below carries the `KilledBy N M` hypothesis. -/
noncomputable def rho0 (N : Ideal R) [N.IsTwoSided] (M : Type*) [AddCommGroup M] [Module R M] :
    ℕ := (udim R (M ⧸ torsionN N M)).toNat

theorem rho0_def : rho0 N M = (udim R (M ⧸ torsionN N M)).toNat := rfl

theorem map_torsionN (e : M ≃ₗ[R] M') :
    (torsionN N M).map (e : M →ₗ[R] M') = torsionN N M' := by
  rw [torsionN, torsionN, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨m, ⟨c, hc, hcm⟩, rfl⟩
    exact ⟨c, hc, by rw [← map_smul, hcm, map_zero]⟩
  · rintro ⟨c, hc, hcx⟩
    refine ⟨e.symm x, ⟨c, hc, ?_⟩, e.apply_symm_apply x⟩
    rw [← map_smul, hcx, map_zero]

/-- `ρ₀` is an isomorphism invariant. -/
theorem rho0_congr (e : M ≃ₗ[R] M') : rho0 N M = rho0 N M' :=
  congrArg ENat.toNat (udim_congr (Submodule.Quotient.equiv _ _ e (map_torsionN e)))

@[simp] theorem rho0_subsingleton [Subsingleton M] : rho0 N M = 0 := by
  rw [rho0_def, udim_eq_zero_of_subsingleton, ENat.toNat_zero]

/-- **`ρ₀(M) = 0` exactly when `M` is `C(N)`-torsion.** -/
theorem rho0_eq_zero_iff (hore : IsLeftOreRing (R ⧸ N))
    (hreg : EssentialContainsRegular (R ⧸ N)) (hM : KilledBy N M)
    (hdim : HasFiniteUniformDimension R M) :
    rho0 N M = 0 ↔ torsionN N M = ⊤ := by
  have hdimQ : HasFiniteUniformDimension R (M ⧸ torsionN N M) :=
    hasFiniteUniformDimension_quotient hdim (isClosedSubmodule_torsionN hore hreg hM)
  rw [rho0_def, ENat.toNat_eq_zero, or_iff_left (udim_ne_top hdimQ), udim_eq_zero_iff]
  constructor
  · intro h
    refine eq_top_iff.mpr fun m _ => ?_
    have hmem : (Submodule.Quotient.mk m : M ⧸ torsionN N M)
        ∈ (⊥ : Submodule R (M ⧸ torsionN N M)) := by
      rw [← h]; exact Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact (Submodule.Quotient.mk_eq_zero _).mp hmem
  · intro h
    refine eq_bot_iff.mpr fun x _ => ?_
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
    rw [h]; exact Submodule.mem_top

/-- **Additivity of `ρ₀`** on a short exact sequence of modules killed by `N`.  This is
`DartLean.reducedRank_add` (MR 4.1.1, p. 98) read at the ring `R ⧸ N`; the proof is the same
one, with `nonZeroDivisors R` replaced by `C(N)` throughout. -/
theorem rho0_add (hore : IsLeftOreRing (R ⧸ N)) (hreg : EssentialContainsRegular (R ⧸ N))
    (hM : KilledBy N M) (hdim : HasFiniteUniformDimension R M) (A : Submodule R M) :
    rho0 N M = rho0 N ↥A + rho0 N (M ⧸ A) := by
  have hAS : A ≤ saturationN N A := le_saturationN hore hM A
  have hTS : torsionN N M ≤ saturationN N A := torsionN_le_saturationN hore hM A
  have hdimQ : HasFiniteUniformDimension R (M ⧸ torsionN N M) :=
    hasFiniteUniformDimension_quotient hdim (isClosedSubmodule_torsionN hore hreg hM)
  have hclosed : IsClosedSubmodule ((saturationN N A).map (torsionN N M).mkQ) :=
    isClosedSubmodule_of_torsionN_quotient_eq_bot hore hreg (hM.quotient _)
      (torsionN_eq_bot_of_equiv hore (hM.quotient (saturationN N A))
        (Submodule.quotientQuotientEquivQuotient _ _ hTS)
        (torsionN_quotient_saturationN_eq_bot hore hM A))
  have hpart1 : udimIn ((saturationN N A).map (torsionN N M).mkQ) =
      udim R (↥A ⧸ torsionN N ↥A) := by
    have hessA : IsEssentialIn (A.map (torsionN N M).mkQ)
        ((saturationN N A).map (torsionN N M).mkQ) := by
      refine ⟨Submodule.map_mono hAS, fun K hK hK0 hcon => ?_⟩
      obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK0
      obtain ⟨s, hs, rfl⟩ := hK hxK
      obtain ⟨c, hc, hcs⟩ := (mem_saturationN hore hM).mp hs
      have hmem : c • (torsionN N M).mkQ s ∈ (A.map (torsionN N M).mkQ) ⊓ K :=
        ⟨⟨c • s, hcs, by rw [map_smul]⟩, K.smul_mem c hxK⟩
      rw [hcon, Submodule.mem_bot] at hmem
      refine hx0 ?_
      have htor : (torsionN N M).mkQ s ∈ torsionN N (M ⧸ torsionN N M) :=
        (mem_torsionN hore (hM.quotient _)).mpr ⟨c, hc, hmem⟩
      rw [torsionN_quotient_eq_bot hore hM, Submodule.mem_bot] at htor
      exact htor
    have hker : LinearMap.ker ((torsionN N M).mkQ ∘ₗ A.subtype) = torsionN N ↥A := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← torsionN_comap_subtype hore hM A]
    have hrange : LinearMap.range ((torsionN N M).mkQ ∘ₗ A.subtype)
        = A.map (torsionN N M).mkQ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← udimIn_eq_of_isEssentialIn hdimQ hessA, udimIn_eq_udim_coe, ← hker]
    exact (udim_congr ((LinearMap.quotKerEquivRange
      ((torsionN N M).mkQ ∘ₗ A.subtype)).trans (LinearEquiv.ofEq _ _ hrange))).symm
  have hpart2 : udim R ((M ⧸ torsionN N M) ⧸ ((saturationN N A).map (torsionN N M).mkQ))
      = udim R ((M ⧸ A) ⧸ torsionN N (M ⧸ A)) := by
    have htors : (saturationN N A).map A.mkQ = torsionN N (M ⧸ A) :=
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective A) _
    rw [← htors, udim_congr (Submodule.quotientQuotientEquivQuotient _ _ hAS),
      udim_congr (Submodule.quotientQuotientEquivQuotient _ _ hTS)]
  have h := udim_eq_udimIn_add_udim_quotient hdimQ hclosed
  rw [hpart1, hpart2] at h
  have hne := udim_ne_top hdimQ
  rw [h, Ne, ENat.add_eq_top, not_or] at hne
  rw [rho0_def, rho0_def, rho0_def, h, ENat.toNat_add hne.1 hne.2]

end Rho0

/-! ## Subquotients and their reduced rank -/

section RhoSub

variable {N : Ideal R} [N.IsTwoSided] {M : Type*} [AddCommGroup M] [Module R M]
  {M' : Type*} [AddCommGroup M'] [Module R M']

/-- `ρ₀` of the subquotient `A / B` (meaningful when `B ≤ A` and `N • A ≤ B`). -/
noncomputable def rhoSub (N : Ideal R) [N.IsTwoSided] {M : Type*} [AddCommGroup M] [Module R M]
    (A B : Submodule R M) : ℕ :=
  rho0 N (↥A ⧸ Submodule.comap A.subtype B)

/-- `A / A = 0`. -/
@[simp] theorem rhoSub_self (A : Submodule R M) : rhoSub N A A = 0 := by
  have : Submodule.comap A.subtype A = ⊤ := by
    ext x; simp
  rw [rhoSub, this]
  exact rho0_subsingleton

theorem rhoSub_bot (A : Submodule R M) : rhoSub N A ⊥ = rho0 N ↥A := by
  rw [rhoSub, Submodule.comap_bot, Submodule.ker_subtype]
  exact rho0_congr (Submodule.quotEquivOfEqBot _ rfl)

omit [N.IsTwoSided] in
/-- `A / B` is killed by `N` exactly when `N • A ≤ B`. -/
theorem killedBy_subQ {A B : Submodule R M} (h : N • A ≤ B) :
    KilledBy N (↥A ⧸ Submodule.comap A.subtype B) := by
  intro n hn x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact h (Submodule.smul_mem_smul hn a.property)

/-- **Transfer of `rhoSub` along a linear map** that is injective on `A` modulo `B`: if
`ker f ⊓ A ≤ B` then `A / B ≅ f(A) / f(B)`.

With `f` injective this moves a subquotient into any module `A` embeds in; with `ker f ≤ B` it
moves it into a quotient.  Both directions are used. -/
theorem rhoSub_map (f : M →ₗ[R] M') {A B : Submodule R M} (hBA : B ≤ A)
    (hker : LinearMap.ker f ⊓ A ≤ B) :
    rhoSub N A B = rhoSub N (A.map f) (B.map f) := by
  set Q : Submodule R ↥(A.map f) := Submodule.comap (A.map f).subtype (B.map f) with hQ
  have hmem : ∀ x : ↥A, (f ∘ₗ A.subtype) x ∈ A.map f := fun x => ⟨x, x.property, rfl⟩
  set F : ↥A →ₗ[R] ↥(A.map f) := LinearMap.codRestrict (A.map f) (f ∘ₗ A.subtype) hmem with hF
  set h : ↥A →ₗ[R] (↥(A.map f) ⧸ Q) := Q.mkQ ∘ₗ F with hh
  have hsurj : Function.Surjective h := by
    intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hxA, hxz⟩ := z.property
    refine ⟨⟨x, hxA⟩, ?_⟩
    have hz : F ⟨x, hxA⟩ = z := Subtype.ext hxz
    simp [hh, hz]
  have hkerh : LinearMap.ker h = Submodule.comap A.subtype B := by
    ext x
    have hiff : x ∈ LinearMap.ker h ↔ f (x : M) ∈ B.map f := by
      rw [LinearMap.mem_ker, hh]
      change Q.mkQ (F x) = 0 ↔ _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Iff.rfl
    rw [hiff, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨b, hbB, hb⟩
      have hsub : (x : M) - b ∈ LinearMap.ker f ⊓ A :=
        ⟨by simp [LinearMap.mem_ker, map_sub, hb], A.sub_mem x.property (hBA hbB)⟩
      simpa using B.add_mem (hker hsub) hbB
    · intro hx
      exact ⟨(x : M), hx, rfl⟩
  rw [rhoSub, rhoSub, ← hkerh]
  exact rho0_congr (LinearMap.quotKerEquivOfSurjective h hsurj)

/-- **Second isomorphism theorem** for `rhoSub`: `(p ⊔ q) / q ≅ p / (p ⊓ q)`. -/
theorem rhoSub_sup_inf (p q : Submodule R M) : rhoSub N (p ⊔ q) q = rhoSub N p (p ⊓ q) := by
  rw [rhoSub, rhoSub, Submodule.comap_inf]
  exact (rho0_congr (LinearMap.quotientInfEquivSupQuotient p q)).symm

/-- Uniform dimension of a subquotient of a Noetherian module is finite. -/
theorem hasFiniteUniformDimension_subQ (hnoeth : IsNoetherian R M) (A B : Submodule R M) :
    HasFiniteUniformDimension R (↥A ⧸ Submodule.comap A.subtype B) := by
  have := hnoeth
  exact hasFiniteUniformDimension_of_isNoetherian

/-- **Additivity of `rhoSub`** on a subquotient killed by `N` (this is `rho0_add`, i.e. MR 4.1.1,
transcribed to the `Submodule R M` lattice). -/
theorem rhoSub_add (hore : IsLeftOreRing (R ⧸ N)) (hreg : EssentialContainsRegular (R ⧸ N))
    (hnoeth : IsNoetherian R M) {A B C : Submodule R M} (hBC : B ≤ C) (hCA : C ≤ A)
    (hkill : N • A ≤ B) :
    rhoSub N A B = rhoSub N C B + rhoSub N A C := by
  set B' : Submodule R ↥A := Submodule.comap A.subtype B with hB'
  set C' : Submodule R ↥A := Submodule.comap A.subtype C with hC'
  have hB'C' : B' ≤ C' := Submodule.comap_mono hBC
  set Y : Submodule R (↥A ⧸ B') := C'.map B'.mkQ with hY
  have hkey := rho0_add hore hreg (killedBy_subQ hkill)
    (hasFiniteUniformDimension_subQ hnoeth A B) Y
  -- second summand
  have h2 : rho0 N ((↥A ⧸ B') ⧸ Y) = rhoSub N A C :=
    rho0_congr (Submodule.quotientQuotientEquivQuotient B' C' hB'C')
  -- first summand
  have hmapA : Submodule.map A.subtype C' = C := by
    rw [hC', Submodule.map_comap_subtype, inf_eq_right.mpr hCA]
  have hmapB : Submodule.map A.subtype B' = B := by
    rw [hB', Submodule.map_comap_subtype, inf_eq_right.mpr (hBC.trans hCA)]
  have ha : rhoSub N C' B' = rhoSub N C B := by
    rw [rhoSub_map A.subtype hB'C' (by rw [Submodule.ker_subtype]; simp), hmapA, hmapB]
  have hmapBmk : Submodule.map B'.mkQ B' = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨b, hb, rfl⟩
    simpa using hb
  have hb : rhoSub N C' B' = rho0 N ↥Y := by
    rw [rhoSub_map B'.mkQ hB'C' (by rw [Submodule.ker_mkQ]; exact inf_le_left), hmapBmk,
      ← hY, rhoSub_bot]
  rw [rhoSub, hkey, h2, ← hb, ha]

end RhoSub

/-! ## The Loewy filtration and the general reduced rank (MR 4.1.2) -/

section LoewyFil

variable {N : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

theorem smul_pow_smul (N : Ideal R) (A : Submodule R M) :
    ∀ i : ℕ, N • (N ^ i • A) = N ^ (i + 1) • A
  | 0 => by rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul, Submodule.pow_one]
  | i + 1 => by
      rw [← Submodule.mul_smul,
        ← Submodule.pow_succ' (M := N) (n := i + 1) (by omega)]

theorem pow_smul_smul (N : Ideal R) (A : Submodule R M) (i : ℕ) :
    N ^ i • (N • A) = N ^ (i + 1) • A := by
  rw [← Submodule.mul_smul, ← Submodule.pow_succ]

/-- The `i`-th term of the canonical (`N`-adic) Loewy filtration of the subquotient `A / B`. -/
def loewyFil (N : Ideal R) {M : Type*} [AddCommGroup M] [Module R M]
    (A B : Submodule R M) (i : ℕ) : Submodule R M := (N ^ i • A) ⊔ B

theorem loewyFil_zero {A B : Submodule R M} (hBA : B ≤ A) : loewyFil N A B 0 = A := by
  rw [loewyFil, Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul, sup_eq_left.mpr hBA]

theorem loewyFil_one (A B : Submodule R M) : loewyFil N A B 1 = N • A ⊔ B := by
  rw [loewyFil, Submodule.pow_one]

theorem le_loewyFil (A B : Submodule R M) (i : ℕ) : B ≤ loewyFil N A B i := le_sup_right

theorem loewyFil_le (A B : Submodule R M) (i : ℕ) :
    loewyFil N A B (i + 1) ≤ loewyFil N A B i := by
  refine sup_le_sup_right ?_ _
  rw [← pow_smul_smul]
  exact Submodule.smul_mono le_rfl Submodule.smul_le_right

theorem loewyFil_le_self {A B : Submodule R M} (hBA : B ≤ A) (i : ℕ) :
    loewyFil N A B i ≤ A :=
  sup_le Submodule.smul_le_right hBA

/-- The defining property of a Loewy series: `N` maps each layer into the next. -/
theorem smul_loewyFil_le (A B : Submodule R M) (i : ℕ) :
    N • loewyFil N A B i ≤ loewyFil N A B (i + 1) := by
  rw [loewyFil, loewyFil, Submodule.smul_sup, smul_pow_smul]
  exact sup_le_sup_left Submodule.smul_le_right _

/-- The filtration of `A / B` shifted by one is the filtration of `(N A + B) / B`. -/
theorem loewyFil_shift (A B : Submodule R M) (i : ℕ) :
    loewyFil N (N • A ⊔ B) B i = loewyFil N A B (i + 1) := by
  rw [loewyFil, loewyFil, Submodule.smul_sup, pow_smul_smul, sup_assoc,
    sup_eq_right.mpr (Submodule.smul_le_right : N ^ i • B ≤ B)]

end LoewyFil

section RhoK

variable {N : Ideal R} [N.IsTwoSided] {M : Type*} [AddCommGroup M] [Module R M]

/-- **The reduced rank of the subquotient `A / B` relative to a nilpotent ideal `N`** (MR 4.1.2,
p. 98), computed along the canonical Loewy filtration `N^i A + B`. -/
noncomputable def rhoK (N : Ideal R) [N.IsTwoSided] (k : ℕ) {M : Type*} [AddCommGroup M]
    [Module R M] (A B : Submodule R M) : ℕ :=
  ∑ i ∈ Finset.range k, rhoSub N (loewyFil N A B i) (loewyFil N A B (i + 1))

@[simp] theorem rhoK_zero (A B : Submodule R M) : rhoK N 0 A B = 0 := rfl

@[simp] theorem rhoK_self (k : ℕ) (B : Submodule R M) : rhoK N k B B = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : ∀ j, loewyFil N B B j = B := fun j => sup_eq_right.mpr Submodule.smul_le_right
  rw [h, h, rhoSub_self]

/-- **The Loewy recursion**: peeling off the top layer `A / (N A + B)`. -/
theorem rhoK_succ {k : ℕ} {A B : Submodule R M} (hBA : B ≤ A) :
    rhoK N (k + 1) A B = rhoSub N A (N • A ⊔ B) + rhoK N k (N • A ⊔ B) B := by
  rw [rhoK, Finset.sum_range_succ', loewyFil_zero hBA, loewyFil_one, rhoK, Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [loewyFil_shift, loewyFil_shift]

omit [N.IsTwoSided] in
theorem loewyFil_antitone (A B : Submodule R M) {i j : ℕ} (hij : i ≤ j) :
    loewyFil N A B j ≤ loewyFil N A B i := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (loewyFil_le A B j).trans (ih (Nat.lt_succ_iff.mp h))
    · rw [Nat.le_antisymm hij h]

/-- **The reduced rank does not change once the filtration has died**: any `k` past the
nilpotency length of `N` on `A / B` gives the same value. -/
theorem rhoK_eq_of_le {k k' : ℕ} {A B : Submodule R M} (hkill : N ^ k • A ≤ B) (hk : k ≤ k') :
    rhoK N k' A B = rhoK N k A B := by
  have hfil : ∀ i, k ≤ i → loewyFil N A B i = B := fun i hi =>
    le_antisymm ((loewyFil_antitone A B hi).trans (sup_eq_right.mpr hkill).le)
      (le_loewyFil A B i)
  rw [rhoK, rhoK, ← Finset.sum_range_add_sum_Ico _ hk]
  have : ∑ i ∈ Finset.Ico k k', rhoSub N (loewyFil N A B i) (loewyFil N A B (i + 1)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hfil i (Finset.mem_Ico.mp hi).1, hfil (i + 1) (le_trans (Finset.mem_Ico.mp hi).1
      (Nat.le_succ i)), rhoSub_self]
  omega

/-- If `A / B` is already killed by `N` then `ρ_k` collapses to `ρ₀` (a Loewy series of
length one). -/
theorem rhoK_of_smul_le {k : ℕ} {A B : Submodule R M} (hBA : B ≤ A) (hkill : N • A ≤ B) :
    rhoK N (k + 1) A B = rhoSub N A B := by
  rw [rhoK_succ hBA, sup_eq_right.mpr hkill, rhoK_self, Nat.add_zero]

/-- `(X ⊔ Z) / (Y ⊔ Z) ≅ X / ((X ⊓ Z) ⊔ Y)`: the second isomorphism theorem in the form the
Loewy bookkeeping needs.  The modular law is what identifies the two denominators. -/
theorem rhoSub_sup_eq {X Y : Submodule R M} (hYX : Y ≤ X) (Z : Submodule R M) :
    rhoSub N (X ⊔ Z) (Y ⊔ Z) = rhoSub N X (X ⊓ Z ⊔ Y) := by
  have h1 : X ⊔ (Y ⊔ Z) = X ⊔ Z := by rw [← sup_assoc, sup_eq_left.mpr hYX]
  have h2 : X ⊓ (Y ⊔ Z) = X ⊓ Z ⊔ Y := by
    rw [inf_comm X (Y ⊔ Z), sup_inf_assoc_of_le Z hYX, sup_comm Y (Z ⊓ X), inf_comm Z X]
  rw [← h1, rhoSub_sup_inf, h2]

omit [N.IsTwoSided] in
theorem loewyFil_sup (A B Z : Submodule R M) (i : ℕ) :
    loewyFil N (A ⊔ Z) (B ⊔ Z) i = loewyFil N A B i ⊔ Z := by
  simp only [loewyFil, Submodule.smul_sup, sup_assoc]
  congr 1
  exact sup_eq_right.mpr (le_sup_of_le_right (Submodule.smul_le_right : N ^ i • Z ≤ Z))

omit [N.IsTwoSided] in
theorem loewyFil_sup_right (A B W : Submodule R M) (i : ℕ) :
    loewyFil N A (B ⊔ W) i = loewyFil N A B i ⊔ W := by
  rw [loewyFil, loewyFil, sup_assoc]

/-- **Adding a common submodule** to numerator and denominator of a whole Loewy filtration. -/
theorem rhoK_sup {k : ℕ} {A B : Submodule R M} (hBA : B ≤ A) (Z : Submodule R M) :
    rhoK N k (A ⊔ Z) (B ⊔ Z) = rhoK N k A (B ⊔ A ⊓ Z) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : loewyFil N A B (i + 1) ≤ loewyFil N A B i := loewyFil_le A B i
  have hXA : loewyFil N A B i ≤ A := loewyFil_le_self hBA i
  rw [loewyFil_sup, loewyFil_sup, rhoSub_sup_eq hle,
    loewyFil_sup_right, loewyFil_sup_right, rhoSub_sup_eq hle]
  congr 2
  rw [← inf_assoc, inf_eq_left.mpr hXA]

/-- **Additivity of the general reduced rank** (MR 4.1.2, p. 98): for `B ≤ C ≤ A` with `A / B`
killed by `N ^ (k+1)`, `ρ_{k+1}(A/B) = ρ_{k+1}(C/B) + ρ_{k+1}(A/C)`.

MR deduces the independence of `ρ` from the chosen Loewy series via the Schreier refinement
theorem, and then reads additivity off a refinement.  Here the statement is proved directly, by
induction on the nilpotency length `k`, from the Loewy recursion `ρ_{k+1}(A/B) = ρ₀(A/(NA+B)) +
ρ_k((NA+B)/B)` and `rho0_add`; no refinement theorem is needed.  (The telescoping argument
through "hybrid" Loewy series does **not** work: a hybrid that takes the small terms below a cut
and the large ones above it need not be a descending chain, and the opposite hybrid need not
satisfy `N • Mᵢ ≤ Mᵢ₊₁`.) -/
theorem rhoK_add (hore : IsLeftOreRing (R ⧸ N)) (hreg : EssentialContainsRegular (R ⧸ N))
    (hnoeth : IsNoetherian R M) :
    ∀ (k : ℕ) {A B C : Submodule R M}, B ≤ C → C ≤ A → N ^ (k + 1) • A ≤ B →
      rhoK N (k + 1) A B = rhoK N (k + 1) C B + rhoK N (k + 1) A C := by
  intro k
  induction k with
  | zero =>
    intro A B C hBC hCA hkill
    rw [Submodule.pow_one] at hkill
    rw [rhoK_of_smul_le (hBC.trans hCA) hkill,
      rhoK_of_smul_le hBC ((Submodule.smul_mono le_rfl hCA).trans hkill),
      rhoK_of_smul_le hCA (hkill.trans hBC)]
    exact rhoSub_add hore hreg hnoeth hBC hCA hkill
  | succ k ih =>
    intro A B C hBC hCA hkill
    have hBA : B ≤ A := hBC.trans hCA
    -- the three "next layers"
    have hPA : N • A ⊔ B ≤ A := sup_le Submodule.smul_le_right hBA
    have hBP : B ≤ N • A ⊔ B := le_sup_right
    have hQP : N • C ⊔ B ≤ N • A ⊔ B := sup_le_sup_right (Submodule.smul_mono le_rfl hCA) B
    have hQC : N • C ⊔ B ≤ C := sup_le Submodule.smul_le_right hBC
    have hBQ : B ≤ N • C ⊔ B := le_sup_right
    have hQD : N • C ⊔ B ≤ (N • A ⊔ B) ⊓ C := le_inf hQP hQC
    have hPk : N ^ (k + 1) • (N • A ⊔ B) ≤ B := by
      rw [Submodule.smul_sup, pow_smul_smul]
      exact sup_le hkill Submodule.smul_le_right
    have hPkQ : N ^ (k + 1) • (N • A ⊔ B) ≤ N • C ⊔ B := hPk.trans le_sup_right
    have hND : N • ((N • A ⊔ B) ⊓ C) ≤ N • C ⊔ B :=
      (Submodule.smul_mono le_rfl inf_le_right).trans le_sup_left
    have hPCA : N • A ⊔ B ⊔ C ≤ A := sup_le hPA hCA
    -- the inductive applications
    have e4 := ih hBQ hQP hPk
    have e5 := ih hQD inf_le_left hPkQ
    have e6 : rhoK N (k + 1) ((N • A ⊔ B) ⊓ C) (N • C ⊔ B) = rhoSub N ((N • A ⊔ B) ⊓ C) (N • C ⊔ B)
      := rhoK_of_smul_le hQD hND
    have estar : rhoK N (k + 1) (N • A ⊔ B ⊔ C) C
        = rhoK N (k + 1) (N • A ⊔ B) ((N • A ⊔ B) ⊓ C) := by
      have h := rhoK_sup (N := N) (k := k + 1) (A := N • A ⊔ B) (B := (N • A ⊔ B) ⊓ C)
        inf_le_left C
      have h1 : (N • A ⊔ B) ⊓ C ⊔ C = C := sup_eq_right.mpr inf_le_right
      have h2 : (N • A ⊔ B) ⊓ C ⊔ (N • A ⊔ B) ⊓ C = (N • A ⊔ B) ⊓ C := sup_idem _
      rw [h1, h2] at h
      exact h
    have e7 : rhoSub N A (N • A ⊔ B)
        = rhoSub N (N • A ⊔ B ⊔ C) (N • A ⊔ B) + rhoSub N A (N • A ⊔ B ⊔ C) :=
      rhoSub_add hore hreg hnoeth le_sup_left hPCA le_sup_left
    have e7' : rhoSub N (N • A ⊔ B ⊔ C) (N • A ⊔ B) = rhoSub N C ((N • A ⊔ B) ⊓ C) := by
      rw [sup_comm (N • A ⊔ B) C, rhoSub_sup_inf, inf_comm C (N • A ⊔ B)]
    have e8 : rhoSub N C (N • C ⊔ B)
        = rhoSub N ((N • A ⊔ B) ⊓ C) (N • C ⊔ B) + rhoSub N C ((N • A ⊔ B) ⊓ C) :=
      rhoSub_add hore hreg hnoeth hQD inf_le_right le_sup_left
    -- assemble
    rw [rhoK_succ hBA, rhoK_succ hBC, rhoK_succ hCA,
      show N • A ⊔ C = N • A ⊔ B ⊔ C by rw [sup_assoc, sup_eq_right.mpr hBC],
      e4, e5, e6, estar, e7, e7']
    omega

end RhoK

/-! ## MR 4.1.3(i): vanishing of the reduced rank -/

section Vanishing

variable {N : Ideal R} [N.IsTwoSided] {M : Type*} [AddCommGroup M] [Module R M]

theorem rhoSub_eq_zero_iff (hore : IsLeftOreRing (R ⧸ N))
    (hreg : EssentialContainsRegular (R ⧸ N)) (hnoeth : IsNoetherian R M)
    {A B : Submodule R M} (hkill : N • A ≤ B) :
    rhoSub N A B = 0 ↔ ∀ a ∈ A, ∃ c ∈ regMod N, c • a ∈ B := by
  have hK := killedBy_subQ hkill
  rw [rhoSub, rho0_eq_zero_iff hore hreg hK (hasFiniteUniformDimension_subQ hnoeth A B)]
  constructor
  · intro h a ha
    have hmem : (Submodule.Quotient.mk (⟨a, ha⟩ : ↥A) : ↥A ⧸ Submodule.comap A.subtype B)
        ∈ torsionN N (↥A ⧸ Submodule.comap A.subtype B) := by rw [h]; exact Submodule.mem_top
    obtain ⟨c, hc, hcm⟩ := (mem_torsionN hore hK).mp hmem
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcm
    exact ⟨c, hc, hcm⟩
  · intro h
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨c, hc, hca⟩ := h a a.property
    refine (mem_torsionN hore hK).mpr ⟨c, hc, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hca

/-- **MR 4.1.3(i)** (p. 99, left-handed): the reduced rank of `A / B` vanishes exactly when every
element of `A` is carried into `B` by an element of `C(N)`. -/
theorem rhoK_eq_zero_iff (hore : IsLeftOreRing (R ⧸ N))
    (hreg : EssentialContainsRegular (R ⧸ N)) (hnoeth : IsNoetherian R M) {k : ℕ}
    {A B : Submodule R M} (hBA : B ≤ A) (hkill : N ^ k • A ≤ B) :
    rhoK N k A B = 0 ↔ ∀ a ∈ A, ∃ c ∈ regMod N, c • a ∈ B := by
  have hfilk : loewyFil N A B k = B := sup_eq_right.mpr hkill
  constructor
  · intro h
    have hterm : ∀ j < k, ∀ x ∈ loewyFil N A B j,
        ∃ c ∈ regMod N, c • x ∈ loewyFil N A B (j + 1) := by
      intro j hj
      have hz : rhoSub N (loewyFil N A B j) (loewyFil N A B (j + 1)) = 0 :=
        (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_range.mpr hj)
      exact (rhoSub_eq_zero_iff hore hreg hnoeth (smul_loewyFil_le A B j)).mp hz
    have key : ∀ j, j ≤ k → ∀ a ∈ A, ∃ c ∈ regMod N, c • a ∈ loewyFil N A B j := by
      intro j
      induction j with
      | zero =>
        intro _ a ha
        exact ⟨1, one_mem_regMod N, by rw [one_smul, loewyFil_zero hBA]; exact ha⟩
      | succ j ihj =>
        intro hjk a ha
        obtain ⟨c, hc, hca⟩ := ihj (Nat.le_of_succ_le hjk) a ha
        obtain ⟨d, hd, hd2⟩ := hterm j (by omega) _ hca
        exact ⟨d * c, mul_mem_regMod N hd hc, by rw [mul_smul]; exact hd2⟩
    intro a ha
    simpa [hfilk] using key k le_rfl a ha
  · intro h
    refine Finset.sum_eq_zero fun i _ => ?_
    refine (rhoSub_eq_zero_iff hore hreg hnoeth (smul_loewyFil_le A B i)).mpr fun x hx => ?_
    obtain ⟨c, hc, hcx⟩ := h x (loewyFil_le_self hBA i hx)
    exact ⟨c, hc, le_loewyFil A B (i + 1) hcx⟩

end Vanishing

/-! ## MR 4.1.3(ii) and the left Ore condition -/

section Ore

variable {N : Ideal R} [N.IsTwoSided]

/-- Right multiplication by `c`, as an endomorphism of `R` as a **left** `R`-module. -/
def rightMul (c : R) : R →ₗ[R] R where
  toFun x := x * c
  map_add' x y := add_mul x y c
  map_smul' r x := by simp [mul_assoc]

@[simp] theorem rightMul_apply (c x : R) : rightMul c x = x * c := rfl

theorem ker_rightMul (c : R) (hc : c ∈ nonZeroDivisors R) : LinearMap.ker (rightMul c) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [LinearMap.mem_ker, rightMul_apply] at hx
  exact (Submodule.mem_bot _).mpr ((mul_right_mem_nonZeroDivisors_eq_zero_iff hc).mp hx)

/-- **MR 4.1.3(ii)** (p. 99), the "pseudo-Ore condition", left-handed: for `a : R` and a regular
`c` there are `a₁ : R` and `c₁ ∈ C(N)` with `c₁ * a = a₁ * c`.

`R ≅ R c` as left `R`-modules, so `ρ(R c) = ρ(R)`; additivity forces `ρ(R / R c) = 0`, and
MR 4.1.3(i) applied to the class of `a` produces `c₁`. -/
theorem exists_regMod_mul_eq (hore : IsLeftOreRing (R ⧸ N))
    (hreg : EssentialContainsRegular (R ⧸ N)) (hnoeth : IsNoetherianRing R) {k : ℕ}
    (hNk : N ^ k = ⊥) (a : R) {c : R} (hc : c ∈ nonZeroDivisors R) :
    ∃ a₁ : R, ∃ c₁ ∈ regMod N, c₁ * a = a₁ * c := by
  have hnoethM : IsNoetherian R R := hnoeth
  set Ic : Ideal R := Submodule.map (rightMul c) ⊤ with hIc
  have hker : LinearMap.ker (rightMul c) = ⊥ := ker_rightMul c hc
  -- the filtration of `R` maps onto the filtration of `R c`
  have hfil : ∀ i : ℕ, Submodule.map (rightMul c) (loewyFil N (⊤ : Ideal R) ⊥ i)
      = loewyFil N Ic ⊥ i := by
    intro i
    rw [loewyFil, loewyFil, sup_bot_eq, sup_bot_eq, hIc, Submodule.map_smul'']
  -- `ρ(R) = ρ(R c)`
  have hrho : rhoK N (k + 1) (⊤ : Ideal R) ⊥ = rhoK N (k + 1) Ic ⊥ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hfil, ← hfil]
    exact rhoSub_map (rightMul c) (loewyFil_le _ _ i)
      (by rw [hker]; exact le_trans inf_le_left bot_le)
  -- the filtration dies at step `k + 1`
  have hbot : N ^ (k + 1) • (⊤ : Ideal R) ≤ ⊥ := by
    rw [← pow_smul_smul]
    calc N ^ k • (N • (⊤ : Ideal R)) ≤ N ^ k • (⊤ : Ideal R) :=
          Submodule.smul_mono le_rfl le_top
      _ = ⊥ := by rw [hNk, Submodule.bot_smul]
  have hadd := rhoK_add hore hreg hnoethM k (bot_le : (⊥ : Ideal R) ≤ Ic) le_top hbot
  have hzero : rhoK N (k + 1) (⊤ : Ideal R) Ic = 0 := by omega
  obtain ⟨c₁, hc₁, hmem⟩ :=
    (rhoK_eq_zero_iff hore hreg hnoethM le_top (hbot.trans bot_le)).mp hzero a Submodule.mem_top
  obtain ⟨a₁, -, ha₁⟩ := hmem
  exact ⟨a₁, c₁, hc₁, by simpa using ha₁.symm⟩

/-- **MR 4.1.4, the direction Small's criterion needs** (p. 99, left-handed): if every element
regular modulo the nilpotent ideal `N` is regular, then `R` satisfies the left Ore condition. -/
theorem isLeftOreRing_of_regMod_le (hore : IsLeftOreRing (R ⧸ N))
    (hreg : EssentialContainsRegular (R ⧸ N)) (hnoeth : IsNoetherianRing R) {k : ℕ}
    (hNk : N ^ k = ⊥) (hCN : ∀ c ∈ regMod N, c ∈ nonZeroDivisors R) : IsLeftOreRing R := by
  intro r s hs
  obtain ⟨a₁, c₁, hc₁, h⟩ := exists_regMod_mul_eq hore hreg hnoeth hNk r hs
  exact ⟨c₁, a₁, hCN c₁ hc₁, h⟩

end Ore

/-! ## The prime radical of a left Noetherian ring -/

section PrimeRadical

/-- The prime radical, as a (two-sided) `Ideal R`. -/
abbrev nilRad (R : Type u) [Ring R] : Ideal R := (primeRadical R).asIdeal

/-- **`R / nilRad R` is semiprime**, in the elementwise form `a R a = 0 → a = 0` that
`DartLean/Slop/ChainConditions/Goldie.lean` uses: if `x R x ⊆ P` for every prime `P`, then `x ∈ P`
    for every prime. -/
theorem semiprime_quotient_nilRad (R : Type u) [Ring R] :
    ∀ a : R ⧸ nilRad R, (∀ r : R ⧸ nilRad R, a * r * a = 0) → a = 0 := by
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hx : ∀ r : R, x * r * x ∈ primeRadical R := by
    intro r
    have := ha (Ideal.Quotient.mk _ r)
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      TwoSidedIdeal.mem_asIdeal] at this
    exact this
  have hmem : x ∈ primeRadical R := by
    refine mem_primeRadical.mpr fun P hP => ?_
    rcases hP.2 x x (fun r => primeRadical_le hP (hx r)) with h | h <;> exact h
  rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  exact hmem

/-- **The prime radical of a left Noetherian ring is nilpotent** (Levitzki): it is nil
(`isNilpotent_of_mem_primeRadical`) and left ACC upgrades nil to nilpotent. -/
theorem exists_pow_nilRad_eq_bot (R : Type u) [Ring R] [IsNoetherianRing R] :
    ∃ k : ℕ, nilRad R ^ k = ⊥ := by
  obtain ⟨k, hk⟩ := Levitzki.isNilpotent_of_nil (nilRad R)
    fun a ha => isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp ha)
  exact ⟨k, by rw [hk, Submodule.zero_eq_bot]⟩

/-- The quotient of a left Noetherian ring by a two-sided ideal is left Noetherian. -/
theorem isNoetherianRing_quotient {I : Ideal R} [I.IsTwoSided] (h : IsNoetherianRing R) :
    IsNoetherianRing (R ⧸ I) :=
  have := h
  isNoetherianRing_of_surjective R (R ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end PrimeRadical

/-! ## The module-level reduced rank -/

section Rho

variable {N : Ideal R} [N.IsTwoSided] {M : Type*} [AddCommGroup M] [Module R M]
  {M' : Type*} [AddCommGroup M'] [Module R M']

/-- **The reduced rank of a module** relative to the nilpotent ideal `N` (MR 4.1.2, p. 98):
`ρ_k(M) = Σ_{i<k} ρ₀(N^i M / N^{i+1} M)`.  Isomorphism invariance (`rho_congr`) is immediate
because the filtration is the canonical one. -/
noncomputable def rho (N : Ideal R) [N.IsTwoSided] (k : ℕ) (M : Type*) [AddCommGroup M]
    [Module R M] : ℕ := rhoK N k (⊤ : Submodule R M) ⊥

omit [N.IsTwoSided] in
theorem loewyFil_top_bot (i : ℕ) :
    loewyFil N (⊤ : Submodule R M) ⊥ i = N ^ i • (⊤ : Submodule R M) := by
  rw [loewyFil, sup_bot_eq]

theorem rho_congr (k : ℕ) (e : M ≃ₗ[R] M') : rho N k M = rho N k M' := by
  rw [rho, rho]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmap : ∀ j : ℕ, Submodule.map (e : M →ₗ[R] M') (loewyFil N (⊤ : Submodule R M) ⊥ j)
      = loewyFil N (⊤ : Submodule R M') ⊥ j := by
    intro j
    rw [loewyFil_top_bot, loewyFil_top_bot, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]
  have hker : LinearMap.ker (e : M →ₗ[R] M') ⊓ loewyFil N (⊤ : Submodule R M) ⊥ i
      ≤ loewyFil N (⊤ : Submodule R M) ⊥ (i + 1) := by
    rw [LinearMap.ker_eq_bot.mpr e.injective]
    exact le_trans inf_le_left bot_le
  rw [rhoSub_map (N := N) (e : M →ₗ[R] M') (loewyFil_le _ _ i) hker, hmap, hmap]

/-- `ρ_k` of a submodule, computed inside the ambient module. -/
theorem rhoK_bot_eq_rho (k : ℕ) (A : Submodule R M) : rhoK N k A ⊥ = rho N k ↥A := by
  rw [rho]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmap : ∀ j : ℕ, Submodule.map A.subtype (loewyFil N (⊤ : Submodule R ↥A) ⊥ j)
      = loewyFil N A ⊥ j := by
    intro j
    rw [loewyFil_top_bot, loewyFil, sup_bot_eq, Submodule.map_smul'', Submodule.map_top,
      Submodule.range_subtype]
  have hker : LinearMap.ker A.subtype ⊓ loewyFil N (⊤ : Submodule R ↥A) ⊥ i
      ≤ loewyFil N (⊤ : Submodule R ↥A) ⊥ (i + 1) := by
    rw [Submodule.ker_subtype]
    exact le_trans inf_le_left bot_le
  rw [← hmap, ← hmap, ← rhoSub_map (N := N) A.subtype (loewyFil_le _ _ i) hker]

/-- `ρ_k` of a quotient, computed inside the ambient module. -/
theorem rhoK_top_eq_rho (k : ℕ) (A : Submodule R M) : rhoK N k ⊤ A = rho N k (M ⧸ A) := by
  have hAbot : Submodule.map A.mkQ A = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨b, hb, rfl⟩; simpa using hb
  have hmap : ∀ j : ℕ, Submodule.map A.mkQ (loewyFil N (⊤ : Submodule R M) A j)
      = loewyFil N (⊤ : Submodule R (M ⧸ A)) ⊥ j := by
    intro j
    rw [loewyFil, loewyFil_top_bot, Submodule.map_sup, Submodule.map_smul'', Submodule.map_top,
      Submodule.range_mkQ, hAbot, sup_bot_eq]
  rw [rho]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hker : LinearMap.ker A.mkQ ⊓ loewyFil N (⊤ : Submodule R M) A i
      ≤ loewyFil N (⊤ : Submodule R M) A (i + 1) := by
    rw [Submodule.ker_mkQ]
    exact le_trans inf_le_left (le_loewyFil _ _ _)
  rw [rhoSub_map (N := N) A.mkQ (loewyFil_le _ _ i) hker, hmap, hmap]

/-- **Additivity of the reduced rank** (MR 4.1.2, p. 98), at the level of modules. -/
theorem rho_add (hore : IsLeftOreRing (R ⧸ N)) (hreg : EssentialContainsRegular (R ⧸ N))
    (hnoeth : IsNoetherian R M) (k : ℕ) (hNk : N ^ (k + 1) • (⊤ : Submodule R M) = ⊥)
    (A : Submodule R M) :
    rho N (k + 1) M = rho N (k + 1) ↥A + rho N (k + 1) (M ⧸ A) := by
  rw [rho, rhoK_add hore hreg hnoeth k bot_le (le_top : A ≤ ⊤) (le_of_eq hNk),
    rhoK_bot_eq_rho, rhoK_top_eq_rho]

/-- **MR 4.1.3(i)** (p. 99) at the level of modules: `ρ_k(M) = 0` iff `M` is `C(N)`-torsion. -/
theorem rho_eq_zero_iff (hore : IsLeftOreRing (R ⧸ N))
    (hreg : EssentialContainsRegular (R ⧸ N)) (hnoeth : IsNoetherian R M) {k : ℕ}
    (hNk : N ^ k • (⊤ : Submodule R M) = ⊥) :
    rho N k M = 0 ↔ ∀ m : M, ∃ c ∈ regMod N, c • m = 0 := by
  rw [rho, rhoK_eq_zero_iff hore hreg hnoeth le_top (le_of_eq hNk)]
  constructor
  · intro h m
    obtain ⟨c, hc, hcm⟩ := h m Submodule.mem_top
    exact ⟨c, hc, (Submodule.mem_bot R).mp hcm⟩
  · intro h m _
    obtain ⟨c, hc, hcm⟩ := h m
    exact ⟨c, hc, (Submodule.mem_bot R).mpr hcm⟩

end Rho

/-! ## Small's criterion -/

section Criterion

/-- **Small's criterion (the sufficient direction), MR 4.1.4 / 5.4.2 input** (left-handed): a
left Noetherian ring in which every element regular modulo the prime radical is regular has a
classical left quotient ring, i.e. satisfies the left Ore condition.

This is stage 2 of Small's theorem (L. W. Small, *Hereditary rings*, Proc. Nat. Acad. Sci.
U.S.A. **55** (1966), 25–27, Theorem 2, p. 26); stage 3 supplies `C(N) ⊆ C(0)` for a left
hereditary ring (MR 5.4.2). -/
theorem isLeftOreRing_of_regMod_nilRad_le (hnoeth : IsNoetherianRing R)
    (hCN : ∀ c ∈ regMod (nilRad R), c ∈ nonZeroDivisors R) : IsLeftOreRing R := by
  have hQ : IsNoetherianRing (R ⧸ nilRad R) := isNoetherianRing_quotient hnoeth
  have hsemi := semiprime_quotient_nilRad R
  have hore := isLeftOreRing_of_semiprime_of_isNoetherianRing hsemi hQ
  have hreg := essentialContainsRegular_of_semiprime_of_isNoetherianRing hsemi hQ
  have hN := hnoeth
  obtain ⟨k, hk⟩ := exists_pow_nilRad_eq_bot R
  exact isLeftOreRing_of_regMod_le hore hreg hnoeth hk hCN

end Criterion

end Small

end DartLean
