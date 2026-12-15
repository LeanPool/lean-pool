/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.Goldie
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Reduced rank over a semiprime left Goldie ring

This file develops the **reduced rank** `ρ` of a module over a semiprime left Goldie ring, and
its additivity on short exact sequences.  The source is McConnell–Robson, *Noncommutative
Noetherian Rings*, **§4.1 ("Reduced Rank and Applications"), pp. 98–102** — all of the material
formalized here is **4.1.1, p. 98**: the definition of `ρ`, the identification
`ρ(M) = u.dim(M/t(M))` and additivity on short exact sequences.  (MR 4.1.2, also p. 98, extends
`ρ` to a ring with nilpotent prime radical via Loewy series; that is stage 2, not this file.)
The torsion submodule itself is MR **2.1.17, p. 50**, where the Ore condition is what makes
`ass_M S = {m | s·m = 0 for some regular s}` a submodule.  MR works on the right; everything here
is the mirrored, **left-handed** reading, which is this repo's convention:
`Submodule R R = Ideal R` is the lattice of *left* ideals and `nonZeroDivisors R` is the
two-sided ("regular") condition MR localizes at.

This is stage 1 of the chain leading to Small's theorem that a left Noetherian, left hereditary
ring has a classical left quotient ring (L. W. Small, *Hereditary rings*, Proc. Nat. Acad. Sci.
U.S.A. **55** (1966), 25–27, Theorem 2, p. 26).

## Why the torsion formulation, and not `M ⊗ Q`

MR *defines* `ρ(M) = u.dim(M ⊗_R Q)` for `Q` the classical quotient ring, which presupposes the
"`Q` is semisimple" half of Goldie's theorem.  That half is exactly what
`DartLean/Slop/ChainConditions/Goldie.lean` does **not** have (see its "What is missing"
section: it would need a
theory of contraction/extension of ideals along `R → Q` that Mathlib's `OreLocalization` lacks).
MR 4.1.1 observes that `ρ(M) = u.dim(M/t(M))`, where `t(M)` is the torsion submodule of 2.1.17,
and *that* is the definition used here: no `Q` ever appears, and the existing uniform-dimension
machinery (`DartLean/Slop/ChainConditions/GoldieDimension.lean`) suffices.

The same choice forces a different **proof** of additivity.  MR derives it from flatness of `Q`
(a short exact sequence of `Q`-modules splits, so `u.dim` is additive on it).  Here it is proved
the elementary way, by showing that the image of the *saturation* of `A` in `M/t(M)` is a
**closed** submodule and that uniform dimension is additive across a closed submodule
(`udim_eq_udimIn_add_udim_quotient`).

## Hypotheses

Following the style of `DartLean/Slop/ChainConditions/Goldie.lean`, the ring-theoretic input is
    passed **explicitly**, as
two predicates rather than typeclasses:

* `IsLeftOreRing R` — the left Ore condition for `nonZeroDivisors R`.  This is precisely what
  makes the torsion *set* a *submodule* (MR 4.1.1); `Goldie.exists_ore` supplies it for a
  semiprime left Goldie ring.
* `EssentialContainsRegular R` — every essential left ideal contains a regular element, i.e.
  Goldie's theorem (`Goldie.exists_mem_nonZeroDivisors_of_isEssential`).

`isLeftOreRing_of_semiprime_of_isNoetherianRing` /
`essentialContainsRegular_of_semiprime_of_isNoetherianRing` produce both from "semiprime + left
Noetherian", which is the form the later stages use.

## Main results

Lattice preliminaries (these are general facts about `udim`, and belong in
`DartLean/Slop/ChainConditions/GoldieDimension.lean`; they are proved here to avoid rebuilding its
    dependents):

* `hasIndepChain_map_iff`, `udimIn_map_of_disjoint_ker` — a linear map whose kernel meets `A`
  trivially preserves the whole independent-chain structure of `A`, hence `udimIn`.  (This
  generalizes `HasIndepChain.map`, which assumes `f` globally injective.)
* `udimIn_eq_udim_coe` — `udimIn A = udim R ↥A`.
* `udimIn_sup_of_disjoint` — `udimIn (A ⊔ B) = udimIn A + udimIn B` for `A`, `B` disjoint.
* `udim_eq_udimIn_add_udim_quotient` — **additivity across a closed submodule**:
  `udim R M = udimIn Y + udim R (M ⧸ Y)` for `Y` a closed (complement) submodule.  This is the
  one genuinely new lattice-theoretic ingredient of this file, and the engine of 4.1.2.
* `hasFiniteUniformDimension_quotient` — the quotient by a closed submodule again has finite
  uniform dimension.

Torsion (MR 4.1.1):

* `torsionSubmodule hore M` — `{m | ∃ c ∈ nonZeroDivisors R, c • m = 0}`, a submodule *because*
  of the Ore condition (MR 2.1.17).
* `torsionSubmodule_comap_subtype` — `t(A) = A ⊓ t(M)`.
* `torsionSubmodule_quotient_eq_bot` — `t(M/t(M)) = ⊥`.
* `torsionSubmodule_eq_top_of_isEssential` — an essential extension has torsion quotient.
* `isClosedSubmodule_of_torsionSubmodule_quotient_eq_bot` — conversely, a torsion-free quotient
  makes `Y` closed; in particular `isClosedSubmodule_torsionSubmodule`.
* `exists_mem_nonZeroDivisors_smul_mem` — the elementwise form: a regular element pushes any
  member of an essential extension back into the small module.
* `saturation hore A` / `mem_saturation` — `{m | c • m ∈ A for some regular c}`; its quotient is
  torsion free (`torsionSubmodule_quotient_saturation_eq_bot`), which is what puts a *closed*
  submodule into the additivity argument.

Reduced rank (MR 4.1.1):

* `reducedRank hore M := udim R (M ⧸ torsionSubmodule hore M)`.
* `reducedRank_add` — **additivity**: `ρ(M) = ρ(A) + ρ(M/A)` for any submodule `A ≤ M`.
* `reducedRank_eq_zero_iff` — `ρ(M) = 0 ↔ M` is torsion.
* `reducedRank_quotient_eq_zero_iff` — for cyclic `M = R ⧸ I`, `ρ(M) = 0` iff `I` contains a
  regular element.  This is the form MR 4.1.3/4.1.4 (and hence stage 2) consumes.
-/

@[expose] public section

namespace DartLean

universe u



/-! ## Lattice preliminaries

Uniform dimension along a map that is injective *on the submodule of interest*. -/

section MapChain

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}

/-- If `f` is injective on `A` (`ker f ⊓ A = ⊥`), a submodule of `A` dies under `f` only if it is
already zero. -/
theorem map_eq_bot_iff_of_disjoint_ker {A : Submodule R M}
    (h : Disjoint (LinearMap.ker f) A) {K : Submodule R M} (hK : K ≤ A) :
    K.map f = ⊥ ↔ K = ⊥ := by
  refine ⟨fun hmap => ?_, ?_⟩
  · have hk : K ≤ LinearMap.ker f := by
      intro x hx
      have hx' : f x ∈ K.map f := Submodule.mem_map_of_mem hx
      rw [hmap, Submodule.mem_bot] at hx'
      exact LinearMap.mem_ker.mpr hx'
    exact le_bot_iff.mp ((le_inf hk hK).trans h.le_bot)
  · rintro rfl; exact Submodule.map_bot f

/-- If `f` is injective on `A`, it preserves disjointness of submodules of `A`. -/
theorem disjoint_map_of_disjoint_ker {A : Submodule R M}
    (h : Disjoint (LinearMap.ker f) A) {V W : Submodule R M} (hV : V ≤ A) (hW : W ≤ A)
    (hd : Disjoint V W) : Disjoint (V.map f) (W.map f) := by
  rw [disjoint_iff_inf_le]
  rintro x ⟨⟨v, hv, rfl⟩, ⟨w, hw, hwv⟩⟩
  have hker : v - w ∈ LinearMap.ker f ⊓ A :=
    ⟨by simp [LinearMap.mem_ker, map_sub, hwv], sub_mem (hV hv) (hW hw)⟩
  have hvw : v = w := sub_eq_zero.mp (by simpa using h.le_bot hker)
  have hv' : v ∈ V := hv
  have hvW : v ∈ W := by rw [hvw]; exact hw
  have hv0 : v = 0 := by simpa using hd.le_bot ⟨hv', hvW⟩
  simp [hv0]

/-- **Independent chains transport both ways along a relatively injective map.**

If `ker f ⊓ A = ⊥`, then `K ↦ K.map f` is an order isomorphism from the submodules of `A` onto
the submodules of `A.map f`, and `HasIndepChain` is a purely lattice-theoretic predicate.  This
generalizes `HasIndepChain.map`, which assumes `f` injective on all of `M`. -/
theorem hasIndepChain_map_iff :
    ∀ {n : ℕ} {A : Submodule R M}, Disjoint (LinearMap.ker f) A →
      (HasIndepChain n (A.map f) ↔ HasIndepChain n A) := by
  intro n
  induction n with
  | zero => intro A _; exact Iff.rfl
  | succ n ih =>
      intro A h
      -- Every submodule of `A.map f` is the image of a submodule of `A`.
      have key : ∀ K : Submodule R N, K ≤ A.map f →
          (A ⊓ K.comap f).map f = K ∧ A ⊓ K.comap f ≤ A := by
        intro K hK
        refine ⟨le_antisymm ?_ ?_, inf_le_left⟩
        · rintro x ⟨a, ⟨-, ha2⟩, rfl⟩
          exact ha2
        · intro x hx
          obtain ⟨a, ha, rfl⟩ := hK hx
          exact ⟨a, ⟨ha, hx⟩, rfl⟩
      constructor
      · rintro ⟨V, W, hV0, hVA, hWA, hd, hW⟩
        obtain ⟨hVmap, hVle⟩ := key V hVA
        obtain ⟨hWmap, hWle⟩ := key W hWA
        refine ⟨A ⊓ V.comap f, A ⊓ W.comap f, ?_, hVle, hWle, ?_, ?_⟩
        · exact fun hc => hV0 (by rw [← hVmap, hc, Submodule.map_bot])
        · have hmap : ((A ⊓ V.comap f) ⊓ (A ⊓ W.comap f)).map f = ⊥ := by
            refine le_bot_iff.mp ?_
            have h1 : ((A ⊓ V.comap f) ⊓ (A ⊓ W.comap f)).map f
                ≤ (A ⊓ V.comap f).map f ⊓ (A ⊓ W.comap f).map f :=
              le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
            rw [hVmap, hWmap] at h1
            exact h1.trans hd.le_bot
          rw [disjoint_iff]
          exact (map_eq_bot_iff_of_disjoint_ker h (inf_le_left.trans inf_le_left)).mp hmap
        · exact (ih (h.mono_right hWle)).mp (by rw [hWmap]; exact hW)
      · rintro ⟨V, W, hV0, hVA, hWA, hd, hW⟩
        refine ⟨V.map f, W.map f, ?_, Submodule.map_mono hVA, Submodule.map_mono hWA,
          disjoint_map_of_disjoint_ker h hVA hWA hd, (ih (h.mono_right hWA)).mpr hW⟩
        exact fun hc => hV0 ((map_eq_bot_iff_of_disjoint_ker h hVA).mp hc)

/-- **Uniform dimension is preserved by a map injective on the submodule.** -/
theorem udimIn_map_of_disjoint_ker {A : Submodule R M} (h : Disjoint (LinearMap.ker f) A) :
    udimIn (A.map f) = udimIn A := by
  simp only [udimIn, hasIndepChain_map_iff h]

/-- The uniform dimension of a submodule, computed inside `M`, agrees with the uniform dimension
of the module `↥A`. -/
theorem udimIn_eq_udim_coe (A : Submodule R M) : udimIn A = udim R ↥A := by
  have h : Disjoint (LinearMap.ker A.subtype) (⊤ : Submodule R ↥A) := by
    rw [Submodule.ker_subtype]; exact disjoint_bot_left
  have h2 := udimIn_map_of_disjoint_ker h
  rw [Submodule.map_top, Submodule.range_subtype] at h2
  exact h2

end MapChain

/-! ## Additivity of uniform dimension across a closed submodule -/

section ClosedAdditivity

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Uniform dimension is additive over an internal direct sum.**  (The internal counterpart of
`udim_prod`.) -/
theorem udimIn_sup_of_disjoint (hdim : HasFiniteUniformDimension R M) {A B : Submodule R M}
    (hd : Disjoint A B) : udimIn (A ⊔ B) = udimIn A + udimIn B := by
  obtain ⟨n, E, hE, hEA⟩ := exists_isUniformSum_isEssentialIn hdim A
  obtain ⟨m, F, hF, hFB⟩ := exists_isUniformSum_isEssentialIn hdim B
  have hEF : Disjoint E F := hd.mono hEA.le hFB.le
  rw [udimIn_eq_of_isUniformSum (hE.sup hF hEF) (hEA.sup_disjoint hFB hd),
    udimIn_eq_of_isUniformSum hE hEA, udimIn_eq_of_isUniformSum hF hFB, Nat.cast_add]

/-- **The image of a complement of a closed submodule is essential in the quotient.**

If `Y` is closed and `Y ⊔ Y'` is essential in `M`, then `(Y' + Y)/Y` is essential in `M/Y`.  This
is the step that makes `udim` additive across `Y`: a nonzero submodule `S` of `M/Y` pulls back to
an `L > Y`, closedness of `Y` produces a nonzero `C ≤ L` disjoint from `Y`, essentiality of
`Y ⊔ Y'` meets `C`, and the resulting element is a nonzero member of `S` lying in the image of
`Y'`. -/
theorem isEssential_map_mkQ_of_isClosedSubmodule {Y Y' : Submodule R M}
    (hY : IsClosedSubmodule Y) (hess : IsEssential (Y ⊔ Y')) :
    IsEssential (Y'.map Y.mkQ) := by
  intro S hS hcon
  set L : Submodule R M := Submodule.comap Y.mkQ S with hL
  have hYL : Y ≤ L := by
    intro y hy
    simp [hL, Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero Y).mpr hy]
  have hlt : Y < L := by
    refine lt_of_le_of_ne hYL fun hEq => hS (eq_bot_iff.mpr fun x hx => ?_)
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective Y x
    have hmL : m ∈ L := hx
    rw [← hEq] at hmL
    simpa using (Submodule.Quotient.mk_eq_zero Y).mpr hmL
  obtain ⟨C, hCL, hC0, hdYC⟩ := hY.exists_disjoint_of_lt hlt
  obtain ⟨d, ⟨hdYY', hdC⟩, hd0⟩ := (Submodule.ne_bot_iff _).mp (hess C hC0)
  obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.mp hdYY'
  have hmk : (Submodule.Quotient.mk (y + y') : M ⧸ Y) = Submodule.Quotient.mk y' := by
    rw [Submodule.Quotient.eq]
    simpa using hy
  refine hd0 ?_
  have hmem : (Submodule.Quotient.mk (y + y') : M ⧸ Y) ∈ Y'.map Y.mkQ ⊓ S := by
    refine ⟨?_, hCL hdC⟩
    exact hmk ▸ ⟨y', hy', rfl⟩
  rw [hcon, Submodule.mem_bot] at hmem
  -- `y + y'` maps to `0`, i.e. lies in `Y`; but it also lies in `C`, which meets `Y` trivially.
  have : y + y' ∈ Y := (Submodule.Quotient.mk_eq_zero Y).mp hmem
  simpa using hdYC.le_bot ⟨this, hdC⟩

/-- **The quotient by a closed submodule again has finite uniform dimension.** -/
theorem hasFiniteUniformDimension_quotient (hdim : HasFiniteUniformDimension R M)
    {Y : Submodule R M} (hY : IsClosedSubmodule Y) :
    HasFiniteUniformDimension R (M ⧸ Y) := by
  obtain ⟨Y', hdisj, hess⟩ := exists_disjoint_sup_essential Y
  have hessQ : IsEssential (Y'.map Y.mkQ) := isEssential_map_mkQ_of_isClosedSubmodule hY hess
  have hker : Disjoint (LinearMap.ker Y.mkQ) Y' := by rw [Submodule.ker_mkQ]; exact hdisj
  rintro ⟨g, h0, hi⟩
  refine udim_ne_top hdim (udim_eq_top_of_forall_hasIndepChain fun n => ?_)
  have h2 : HasIndepChain n (Y'.map Y.mkQ) := HasIndepChain.of_isEssentialIn
    (isEssentialIn_top_iff.mpr hessQ) (hasIndepChain_top_of_iSupIndep h0 hi n)
  exact ((hasIndepChain_map_iff hker).mp h2).mono le_top

/-- **Uniform dimension is additive across a closed submodule**:
`u.dim M = u.dim Y + u.dim (M/Y)` when `Y` is a closed (complement) submodule.

Take `Y'` maximal disjoint from `Y`; then `Y ⊔ Y'` is essential in `M`, which gives
`u.dim M = u.dim Y + u.dim Y'`, and — because `Y` is *closed* — the image of `Y'` in `M/Y` is
essential and carries the same independent chains as `Y'`, which gives
`u.dim (M/Y) = u.dim Y'`. -/
theorem udim_eq_udimIn_add_udim_quotient (hdim : HasFiniteUniformDimension R M)
    {Y : Submodule R M} (hY : IsClosedSubmodule Y) :
    udim R M = udimIn Y + udim R (M ⧸ Y) := by
  obtain ⟨Y', hdisj, hess⟩ := exists_disjoint_sup_essential Y
  have hessQ : IsEssential (Y'.map Y.mkQ) := isEssential_map_mkQ_of_isClosedSubmodule hY hess
  have hker : Disjoint (LinearMap.ker Y.mkQ) Y' := by rw [Submodule.ker_mkQ]; exact hdisj
  have hdimQ : HasFiniteUniformDimension R (M ⧸ Y) := hasFiniteUniformDimension_quotient hdim hY
  have h1 : udim R M = udimIn Y + udimIn Y' := by
    rw [← udimIn_sup_of_disjoint hdim hdisj]
    exact (udimIn_eq_of_isEssentialIn hdim (isEssentialIn_top_iff.mpr hess)).symm
  have h2 : udim R (M ⧸ Y) = udimIn Y' := by
    rw [udim_def, ← udimIn_eq_of_isEssentialIn hdimQ (isEssentialIn_top_iff.mpr hessQ)]
    exact udimIn_map_of_disjoint_ker hker
  rw [h1, h2]

end ClosedAdditivity

/-! ## The Ore and Goldie hypotheses -/

section Hypotheses

variable {R : Type*} [Ring R]

/-- **The left Ore condition** for the regular elements of `R`: any `r : R` and regular `s` have a
common left multiple `u * r = v * s` with `u` regular.

This is exactly `Goldie.exists_ore`, packaged as a predicate so that the reduced-rank development
below can take it as a hypothesis. -/
def IsLeftOreRing (R : Type*) [Ring R] : Prop :=
  ∀ r s : R, s ∈ nonZeroDivisors R → ∃ u v : R, u ∈ nonZeroDivisors R ∧ u * r = v * s

/-- **Goldie's condition**: every essential left ideal of `R` contains a regular element. -/
def EssentialContainsRegular (R : Type*) [Ring R] : Prop :=
  ∀ A : Ideal R, IsEssential A → ∃ a ∈ A, a ∈ nonZeroDivisors R

theorem essentialContainsRegular_of_goldie
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular R)
    (hdim : HasFiniteUniformDimension R R) : EssentialContainsRegular R :=
  fun _ hA => Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim hA

theorem isLeftOreRing_of_goldie (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hacc : WellFoundedGT {J : Ideal R // ∃ X : Set R, J = leftAnnihilator X})
    (hdim : HasFiniteUniformDimension R R) : IsLeftOreRing R := by
  intro r s hs
  obtain ⟨u, v, huv⟩ := Goldie.exists_ore hsemi hacc hdim r ⟨s, hs⟩
  exact ⟨u, v, u.property, huv⟩

/-- **A semiprime left Noetherian ring satisfies Goldie's condition.** -/
theorem essentialContainsRegular_of_semiprime_of_isNoetherianRing
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hnoeth : IsNoetherianRing R) :
    EssentialContainsRegular R :=
  fun _ hA => Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsemi hnoeth hA

/-- **A semiprime left Noetherian ring is a left Ore ring.** -/
theorem isLeftOreRing_of_semiprime_of_isNoetherianRing
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hnoeth : IsNoetherianRing R) :
    IsLeftOreRing R := by
  have hwf : WellFoundedGT (Submodule R R) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing hnoeth
  have := hwf
  exact isLeftOreRing_of_goldie hsemi inferInstance
    (hasFiniteUniformDimension_of_wellFoundedGT hwf)

end Hypotheses

/-! ## The torsion submodule (MR 2.1.17) -/

section Torsion

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- **The torsion submodule** `t(M) = {m | c • m = 0 for some regular c}` (MR 2.1.17, p. 50,
left-handed).

It is closed under addition and under scalar multiplication *because of* the left Ore condition:
a common left multiple of two regular elements kills a sum, and `u * r = v * c` turns a regular
annihilator of `m` into a regular annihilator of `r • m`. -/
def torsionSubmodule {R : Type*} [Ring R] (hore : IsLeftOreRing R)
    (M : Type*) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {m | ∃ c ∈ nonZeroDivisors R, c • m = 0}
  add_mem' := by
    rintro a b ⟨c, hc, hca⟩ ⟨d, hd, hdb⟩
    obtain ⟨u, v, hu, huv⟩ := hore c d hd
    refine ⟨u * c, mul_mem hu hc, ?_⟩
    have h1 : (u * c) • a = 0 := by rw [mul_smul, hca, smul_zero]
    have h2 : (u * c) • b = 0 := by rw [huv, mul_smul, hdb, smul_zero]
    rw [smul_add, h1, h2, add_zero]
  zero_mem' := ⟨1, one_mem _, smul_zero 1⟩
  smul_mem' := by
    rintro r a ⟨c, hc, hca⟩
    obtain ⟨u, v, hu, huv⟩ := hore r c hc
    exact ⟨u, hu, by rw [← mul_smul, huv, mul_smul, hca, smul_zero]⟩

variable {hore : IsLeftOreRing R}

@[simp] theorem mem_torsionSubmodule {m : M} :
    m ∈ torsionSubmodule hore M ↔ ∃ c ∈ nonZeroDivisors R, c • m = 0 := Iff.rfl

/-- **`t(A) = A ⊓ t(M)`** (MR 4.1.1): the torsion submodule of a submodule is the induced one. -/
theorem torsionSubmodule_comap_subtype (A : Submodule R M) :
    torsionSubmodule hore ↥A = (torsionSubmodule hore M).comap A.subtype := by
  ext x
  simp [Submodule.mem_comap, Subtype.ext_iff]

/-- **`t(A) = A ⊓ t(M)`**, in the spelling that lives inside the lattice `Submodule R M`. -/
theorem map_torsionSubmodule_subtype (A : Submodule R M) :
    (torsionSubmodule hore ↥A).map A.subtype = A ⊓ torsionSubmodule hore M := by
  rw [torsionSubmodule_comap_subtype, Submodule.map_comap_subtype]

/-- **A torsion module is its own torsion submodule.** -/
theorem torsionSubmodule_coe_torsionSubmodule :
    torsionSubmodule hore ↥(torsionSubmodule hore M) = ⊤ := by
  rw [torsionSubmodule_comap_subtype, Submodule.comap_subtype_self]

/-- **`M/t(M)` is torsion free** (MR 4.1.1): a regular element killing `m` modulo `t(M)` composes
with a regular element killing the result to a regular element killing `m`. -/
theorem torsionSubmodule_quotient_eq_bot :
    torsionSubmodule hore (M ⧸ torsionSubmodule hore M) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc, hcm⟩ := hx
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcm
  obtain ⟨d, hd, hdcm⟩ := hcm
  refine (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ⟨d * c, mul_mem hd hc,
    ?_⟩)
  rw [mul_smul, hdcm]

/-- Transport of torsion-freeness along a linear equivalence. -/
theorem torsionSubmodule_eq_bot_of_equiv (e : M ≃ₗ[R] N)
    (h : torsionSubmodule hore N = ⊥) : torsionSubmodule hore M = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨c, hc, hcx⟩ := hx
  have hmem : e x ∈ torsionSubmodule hore N := ⟨c, hc, by rw [← map_smul, hcx, map_zero]⟩
  rw [h, Submodule.mem_bot] at hmem
  have hx0 : x = 0 := e.map_eq_zero_iff.mp hmem
  simp [hx0]

/-- The **saturation** of `A` in `M`: the elements pushed into `A` by some regular element, i.e.
the preimage in `M` of the torsion submodule of `M/A`.  It is the essential closure of `A` modulo
torsion, and is what makes `A`'s image in `M/t(M)` sit inside a *closed* submodule. -/
def saturation {R : Type*} [Ring R] (hore : IsLeftOreRing R) {M : Type*} [AddCommGroup M]
    [Module R M] (A : Submodule R M) : Submodule R M :=
  (torsionSubmodule hore (M ⧸ A)).comap A.mkQ

theorem mem_saturation {A : Submodule R M} {m : M} :
    m ∈ saturation hore A ↔ ∃ c ∈ nonZeroDivisors R, c • m ∈ A := by
  simp [saturation, Submodule.mem_comap, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero]

theorem le_saturation (A : Submodule R M) : A ≤ saturation hore A :=
  fun a ha => mem_saturation.mpr ⟨1, one_mem _, by simpa using ha⟩

theorem torsionSubmodule_le_saturation (A : Submodule R M) :
    torsionSubmodule hore M ≤ saturation hore A := by
  rintro m ⟨c, hc, hcm⟩
  exact mem_saturation.mpr ⟨c, hc, by rw [hcm]; exact A.zero_mem⟩

/-- **The quotient by a saturation is torsion free.** -/
theorem torsionSubmodule_quotient_saturation_eq_bot (A : Submodule R M) :
    torsionSubmodule hore (M ⧸ saturation hore A) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc, hcm⟩ := hx
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcm
  obtain ⟨d, hd, hdcm⟩ := mem_saturation.mp hcm
  refine (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
  exact mem_saturation.mpr ⟨d * c, mul_mem hd hc, by rw [mul_smul]; exact hdcm⟩

end Torsion

/-! ## Essential extensions, torsion quotients, and closed submodules (MR 4.1.1) -/

section EssentialTorsion

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {hore : IsLeftOreRing R}

/-- **An element of an essential extension is pushed into the small module by a regular element.**

`{r : R | r • d ∈ Y}` is the preimage of `Y` under `r ↦ r • d : R → D`, hence an essential left
ideal (`isEssential_comap_of_isEssentialIn`), hence it contains a regular element by Goldie's
theorem. -/
theorem exists_mem_nonZeroDivisors_smul_mem (hreg : EssentialContainsRegular R)
    {Y D : Submodule R M} (hYD : IsEssentialIn Y D) {d : M} (hd : d ∈ D) :
    ∃ c ∈ nonZeroDivisors R, c • d ∈ Y := by
  have hess : IsEssential (Y.comap (LinearMap.toSpanSingleton R M d)) :=
    isEssential_comap_of_isEssentialIn _ hYD fun x => by
      simpa [LinearMap.toSpanSingleton_apply] using D.smul_mem x hd
  obtain ⟨c, hcmem, hcreg⟩ := hreg _ hess
  exact ⟨c, hcreg, by simpa [LinearMap.toSpanSingleton_apply] using hcmem⟩

/-- **An essential submodule has torsion quotient** (MR 4.1.1). -/
theorem torsionSubmodule_eq_top_of_isEssential (hreg : EssentialContainsRegular R)
    {Y : Submodule R M} (hY : IsEssential Y) :
    torsionSubmodule hore (M ⧸ Y) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc, hcm⟩ :=
    exists_mem_nonZeroDivisors_smul_mem hreg (isEssentialIn_top_iff.mpr hY) (Submodule.mem_top (x
      := m))
  exact ⟨c, hc, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hcm⟩

/-- **A torsion-free quotient makes the submodule closed** (the converse direction of MR 4.1.1
that additivity needs): if `M/Y` has no torsion then `Y` has no proper essential extension. -/
theorem isClosedSubmodule_of_torsionSubmodule_quotient_eq_bot
    (hreg : EssentialContainsRegular R) {Y : Submodule R M}
    (h : torsionSubmodule hore (M ⧸ Y) = ⊥) : IsClosedSubmodule Y := by
  intro D hD
  refine le_antisymm (fun d hd => ?_) hD.le
  obtain ⟨c, hc, hcd⟩ := exists_mem_nonZeroDivisors_smul_mem hreg hD hd
  have hmem : (Submodule.Quotient.mk d : M ⧸ Y) ∈ torsionSubmodule hore (M ⧸ Y) :=
    ⟨c, hc, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hcd⟩
  rw [h, Submodule.mem_bot] at hmem
  exact (Submodule.Quotient.mk_eq_zero _).mp hmem

/-- **The torsion submodule is closed.** -/
theorem isClosedSubmodule_torsionSubmodule (hreg : EssentialContainsRegular R) :
    IsClosedSubmodule (torsionSubmodule hore M) :=
  isClosedSubmodule_of_torsionSubmodule_quotient_eq_bot hreg torsionSubmodule_quotient_eq_bot

end EssentialTorsion

/-! ## Reduced rank and its additivity (MR 4.1.1) -/

section ReducedRank

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **The reduced rank** `ρ(M) = u.dim (M / t(M))` (MR 4.1.1, p. 98).

MR's own definition is `u.dim (M ⊗_R Q)` for `Q` the classical quotient ring; 4.1.1 identifies it
with this one, which is what is used here (see the module docstring). -/
noncomputable def reducedRank {R : Type*} [Ring R] (hore : IsLeftOreRing R)
    (M : Type*) [AddCommGroup M] [Module R M] : ℕ∞ :=
  udim R (M ⧸ torsionSubmodule hore M)

variable {hore : IsLeftOreRing R}

theorem reducedRank_def : reducedRank hore M = udim R (M ⧸ torsionSubmodule hore M) := rfl

/-- **`ρ(M) = 0` exactly when `M` is torsion** (MR 4.1.1). -/
theorem reducedRank_eq_zero_iff : reducedRank hore M = 0 ↔ torsionSubmodule hore M = ⊤ := by
  rw [reducedRank_def, udim_eq_zero_iff]
  constructor
  · intro h
    refine eq_top_iff.mpr fun m _ => ?_
    have hmem : (Submodule.Quotient.mk m : M ⧸ torsionSubmodule hore M)
        ∈ (⊥ : Submodule R (M ⧸ torsionSubmodule hore M)) := by
      rw [← h]; exact Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact (Submodule.Quotient.mk_eq_zero _).mp hmem
  · intro h
    refine eq_bot_iff.mpr fun x _ => ?_
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
    rw [h]; exact Submodule.mem_top

/-- **The cyclic case**: `ρ(R/I) = 0` iff the left ideal `I` contains a regular element.

This is the form MR 4.1.3/4.1.4 uses to convert a reduced-rank statement into the statement that
a left ideal is "`C(0)`-dense". -/
theorem reducedRank_quotient_eq_zero_iff {I : Ideal R} :
    reducedRank hore (R ⧸ I) = 0 ↔ ∃ c ∈ I, c ∈ nonZeroDivisors R := by
  rw [reducedRank_eq_zero_iff]
  constructor
  · intro h
    have h1 : (Submodule.Quotient.mk (1 : R) : R ⧸ I) ∈ torsionSubmodule hore (R ⧸ I) := by
      rw [h]; exact Submodule.mem_top
    obtain ⟨c, hc, hc1⟩ := h1
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc1
    exact ⟨c, by simpa using hc1, hc⟩
  · rintro ⟨c, hcI, hc⟩
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨u, v, hu, huv⟩ := hore r c hc
    refine ⟨u, hu, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    simpa [huv] using I.mul_mem_left v hcI

/-- **Additivity of the reduced rank** (MR 4.1.1, p. 98, left-handed): for every submodule
`A ≤ M`, `ρ(M) = ρ(A) + ρ(M/A)`.

Let `T = t(M)` and let `S` be the saturation of `A` (the preimage of `t(M/A)`).  The image of `S`
in `M/T` is **closed**, because `(M/T)/(S/T) ≅ M/S` is torsion free, so uniform dimension is
additive across it (`udim_eq_udimIn_add_udim_quotient`).  The image of `A` is essential in the
image of `S` (that is what saturation buys), so the first summand is
`u.dim (A/t(A)) = ρ(A)`; and `(M/T)/(S/T) ≅ M/S ≅ (M/A)/t(M/A)`, so the second is `ρ(M/A)`. -/
theorem reducedRank_add (hreg : EssentialContainsRegular R)
    (hdim : HasFiniteUniformDimension R M) (A : Submodule R M) :
    reducedRank hore M = reducedRank hore ↥A + reducedRank hore (M ⧸ A) := by
  have hAS : A ≤ saturation hore A := le_saturation A
  have hTS : torsionSubmodule hore M ≤ saturation hore A := torsionSubmodule_le_saturation A
  have hdimQ : HasFiniteUniformDimension R (M ⧸ torsionSubmodule hore M) :=
    hasFiniteUniformDimension_quotient hdim (isClosedSubmodule_torsionSubmodule hreg)
  -- The image of the saturation in `M/t(M)` is closed.
  have hclosed : IsClosedSubmodule ((saturation hore A).map (torsionSubmodule hore M).mkQ) :=
    isClosedSubmodule_of_torsionSubmodule_quotient_eq_bot hreg
      (torsionSubmodule_eq_bot_of_equiv
        (Submodule.quotientQuotientEquivQuotient _ _ hTS)
        (torsionSubmodule_quotient_saturation_eq_bot A))
  -- First summand: the image of `A` is essential in the image of `S`.
  have hpart1 : udimIn ((saturation hore A).map (torsionSubmodule hore M).mkQ)
      = reducedRank hore ↥A := by
    have hessA : IsEssentialIn (A.map (torsionSubmodule hore M).mkQ)
        ((saturation hore A).map (torsionSubmodule hore M).mkQ) := by
      refine ⟨Submodule.map_mono hAS, fun K hK hK0 hcon => ?_⟩
      obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK0
      obtain ⟨s, hs, rfl⟩ := hK hxK
      obtain ⟨c, hc, hcs⟩ := mem_saturation.mp hs
      have hmem : c • (torsionSubmodule hore M).mkQ s
          ∈ (A.map (torsionSubmodule hore M).mkQ) ⊓ K :=
        ⟨⟨c • s, hcs, by rw [map_smul]⟩, K.smul_mem c hxK⟩
      rw [hcon, Submodule.mem_bot] at hmem
      refine hx0 ?_
      have htor : (torsionSubmodule hore M).mkQ s
          ∈ torsionSubmodule hore (M ⧸ torsionSubmodule hore M) := ⟨c, hc, hmem⟩
      rw [torsionSubmodule_quotient_eq_bot, Submodule.mem_bot] at htor
      exact htor
    have hker : LinearMap.ker ((torsionSubmodule hore M).mkQ ∘ₗ A.subtype)
        = torsionSubmodule hore ↥A := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← torsionSubmodule_comap_subtype]
    have hrange : LinearMap.range ((torsionSubmodule hore M).mkQ ∘ₗ A.subtype)
        = A.map (torsionSubmodule hore M).mkQ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← udimIn_eq_of_isEssentialIn hdimQ hessA, udimIn_eq_udim_coe, reducedRank_def, ← hker]
    exact (udim_congr ((LinearMap.quotKerEquivRange
      ((torsionSubmodule hore M).mkQ ∘ₗ A.subtype)).trans (LinearEquiv.ofEq _ _ hrange))).symm
  -- Second summand: `(M/T)/(S/T) ≅ M/S ≅ (M/A)/t(M/A)`.
  have hpart2 : udim R ((M ⧸ torsionSubmodule hore M) ⧸
      ((saturation hore A).map (torsionSubmodule hore M).mkQ))
      = reducedRank hore (M ⧸ A) := by
    have htors : (saturation hore A).map A.mkQ = torsionSubmodule hore (M ⧸ A) :=
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective A) _
    rw [reducedRank_def, ← htors,
      udim_congr (Submodule.quotientQuotientEquivQuotient _ _ hAS),
      udim_congr (Submodule.quotientQuotientEquivQuotient _ _ hTS)]
  rw [reducedRank_def, udim_eq_udimIn_add_udim_quotient hdimQ hclosed, hpart1, hpart2]

end ReducedRank

end DartLean
