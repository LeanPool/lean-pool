/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.LocalProperties.Basic

/-! # Gill–Lafon: a local FGC ring is a (generalized) valuation ring

This file proves **Brandal, LNM 723, Proposition 4.3** (= D. T. Gill, *Almost maximal valuation
rings*, J. London Math. Soc. (2) **4** (1971) 140–146; = J.-P. Lafon, 1971):

> A **local** ring over which every finitely generated module is a direct sum of cyclic modules
> is a valuation ring, i.e. its ideals are totally ordered by inclusion.

This is the shared bottleneck of the FGC cluster in DART (`LOG_000516`, `LOG_000517`,
`LOG_000537` all route through it).

Note that "valuation ring" here is the *chain ring* / "generalized valuation ring" notion: no
domain hypothesis. Mathlib's `ValuationRing` is set up for domains only, so the conclusion is
spelled directly as `∀ I J : Ideal R, I ≤ J ∨ J ≤ I` — which is exactly the predicate behind
this repo's `P76`.

## The proof

Brandal's write-up of Lafon's argument runs through two change-of-basis matrices over `R/𝔪` and
a determinant computation. The argument below is a streamlined version of the same idea which
avoids matrices, residue-field dimension counting, and even the "at most two summands" count:

Let `x, y ∈ 𝔪` (units are trivial) and put `w = (x, y) ∈ R²`, `N = R² / Rw`. Decompose
`N = ⨁ C i` into cyclics, `C i = R ∙ a i`, and lift each `a i` to `u i ∈ R²`.

* The `u i` span `R²`. Indeed `span {u i} ⊔ Rw = R²` (its image under `R² ↠ N` is everything and
  it contains the kernel), and `Rw ⊆ 𝔪 R²`, so Nakayama upgrades this to `span {u i} = R²`.
* Write `w = ∑ c i • u i`. Pushing to `N` gives `∑ c i • a i = 0`, so **each** `c i • a i = 0` by
  independence of the summands; hence `c i • u i ∈ Rw`, say `c i • u i = d i • w`.
* Summing, `w = (∑ d i) • w`. If `∑ d i ∈ 𝔪` then `1 - ∑ d i` is a unit and `w = 0`, i.e.
  `x = y = 0`. Otherwise `∑ d i` is a unit, so some `d j ∉ 𝔪` is a unit, and then
  `w = e • u j` with `e = (d j)⁻¹ * c j`.
* That `u j` is *unimodular*: `a j ≠ 0` (else `u j = 0` and `w = 0` again), and a nonzero direct
  summand cannot meet `𝔪 N` (Nakayama again on `C j`), so `u j ∉ 𝔪 R²`, i.e. one coordinate of
  `u j = (p, q)` is a unit.
* Finally `x = e * p` and `y = e * q`, and a unit among `p, q` makes `x ∣ y` or `y ∣ x`.

Total divisibility of elements then upgrades to total ordering of ideals in three lines.
-/

@[expose] public section

universe u

namespace DartLean

open IsLocalRing



/-- The FGC condition on a commutative ring, spelled exactly as in `P168`: every finitely
generated module is an (internal) direct sum of cyclic submodules.

Kept as a bare predicate (rather than going through `P168`, which is packaged as a
`SymmetricRingProperty` over a possibly-noncommutative `Ring`) so that it can be used directly
with `CommRing`/`IsLocalRing` instances. -/
def IsFGCRing (R : Type u) [CommRing R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M →
    ∃ (ι : Type u) (C : ι → Submodule R M),
      (letI := Classical.decEq ι; DirectSum.IsInternal C) ∧ ∀ i, (C i).IsPrincipal

section Prod

variable {R : Type u} [CommRing R]

/-- A pair with both coordinates in `I` lies in `I • ⊤` inside `R × R`. -/
theorem mk_mem_smul_top {I : Ideal R} {p q : R} (hp : p ∈ I) (hq : q ∈ I) :
    (p, q) ∈ I • (⊤ : Submodule R (R × R)) := by
  have h1 : (p, (0 : R)) ∈ I • (⊤ : Submodule R (R × R)) := by
    simpa using Submodule.smul_mem_smul hp (Submodule.mem_top (x := ((1 : R), (0 : R))))
  have h2 : ((0 : R), q) ∈ I • (⊤ : Submodule R (R × R)) := by
    simpa using Submodule.smul_mem_smul hq (Submodule.mem_top (x := ((0 : R), (1 : R))))
  simpa using Submodule.add_mem _ h1 h2

end Prod

section Decomp

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} {C : ι → Submodule R M}

/-- The complementary summand of `C j` in an internal direct sum. -/
private def compl (C : ι → Submodule R M) (j : ι) : Submodule R M := ⨆ i, ⨆ _ : i ≠ j, C i

omit [IsLocalRing R] in
private theorem disjoint_compl (hind : iSupIndep C) (j : ι) : Disjoint (C j) (compl C j) :=
  hind j

omit [IsLocalRing R] in
private theorem sup_compl (htop : ⨆ i, C i = ⊤) (j : ι) : C j ⊔ compl C j = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← htop]
  refine iSup_le fun i => ?_
  by_cases h : i = j
  · subst h; exact le_sup_left
  · exact le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le h le_rfl))

omit [IsLocalRing R] in
private theorem le_compl_of_ne {i j : ι} (h : i ≠ j) : C i ≤ compl C j := by
  refine le_iSup_of_le i ?_
  exact le_iSup (fun _ : i ≠ j => C i) h

omit [IsLocalRing R] in
/-- In an internal direct sum, if a finite sum of elements taken from distinct summands is zero
then every term is zero. -/
private theorem eq_zero_of_sum_eq_zero (hind : iSupIndep C) {s : Finset ι} {f : ι → M}
    (hf : ∀ i ∈ s, f i ∈ C i) (hsum : ∑ i ∈ s, f i = 0) {j : ι} (hj : j ∈ s) : f j = 0 := by
  classical
  have hrest : ∑ i ∈ s.erase j, f i ∈ compl C j :=
    Submodule.sum_mem _ fun i hi =>
      le_compl_of_ne (Finset.ne_of_mem_erase hi) (hf i (Finset.mem_of_mem_erase hi))
  have hfj : f j = -∑ i ∈ s.erase j, f i := by
    have h := Finset.add_sum_erase s f hj
    rw [hsum] at h
    exact eq_neg_of_add_eq_zero_left h
  refine Submodule.disjoint_def.mp (disjoint_compl hind j) _ (hf j hj) ?_
  rw [hfj]
  exact Submodule.neg_mem _ hrest

/-- An element of one summand of an internal direct sum which lies in `𝔪 • ⊤` already lies in
`𝔪 •` that summand. -/
private theorem mem_smul_self_of_mem_smul_top (hind : iSupIndep C) (htop : ⨆ i, C i = ⊤)
    {j : ι} {z : M} (hz : z ∈ C j) :
    z ∈ maximalIdeal R • (⊤ : Submodule R M) → z ∈ maximalIdeal R • C j := by
  intro hmem
  rw [← sup_compl htop j, Submodule.smul_sup, Submodule.mem_sup] at hmem
  obtain ⟨p, hp, q, hq, hpq⟩ := hmem
  have hle : ∀ (P : Submodule R M), maximalIdeal R • P ≤ P := fun P =>
    Submodule.smul_le.mpr fun _ _ _ h => Submodule.smul_mem _ _ h
  have hpC : p ∈ C j := hle _ hp
  have hqC : q ∈ compl C j := hle _ hq
  have hq0 : q = 0 := by
    refine Submodule.disjoint_def.mp (disjoint_compl hind j) _ ?_ hqC
    have hqz : q = z - p := by rw [← hpq]; abel
    rw [hqz]
    exact Submodule.sub_mem _ hz hpC
  rw [hq0, add_zero] at hpq
  rw [← hpq]
  exact hp

end Decomp

section Main

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- **Brandal, LNM 723, Proposition 4.3** (Gill 1971 / Lafon 1971): over a *local* FGC ring,
divisibility is total. -/
theorem dvd_total_of_isFGCRing (hR : IsFGCRing R) (x y : R) : x ∣ y ∨ y ∣ x := by
  classical
  by_cases hxu : IsUnit x
  · exact Or.inl hxu.dvd
  by_cases hyu : IsUnit y
  · exact Or.inr hyu.dvd
  have hxm : x ∈ maximalIdeal R := (mem_maximalIdeal x).mpr hxu
  have hym : y ∈ maximalIdeal R := (mem_maximalIdeal y).mpr hyu
  set w : R × R := (x, y) with hwdef
  set W : Submodule R (R × R) := Submodule.span R {w} with hWdef
  let π : (R × R) →ₗ[R] ((R × R) ⧸ W) := W.mkQ
  have hπsurj : Function.Surjective π := W.mkQ_surjective
  have hπw : π w = 0 := by
    simp [π, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hWdef]
  -- a unit scalar cannot annihilate `w` unless `w = 0`
  have hkey : ∀ r : R, IsUnit r → r • w = 0 → w = 0 := by
    intro r hr hrw
    obtain ⟨v, rfl⟩ := hr
    have := congrArg (fun z : R × R => ((↑v⁻¹ : R)) • z) hrw
    simpa [smul_smul] using this
  have hw0 : w = 0 → x ∣ y ∨ y ∣ x := by
    intro h
    have hx0 : x = 0 := congrArg Prod.fst h
    have hy0 : y = 0 := congrArg Prod.snd h
    exact Or.inl (by simp [hx0, hy0])
  have : Module.Finite R ((R × R) ⧸ W) :=
    Module.Finite.of_surjective W.mkQ W.mkQ_surjective
  obtain ⟨ι, C, hint, hprin⟩ := hR ((R × R) ⧸ W) inferInstance
  let _ := Classical.decEq ι
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint
  obtain ⟨hind, htop⟩ := hint
  choose a ha using fun i => (hprin i).principal
  have hlift : ∀ i, ∃ v : R × R, π v = a i ∧ (a i = 0 → v = 0) := by
    intro i
    by_cases h : a i = 0
    · exact ⟨0, by simp [h], fun _ => rfl⟩
    · obtain ⟨v, hv⟩ := hπsurj (a i)
      exact ⟨v, hv, fun h' => absurd h' h⟩
  choose u hu hu0 using hlift
  set U : Submodule R (R × R) := Submodule.span R (Set.range u) with hUdef
  -- the lifts generate `R²` modulo `W`
  have hmapU : Submodule.map π U = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← htop]
    refine iSup_le fun i => ?_
    rw [ha i, Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨u i, Submodule.subset_span (Set.mem_range_self i), hu i⟩
  have hUW : U ⊔ W = ⊤ := by
    have h := Submodule.comap_map_eq π (U ⊔ W)
    have h2 : Submodule.map π (U ⊔ W) = ⊤ :=
      le_antisymm le_top (by rw [← hmapU]; exact Submodule.map_mono le_sup_left)
    rw [h2, Submodule.comap_top, show LinearMap.ker π = W from Submodule.ker_mkQ W] at h
    simpa [sup_assoc] using h.symm
  -- ... and hence, by Nakayama, generate `R²` outright
  have hWsmul : W ≤ maximalIdeal R • (⊤ : Submodule R (R × R)) := by
    rw [hWdef, Submodule.span_le, Set.singleton_subset_iff]
    exact mk_mem_smul_top hxm hym
  have hUtop : U = ⊤ := by
    have hNN : (⊤ : Submodule R (R × R)) ≤ U ⊔ maximalIdeal R • (⊤ : Submodule R (R × R)) := by
      exact le_trans (le_of_eq hUW.symm) (sup_le_sup_left hWsmul U)
    have h := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson (N := U)
      (N' := (⊤ : Submodule R (R × R))) Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R)) hNN
    simpa using h.symm
  -- write `w` in terms of the lifts
  have hwU : w ∈ Submodule.span R (Set.range u) := by rw [← hUdef, hUtop]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hwU
  rw [Finsupp.sum] at hc
  have hzero : ∀ i ∈ c.support, c i • a i = 0 := by
    refine fun j hj => eq_zero_of_sum_eq_zero hind (f := fun i => c i • a i) ?_ ?_ hj
    · intro i _
      rw [ha i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · have hsum : ∑ i ∈ c.support, c i • a i = π w := by
        rw [← hc, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hu i]
      rw [hsum, hπw]
  have hd : ∀ i ∈ c.support, ∃ e : R, e • w = c i • u i := by
    intro i hi
    have h0 : π (c i • u i) = 0 := by rw [map_smul, hu i]; exact hzero i hi
    have hmem : c i • u i ∈ W := by
      have := (Submodule.ker_mkQ W) ▸ (LinearMap.mem_ker (f := π)).mpr h0
      exact this
    rwa [hWdef, Submodule.mem_span_singleton] at hmem
  choose! d hdd using hd
  have hsumd : (∑ i ∈ c.support, d i) • w = w := by
    rw [Finset.sum_smul, show (∑ i ∈ c.support, d i • w) = ∑ i ∈ c.support, c i • u i from
      Finset.sum_congr rfl fun i hi => hdd i hi]
    exact hc
  by_cases hs : (∑ i ∈ c.support, d i) ∈ maximalIdeal R
  · -- `1 - ∑ dᵢ` is a unit killing `w`
    refine hw0 (hkey (1 - ∑ i ∈ c.support, d i) ?_ ?_)
    · exact isUnit_one_sub_self_of_mem_nonunits _ hs
    · rw [sub_smul, one_smul, hsumd, sub_self]
  · -- some `d j` is a unit
    have hex : ∃ j ∈ c.support, d j ∉ maximalIdeal R := by
      by_contra hcon
      push Not at hcon
      exact hs (Submodule.sum_mem _ hcon)
    obtain ⟨j, hj, hdj⟩ := hex
    have hdju : IsUnit (d j) := by
      by_contra hcon
      exact hdj ((mem_maximalIdeal _).mpr hcon)
    by_cases haj : a j = 0
    · refine hw0 (hkey (d j) hdju ?_)
      rw [hdd j hj, hu0 j haj, smul_zero]
    -- `C j` is a nonzero summand, so its generator avoids `𝔪 N`, so `u j` avoids `𝔪 R²`
    have hCj : C j ≠ ⊥ := by
      intro hbot
      apply haj
      have : a j ∈ C j := by rw [ha j]; exact Submodule.subset_span rfl
      rw [hbot] at this
      simpa using this
    have hnotmem : u j ∉ maximalIdeal R • (⊤ : Submodule R (R × R)) := by
      intro hmem
      have h1 : a j ∈ maximalIdeal R • (⊤ : Submodule R ((R × R) ⧸ W)) := by
        rw [← hu j]
        have h2 : Submodule.map π (maximalIdeal R • (⊤ : Submodule R (R × R)))
            = maximalIdeal R • (⊤ : Submodule R ((R × R) ⧸ W)) := by
          rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hπsurj]
        rw [← h2]
        exact ⟨u j, hmem, rfl⟩
      have h3 : a j ∈ maximalIdeal R • C j :=
        mem_smul_self_of_mem_smul_top hind htop
          (by rw [ha j]; exact Submodule.subset_span rfl) h1
      have h4 : C j ≤ maximalIdeal R • C j := by
        conv_lhs => rw [ha j]
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact h3
      exact hCj (Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) (C j)
        (by rw [ha j]; exact Submodule.fg_span_singleton _) h4
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge)
    -- so one coordinate of `u j` is a unit
    obtain ⟨v, hv⟩ := hdju
    have hwe : ((↑v⁻¹ : R) * c j) • u j = w := by
      have hthis : (↑v : R) • w = c j • u j := by rw [hv]; exact hdd j hj
      rw [mul_smul, ← hthis, smul_smul]
      simp
    have hcoord : ¬ ((u j).1 ∈ maximalIdeal R ∧ (u j).2 ∈ maximalIdeal R) := by
      intro ⟨h1, h2⟩
      exact hnotmem (by simpa using mk_mem_smul_top h1 h2)
    set e : R := (↑v⁻¹ : R) * c j with hedef
    have hx : e * (u j).1 = x := congrArg Prod.fst hwe
    have hy : e * (u j).2 = y := congrArg Prod.snd hwe
    rcases not_and_or.mp hcoord with h | h
    · -- first coordinate is a unit: `x ∣ y`
      obtain ⟨p, hp⟩ : IsUnit (u j).1 := by
        by_contra hcon; exact h ((mem_maximalIdeal _).mpr hcon)
      refine Or.inl ⟨(↑p⁻¹ : R) * (u j).2, ?_⟩
      have h1 : x * ((↑p⁻¹ : R) * (u j).2) = e * ((↑p : R) * (↑p⁻¹ : R)) * (u j).2 := by
        rw [← hx, hp]; ring
      rw [h1, Units.mul_inv, mul_one, hy]
    · -- second coordinate is a unit: `y ∣ x`
      obtain ⟨q, hq⟩ : IsUnit (u j).2 := by
        by_contra hcon; exact h ((mem_maximalIdeal _).mpr hcon)
      refine Or.inr ⟨(↑q⁻¹ : R) * (u j).1, ?_⟩
      have h1 : y * ((↑q⁻¹ : R) * (u j).1) = e * ((↑q : R) * (↑q⁻¹ : R)) * (u j).1 := by
        rw [← hy, hq]; ring
      rw [h1, Units.mul_inv, mul_one, hx]

/-- **Brandal, LNM 723, Proposition 4.3**, in the form used downstream: a local FGC ring is a
(generalized) valuation ring — its ideals are totally ordered by inclusion, which is exactly the
predicate behind `P76`. -/
theorem ideal_total_of_isFGCRing (hR : IsFGCRing R) (I J : Ideal R) : I ≤ J ∨ J ≤ I := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hIJ, hJI⟩ := hcon
  obtain ⟨p, hpI, hpJ⟩ := IsConcreteLE.not_le_iff_exists.mp hIJ
  obtain ⟨q, hqJ, hqI⟩ := IsConcreteLE.not_le_iff_exists.mp hJI
  rcases dvd_total_of_isFGCRing hR p q with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact hqI (hk ▸ I.mul_mem_right k hpI)
  · exact hpJ (hk ▸ J.mul_mem_right k hqJ)

end Main



section Transfer

variable {R : Type u} [CommRing R] {N : Type u} [AddCommGroup N] [Module R N]

/-- FGC applied to a finitely generated *submodule* `M` of an ambient module `N`: the cyclic
summands may be taken to be cyclic submodules of `N` itself. -/
theorem IsFGCRing.exists_span_decomposition (hR : IsFGCRing R) (M : Submodule R N) (hM : M.FG) :
    ∃ (ι : Type u) (a : ι → N),
      iSupIndep (fun i => Submodule.span R {a i}) ∧ ⨆ i, Submodule.span R {a i} = M := by
  classical
  have : Module.Finite R M := ⟨(Submodule.fg_top M).mpr hM⟩
  obtain ⟨ι, C, hint, hprin⟩ := hR M inferInstance
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint
  obtain ⟨hind, htop⟩ := hint
  choose b hb using fun i => (hprin i).principal
  have hmap : ∀ i, Submodule.span R {((b i : M) : N)} = (C i).map M.subtype := by
    intro i
    rw [hb i, Submodule.map_span, Set.image_singleton]
    rfl
  refine ⟨ι, fun i => ((b i : M) : N), ?_, ?_⟩
  · simp only [hmap]
    exact LinearMap.iSupIndep_map M.subtype Subtype.val_injective hind
  · simp only [hmap, ← Submodule.map_iSup, htop, Submodule.map_top, Submodule.range_subtype]

end Transfer

section Localization

variable {R : Type u} [CommRing R] (S : Submonoid R) (R' : Type u) [CommRing R'] [Algebra R R']
  [IsLocalization S R']

section Module

variable {N : Type u} [AddCommGroup N] [Module R N] [Module R' N] [IsScalarTower R R' N]

/-- The `R'`-submodule of `N` cut out by "some denominator clears me into `P`", for `P` an
`R`-submodule.  It is exactly the `R'`-span of `P` (`localSpan_eq_span`). -/
private def localSpan (P : Submodule R N) : Submodule R' N where
  carrier := {z | ∃ s : S, ((s : R)) • z ∈ P}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro z w ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    have hz : ((s * t : S) : R) • (z + w) = (t : R) • ((s : R) • z) + (s : R) • ((t : R) • w) := by
      simp only [Submonoid.coe_mul, smul_add, smul_smul]
      rw [mul_comm ((t : R)) ((s : R))]
    rw [hz]
    exact P.add_mem (P.smul_mem _ hs) (P.smul_mem _ ht)
  smul_mem' := by
    rintro c z ⟨s, hs⟩
    obtain ⟨⟨r, u⟩, hru⟩ := IsLocalization.mk'_surjective S c
    refine ⟨s * u, ?_⟩
    have hz : ((s * u : S) : R) • (c • z) = r • ((s : R) • z) := by
      rw [← hru, ← algebraMap_smul R' (((s * u : S) : R)) (IsLocalization.mk' R' r u • z),
        ← algebraMap_smul R' (r : R) ((s : R) • z),
        ← algebraMap_smul R' ((s : R)) z, smul_smul, smul_smul]
      congr 1
      rw [Submonoid.coe_mul, map_mul, mul_assoc, IsLocalization.mk'_spec' R' r u]
      rw [mul_comm]
    rw [hz]
    exact P.smul_mem _ hs

private theorem mem_localSpan {P : Submodule R N} {z : N} :
    z ∈ localSpan S R' P ↔ ∃ s : S, ((s : R)) • z ∈ P := Iff.rfl

/-- Elementwise description of the `R'`-span of an `R`-submodule of `N`. -/
theorem mem_span_localization (P : Submodule R N) (z : N) :
    z ∈ Submodule.span R' (P : Set N) ↔ ∃ s : S, ((s : R)) • z ∈ P := by
  constructor
  · intro hz
    have hle : Submodule.span R' (P : Set N) ≤ localSpan S R' P :=
      Submodule.span_le.mpr fun p hp => ⟨1, by simpa using hp⟩
    exact hle hz
  · rintro ⟨s, hs⟩
    have hu : (IsLocalization.mk' R' (1 : R) s) • (((s : R)) • z) = z := by
      rw [← algebraMap_smul R' ((s : R)) z, smul_smul, IsLocalization.mk'_spec R' 1 s,
        map_one, one_smul]
    rw [← hu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hs)

/-- The `R'`-span of a supremum of `R`-submodules is the supremum of the `R'`-spans. -/
theorem span_iSup_localization {ι : Sort*} (P : ι → Submodule R N) :
    Submodule.span R' ((⨆ i, P i : Submodule R N) : Set N)
      = ⨆ i, Submodule.span R' ((P i : Submodule R N) : Set N) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun i => Submodule.span_mono ?_)
  · intro z hz
    have : (⨆ i, P i) ≤ (⨆ i, Submodule.span R' ((P i : Submodule R N) : Set N)).restrictScalars R
      :=
      iSup_le fun i => by
        intro w hw
        exact le_iSup (fun i => Submodule.span R' ((P i : Submodule R N) : Set N)) i
          (Submodule.subset_span hw)
    exact this hz
  · exact fun w hw => le_iSup P i hw

end Module

end Localization

/-- **Brandal, LNM 723, Lemma 4.1(3)**: a localization of an FGC ring is an FGC ring. -/
theorem isFGCRing_of_isLocalization {R : Type u} [CommRing R] (hR : IsFGCRing R)
    (S : Submonoid R) (R' : Type u) [CommRing R'] [Algebra R R'] [IsLocalization S R'] :
    IsFGCRing R' := by
  classical
  intro N _ _ hfin
  let : Module R N := Module.compHom N (algebraMap R R')
  have : IsScalarTower R R' N := ⟨fun x y z => by
    rw [Algebra.smul_def]
    change (algebraMap R R' x * y) • z = algebraMap R R' x • (y • z)
    rw [mul_smul]⟩
  obtain ⟨G, hG⟩ := hfin.fg_top
  set M : Submodule R N := Submodule.span R (G : Set N) with hMdef
  obtain ⟨ι, a, hind, hsup⟩ := hR.exists_span_decomposition M ⟨G, rfl⟩
  refine ⟨ι, fun i => Submodule.span R' {a i}, ?_, fun i => ⟨a i, rfl⟩⟩
  have hspan : ∀ i, Submodule.span R' ((Submodule.span R {a i} : Submodule R N) : Set N)
      = Submodule.span R' {a i} := fun i => Submodule.span_span_of_tower R R' _
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · -- independence, via the elementwise description of the `R'`-span
    intro i
    rw [Submodule.disjoint_def]
    intro z hz hz'
    have hz0 : z ∈ Submodule.span R' ((Submodule.span R {a i} : Submodule R N) : Set N) := by
      rw [hspan i]; exact hz
    rw [mem_span_localization S] at hz0
    replace hz := hz0
    have hz2 : z ∈ Submodule.span R'
        ((⨆ (j) (_ : j ≠ i), Submodule.span R {a j} : Submodule R N) : Set N) := by
      have heq : Submodule.span R'
          ((⨆ (j) (_ : j ≠ i), Submodule.span R {a j} : Submodule R N) : Set N)
          = ⨆ (j) (_ : j ≠ i), Submodule.span R' ({a j} : Set N) := by
        rw [span_iSup_localization]
        exact iSup_congr fun j => by
          rw [span_iSup_localization]; exact iSup_congr fun _ => hspan j
      rw [heq]
      exact hz'
    rw [mem_span_localization S] at hz2
    obtain ⟨s, hs⟩ := hz
    obtain ⟨t, ht⟩ := hz2
    have hzero : ((t : R) * (s : R)) • z = 0 := by
      refine Submodule.disjoint_def.mp (hind i) _ ?_ ?_
      · rw [mul_smul]; exact Submodule.smul_mem _ _ hs
      · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ ht
    have hu : IsUnit (algebraMap R R' ((t : R) * (s : R))) := by
      rw [map_mul]
      exact (IsLocalization.map_units R' t).mul (IsLocalization.map_units R' s)
    obtain ⟨v, hv⟩ := hu
    have : (algebraMap R R' ((t : R) * (s : R))) • z = 0 := by
      rw [algebraMap_smul]; exact hzero
    calc z = ((v⁻¹ : R'ˣ) : R') • ((v : R') • z) := by rw [smul_smul]; simp
    _ = 0 := by rw [hv, this, smul_zero]
  · -- the cyclic pieces span
    refine le_antisymm le_top ?_
    rw [← hG, Submodule.span_le]
    intro g hg
    have hgM : g ∈ M := Submodule.subset_span hg
    rw [← hsup] at hgM
    have : (⨆ i, Submodule.span R {a i})
        ≤ (⨆ i, Submodule.span R' ({a i} : Set N)).restrictScalars R :=
      iSup_le fun i => Submodule.span_le.mpr fun w hw =>
        le_iSup (fun i => Submodule.span R' ({a i} : Set N)) i (Submodule.subset_span hw)
    exact this hgM

section Bezout

/-- Disjointness of two principal ideals survives localization. -/
theorem disjoint_span_singleton_localization {R : Type u} [CommRing R] (S : Submonoid R)
    (R' : Type u) [CommRing R'] [Algebra R R'] [IsLocalization S R'] {x y : R}
    (h : Disjoint (Ideal.span {x} : Ideal R) (Ideal.span {y})) :
    Disjoint (Ideal.span {algebraMap R R' x} : Ideal R') (Ideal.span {algebraMap R R' y}) := by
  rw [Submodule.disjoint_def] at h ⊢
  intro z hz hz'
  rw [Ideal.mem_span_singleton'] at hz hz'
  obtain ⟨c, hc⟩ := hz
  obtain ⟨d, hd⟩ := hz'
  obtain ⟨⟨r, u⟩, hru⟩ := IsLocalization.mk'_surjective S c
  obtain ⟨⟨t, v⟩, htv⟩ := IsLocalization.mk'_surjective S d
  have hru' : algebraMap R R' (u : R) * c = algebraMap R R' r := by
    rw [← hru]; exact IsLocalization.mk'_spec' R' r u
  have htv' : algebraMap R R' (v : R) * d = algebraMap R R' t := by
    rw [← htv]; exact IsLocalization.mk'_spec' R' t v
  have e1 : algebraMap R R' ((v : R) * r * x)
      = algebraMap R R' (u : R) * algebraMap R R' (v : R) * z := by
    rw [← hc, map_mul, map_mul, ← hru']; ring
  have e2 : algebraMap R R' ((u : R) * t * y)
      = algebraMap R R' (u : R) * algebraMap R R' (v : R) * z := by
    rw [← hd, map_mul, map_mul, ← htv']; ring
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists S R').mp (e1.trans e2.symm)
  have hmem : (w : R) * ((v : R) * r * x) = 0 := by
    refine h _ ?_ ?_
    · exact Ideal.mem_span_singleton'.mpr ⟨(w : R) * ((v : R) * r), by ring⟩
    · rw [hw]; exact Ideal.mem_span_singleton'.mpr ⟨(w : R) * ((u : R) * t), by ring⟩
  have hz0 : algebraMap R R' ((w : R) * ((v : R) * r * x)) = 0 := by rw [hmem, map_zero]
  rw [map_mul, e1] at hz0
  have hunit : IsUnit (algebraMap R R' (w : R) * (algebraMap R R' (u : R)
      * algebraMap R R' (v : R))) :=
    (IsLocalization.map_units R' w).mul
      ((IsLocalization.map_units R' u).mul (IsLocalization.map_units R' v))
  refine hunit.mul_right_eq_zero.mp ?_
  rw [← hz0]; ring

/-- **Brandal, LNM 723, Lemma 4.6** (first half; Gill 1971 / Lafon 1971 via `Prop. 4.3`):
an FGC ring is a Bézout ring. -/
theorem isBezout_of_isFGCRing {R : Type u} [CommRing R] (hR : IsFGCRing R) : IsBezout R := by
  classical
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  have hIfg : (Ideal.span {x, y} : Ideal R).FG := ⟨{x, y}, by simp⟩
  obtain ⟨ι, a, hind, hsup⟩ :=
    hR.exists_span_decomposition (Ideal.span {x, y} : Submodule R R) hIfg
  -- a finite subfamily of the cyclic summands already spans the ideal
  have hmem : ∀ z ∈ ({x, y} : Set R), z ∈ ⨆ i, Submodule.span R {a i} := by
    intro z hz; rw [hsup]; exact Ideal.subset_span hz
  obtain ⟨s₁, hs₁⟩ := Submodule.mem_iSup_iff_exists_finset.mp (hmem x (by simp))
  obtain ⟨s₂, hs₂⟩ := Submodule.mem_iSup_iff_exists_finset.mp (hmem y (by simp))
  set s : Finset ι := s₁ ∪ s₂ with hsdef
  have hsub : ∀ t : Finset ι, t ⊆ s →
      (⨆ i ∈ t, Submodule.span R {a i}) ≤ ⨆ i ∈ s, Submodule.span R {a i} := fun t ht =>
    iSup₂_le fun i hi =>
      le_iSup₂ (f := fun i (_ : i ∈ s) => Submodule.span R {a i}) i (ht hi)
  have hIs : (Ideal.span {x, y} : Ideal R) = ⨆ i ∈ s, Submodule.span R {a i} := by
    refine le_antisymm ?_ (iSup₂_le fun i _ => hsup ▸ le_iSup (fun i => Submodule.span R {a i}) i)
    rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact hsub s₁ Finset.subset_union_left hs₁
    · exact hsub s₂ Finset.subset_union_right hs₂
  set g : R := ∑ i ∈ s, a i with hgdef
  have hgI : g ∈ (Ideal.span {x, y} : Ideal R) := by
    rw [hIs, hgdef]
    refine Submodule.sum_mem _ fun i hi => ?_
    exact le_iSup₂ (f := fun i (_ : i ∈ s) => Submodule.span R {a i}) i hi
      (Submodule.mem_span_singleton_self _)
  refine ⟨⟨g, ?_⟩⟩
  change (Ideal.span {x, y} : Ideal R) = Ideal.span {g}
  refine Ideal.eq_of_localization_maximal fun P hP => ?_
  have : P.IsPrime := hP.isPrime
  set R' := Localization.AtPrime P with hR'def
  set φ := algebraMap R R' with hφdef
  have hFGC : IsFGCRing R' := isFGCRing_of_isLocalization hR P.primeCompl R'
  have htot := ideal_total_of_isFGCRing hFGC
  -- at most one of the `φ (a i)`, `i ∈ s`, is nonzero
  have hpair : ∀ i, ∀ j, i ≠ j → φ (a i) = 0 ∨ φ (a j) = 0 := by
    intro i j hij
    have hdisj : Disjoint (Ideal.span {a i} : Ideal R) (Ideal.span {a j}) :=
      (hind i).mono_right
        (le_iSup₂ (f := fun j (_ : j ≠ i) => Submodule.span R {a j}) j (Ne.symm hij))
    have hd := disjoint_span_singleton_localization P.primeCompl R' hdisj
    rcases htot (Ideal.span {φ (a i)}) (Ideal.span {φ (a j)}) with hle | hle
    · exact Or.inl (Submodule.disjoint_def.mp hd _
        (Ideal.subset_span (Set.mem_singleton _)) (hle (Ideal.subset_span (Set.mem_singleton _))))
    · exact Or.inr (Submodule.disjoint_def.mp hd _
        (hle (Ideal.subset_span (Set.mem_singleton _))) (Ideal.subset_span (Set.mem_singleton _)))
  have hkey : ∀ i ∈ s, φ (a i) ∈ (Ideal.span {φ g} : Ideal R') := by
    intro i hi
    by_cases h0 : φ (a i) = 0
    · rw [h0]; exact Submodule.zero_mem _
    · have hgi : φ g = φ (a i) := by
        rw [hgdef, map_sum]
        refine Finset.sum_eq_single_of_mem i hi fun j _ hji => ?_
        rcases hpair i j (Ne.symm hji) with h | h
        · exact absurd h h0
        · exact h
      rw [hgi]
      exact Ideal.subset_span (Set.mem_singleton _)
  have hmapg : Ideal.map φ (Ideal.span {g} : Ideal R) = Ideal.span {φ g} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hmapg]
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, hIs]
    refine iSup₂_le fun i hi => ?_
    rw [Submodule.span_le]
    simp only [Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    exact hkey i hi
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hgI

end Bezout

section FPF

/-! # Towards `T517` (Faith, *Rings and things*, Remark (2) on p. 111): FGC ⟹ FPF

Faith's remark reads, verbatim (OCR of p. 111, immediately after Theorem 5.15A):

> (2) It is easy to see that any FGC ring is FPF: if `M` is finitely generated, then
> `M = R/I₁ ⊕ ⋯ ⊕ R/Iₙ` for ideals `I₁ ⊆ I₂ ⊆ ⋯ ⊆ Iₙ` (i.e. `R` is an elementary divisor ring
> (see sup 6.3)) in accordance with the structure theory of FGC rings (see e.g. Brandal [79] or
> Vamos [77]), so `M` is faithful only if `I₁ = 0`, so `M ≅ R ⊕ X` in mod-`R` as required. Thus,
> any FGC ring is CFPF.

The **chain** `I₁ ⊆ ⋯ ⊆ Iₙ` is the whole content: without it, "`⋂ Iᵢ = 0`" does not imply
"some `Iᵢ = 0`" (take `R = k[x,y]/(xy)`, `I₁ = (x)`, `I₂ = (y)`), and the chain is exactly the
FGC structure theory (elementary divisor rings; Vámos 1977 + R. Wiegand).

This section isolates the parts that do *not* need the structure theorem:

* `exists_dual_eq_one_of_ann_eq_bot` — the "so `M ≅ R ⊕ X`" step, in general.
* `IsFGCRing.exists_fintype_span_decomposition` — FGC gives a **finite** independent family of
  cyclic generators (Faith's `n`).
* `exists_min_of_total`, `exists_eq_bot_of_iInf_eq_bot_of_isDomain` — the two situations in which
  the chain is free: a *local* FGC ring (ideals totally ordered, `ideal_total_of_isFGCRing`) and a
  *domain* (finitely many nonzero ideals have nonzero intersection).
* `IsFGCRing.isFPF_of_isLocalRing`, `IsFGCRing.isFPF_of_isDomain` — the resulting two cases of
  `T517`.
-/

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- If `M` is the independent supremum of cyclic submodules `R ∙ a i` and one generator `a i₀` has
zero annihilator, then `R ∙ a i₀ ≅ R` is a direct summand: there is `φ : M →ₗ[R] R` with
`φ (a i₀) = 1`.  This is Faith's "`M` is faithful only if `I₁ = 0`, so `M ≅ R ⊕ X`" step. -/
theorem exists_dual_eq_one_of_ann_eq_bot {ι : Type*} (a : ι → M)
    (hind : iSupIndep fun i => Submodule.span R {a i})
    (htop : ⨆ i, Submodule.span R {a i} = ⊤)
    {i₀ : ι} (h0 : ∀ r : R, r • a i₀ = 0 → r = 0) :
    ∃ φ : M →ₗ[R] R, φ (a i₀) = 1 := by
  set t : R →ₗ[R] M := LinearMap.toSpanSingleton R M (a i₀) with ht
  have htone : t 1 = a i₀ := one_smul R (a i₀)
  have hinj : Function.Injective t := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    exact h0 r hr
  have hrange : LinearMap.range t = Submodule.span R {a i₀} :=
    (LinearMap.span_singleton_eq_range R M (a i₀)).symm
  set K : Submodule R M := ⨆ (j) (_ : j ≠ i₀), Submodule.span R {a j} with hK
  have hdisj : Disjoint (LinearMap.range t) K := by
    rw [hrange]; exact hind i₀
  have hcodisj : Codisjoint (LinearMap.range t) K := by
    rw [codisjoint_iff, hrange, ← iSup_split_single (fun i => Submodule.span R {a i}) i₀]
    exact htop
  refine ⟨LinearMap.linearProjOfIsCompl K t hinj ⟨hdisj, hcodisj⟩, ?_⟩
  rw [← htone, LinearMap.linearProjOfIsCompl_apply_left]

/-- A finitely generated module over an FGC ring is the independent supremum of a **finite**
family of cyclic submodules.  `IsFGCRing.exists_span_decomposition` gives an arbitrary index type;
compactness of `⊤` cuts it down to a finite one (all other generators are forced to be `0`). -/
theorem IsFGCRing.exists_fintype_span_decomposition (hR : IsFGCRing R) (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (ι : Type u) (_ : Fintype ι) (a : ι → M),
      (iSupIndep fun i => Submodule.span R {a i}) ∧ ⨆ i, Submodule.span R {a i} = ⊤ := by
  classical
  obtain ⟨ι, a, hind, hsup⟩ :=
    hR.exists_span_decomposition (N := M) ⊤ Module.Finite.fg_top
  have hcompact : IsCompactElement (⊤ : Submodule R M) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  obtain ⟨s, hs⟩ :=
    IsCompactElement.exists_finset_of_le_iSup (hk := hcompact)
      (f := fun i => Submodule.span R {a i}) (h := le_of_eq hsup.symm)
  refine ⟨{i // i ∈ s}, FinsetCoe.fintype s, fun i => a i, hind.comp Subtype.val_injective, ?_⟩
  refine le_antisymm le_top (hs.trans ?_)
  exact iSup₂_le fun i hi => le_iSup (fun j : {i // i ∈ s} => Submodule.span R {a (j : ι)}) ⟨i, hi⟩

/-- A nonempty finite family in a partial order that is **totally** ordered has a least member. -/
theorem exists_min_of_total {α : Type*} [PartialOrder α] (htot : ∀ x y : α, x ≤ y ∨ y ≤ x)
    {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → α) : ∃ i₀, ∀ j, f i₀ ≤ f j := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ (s : Finset ι), s.Nonempty → ∃ i₀ ∈ s, ∀ j ∈ s, f i₀ ≤ f j := by
    intro s
    induction s using Finset.induction with
    | empty => intro h; simp at h
    | insert x s hx ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨x, by simp, by simp⟩
      · obtain ⟨i₀, hi₀, hmin⟩ := ih hs
        rcases htot (f x) (f i₀) with h | h
        · refine ⟨x, Finset.mem_insert_self _ _, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact le_rfl
          · exact h.trans (hmin j hj)
        · refine ⟨i₀, Finset.mem_insert_of_mem hi₀, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact h
          · exact hmin j hj
  obtain ⟨i₀, _, hmin⟩ := key Finset.univ ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
  exact ⟨i₀, fun j => hmin j (Finset.mem_univ _)⟩

/-- If the `R ∙ a i` sum to `⊤`, an element killing every `a i` kills `M`. -/
theorem iInf_torsionOf_le_annihilator {ι : Type*} (a : ι → M)
    (htop : ⨆ i, Submodule.span R {a i} = ⊤) :
    (⨅ i, Ideal.torsionOf R _ (a i)) ≤ Module.annihilator R M := by
  intro r hr
  rw [Module.mem_annihilator]
  intro m
  have hm : m ∈ (⊤ : Submodule R M) := trivial
  rw [← htop] at hm
  induction hm using Submodule.iSup_induction' with
  | mem i x hx =>
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have : r • a i = 0 := (Ideal.mem_torsionOf_iff _ _).mp (Submodule.mem_iInf _ |>.mp hr i)
    rw [smul_comm, this, smul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]

/-- If `M` is faithful over a nontrivial ring and is spanned by the `a i`, the index type is
nonempty (otherwise `M = 0`, which no nontrivial ring acts faithfully on). -/
theorem nonempty_of_faithful {ι : Type*} (a : ι → M) [Nontrivial R] [FaithfulSMul R M]
    (htop : ⨆ i, Submodule.span R {a i} = ⊤) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hbot : (⊤ : Submodule R M) = ⊥ := by rw [← htop]; simp
  have hann : (1 : R) ∈ Module.annihilator R M := by
    rw [Module.mem_annihilator]
    intro m
    have hm : m ∈ (⊥ : Submodule R M) := hbot ▸ (Submodule.mem_top : m ∈ (⊤ : Submodule R M))
    rw [Submodule.mem_bot] at hm
    rw [hm, smul_zero]
  rw [Module.annihilator_eq_bot.mpr ‹FaithfulSMul R M›, Ideal.mem_bot] at hann
  exact one_ne_zero hann

/-- **Faith's argument (Rings and Things, p. 111, Remark (2)) with the chain as an explicit
hypothesis.**  If a finitely generated faithful module `M` admits *some* decomposition into
cyclics `M = ⨁ R ∙ a i` whose annihilators are **totally ordered** — Faith's `I₁ ⊆ ⋯ ⊆ Iₙ`, i.e.
the elementary-divisor form of the decomposition — then the least annihilator is `0` by
faithfulness, and that summand is a free direct summand: `∃ φ : M →ₗ[R] R, φ (a i₀) = 1`.

This isolates exactly what `T517` (FGC ⟹ FPF) needs from the FGC structure theory: not the
classification, only the *chain*.  The local and domain cases below produce the chain for free. -/
theorem exists_dual_eq_one_of_total_decomposition [Nontrivial R] [FaithfulSMul R M]
    {ι : Type*} [Finite ι] (a : ι → M)
    (hind : iSupIndep fun i => Submodule.span R {a i})
    (htop : ⨆ i, Submodule.span R {a i} = ⊤)
    (htot : ∀ i j, Ideal.torsionOf R _ (a i) ≤ Ideal.torsionOf R _ (a j) ∨
      Ideal.torsionOf R _ (a j) ≤ Ideal.torsionOf R _ (a i)) :
    ∃ (m : M) (φ : M →ₗ[R] R), φ m = 1 := by
  classical
  have hne : Nonempty ι := nonempty_of_faithful (R := R) a htop
  obtain ⟨i₀, hmin⟩ : ∃ i₀, ∀ j, Ideal.torsionOf R _ (a i₀) ≤ Ideal.torsionOf R _ (a j) := by
    obtain ⟨i₀, hmin⟩ := exists_min_of_total (α := {I : Ideal R // ∃ i, I = Ideal.torsionOf R _ (a
      i)})
      (fun x y => by
        obtain ⟨I, i, rfl⟩ := x
        obtain ⟨J, j, rfl⟩ := y
        rcases htot i j with h | h
        · exact Or.inl h
        · exact Or.inr h)
      (fun i => (⟨Ideal.torsionOf R _ (a i), i, rfl⟩ :
        {I : Ideal R // ∃ i, I = Ideal.torsionOf R _ (a i)}))
    exact ⟨i₀, fun j => hmin j⟩
  have hbot : Ideal.torsionOf R _ (a i₀) = ⊥ := by
    refine le_bot_iff.mp ?_
    rw [← Module.annihilator_eq_bot.mpr ‹FaithfulSMul R M›]
    refine le_trans ?_ (iInf_torsionOf_le_annihilator a htop)
    exact le_iInf hmin
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one_of_ann_eq_bot a hind htop (i₀ := i₀) fun r hr => by
    have : r ∈ Ideal.torsionOf R _ (a i₀) := hr
    rwa [hbot, Ideal.mem_bot] at this
  exact ⟨a i₀, φ, hφ⟩

/-- **FGC + local ⟹ FPF.**  Over a *local* FGC ring the ideals are totally ordered
(`ideal_total_of_isFGCRing`, i.e. Gill–Lafon), so Faith's chain `I₁ ⊆ ⋯ ⊆ Iₙ` is automatic and
his argument goes through verbatim. -/
theorem IsFGCRing.exists_dual_eq_one_of_isLocalRing [IsLocalRing R] (hR : IsFGCRing R)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [FaithfulSMul R M] :
    ∃ (m : M) (φ : M →ₗ[R] R), φ m = 1 := by
  classical
  obtain ⟨ι, hfin, a, hind, htop⟩ := hR.exists_fintype_span_decomposition M
  have hne : Nonempty ι := nonempty_of_faithful (R := R) a htop
  obtain ⟨i₀, hmin⟩ := exists_min_of_total (ideal_total_of_isFGCRing hR) fun i => Ideal.torsionOf
    R _ (a i)
  have hbot : Ideal.torsionOf R _ (a i₀) = ⊥ := by
    refine le_bot_iff.mp ?_
    rw [← Module.annihilator_eq_bot.mpr ‹FaithfulSMul R M›]
    refine le_trans ?_ (iInf_torsionOf_le_annihilator a htop)
    exact le_iInf hmin
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one_of_ann_eq_bot a hind htop (i₀ := i₀) fun r hr => by
    have : r ∈ Ideal.torsionOf R _ (a i₀) := hr
    rwa [hbot, Ideal.mem_bot] at this
  exact ⟨a i₀, φ, hφ⟩

/-- In a domain, a nonempty finite family of ideals with zero intersection contains `⊥`. -/
theorem exists_eq_bot_of_iInf_eq_bot_of_isDomain [IsDomain R] {ι : Type*} [Finite ι] (I : ι →
    Ideal R)
    (h : (⨅ i, I i) = ⊥) (_hne : Nonempty ι) : ∃ i, I i = ⊥ := by
  classical
  have := Fintype.ofFinite ι
  by_contra hcon
  push Not at hcon
  choose x hx hx0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hcon i)
  set p : R := ∏ i, x i with hp
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hx0 i
  have hpmem : p ∈ ⨅ i, I i := by
    refine Submodule.mem_iInf _ |>.mpr fun i => ?_
    rw [hp, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact Ideal.mul_mem_left _ _ (hx i)
  rw [h, Ideal.mem_bot] at hpmem
  exact hp0 hpmem

/-- **FGC + domain ⟹ FPF.**  Over a domain Faith's chain is not needed at all: finitely many
*nonzero* ideals of a domain have nonzero intersection, so `⋂ Iᵢ = 0` already forces some
`Iᵢ = 0`. -/
theorem IsFGCRing.exists_dual_eq_one_of_isDomain [IsDomain R] (hR : IsFGCRing R)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [FaithfulSMul R M] :
    ∃ (m : M) (φ : M →ₗ[R] R), φ m = 1 := by
  classical
  obtain ⟨ι, hfin, a, hind, htop⟩ := hR.exists_fintype_span_decomposition M
  have hne : Nonempty ι := nonempty_of_faithful (R := R) a htop
  have hiInf : (⨅ i, Ideal.torsionOf R _ (a i)) = ⊥ := by
    refine le_bot_iff.mp ?_
    rw [← Module.annihilator_eq_bot.mpr ‹FaithfulSMul R M›]
    exact iInf_torsionOf_le_annihilator a htop
  obtain ⟨i₀, hbot⟩ := exists_eq_bot_of_iInf_eq_bot_of_isDomain _ hiInf hne
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one_of_ann_eq_bot a hind htop (i₀ := i₀) fun r hr => by
    have : r ∈ Ideal.torsionOf R _ (a i₀) := hr
    rwa [hbot, Ideal.mem_bot] at this
  exact ⟨a i₀, φ, hφ⟩

end FPF

end DartLean
