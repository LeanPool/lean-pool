/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Framework.UltrafilterCardinality
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# A Boolean algebra of central idempotents forces many simple modules

Osofsky's counting argument (Osofsky, *A generalization of quasi-Frobenius rings*, J. Algebra
**4** (1966) 373–387, proof of Theorem 1; Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003,
Lemma 7.26, due to Gómez Pardo–Guil Asensio), stated abstractly and with **Tarski's
almost-disjoint family lemma removed**.

The input (`IsBooleanCentralIdempotents`) is a copy of the Boolean algebra `𝒫 ι` inside the
central idempotents of a ring `Q`: a map `e : Set ι → Q` landing in central idempotents, with
`e (X ∩ Y) = e X * e Y`, `e (X ⊔ Y) = e X + e Y` for disjoint `X`, `Y`, and `e Z ≠ 0` for `Z`
nonempty.  `e Set.univ` is deliberately **not** required to be `1`: everything happens inside the
corner `e Set.univ * Q`, and `1 - e Set.univ` is thrown into every ideal built below (this is
what `boolIdem` does).

In the ring-theoretic application `Q = R ⧸ J(R)` for a left self-injective, left Kasch ring `R`,
`ι` indexes the isomorphism classes of minimal left ideals of `Q`, and `e Z` is the central cover
of the sum of the homogeneous components of `soc Q` belonging to `Z`
(`DartLean/Slop/Socle/HomogeneousCentralCover.lean`).

The output (`exists_maximal_of_ultrafilter`) is a family of maximal left ideals of `Q` indexed by
the **ultrafilters** on `ι`, with pairwise non-isomorphic simple quotients: the maximal left
ideal attached to `U` contains `e Z` exactly for `Z ∉ U`, and `e Z` is central, so it acts as `0`
on one simple quotient and as the identity on the other.

Classically one instead enlarges each member of a Tarski almost-disjoint family `𝔛` on `ι` to a
maximal ideal, obtaining `|𝔛| > |ι|` simple modules.  The point of Tarski's lemma there is only
to produce more than `|ι|` maximal ideals of `𝒫 ι`; the ultrafilters *are* those maximal ideals,
and there are `2 ^ 2 ^ #ι` of them (`DartLean/Slop/Framework/UltrafilterCardinality.lean`), so no
almost-disjointness is needed.  `false_of_isBooleanCentralIdempotents` packages the resulting
contradiction.
-/

@[expose] public section



universe u v

namespace DartLean

variable {ι : Type u} {Q : Type v} [Ring Q]

/-- The hypotheses of Osofsky's counting argument: a copy of the Boolean algebra `𝒫 ι` inside the
central idempotents of `Q`, with no nonempty set collapsing to `0`.  Note that `e Set.univ` need
not be `1`. -/
structure IsBooleanCentralIdempotents (e : Set ι → Q) : Prop where
  /-- Each `e Z` is idempotent. -/
  idem : ∀ Z, IsIdempotentElem (e Z)
  /-- Each `e Z` is central. -/
  central : ∀ Z x, e Z * x = x * e Z
  /-- Intersections go to products. -/
  inter : ∀ X Y, e (X ∩ Y) = e X * e Y
  /-- Disjoint unions go to sums. -/
  union : ∀ X Y, Disjoint X Y → e (X ∪ Y) = e X + e Y
  /-- No nonempty set is annihilated. -/
  ne_zero : ∀ Z : Set ι, Z.Nonempty → e Z ≠ 0

namespace IsBooleanCentralIdempotents

variable {e : Set ι → Q} (he : IsBooleanCentralIdempotents e)
include he

theorem empty : e ∅ = 0 := by
  have h := he.union ∅ ∅ (by simp)
  simp only [Set.union_self] at h
  have h2 : e ∅ + e ∅ = e ∅ + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem mul_univ (Z : Set ι) : e Z * e Set.univ = e Z := by
  rw [← he.inter, Set.inter_univ]

theorem add_compl (Z : Set ι) : e Z + e Zᶜ = e Set.univ := by
  have h := he.union Z Zᶜ disjoint_compl_right
  rw [Set.union_compl_self] at h
  exact h.symm

theorem mul_compl (Z : Set ι) : e Z * e Zᶜ = 0 := by
  rw [← he.inter, Set.inter_compl_self, he.empty]

theorem compl_mul (Z : Set ι) : e Zᶜ * e Z = 0 := by
  rw [← he.inter, Set.compl_inter_self, he.empty]

theorem mul_one_sub_univ (Z : Set ι) : e Z * (1 - e Set.univ) = 0 := by
  rw [mul_sub, mul_one, he.mul_univ, sub_self]

theorem one_sub_univ_mul (Z : Set ι) : (1 - e Set.univ) * e Z = 0 := by
  rw [← he.central, he.mul_one_sub_univ]

/-! ### The relativised family

`e Set.univ` is only an idempotent, so we work with `boolIdem he Z = e Z + (1 - e Set.univ)`,
which is a central idempotent with `boolIdem he Set.univ = 1`, still multiplicative on
intersections, and still nonzero on nonempty sets. -/

/-- `e Z` together with the complement of the top idempotent `e Set.univ`. -/
noncomputable def boolIdem (_he : IsBooleanCentralIdempotents e) (Z : Set ι) : Q :=
  e Z + (1 - e Set.univ)

theorem one_sub_univ_sq : (1 - e Set.univ) * (1 - e Set.univ) = 1 - e Set.univ := by
  have hu : e Set.univ * e Set.univ = e Set.univ := (he.idem Set.univ).eq
  calc (1 - e Set.univ) * (1 - e Set.univ)
      = 1 - e Set.univ - e Set.univ + e Set.univ * e Set.univ := by noncomm_ring
    _ = 1 - e Set.univ := by rw [hu]; abel

theorem central_boolIdem (Z : Set ι) (x : Q) : he.boolIdem Z * x = x * he.boolIdem Z := by
  simp only [boolIdem, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, he.central]

theorem boolIdem_mul (X Y : Set ι) : he.boolIdem X * he.boolIdem Y = he.boolIdem (X ∩ Y) := by
  simp only [boolIdem, add_mul, mul_add, he.mul_one_sub_univ, he.one_sub_univ_mul,
    he.one_sub_univ_sq, ← he.inter]
  abel

theorem boolIdem_univ : he.boolIdem Set.univ = 1 := by
  simp [boolIdem]

theorem boolIdem_mul_univ (Z : Set ι) : he.boolIdem Z * e Set.univ = e Z := by
  simp only [boolIdem, add_mul, sub_mul, one_mul, (he.idem Set.univ).eq, sub_self, add_zero,
    he.mul_univ]

theorem boolIdem_ne_zero {Z : Set ι} (hZ : Z.Nonempty) : he.boolIdem Z ≠ 0 := by
  intro h
  refine he.ne_zero Z hZ ?_
  rw [← he.boolIdem_mul_univ Z, h, zero_mul]

theorem one_sub_boolIdem (Z : Set ι) : 1 - he.boolIdem Z = e Zᶜ := by
  have h := he.add_compl Z
  calc 1 - he.boolIdem Z = e Set.univ - e Z := by simp only [boolIdem]; abel
    _ = e Zᶜ := by rw [← h]; abel

theorem compl_mul_boolIdem (Z : Set ι) : e Zᶜ * he.boolIdem Z = 0 := by
  simp only [boolIdem, mul_add, he.compl_mul, he.mul_one_sub_univ, add_zero]

theorem compl_mul_boolIdem_compl (Z : Set ι) : e Zᶜ * he.boolIdem Zᶜ = e Zᶜ := by
  simp only [boolIdem, mul_add, (he.idem Zᶜ).eq, he.mul_one_sub_univ, add_zero]

/-! ### The maximal left ideals attached to ultrafilters -/

/-- The left ideal generated by all `boolIdem he Z` with `Z ∉ U`. -/
noncomputable def idealOfUltrafilter (U : Ultrafilter ι) : Ideal Q :=
  ⨆ Z : {Z : Set ι // Z ∉ U}, (Ideal.span {he.boolIdem Z.val} : Ideal Q)

theorem span_boolIdem_le {X Y : Set ι} (h : X ⊆ Y) :
    (Ideal.span {he.boolIdem X} : Ideal Q) ≤ Ideal.span {he.boolIdem Y} := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  refine Submodule.mem_span_singleton.mpr ⟨he.boolIdem X, ?_⟩
  rw [smul_eq_mul, he.boolIdem_mul, Set.inter_eq_self_of_subset_left h]

theorem mem_idealOfUltrafilter (U : Ultrafilter ι) {x : Q} :
    x ∈ he.idealOfUltrafilter U ↔
      ∃ Z : Set ι, Z ∉ U ∧ x ∈ (Ideal.span {he.boolIdem Z} : Ideal Q) := by
  have hne : Nonempty {Z : Set ι // Z ∉ U} := ⟨⟨∅, U.empty_notMem⟩⟩
  have hdir : Directed (· ≤ ·)
      (fun Z : {Z : Set ι // Z ∉ U} => (Ideal.span {he.boolIdem Z.val} : Ideal Q)) := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩
    have hXY : X ∪ Y ∉ U := by
      intro hmem
      rcases U.union_mem_iff.mp hmem with h | h
      · exact hX h
      · exact hY h
    exact ⟨⟨X ∪ Y, hXY⟩, he.span_boolIdem_le Set.subset_union_left,
      he.span_boolIdem_le Set.subset_union_right⟩
  rw [idealOfUltrafilter, Submodule.mem_iSup_of_directed _ hdir]
  exact ⟨fun ⟨Z, hZ⟩ => ⟨Z.val, Z.property, hZ⟩, fun ⟨Z, hZ, hx⟩ => ⟨⟨Z, hZ⟩, hx⟩⟩

theorem idealOfUltrafilter_ne_top (U : Ultrafilter ι) : he.idealOfUltrafilter U ≠ ⊤ := by
  intro htop
  obtain ⟨Z, hZ, hmem⟩ := (he.mem_idealOfUltrafilter U).mp (htop ▸ Submodule.mem_top : (1 : Q) ∈ _)
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
  have hZuniv : Z ≠ Set.univ := by
    rintro rfl
    exact hZ U.univ_mem
  obtain ⟨a, ha⟩ : (Zᶜ : Set ι).Nonempty := by
    rw [Set.nonempty_compl]; exact hZuniv
  refine he.ne_zero _ ⟨a, ha⟩ ?_
  calc e Zᶜ = (1 : Q) * e Zᶜ := (one_mul _).symm
    _ = q * he.boolIdem Z * e Zᶜ := by rw [← hq, smul_eq_mul]
    _ = q * (e Zᶜ * he.boolIdem Z) := by rw [mul_assoc, he.central_boolIdem]
    _ = 0 := by rw [he.compl_mul_boolIdem, mul_zero]

/-- A maximal left ideal of `Q` attached to an ultrafilter on `ι`. -/
noncomputable def maximalOfUltrafilter (U : Ultrafilter ι) : Ideal Q :=
  (Ideal.exists_le_maximal _ (he.idealOfUltrafilter_ne_top U)).choose

theorem maximalOfUltrafilter_isMaximal (U : Ultrafilter ι) :
    (he.maximalOfUltrafilter U).IsMaximal :=
  (Ideal.exists_le_maximal _ (he.idealOfUltrafilter_ne_top U)).choose_spec.1

theorem le_maximalOfUltrafilter (U : Ultrafilter ι) :
    he.idealOfUltrafilter U ≤ he.maximalOfUltrafilter U :=
  (Ideal.exists_le_maximal _ (he.idealOfUltrafilter_ne_top U)).choose_spec.2

theorem mem_maximalOfUltrafilter {U : Ultrafilter ι} {Z : Set ι} (hZ : Z ∉ U) :
    he.boolIdem Z ∈ he.maximalOfUltrafilter U :=
  he.le_maximalOfUltrafilter U
    ((he.mem_idealOfUltrafilter U).mpr ⟨Z, hZ, Submodule.mem_span_singleton_self _⟩)

theorem notMem_maximalOfUltrafilter {U : Ultrafilter ι} {Z : Set ι} (hZ : Z ∈ U) :
    he.boolIdem Z ∉ he.maximalOfUltrafilter U := by
  intro hmem
  have hcompl : he.boolIdem Zᶜ ∈ he.maximalOfUltrafilter U :=
    he.mem_maximalOfUltrafilter (Ultrafilter.compl_notMem_iff.mpr hZ)
  have hsub : e Zᶜ ∈ he.maximalOfUltrafilter U := by
    have hx : e Zᶜ * he.boolIdem Zᶜ ∈ he.maximalOfUltrafilter U :=
      Ideal.mul_mem_left _ _ hcompl
    rwa [he.compl_mul_boolIdem_compl] at hx
  have hone : (1 : Q) ∈ he.maximalOfUltrafilter U := by
    have h1 : (1 : Q) = he.boolIdem Z + e Zᶜ := by
      rw [← he.one_sub_boolIdem Z]; abel
    rw [h1]
    exact Submodule.add_mem _ hmem hsub
  exact (he.maximalOfUltrafilter_isMaximal U).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

omit he in
/-- A central element lying in a left ideal `M` acts as zero on `Q ⧸ M`. -/
theorem smul_quotient_eq_zero {M : Ideal Q} {a : Q} (hcen : ∀ x, a * x = x * a) (ha : a ∈ M)
    (y : Q ⧸ M) : a • y = 0 := by
  induction y using Submodule.Quotient.induction_on with
  | H q =>
    have : a * q ∈ M := by rw [hcen q]; exact M.mul_mem_left q ha
    exact (Submodule.Quotient.mk_eq_zero M).mpr this

theorem isEmpty_linearEquiv_of_mem_notMem {U V : Ultrafilter ι} {Z : Set ι}
    (hU : Z ∈ U) (hV : Z ∉ V) :
    IsEmpty ((Q ⧸ he.maximalOfUltrafilter U) ≃ₗ[Q] (Q ⧸ he.maximalOfUltrafilter V)) := by
  refine ⟨fun φ => ?_⟩
  set x : Q ⧸ he.maximalOfUltrafilter U := Submodule.Quotient.mk 1 with hx
  have hne : he.boolIdem Z • x ≠ 0 := by
    rw [hx, ← Submodule.Quotient.mk_smul]
    simp only [smul_eq_mul, mul_one]
    exact fun h => he.notMem_maximalOfUltrafilter hU ((Submodule.Quotient.mk_eq_zero _).mp h)
  have hzero : he.boolIdem Z • φ x = 0 :=
    smul_quotient_eq_zero (he.central_boolIdem Z) (he.mem_maximalOfUltrafilter hV) _
  rw [← map_smul] at hzero
  exact hne (by simpa using φ.injective (hzero.trans (map_zero φ).symm))

/-- **The counting step of Osofsky's theorem.**  A copy of `𝒫 ι` inside the central idempotents
of `Q` produces an `Ultrafilter ι`-indexed family of maximal left ideals with pairwise
non-isomorphic simple quotients. -/
theorem exists_maximal_of_ultrafilter :
    ∃ M : Ultrafilter ι → Ideal Q, (∀ U, (M U).IsMaximal) ∧
      ∀ U V, U ≠ V → IsEmpty ((Q ⧸ M U) ≃ₗ[Q] (Q ⧸ M V)) := by
  refine ⟨he.maximalOfUltrafilter, he.maximalOfUltrafilter_isMaximal, fun U V hUV => ?_⟩
  have hex : ∃ Z : Set ι, ¬ (Z ∈ U ↔ Z ∈ V) := by
    by_contra hcon
    push Not at hcon
    exact hUV (Ultrafilter.ext hcon)
  obtain ⟨Z, hZ⟩ := hex
  by_cases hU : Z ∈ U
  · exact he.isEmpty_linearEquiv_of_mem_notMem hU (fun hV => hZ ⟨fun _ => hV, fun _ => hU⟩)
  · have hV : Z ∈ V := by
      by_contra hV
      exact hZ ⟨fun h => absurd h hU, fun h => absurd h hV⟩
    exact ⟨fun φ => (he.isEmpty_linearEquiv_of_mem_notMem hV hU).elim' φ.symm⟩

/-- **The counting step, in a transfer-friendly form.**  Same as
`exists_maximal_of_ultrafilter`, but the separation of two ultrafilters is witnessed by a
*central element of `Q`* rather than by the non-isomorphism of the quotients.

This is the form the ring-theoretic application wants: the maximal left ideals `M U` of
`Q = R ⧸ J(R)` are pulled back to maximal left ideals `m U` of `R`, and a central `a ∈ Q` with
`a ∉ M U`, `a ∈ M V` lifts to `ã ∈ R` with `ã ∉ m U` and `ã * R ⊆ m V`, which already forbids an
`R`-linear isomorphism `R ⧸ m U ≃ₗ R ⧸ m V`.  No `Q`-module theory is needed downstream. -/
theorem exists_maximal_separating :
    ∃ M : Ultrafilter ι → Ideal Q, (∀ U, (M U).IsMaximal) ∧
      ∀ U V, U ≠ V → ∃ a : Q, (∀ x, a * x = x * a) ∧ a ∉ M U ∧ a ∈ M V := by
  refine ⟨he.maximalOfUltrafilter, he.maximalOfUltrafilter_isMaximal, fun U V hUV => ?_⟩
  have hex : ∃ Z : Set ι, ¬ (Z ∈ U ↔ Z ∈ V) := by
    by_contra hcon
    push Not at hcon
    exact hUV (Ultrafilter.ext hcon)
  obtain ⟨Z, hZ⟩ := hex
  by_cases hU : Z ∈ U
  · exact ⟨he.boolIdem Z, he.central_boolIdem Z, he.notMem_maximalOfUltrafilter hU,
      he.mem_maximalOfUltrafilter (fun hV => hZ ⟨fun _ => hV, fun _ => hU⟩)⟩
  · have hV : Z ∈ V := by
      by_contra hV
      exact hZ ⟨fun h => absurd h hU, fun h => absurd h hV⟩
    exact ⟨he.boolIdem Zᶜ, he.central_boolIdem Zᶜ,
      he.notMem_maximalOfUltrafilter (U.compl_mem_iff_notMem.mpr hU),
      he.mem_maximalOfUltrafilter (Ultrafilter.compl_notMem_iff.mpr hV)⟩

/-- **Osofsky's finiteness argument.**  If moreover `ι` is infinite and the simple quotients of
maximal left ideals of `Q` are classified by a type `κ` no bigger than `ι` (`f` assigns to each
maximal left ideal an index, and equal indices force isomorphic quotients), the Boolean algebra
cannot exist.

In the application `ι` is the set of isomorphism classes of minimal left ideals of `Q = R ⧸ J(R)`
and `κ` the set of isomorphism classes of simple left `R`-modules; `#κ ≤ #ι` is the injection
`U ↦ E(U)/J E(U)` supplied by the left Kasch condition. -/
theorem false_of_isBooleanCentralIdempotents [Infinite ι] {κ : Type u}
    (hκ : Cardinal.mk κ ≤ Cardinal.mk ι)
    (f : ∀ M : Ideal Q, M.IsMaximal → κ)
    (hf : ∀ (M : Ideal Q) (hM : M.IsMaximal) (M' : Ideal Q) (hM' : M'.IsMaximal),
      f M hM = f M' hM' → Nonempty ((Q ⧸ M) ≃ₗ[Q] (Q ⧸ M'))) : False := by
  obtain ⟨M, hMmax, hMiso⟩ := he.exists_maximal_of_ultrafilter
  have hinj : Function.Injective (fun U : Ultrafilter ι => f (M U) (hMmax U)) := by
    intro U V huv
    by_contra hne
    obtain ⟨φ⟩ := hf _ (hMmax U) _ (hMmax V) huv
    exact (hMiso U V hne).elim' φ
  have hle : Cardinal.mk (Ultrafilter ι) ≤ Cardinal.mk ι :=
    (Cardinal.mk_le_of_injective hinj).trans hκ
  exact absurd hle (not_le_of_gt (Cardinal.mk_lt_mk_ultrafilter ι))

end IsBooleanCentralIdempotents

end DartLean
