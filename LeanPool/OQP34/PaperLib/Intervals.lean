/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

/-
Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  PaperLib/ModelTheory/Geometric/OMinimal/IntervalAlgebra.lean
  PaperLib/ModelTheory/OMinimality/Basic.lean
  PaperLib/ModelTheory/OMinimality/RealClosedField.lean
Only the declarations used here are kept, with their proofs and docstrings unchanged.
Imports, section headers and this note are new.
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Algebra.Polynomial.RealClosed.Sign

/-!
# One-variable semialgebraic sets

A semialgebraic subset of the line is a finite union of points and open intervals, and in a
densely ordered line such a union is infinite only if it contains an interval.
-/

@[expose] public section

namespace Set

section IntervalAlgebra

variable {M N : Type*} [LinearOrder M] [LinearOrder N]

/-- A subset $I \subseteq M$ of a linearly ordered type is an open interval or ray if
$I = \emptyset$, $I = M$, $I = (-\infty, b)$, $I = (a, +\infty)$, or $I = (a, b)$ for some
$a, b \in M$. -/
def IsOpenIntervalOrRay (I : Set M) : Prop :=
  I = ∅ ∨ I = Set.univ ∨ (∃ b : M, I = Set.Iio b) ∨ (∃ a : M, I = Set.Ioi a) ∨
    ∃ a b : M, I = Set.Ioo a b

/-- The whole carrier `Set.univ` is an open interval or ray. -/
theorem IsOpenIntervalOrRay.univ : (Set.univ : Set M).IsOpenIntervalOrRay := Or.inr (Or.inl rfl)

/-- Every lower open ray `Set.Iio b` is an open interval or ray. -/
theorem IsOpenIntervalOrRay.Iio (b : M) : (Set.Iio b).IsOpenIntervalOrRay :=
  Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))

/-- Every upper open ray `Set.Ioi a` is an open interval or ray. -/
theorem IsOpenIntervalOrRay.Ioi (a : M) : (Set.Ioi a).IsOpenIntervalOrRay :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))

/-- Every open interval `Set.Ioo a b` is an open interval or ray. -/
theorem IsOpenIntervalOrRay.Ioo (a b : M) : (Set.Ioo a b).IsOpenIntervalOrRay :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))

/-- A subset $S \subseteq M$ of a linearly ordered type is a finite union of points and open
intervals if there exist a finite subset $P \subseteq M$ and a finite collection
$\mathcal{I} \subseteq \mathcal{P}(M)$ of open intervals or rays such that
$S = P \cup \bigcup_{I \in \mathcal{I}} I$. -/
def IsFiniteUnionOfPointsAndIntervals (S : Set M) : Prop :=
  ∃ (P : Set M) (ℐ : Set (Set M)),
    P.Finite ∧ ℐ.Finite ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ

/-- Unfolding characterization of `Set.IsFiniteUnionOfPointsAndIntervals`. -/
@[simp, grind =]
lemma isFiniteUnionOfPointsAndIntervals_iff {S : Set M} :
    S.IsFiniteUnionOfPointsAndIntervals ↔
      ∃ (P : Set M) (ℐ : Set (Set M)),
        P.Finite ∧ ℐ.Finite ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ := Iff.rfl

end IntervalAlgebra

section DenselyOrdered

variable {M : Type*} [LinearOrder M] [DenselyOrdered M]

/-- On a densely ordered linear order, a finite union of points and open intervals is infinite if
and only if it contains a nonempty open interval `Set.Ioo a b` with `a < b`. -/
theorem IsFiniteUnionOfPointsAndIntervals.infinite_iff_exists_Ioo_subset {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    S.Infinite ↔ ∃ a b : M, a < b ∧ Set.Ioo a b ⊆ S := by
  refine ⟨fun hinf ↦ ?_, fun ⟨a, b, hab, hsub⟩ ↦ (Set.Ioo_infinite hab).mono hsub⟩
  rcases hS with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  have hinf_union : (⋃₀ ℐ).Infinite := fun hfin ↦ hinf (hP.union hfin)
  have ⟨I, hImem, hIinf⟩ : ∃ I ∈ ℐ, I.Infinite := by
    by_contra! h_all_fin
    exact hinf_union (hℐ.sUnion h_all_fin)
  have hsubI : I ⊆ P ∪ ⋃₀ ℐ := (subset_sUnion_of_mem hImem).trans subset_union_right
  rcases hI I hImem with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact False.elim (hIinf finite_empty)
  · have : Infinite M := infinite_univ_iff.mp hIinf
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, (subset_univ _).trans hsubI⟩
    · exact ⟨y, x, hgt, (subset_univ _).trans hsubI⟩
  · obtain ⟨a, ha⟩ := hIinf.nonempty
    exact ⟨a, b, ha, Ioo_subset_Iio_self.trans hsubI⟩
  · obtain ⟨b, hb⟩ := hIinf.nonempty
    exact ⟨a, b, hb, Ioo_subset_Ioi_self.trans hsubI⟩
  · obtain ⟨u, hu⟩ := hIinf.nonempty
    exact ⟨a, b, hu.1.trans hu.2, hsubI⟩

end DenselyOrdered

section IntervalComplexity
variable {M N : Type*} [LinearOrder M] [LinearOrder N]
/-- `S ⊆ M` has *interval complexity at most `k`* if `S = P ∪ ⋃₀ ℐ` with `P.encard ≤ k` and at
most `k` open intervals or rays `ℐ`. -/
def HasIntervalComplexityLe (S : Set M) (k : ℕ) : Prop :=
  ∃ (P : Set M) (ℐ : Set (Set M)),
    P.encard ≤ k ∧ ℐ.encard ≤ k ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ
/-- Every set of bounded interval complexity is a finite union of points and open intervals. -/
theorem HasIntervalComplexityLe.isFiniteUnionOfPointsAndIntervals {S : Set M} {k : ℕ}
    (h : S.HasIntervalComplexityLe k) : S.IsFiniteUnionOfPointsAndIntervals :=
  let ⟨P, ℐ, hP, hℐ, hI, hS⟩ := h
  isFiniteUnionOfPointsAndIntervals_iff.mpr
    ⟨P, ℐ, finite_of_encard_le_coe hP, finite_of_encard_le_coe hℐ, hI, hS⟩
end IntervalComplexity

end Set

section RealClosedFields
open FirstOrder FirstOrder.Language Polynomial MvPolynomial Set TauCeti

section PointSectors
variable {M : Type*} [LinearOrder M]

private def pointSector {k : ℕ} (θ : Fin k → M) (j : Fin (k + 1)) : Set M :=
  Prod.mk () ⁻¹' sectorSet (fun i (_ : Unit) ↦ θ i) j

private lemma isOpenIntervalOrRay_pointSector {k : ℕ} {θ : Fin k → M} (hθ : Monotone θ)
    (j : Fin (k + 1)) : (pointSector θ j).IsOpenIntervalOrRay := by
  cases k with
  | zero =>
    rw [pointSector, sectorSet_fin_zero, preimage_univ]
    exact .univ
  | succ k =>
    cases j using Fin.cases with
    | zero =>
      rw [pointSector, sectorSet_zero fun _ ↦ hθ]
      exact .Iio (θ 0)
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        rw [pointSector, Fin.succ_last, sectorSet_last fun _ ↦ hθ]
        exact .Ioi (θ (Fin.last k))
      | cast i =>
        rw [pointSector, sectorSet_castSucc_succ fun _ ↦ hθ]
        exact .Ioo (θ i.castSucc) (θ i.succ)

private lemma ordConnected_pointSector {k : ℕ} (θ : Fin k → M) (j : Fin (k + 1)) :
    (pointSector θ j).OrdConnected :=
  ordConnected_preimage_mk_sectorSet (fun i (_ : Unit) ↦ θ i) j ()

private lemma pointSector_ne_point {k : ℕ} (θ : Fin k → M) (j : Fin (k + 1)) {x : M}
    (hx : x ∈ pointSector θ j) (i : Fin k) : x ≠ θ i := fun h ↦
  disjoint_left.mp (disjoint_sectionSet_sectorSet (fun i (_ : Unit) ↦ θ i) i j)
    (mem_sectionSet.mpr h.symm) hx

private lemma mem_range_or_exists_pointSector {k : ℕ} {θ : Fin k → M} (hθ : Monotone θ) (x : M) :
    (∃ i : Fin k, x = θ i) ∨ ∃ j : Fin (k + 1), x ∈ pointSector θ j := by
  have hx : ((), x) ∈ (⋃ i, sectionSet (fun i (_ : Unit) ↦ θ i) i) ∪
      ⋃ j, sectorSet (fun i (_ : Unit) ↦ θ i) j := by
    rw [iUnion_sectionSet_union_iUnion_sectorSet fun _ ↦ hθ]
    exact mem_univ _
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Or.inl ⟨i, (mem_sectionSet.mp hi).symm⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact Or.inr ⟨j, hj⟩
end PointSectors

section FinOnePoly
private noncomputable def finOneToPoly {R : Type*} [CommRing R] (p : MvPolynomial (Fin 1) R) :
    R[X] := MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) p
private lemma eval_finOneToPoly {R : Type*} [CommRing R] (p : MvPolynomial (Fin 1) R) (x : R) :
    (finOneToPoly p).eval x = MvPolynomial.eval ![x] p := by
  have hhom : (Polynomial.evalRingHom x).comp
      (MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 ↦ (Polynomial.X : R[X]))) =
      MvPolynomial.eval ![x] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; rw [Subsingleton.elim i 0]; simp
  exact RingHom.congr_fun hhom p
end FinOnePoly

section UnivariatePolynomialSigns
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
private lemma sign_eval_const_on_ordConnected (p : R[X]) {I : Set R} (hI : I.OrdConnected)
    (hzero : ∀ x ∈ I, p.eval x ≠ 0) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    SignType.sign (p.eval x) = SignType.sign (p.eval y) :=
  (le_total x y).elim (fun hxy ↦ p.sign_eval_const hxy fun z hz ↦ hzero z (hI.out hx hy hz))
    fun hyx ↦ (p.sign_eval_const hyx fun z hz ↦ hzero z (hI.out hy hx hz)).symm
private lemma hasIntervalComplexityLe_sign_family {m : ℕ} (q : Fin m → R[X])
    (Φ : (Fin m → SignType) → Prop) {D : ℕ} (hdeg : ∀ i : Fin m, (q i).natDegree ≤ D) :
    {y : R | Φ fun i ↦ SignType.sign ((q i).eval y)}.HasIntervalComplexityLe (m * D + 1) := by
  classical
  let F : Finset R := Finset.univ.biUnion fun i : Fin m ↦ (q i).roots.toFinset
  have hFcard : F.card ≤ m * D := Finset.card_biUnion_le.trans <| by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (q i)).trans (hdeg i))
  let θ : Fin F.card → R := fun r ↦ (F.orderEmbOfFin rfl) r
  have hθ : Monotone θ := (F.orderEmbOfFin rfl).strictMono.monotone
  have hθ_range : range θ = (F : Set R) := Finset.range_orderEmbOfFin F rfl
  let S : Set R := {y : R | Φ fun i ↦ SignType.sign ((q i).eval y)}
  refine ⟨(F : Set R) ∩ S, (fun j : Fin (F.card + 1) ↦ pointSector θ j) ''
    {j : Fin (F.card + 1) | (pointSector θ j ∩ S).Nonempty}, ?_, ?_,
    fun _ ⟨j, _, hJ⟩ ↦ hJ ▸ isOpenIntervalOrRay_pointSector hθ j, Subset.antisymm ?_ ?_⟩
  · exact (encard_le_encard inter_subset_left).trans
      (by rw [encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr (hFcard.trans (Nat.le_succ _)))
  · refine (encard_image_le _ _).trans ((encard_le_encard (subset_univ _)).trans ?_)
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact Nat.cast_le.mpr (Nat.succ_le_succ hFcard)
  · intro y hyS
    rcases mem_range_or_exists_pointSector hθ y with ⟨r, rfl⟩ | ⟨j, hyj⟩
    · exact Or.inl ⟨hθ_range ▸ mem_range_self r, hyS⟩
    · exact Or.inr ⟨pointSector θ j, ⟨j, ⟨y, hyj, hyS⟩, rfl⟩, hyj⟩
  · refine union_subset inter_subset_right ?_
    rintro y ⟨_, ⟨j, ⟨y₀, hy₀j, hy₀S⟩, rfl⟩, hyj⟩
    change Φ _
    suffices h_eq : (fun i : Fin m ↦ SignType.sign ((q i).eval y)) =
        fun i : Fin m ↦ SignType.sign ((q i).eval y₀) by rw [h_eq]; exact hy₀S
    ext i
    by_cases hqi : q i = 0
    · simp [hqi]
    · refine sign_eval_const_on_ordConnected (q i) (ordConnected_pointSector θ j)
        (fun z hz heval ↦ ?_) hyj hy₀j
      have hzF : z ∈ range θ := hθ_range.symm ▸ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqi).mpr heval)⟩)
      rcases hzF with ⟨r, rfl⟩
      exact pointSector_ne_point θ j hz r rfl

/-- Every unary semialgebraic set over an ordered real closed field is a finite union of points and
open intervals. -/
theorem TauCeti.IsSemialgebraic.isFiniteUnionOfPointsAndIntervals_fin_one
    {s : Set (Fin 1 → R)} (hs : TauCeti.IsSemialgebraic s) :
    {x : R | ![x] ∈ s}.IsFiniteUnionOfPointsAndIntervals := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  let q : Fin m → R[X] := fun i ↦ finOneToPoly (p i)
  let D : ℕ := Finset.univ.sup fun i : Fin m ↦ (q i).natDegree
  have hdeg : ∀ i : Fin m, (q i).natDegree ≤ D := fun i ↦
    Finset.le_sup (f := fun j : Fin m ↦ (q j).natDegree) (Finset.mem_univ i)
  have h_eq :
      {x : R | ![x] ∈ {v : Fin 1 → R | Φ fun i ↦ SignType.sign (MvPolynomial.eval v (p i))}} =
        {x : R | Φ fun i ↦ SignType.sign ((q i).eval x)} := by
    ext x
    have hev : ∀ i : Fin m, MvPolynomial.eval ![x] (p i) = (q i).eval x :=
      fun i ↦ (eval_finOneToPoly (p i) x).symm
    simp only [mem_ofPred_eq, hev]
  rw [h_eq]
  exact (hasIntervalComplexityLe_sign_family q Φ hdeg).isFiniteUnionOfPointsAndIntervals
end UnivariatePolynomialSigns

end RealClosedFields
