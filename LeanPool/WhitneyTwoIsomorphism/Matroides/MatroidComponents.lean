/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.MatroidTransport
public import Mathlib.Combinatorics.Matroid.Sum

/-! # Matroid components and connected restrictions -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Matroides

open scoped Matroid

section MatroidConnectivity

variable {α : Type*}

/-- Two ground elements are related if equal or contained in a common circuit. -/
def SameMatroidComponent (M : Matroid α) (e f : M.E) : Prop :=
  e = f ∨ ∃ C : Set α, M.IsCircuit C ∧ e.val ∈ C ∧ f.val ∈ C

theorem sameMatroidComponent_refl (M : Matroid α) :
    ∀ e : M.E, SameMatroidComponent M e e := by
  intro e
  exact Or.inl rfl

theorem sameMatroidComponent_symm (M : Matroid α) :
    ∀ ⦃e f : M.E⦄, SameMatroidComponent M e f → SameMatroidComponent M f e := by
  intro e f h
  rcases h with h | ⟨C, hC, he, hf⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨C, hC, hf, he⟩

theorem circuit_elimination_intermediate {M : Matroid α}
    {C D : Set α} {x y : α}
    (hC : M.IsCircuit C) (hD : M.IsCircuit D)
    (hxC : x ∈ C) (hxD : x ∉ D)
    (hyC : y ∈ C) (hyD : y ∈ D) :
    ∃ K : Set α, M.IsCircuit K ∧ x ∈ K ∧
      K ⊆ (C ∪ D) \ {y} ∧ (K ∩ D).Nonempty := by
  obtain ⟨K, hKs, hK, hxK⟩ := hC.strong_elimination hD hyC hyD hxC hxD
  refine ⟨K, hK, hxK, hKs, ?_⟩
  by_contra hn
  have hKC : K ⊆ C := by
    intro z hz
    rcases (hKs hz).1 with hzC | hzD
    · exact hzC
    · exact False.elim (hn ⟨z, hz, hzD⟩)
  have heq := hK.eq_of_subset_isCircuit hC hKC
  have hyK : y ∈ K := heq.symm ▸ hyC
  exact (hKs hyK).2 (Set.mem_singleton y)

theorem common_circuit_iff_base_exchange {M : Matroid α} {e f : α}
    (he : e ∈ M.E) (hef : e ≠ f) :
    (∃ C : Set α, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C) ↔
      ∃ B : Set α, M.IsBase B ∧ e ∉ B ∧ f ∈ B ∧
        M.IsBase (insert e B \ {f}) := by
  classical
  constructor
  · rintro ⟨C, hC, heC, hfC⟩
    obtain ⟨B, hB, hCB⟩ := (hC.sdiff_singleton_indep heC).exists_isBase_superset
    have heB : e ∉ B := by
      intro h
      apply hC.not_indep
      apply hB.indep.subset
      intro x hx
      by_cases hxe : x = e
      · exact hxe.symm ▸ h
      · exact hCB ⟨hx, by simpa using hxe⟩
    have hfB : f ∈ B := hCB ⟨hfC, by simpa using hef.symm⟩
    have hCs : C ⊆ insert e B := by
      intro x hx
      by_cases hxe : x = e
      · exact Or.inl hxe
      · exact Or.inr (hCB ⟨hx, by simpa using hxe⟩)
    have hfc := hC.eq_fundCircuit_of_subset hB.indep hCs
    have hecl : e ∈ M.closure B := by rwa [hB.closure_eq]
    have hi := (hB.indep.mem_fundCircuit_iff hecl heB).mp (hfc ▸ hfC)
    exact ⟨B, hB, heB, hfB, hB.exchange_isBase_of_indep' hfB heB hi⟩
  · rintro ⟨B, hB, heB, hfB, hswap⟩
    have hecl : e ∈ M.closure B := by rwa [hB.closure_eq]
    exact ⟨M.fundCircuit e B, hB.fundCircuit_isCircuit he heB,
      M.mem_fundCircuit e B, (hB.indep.mem_fundCircuit_iff hecl heB).mpr hswap.indep⟩

theorem common_circuit_imp_common_cocircuit {M : Matroid α} {e f : α}
    (hef : e ≠ f)
    (h : ∃ C : Set α, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C) :
    ∃ K : Set α, M.IsCocircuit K ∧ e ∈ K ∧ f ∈ K := by
  obtain ⟨C, hC, heC, hfC⟩ := h
  obtain ⟨B, hB, heB, hfB, hswap⟩ :=
    (common_circuit_iff_base_exchange (hC.subset_ground heC) hef).mp ⟨C, hC, heC, hfC⟩
  have hecl : e ∈ M.closure B := by rw [hB.closure_eq]; exact hC.subset_ground heC
  have hfF := (hB.indep.mem_fundCircuit_iff hecl heB).mpr hswap.indep
  exact ⟨M.fundCocircuit f B, Matroid.fundCocircuit_isCocircuit hfB hB,
    hB.mem_fundCocircuit_iff_mem_fundCircuit.mpr hfF, M.mem_fundCocircuit f B⟩

theorem common_circuit_iff_common_cocircuit {M : Matroid α} {e f : α}
    (hef : e ≠ f) :
    (∃ C : Set α, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C) ↔
      ∃ K : Set α, M.IsCocircuit K ∧ e ∈ K ∧ f ∈ K := by
  constructor
  · exact common_circuit_imp_common_cocircuit hef
  · intro h
    simpa only [Matroid.IsCocircuit, Matroid.dual_dual] using
      (common_circuit_imp_common_cocircuit (M := M✶) hef h)

theorem common_circuit_iff_closure_exchange {M : Matroid α} {e f : α}
    (hef : e ≠ f) :
    (∃ C : Set α, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C) ↔
      ∃ X : Set α, e ∉ X ∧ f ∉ X ∧
        e ∈ M.closure (insert f X) ∧ e ∉ M.closure X := by
  classical
  constructor
  · rintro ⟨C, hC, heC, hfC⟩
    let X := C \ ({e, f} : Set α)
    have heX : e ∉ X := by simp [X]
    have hfX : f ∉ X := by simp [X]
    refine ⟨X, heX, hfX, ?_, ?_⟩
    · apply M.closure_subset_closure _ (hC.mem_closure_sdiff_singleton_of_mem heC)
      intro x hx
      by_cases hxf : x = f
      · exact Or.inl hxf
      · exact Or.inr ⟨hx.1, by simpa using And.intro hx.2 hxf⟩
    · intro hecl
      obtain ⟨D, hDs, hD, heD⟩ := Matroid.exists_isCircuit_of_mem_closure hecl heX
      have hDC : D ⊆ C := by
        intro x hx
        rcases hDs hx with h | h
        · exact h.symm ▸ heC
        · exact h.1
      have heq := hD.eq_of_subset_isCircuit hC hDC
      have hfD : f ∈ D := heq.symm ▸ hfC
      rcases hDs hfD with h | h
      · exact hef h.symm
      · exact hfX h
  · rintro ⟨X, heX, hfX, hecl, hncl⟩
    have heI : e ∉ insert f X := by simp [hef, heX]
    obtain ⟨C, hCs, hC, heC⟩ := Matroid.exists_isCircuit_of_mem_closure hecl heI
    refine ⟨C, hC, heC, ?_⟩
    by_contra hfC
    apply hncl
    apply M.closure_subset_closure _ (hC.mem_closure_sdiff_singleton_of_mem heC)
    intro x hx
    rcases hCs hx.1 with h | h
    · exact False.elim (hx.2 (by simpa using h))
    · rcases h with h | h
      · exact False.elim (hfC (h ▸ hx.1))
      · exact h

theorem exists_common_circuit_of_inter {M : Matroid α} [M.Finite]
    {C D : Set α} {e g : α}
    (hC : M.IsCircuit C) (hD : M.IsCircuit D)
    (he : e ∈ C) (hg : g ∈ D) (hCD : (C ∩ D).Nonempty) :
    ∃ K : Set α, M.IsCircuit K ∧ e ∈ K ∧ g ∈ K := by
  classical
  suffices aux : ∀ n : ℕ, ∀ C D : Set α,
      (C ∪ D).ncard = n → M.IsCircuit C → M.IsCircuit D →
      e ∈ C → g ∈ D → (C ∩ D).Nonempty →
      ∃ K : Set α, M.IsCircuit K ∧ e ∈ K ∧ g ∈ K by
    exact aux _ C D rfl hC hD he hg hCD
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C D hn hC hD he hg hCD
    by_cases hgC : g ∈ C
    · exact ⟨C, hC, he, hgC⟩
    by_cases heD : e ∈ D
    · exact ⟨D, hD, heD, hg⟩
    obtain ⟨h, hhC, hhD⟩ := hCD
    obtain ⟨P, hPs, hP, heP⟩ := hC.strong_elimination hD hhC hhD he heD
    by_cases hgP : g ∈ P
    · exact ⟨P, hP, heP, hgP⟩
    have hhP : h ∉ P := fun hh => (hPs hh).2 (by simp)
    have hnPC : ¬ P ⊆ C := by
      intro hsub
      have heq := hP.eq_of_subset_isCircuit hC hsub
      exact hhP (heq.symm ▸ hhC)
    obtain ⟨i, hiP, hiC⟩ : ∃ i, i ∈ P ∧ i ∉ C := by
      by_contra! hnone
      exact hnPC hnone
    have hiD : i ∈ D := by
      rcases (hPs hiP).1 with hi | hi
      · exact False.elim (hiC hi)
      · exact hi
    obtain ⟨Q, hQs, hQ, hgQ⟩ := hD.strong_elimination hP hiD hiP hg hgP
    have hiQ : i ∉ Q := fun hi => (hQs hi).2 (by simp)
    have hQU : Q ⊆ C ∪ D := by
      intro x hx
      rcases (hQs hx).1 with hxD | hxP
      · exact Or.inr hxD
      · exact (hPs hxP).1
    have hnQD : ¬ Q ⊆ D := by
      intro hsub
      have heq := hQ.eq_of_subset_isCircuit hD hsub
      exact hiQ (heq.symm ▸ hiD)
    have hCQ : (C ∩ Q).Nonempty := by
      by_contra hnone
      apply hnQD
      intro x hxQ
      rcases hQU hxQ with hxC | hxD
      · exact False.elim (hnone ⟨x, hxC, hxQ⟩)
      · exact hxD
    have hsub : C ∪ Q ⊆ C ∪ D := by
      intro x hx
      rcases hx with hxC | hxQ
      · exact Or.inl hxC
      · exact hQU hxQ
    have hstrict : C ∪ Q ⊂ C ∪ D := by
      refine lt_of_le_of_ne hsub ?_
      intro heq
      have hiU : i ∈ C ∪ D := Or.inr hiD
      have hiV : i ∈ C ∪ Q := heq.symm ▸ hiU
      exact hiV.elim hiC hiQ
    have hlt : (C ∪ Q).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard hstrict
        (M.ground_finite.subset (Set.union_subset hC.subset_ground hD.subset_ground))
    exact ih _ hlt C Q rfl hC hQ he hgQ hCQ

theorem sameMatroidComponent_trans (M : Matroid α) [M.Finite]
    {e f g : M.E}
    (hef : SameMatroidComponent M e f)
    (hfg : SameMatroidComponent M f g) :
    SameMatroidComponent M e g := by
  rcases hef with rfl | ⟨C, hC, heC, hfC⟩
  · exact hfg
  rcases hfg with rfl | ⟨D, hD, hfD, hgD⟩
  · exact Or.inr ⟨C, hC, heC, hfC⟩
  exact Or.inr (exists_common_circuit_of_inter hC hD heC hgD ⟨f.val, hfC, hfD⟩)

theorem sameMatroidComponent_equivalence (M : Matroid α) [M.Finite] :
    Equivalence (SameMatroidComponent M) :=
  ⟨sameMatroidComponent_refl M,
    (fun h => sameMatroidComponent_symm M h),
    (fun h₁ h₂ => sameMatroidComponent_trans M h₁ h₂)⟩

/-- The setoid on ground-set elements given by membership in the same matroid component. -/
def matroidComponentSetoid (M : Matroid α) [M.Finite] : Setoid M.E where
  r := SameMatroidComponent M
  iseqv := sameMatroidComponent_equivalence M

/-- The component of the given ground-set element. -/
def matroidComponent (M : Matroid α) (e : M.E) : Set M.E :=
  {f | SameMatroidComponent M e f}

theorem mem_matroidComponent_self (M : Matroid α) (e : M.E) :
    e ∈ matroidComponent M e :=
  sameMatroidComponent_refl M e

theorem matroidComponent_eq_iff (M : Matroid α) [M.Finite] (e f : M.E) :
    matroidComponent M e = matroidComponent M f ↔ SameMatroidComponent M e f := by
  constructor
  · intro h
    have hf := mem_matroidComponent_self M f
    rw [← h] at hf
    exact hf
  · intro hef
    ext g
    change SameMatroidComponent M e g ↔ SameMatroidComponent M f g
    exact ⟨fun heg => sameMatroidComponent_trans M (sameMatroidComponent_symm M hef) heg,
      fun hfg => sameMatroidComponent_trans M hef hfg⟩

theorem matroidComponent_eq_or_disjoint (M : Matroid α) [M.Finite] (e f : M.E) :
    matroidComponent M e = matroidComponent M f ∨
      Disjoint (matroidComponent M e) (matroidComponent M f) := by
  classical
  by_cases hef : SameMatroidComponent M e f
  · exact Or.inl ((matroidComponent_eq_iff M e f).mpr hef)
  · right
    rw [Set.disjoint_left]
    intro g heg hfg
    exact hef (sameMatroidComponent_trans M heg (sameMatroidComponent_symm M hfg))

theorem matroidComponent_quotient_eq_iff (M : Matroid α) [M.Finite] (e f : M.E) :
    Quotient.mk (matroidComponentSetoid M) e = Quotient.mk (matroidComponentSetoid M) f ↔
      SameMatroidComponent M e f :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem matroidComponent_cover (M : Matroid α) :
    (⋃ e : M.E, matroidComponent M e) = Set.univ := by
  ext f
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨f, mem_matroidComponent_self M f⟩

theorem circuit_subset_matroidComponent (M : Matroid α)
    {C : Set α} (hC : M.IsCircuit C) (e : M.E) (he : e.val ∈ C) :
    ∀ f : M.E, f.val ∈ C → f ∈ matroidComponent M e := by
  intro f hf
  exact Or.inr ⟨C, hC, he, hf⟩

theorem circuit_unique_matroidComponent (M : Matroid α) [M.Finite]
    {C : Set α} (hC : M.IsCircuit C) :
    ∃! S : Set M.E, (∃ e : M.E, S = matroidComponent M e) ∧
      ∀ f : M.E, f.val ∈ C → f ∈ S := by
  obtain ⟨x, hx⟩ := hC.nonempty
  let e : M.E := ⟨x, hC.subset_ground hx⟩
  refine ⟨matroidComponent M e, ⟨⟨e, rfl⟩, ?_⟩, ?_⟩
  · exact circuit_subset_matroidComponent M hC e hx
  · rintro S ⟨⟨f, rfl⟩, hS⟩
    exact (matroidComponent_eq_iff M f e).mpr (hS e hx)

theorem matroidComponent_pairwise_related (M : Matroid α) [M.Finite]
    (e : M.E) {f g : M.E}
    (hf : f ∈ matroidComponent M e) (hg : g ∈ matroidComponent M e) :
    SameMatroidComponent M f g :=
  sameMatroidComponent_trans M (sameMatroidComponent_symm M hf) hg

theorem matroidComponent_maximal (M : Matroid α)
    (e : M.E) (S : Set M.E) (hsub : matroidComponent M e ⊆ S)
    (hrel : ∀ f ∈ S, ∀ g ∈ S, SameMatroidComponent M f g) :
    S = matroidComponent M e := by
  apply Set.Subset.antisymm _ hsub
  intro f hf
  exact hrel e (hsub (mem_matroidComponent_self M e)) f hf

theorem exists_matroidComponent_of_maximal (M : Matroid α) [M.Finite]
    (S : Set M.E) (hne : S.Nonempty)
    (hrel : ∀ f ∈ S, ∀ g ∈ S, SameMatroidComponent M f g)
    (hmax : ∀ T : Set M.E, S ⊆ T →
      (∀ f ∈ T, ∀ g ∈ T, SameMatroidComponent M f g) → T = S) :
    ∃ e : M.E, S = matroidComponent M e := by
  obtain ⟨e, he⟩ := hne
  refine ⟨e, (hmax (matroidComponent M e) ?_ ?_).symm⟩
  · intro f hf
    exact hrel e he f hf
  · intro f hf g hg
    exact matroidComponent_pairwise_related M e hf hg

/-- Every pair of distinct ground elements belongs to a common circuit. -/
def MatroidCircuitConnected (M : Matroid α) : Prop :=
  ∀ e f : M.E, SameMatroidComponent M e f

/-- A nontrivial ground partition with no circuit meeting both sides. -/
def MatroidCircuitSeparatingPartition (M : Matroid α) (X Y : Set α) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ X ∪ Y = M.E ∧
    ∀ C : Set α, M.IsCircuit C → C ⊆ X ∨ C ⊆ Y

theorem matroidCircuitConnected_iff_no_separatingPartition (M : Matroid α) [M.Finite] :
    MatroidCircuitConnected M ↔
      ¬ ∃ X Y : Set α, MatroidCircuitSeparatingPartition M X Y := by
  classical
  constructor
  · rintro hc ⟨X, Y, hX, hY, hd, hu, hs⟩
    obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ := hY
    have hxE : x ∈ M.E := hu ▸ (Or.inl hx : x ∈ X ∪ Y)
    have hyE : y ∈ M.E := hu ▸ (Or.inr hy : y ∈ X ∪ Y)
    have hdis := Set.disjoint_left.mp hd
    rcases hc ⟨x, hxE⟩ ⟨y, hyE⟩ with heq | ⟨C, hC, hxC, hyC⟩
    · have hxy : x = y := congrArg Subtype.val heq
      exact hdis hx (hxy.symm ▸ hy)
    · rcases hs C hC with hCX | hCY
      · exact hdis (hCX hyC) hy
      · exact hdis hx (hCY hxC)
  · intro hn e f
    by_contra hef
    let X : Set α := Set.image Subtype.val (matroidComponent M e)
    let Y : Set α := M.E \ X
    have hXE : X ⊆ M.E := by
      rintro x ⟨a, ha, rfl⟩
      exact a.property
    have heX : e.val ∈ X := ⟨e, mem_matroidComponent_self M e, rfl⟩
    have hfX : f.val ∉ X := by
      rintro ⟨a, ha, haf⟩
      have heq : a = f := Subtype.ext haf
      exact hef (heq ▸ ha)
    apply hn
    refine ⟨X, Y, ⟨e.val, heX⟩, ⟨f.val, f.property, hfX⟩, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      exact fun _ hx hy => hy.2 hx
    · ext x
      constructor
      · rintro (hx | hy)
        · exact hXE hx
        · exact hy.1
      · intro hx
        by_cases hxX : x ∈ X
        · exact Or.inl hxX
        · exact Or.inr ⟨hx, hxX⟩
    · intro C hC
      by_cases h : C ⊆ Y
      · exact Or.inr h
      · left
        obtain ⟨x, hxC, hxY⟩ : ∃ x, x ∈ C ∧ x ∉ Y := by
          by_contra! hh
          exact h hh
        have hxX : x ∈ X := by
          by_contra hh
          exact hxY ⟨hC.subset_ground hxC, hh⟩
        obtain ⟨a, ha, hax⟩ := hxX
        intro z hzC
        let b : M.E := ⟨z, hC.subset_ground hzC⟩
        have haC : a.val ∈ C := hax.symm ▸ hxC
        have hab : SameMatroidComponent M a b := Or.inr ⟨C, hC, haC, hzC⟩
        exact ⟨b, sameMatroidComponent_trans M ha hab, rfl⟩

theorem matroid_disjointSum_restrict_iff (M : Matroid α)
    (X Y : Set α) (hd : Disjoint X Y) (hu : X ∪ Y = M.E) :
    M = (M ↾ X).disjointSum (M ↾ Y) (by simpa using hd) ↔
      ∀ C : Set α, M.IsCircuit C → C ⊆ X ∨ C ⊆ Y := by
  classical
  have hind : ∀ I : Set α,
      ((M ↾ X).disjointSum (M ↾ Y) (by simpa using hd)).Indep I ↔
        M.Indep (I ∩ X) ∧ M.Indep (I ∩ Y) ∧ I ⊆ M.E := by
    intro I
    simp [Matroid.disjointSum_indep_iff, Matroid.restrict_indep_iff,
      hu]
  constructor
  · intro heq C hC
    by_contra hn
    have hnX : ¬ C ⊆ X := fun h => hn (Or.inl h)
    have hnY : ¬ C ⊆ Y := fun h => hn (Or.inr h)
    have hsX : C ∩ X ⊂ C := by
      refine lt_of_le_of_ne Set.inter_subset_left ?_
      intro h
      exact hnX (h ▸ Set.inter_subset_right)
    have hsY : C ∩ Y ⊂ C := by
      refine lt_of_le_of_ne Set.inter_subset_left ?_
      intro h
      exact hnY (h ▸ Set.inter_subset_right)
    have hi := (hind C).mpr
      ⟨hC.ssubset_indep hsX, hC.ssubset_indep hsY, hC.subset_ground⟩
    exact hC.not_indep (heq.symm ▸ hi)
  · intro hs
    apply Matroid.ext_indep
    · simpa using hu.symm
    intro I hI
    rw [hind]
    constructor
    · intro hi
      exact ⟨hi.subset Set.inter_subset_left, hi.subset Set.inter_subset_left, hI⟩
    · rintro ⟨hiX, hiY, _⟩
      apply (Matroid.indep_iff_forall_subset_not_isCircuit hI).mpr
      intro C hCI hC
      rcases hs C hC with hCX | hCY
      · exact hC.not_indep (hiX.subset (fun _ hx => ⟨hCI hx, hCX hx⟩))
      · exact hC.not_indep (hiY.subset (fun _ hx => ⟨hCI hx, hCY hx⟩))

/-- A decomposition of the matroid as a direct sum with two nonempty parts. -/
def MatroidNontrivialDirectDecomposition (M : Matroid α) : Prop :=
  ∃ (N P : Matroid α) (hd : Disjoint N.E P.E),
    N.E.Nonempty ∧ P.E.Nonempty ∧ M = N.disjointSum P hd

theorem matroid_disjointSum_restrict_left (N P : Matroid α)
    (hd : Disjoint N.E P.E) :
    (N.disjointSum P hd) ↾ N.E = N := by
  refine Matroid.ext_indep ?_ ?_
  · rfl
  intro I hI
  change I ⊆ N.E at hI
  have hiN : I ∩ N.E = I := Set.inter_eq_left.mpr hI
  have hiP : I ∩ P.E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp hd (hI hx.1) hx.2
  simp [Matroid.restrict_indep_iff, Matroid.disjointSum_indep_iff,
    hiP, hI, hI.trans Set.subset_union_left]

theorem matroid_disjointSum_restrict_right (N P : Matroid α)
    (hd : Disjoint N.E P.E) :
    (N.disjointSum P hd) ↾ P.E = P := by
  refine Matroid.ext_indep ?_ ?_
  · rfl
  intro I hI
  change I ⊆ P.E at hI
  have hiP : I ∩ P.E = I := Set.inter_eq_left.mpr hI
  have hiN : I ∩ N.E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp hd hx.2 (hI hx.1)
  simp [Matroid.restrict_indep_iff, Matroid.disjointSum_indep_iff,
    hiN, hI, hI.trans Set.subset_union_right]

theorem matroid_nontrivialDirectDecomposition_iff (M : Matroid α) :
    MatroidNontrivialDirectDecomposition M ↔
      ∃ X Y : Set α, MatroidCircuitSeparatingPartition M X Y := by
  constructor
  · rintro ⟨N, P, hd, hN, hP, rfl⟩
    have hu : N.E ∪ P.E = (N.disjointSum P hd).E :=
      Matroid.disjointSum_ground_eq.symm
    refine ⟨N.E, P.E, hN, hP, hd, hu, ?_⟩
    apply (matroid_disjointSum_restrict_iff _ _ _ hd hu).mp
    apply Matroid.ext_indep
    · simp
    intro I hI
    simp only [Matroid.disjointSum_indep_iff, Matroid.restrict_ground_eq]
    simp [matroid_disjointSum_restrict_left N P hd, matroid_disjointSum_restrict_right N P hd]
  · rintro ⟨X, Y, hX, hY, hd, hu, hs⟩
    refine ⟨M ↾ X, M ↾ Y, hd, hX, hY, ?_⟩
    exact (matroid_disjointSum_restrict_iff M X Y hd hu).mpr hs

theorem matroidCircuitConnected_iff_indecomposable (M : Matroid α) [M.Finite] :
    MatroidCircuitConnected M ↔ ¬ MatroidNontrivialDirectDecomposition M := by
  rw [matroid_nontrivialDirectDecomposition_iff]
  exact matroidCircuitConnected_iff_no_separatingPartition M

theorem matroidCircuitConnected_of_subsingleton (M : Matroid α)
    (h : Subsingleton M.E) : MatroidCircuitConnected M := by
  intro e f
  exact Or.inl (h.elim e f)

theorem matroidCircuitConnected_of_empty_ground (M : Matroid α)
    (h : M.E = ∅) : MatroidCircuitConnected M := by
  intro e f
  have he : e.val ∈ (∅ : Set α) := h ▸ e.property
  exact False.elim he

theorem matroidCircuitConnected_of_singleton_ground (M : Matroid α)
    (a : α) (h : M.E = {a}) : MatroidCircuitConnected M := by
  intro e f
  have he : e.val ∈ ({a} : Set α) := h ▸ e.property
  have hf : f.val ∈ ({a} : Set α) := h ▸ f.property
  exact Or.inl (Subtype.ext ((Set.mem_singleton_iff.mp he).trans
    (Set.mem_singleton_iff.mp hf).symm))

end MatroidConnectivity

end Theorie.Matroides

namespace Theorie.Matroides

open scoped Matroid

section ComponentRestrictions
variable {α : Type*}

theorem sameMatroidComponent_of_restrict_connected
    (M : Matroid α) (S : Set α) (hS : S ⊆ M.E)
    (hc : MatroidCircuitConnected (M ↾ S))
    (e f : M.E) (he : e.val ∈ S) (hf : f.val ∈ S) :
    SameMatroidComponent M e f := by
  let x : (M ↾ S).E := ⟨e.val, by simpa using he⟩
  let y : (M ↾ S).E := ⟨f.val, by simpa using hf⟩
  rcases hc x y with hxy | ⟨C, hC, hx, hy⟩
  · exact Or.inl (Subtype.ext (congrArg (fun z : (M ↾ S).E => z.val) hxy))
  · exact Or.inr ⟨C, ((Matroid.restrict_isCircuit_iff hS).mp hC).1, hx, hy⟩

/-- The subset of the ground set belonging to the component of the given element. -/
def matroidComponentSupport (M : Matroid α) (e : M.E) : Set α :=
  Set.image Subtype.val (matroidComponent M e)

theorem matroidComponentSupport_subset_ground (M : Matroid α) (e : M.E) :
    matroidComponentSupport M e ⊆ M.E := by
  rintro _ ⟨f, _, rfl⟩
  exact f.property

theorem mem_matroidComponentSupport_iff (M : Matroid α) (e f : M.E) :
    f.val ∈ matroidComponentSupport M e ↔ SameMatroidComponent M e f := by
  constructor
  · rintro ⟨g, hg, hgf⟩
    have heq : g = f := Subtype.ext hgf
    exact heq ▸ hg
  · intro h
    exact ⟨f, h, rfl⟩

theorem matroid_restrict_component_connected (M : Matroid α) [M.Finite] (e : M.E) :
    MatroidCircuitConnected (M ↾ matroidComponentSupport M e) := by
  let S := matroidComponentSupport M e
  have hS := matroidComponentSupport_subset_ground M e
  intro x y
  have hx : x.val ∈ S := by simpa using x.property
  have hy : y.val ∈ S := by simpa using y.property
  let a : M.E := ⟨x.val, hS hx⟩
  let b : M.E := ⟨y.val, hS hy⟩
  have ha := (mem_matroidComponentSupport_iff M e a).mp hx
  have hb := (mem_matroidComponentSupport_iff M e b).mp hy
  have hab := sameMatroidComponent_trans M (sameMatroidComponent_symm M ha) hb
  rcases hab with hab | ⟨C, hC, hCa, hCb⟩
  · exact Or.inl (Subtype.ext (congrArg (fun z : M.E => z.val) hab))
  · have hCS : C ⊆ S := by
      intro z hz
      let c : M.E := ⟨z, hC.subset_ground hz⟩
      have hac : SameMatroidComponent M a c := Or.inr ⟨C, hC, hCa, hz⟩
      exact (mem_matroidComponentSupport_iff M e c).mpr
        (sameMatroidComponent_trans M ha hac)
    exact Or.inr ⟨C, (Matroid.restrict_isCircuit_iff hS).mpr ⟨hC, hCS⟩, hCa, hCb⟩

end ComponentRestrictions

end Theorie.Matroides

namespace Theorie.Matroides

open scoped Matroid

section MaximalConnectedRestrictions
variable {α : Type*}

theorem matroidComponentSupport_nonempty (M : Matroid α) (e : M.E) :
    (matroidComponentSupport M e).Nonempty := by
  exact ⟨e.val, (mem_matroidComponentSupport_iff M e e).mpr (Or.inl rfl)⟩

theorem subset_matroidComponentSupport_of_restrict_connected
    (M : Matroid α) (S : Set α) (hS : S ⊆ M.E)
    (hc : MatroidCircuitConnected (M ↾ S))
    (e : M.E) (he : e.val ∈ S) :
    S ⊆ matroidComponentSupport M e := by
  intro f hf
  let g : M.E := ⟨f, hS hf⟩
  exact (mem_matroidComponentSupport_iff M e g).mpr
    (sameMatroidComponent_of_restrict_connected M S hS hc e g he hf)

/-- A connected restriction maximal under inclusion in the ground set. -/
def IsMaximalConnectedRestriction (M : Matroid α) (S : Set α) : Prop :=
  S.Nonempty ∧ S ⊆ M.E ∧ MatroidCircuitConnected (M ↾ S) ∧
    ∀ T : Set α, S ⊆ T → T ⊆ M.E →
      MatroidCircuitConnected (M ↾ T) → T = S

theorem matroidComponentSupport_isMaximalConnectedRestriction (M : Matroid α) [M.Finite] (e : M.E) :
    IsMaximalConnectedRestriction M (matroidComponentSupport M e) := by
  refine ⟨matroidComponentSupport_nonempty M e,
    matroidComponentSupport_subset_ground M e,
    matroid_restrict_component_connected M e, ?_⟩
  intro T hST hTE hc
  apply Set.Subset.antisymm _ hST
  apply subset_matroidComponentSupport_of_restrict_connected M T hTE hc e
  exact hST ((mem_matroidComponentSupport_iff M e e).mpr (Or.inl rfl))

theorem isMaximalConnectedRestriction_iff_componentSupport (M : Matroid α) [M.Finite] (S : Set α) :
    IsMaximalConnectedRestriction M S ↔
      ∃ e : M.E, S = matroidComponentSupport M e := by
  constructor
  · rintro ⟨hne, hS, hc, hmax⟩
    obtain ⟨x, hx⟩ := hne
    let e : M.E := ⟨x, hS hx⟩
    have hsub := subset_matroidComponentSupport_of_restrict_connected M S hS hc e hx
    exact ⟨e, (hmax _ hsub (matroidComponentSupport_subset_ground M e)
      (matroid_restrict_component_connected M e)).symm⟩
  · rintro ⟨e, rfl⟩
    exact matroidComponentSupport_isMaximalConnectedRestriction M e

end MaximalConnectedRestrictions

end Theorie.Matroides

namespace Theorie.Matroides

open scoped Matroid

section ElementaryComponents
variable {α : Type*}

theorem matroidComponent_eq_singleton_of_isLoop (M : Matroid α)
    (e : M.E) (he : M.IsLoop e.val) :
    matroidComponent M e = {e} := by
  ext f
  constructor
  · intro hf
    change SameMatroidComponent M e f at hf
    rcases hf with h | ⟨C, hC, heC, hfC⟩
    · exact Set.mem_singleton_iff.mpr h.symm
    · have hCE := he.eq_of_isCircuit_mem hC heC
      rw [hCE] at hfC
      exact Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp hfC))
  · intro hf
    have h := Set.mem_singleton_iff.mp hf
    exact Or.inl h.symm

theorem matroidComponent_eq_singleton_of_isColoop (M : Matroid α)
    (e : M.E) (he : M.IsColoop e.val) :
    matroidComponent M e = {e} := by
  ext f
  constructor
  · intro hf
    change SameMatroidComponent M e f at hf
    rcases hf with h | ⟨C, hC, heC, _⟩
    · exact Set.mem_singleton_iff.mpr h.symm
    · exact False.elim (he.notMem_isCircuit hC heC)
  · intro hf
    exact Or.inl (Set.mem_singleton_iff.mp hf).symm

theorem matroidComponent_eq_singleton_iff (M : Matroid α) (e : M.E) :
    matroidComponent M e = {e} ↔ M.IsLoop e.val ∨ M.IsColoop e.val := by
  classical
  constructor
  · intro h
    by_cases hl : M.IsLoop e.val
    · exact Or.inl hl
    · right
      apply (Matroid.isColoop_iff_forall_notMem_isCircuit e.property).mpr
      intro C hC heC
      apply hl
      apply Matroid.singleton_isCircuit.mp
      have hCE : C = {e.val} := by
        ext x
        constructor
        · intro hx
          let f : M.E := ⟨x, hC.subset_ground hx⟩
          have hf : f ∈ matroidComponent M e := Or.inr ⟨C, hC, heC, hx⟩
          rw [h] at hf
          exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp hf))
        · intro hx
          exact (Set.mem_singleton_iff.mp hx).symm ▸ heC
      exact hCE ▸ hC
  · rintro (hl | hc)
    · exact matroidComponent_eq_singleton_of_isLoop M e hl
    · exact matroidComponent_eq_singleton_of_isColoop M e hc

end ElementaryComponents

section NontrivialConnectedMatroids
variable {α : Type*}

theorem matroidComponent_eq_univ_of_connected (M : Matroid α)
    (hc : MatroidCircuitConnected M) (e : M.E) :
    matroidComponent M e = Set.univ := by
  ext f
  exact ⟨fun _ => Set.mem_univ f, fun _ => hc e f⟩

theorem matroid_noLoop_noColoop_of_connected (M : Matroid α)
    (hc : MatroidCircuitConnected M) (e f : M.E) (hne : e ≠ f) :
    ¬ M.IsLoop e.val ∧ ¬ M.IsColoop e.val := by
  have hn : matroidComponent M e ≠ {e} := by
    intro h
    have hf : f ∈ matroidComponent M e := hc e f
    rw [h] at hf
    exact hne (Set.mem_singleton_iff.mp hf).symm
  constructor
  · intro hl
    exact hn ((matroidComponent_eq_singleton_iff M e).mpr (Or.inl hl))
  · intro hk
    exact hn ((matroidComponent_eq_singleton_iff M e).mpr (Or.inr hk))

end NontrivialConnectedMatroids

section EmbeddingConnectedness
variable {α β : Type*}

theorem matroid_mapEmbedding_connected_iff (M : Matroid α)
    (f : α ↪ β) :
    MatroidCircuitConnected (M.mapEmbedding f) ↔ MatroidCircuitConnected M := by
  constructor
  · intro hc a b
    let x : (M.mapEmbedding f).E := ⟨f a.val, ⟨a.val, a.property, rfl⟩⟩
    let y : (M.mapEmbedding f).E := ⟨f b.val, ⟨b.val, b.property, rfl⟩⟩
    rcases hc x y with hxy | ⟨D, hD, hx, hy⟩
    · exact Or.inl (Subtype.ext (f.injective
      (congrArg (fun z : (M.mapEmbedding f).E => z.val) hxy)))
    · let C := Set.preimage f D
      have hR : D ⊆ Set.range f := hD.subset_ground.trans (Set.image_subset_range _ _)
      have hEq : Set.image f C = D := Set.image_preimage_eq_iff.mpr hR
      have hCE : C ⊆ M.E := by
        intro z hz
        obtain ⟨w, hw, heq⟩ := hD.subset_ground hz
        exact f.injective heq ▸ hw
      have hC : M.IsCircuit C :=
        (matroid_mapEmbedding_image_isCircuit_iff M f C hCE).mp (hEq.symm ▸ hD)
      exact Or.inr ⟨C, hC, hx, hy⟩
  · intro hc x y
    obtain ⟨a, ha, hax⟩ := x.property
    obtain ⟨b, hb, hby⟩ := y.property
    let u : M.E := ⟨a, ha⟩
    let v : M.E := ⟨b, hb⟩
    rcases hc u v with huv | ⟨C, hC, hu, hv⟩
    · have hab : a = b := congrArg (fun z : M.E => z.val) huv
      exact Or.inl (Subtype.ext (hax.symm.trans ((congrArg f hab).trans hby)))
    · exact Or.inr ⟨Set.image f C,
        (matroid_mapEmbedding_image_isCircuit_iff M f C hC.subset_ground).mpr hC,
        ⟨a, hu, hax⟩, ⟨b, hv, hby⟩⟩

end EmbeddingConnectedness

end Theorie.Matroides

namespace Theorie.Matroides

section ComponentTransport

variable {α β : Type*}

theorem sameMatroidComponent_iff_of_circuit_equiv
    (M : Matroid α) (N : Matroid β) (f : α ≃ β)
    (hc : ∀ C : Set α, M.IsCircuit C ↔ N.IsCircuit (f '' C))
    (a b : M.E) (x y : N.E)
    (hx : f a.val = x.val) (hy : f b.val = y.val) :
    SameMatroidComponent M a b ↔ SameMatroidComponent N x y := by
  constructor
  · rintro (hab | ⟨C, hC, ha, hb⟩)
    · exact Or.inl (Subtype.ext (hx.symm.trans ((congrArg (fun z : M.E => f z.val) hab).trans hy)))
    · exact Or.inr ⟨f '' C, (hc C).mp hC, ⟨a.val, ha, hx⟩, ⟨b.val, hb, hy⟩⟩
  · rintro (hxy | ⟨D, hD, hxD, hyD⟩)
    · exact Or.inl (Subtype.ext (f.injective (hx.trans ((congrArg Subtype.val hxy).trans hy.symm))))
    · let C : Set α := f ⁻¹' D
      have heq : f '' C = D := Set.image_preimage_eq _ f.surjective
      have hC : M.IsCircuit C := (hc C).mpr (heq.symm ▸ hD)
      exact Or.inr ⟨C, hC, by simpa [C, hx] using hxD, by simpa [C, hy] using hyD⟩

end ComponentTransport

end Theorie.Matroides

namespace Theorie.Matroides

variable {α β : Type*}

theorem matroidComponentSupport_image_eq_of_circuit_equiv
    (M : Matroid α) (N : Matroid β) (f : α ≃ β)
    (hg : f '' M.E = N.E)
    (hc : ∀ C : Set α, M.IsCircuit C ↔ N.IsCircuit (f '' C))
    (a : M.E) (x : N.E) (hx : f a.val = x.val) :
    f '' matroidComponentSupport M a = matroidComponentSupport N x := by
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hbE := matroidComponentSupport_subset_ground M a hb
    let u : M.E := ⟨b, hbE⟩
    have hfE : f b ∈ N.E := by
      rw [← hg]
      exact ⟨b, hbE, rfl⟩
    let v : N.E := ⟨f b, hfE⟩
    apply (mem_matroidComponentSupport_iff N x v).mpr
    apply (sameMatroidComponent_iff_of_circuit_equiv M N f hc a u x v hx rfl).mp
    exact (mem_matroidComponentSupport_iff M a u).mp hb
  · intro hz
    have hzE := matroidComponentSupport_subset_ground N x hz
    rw [← hg] at hzE
    obtain ⟨b, hbE, hbz⟩ := hzE
    let u : M.E := ⟨b, hbE⟩
    let v : N.E := ⟨z, matroidComponentSupport_subset_ground N x hz⟩
    refine ⟨b, ?_, hbz⟩
    apply (mem_matroidComponentSupport_iff M a u).mpr
    apply (sameMatroidComponent_iff_of_circuit_equiv M N f hc a u x v hx hbz).mpr
    exact (mem_matroidComponentSupport_iff N x v).mp hz

end Theorie.Matroides
namespace Theorie.Matroides

open scoped Matroid

section MatroidComponentConfinement

variable {α : Type*}

theorem whitney_componentSupport_confined_of_circuits
    (M : Matroid α) (S : Set α)
    (hc : ∀ C : Set α, M.IsCircuit C → C ⊆ S ∨ C ⊆ Sᶜ)
    (e : M.E) (he : e.val ∈ S) :
    matroidComponentSupport M e ⊆ S := by
  rintro x ⟨f, hf, rfl⟩
  change SameMatroidComponent M e f at hf
  rcases hf with hef | ⟨C, hC, heC, hfC⟩
  · simpa only [← hef] using he
  · rcases hc C hC with hleft | hright
    · exact hleft hfC
    · exact False.elim ((hright heC) he)

theorem whitney_componentSupport_partition_of_circuits
    (M : Matroid α) (S : Set α)
    (hc : ∀ C : Set α, M.IsCircuit C → C ⊆ S ∨ C ⊆ Sᶜ)
    (e : M.E) :
    matroidComponentSupport M e ⊆ S ∨
      matroidComponentSupport M e ⊆ Sᶜ := by
  classical
  by_cases he : e.val ∈ S
  · exact Or.inl (whitney_componentSupport_confined_of_circuits M S hc e he)
  · right
    apply whitney_componentSupport_confined_of_circuits M Sᶜ _ e he
    intro C hC
    simpa only [compl_compl] using (hc C hC).symm

end MatroidComponentConfinement

end Theorie.Matroides
namespace Theorie.Matroides

open scoped Matroid

section SeparatingRestrictionComponents

variable {α : Type*}

theorem whitney_componentSupport_restrict_eq_of_circuits
    (M : Matroid α) (S : Set α) (hS : S ⊆ M.E)
    (hc : ∀ C : Set α, M.IsCircuit C → C ⊆ S ∨ C ⊆ Sᶜ)
    (e : M.E) (he : e.val ∈ S) :
    matroidComponentSupport (M ↾ S) ⟨e.val, by simpa using he⟩ =
      matroidComponentSupport M e := by
  classical
  let a : (M ↾ S).E := ⟨e.val, by simpa using he⟩
  change matroidComponentSupport (M ↾ S) a = matroidComponentSupport M e
  apply Set.Subset.antisymm
  · rintro x ⟨f, hf, rfl⟩
    have hfS : f.val ∈ S := by simpa using f.property
    let g : M.E := ⟨f.val, hS hfS⟩
    apply (mem_matroidComponentSupport_iff M e g).mpr
    change SameMatroidComponent (M ↾ S) a f at hf
    rcases hf with hef | ⟨C, hC, haC, hfC⟩
    · exact Or.inl (Subtype.ext (congrArg (fun z : (M ↾ S).E => z.val) hef))
    · exact Or.inr ⟨C, ((Matroid.restrict_isCircuit_iff hS).mp hC).1, haC, hfC⟩
  · rintro x ⟨f, hf, rfl⟩
    have hfS : f.val ∈ S :=
      whitney_componentSupport_confined_of_circuits M S hc e he ⟨f, hf, rfl⟩
    let g : (M ↾ S).E := ⟨f.val, by simpa using hfS⟩
    apply (mem_matroidComponentSupport_iff (M ↾ S) a g).mpr
    change SameMatroidComponent M e f at hf
    rcases hf with hef | ⟨C, hC, heC, hfC⟩
    · exact Or.inl (Subtype.ext (congrArg (fun z : M.E => z.val) hef))
    · have hCS : C ⊆ S := by
        rcases hc C hC with hleft | hright
        · exact hleft
        · exact False.elim ((hright heC) he)
      exact Or.inr ⟨C, (Matroid.restrict_isCircuit_iff hS).mpr ⟨hC, hCS⟩, heC, hfC⟩

end SeparatingRestrictionComponents

end Theorie.Matroides

namespace Theorie.Matroides

open scoped Matroid

section SeparatingRestrictionMaximality

variable {α : Type*}

theorem whitney_maximalConnectedRestriction_restrict_iff
    (M : Matroid α) [M.Finite] (S A : Set α)
    (hS : S ⊆ M.E) (hA : A ⊆ S)
    (hc : ∀ C : Set α, M.IsCircuit C → C ⊆ S ∨ C ⊆ Sᶜ) :
    IsMaximalConnectedRestriction (M ↾ S) A ↔
      IsMaximalConnectedRestriction M A := by
  classical
  let : (M ↾ S).Finite := Matroid.restrict_finite (M.ground_finite.subset hS)
  rw [isMaximalConnectedRestriction_iff_componentSupport,
    isMaximalConnectedRestriction_iff_componentSupport]
  constructor
  · rintro ⟨e, he⟩
    have heS : e.val ∈ S := by simpa using e.property
    let f : M.E := ⟨e.val, hS heS⟩
    have hEq : matroidComponentSupport (M ↾ S) e =
        matroidComponentSupport M f :=
      whitney_componentSupport_restrict_eq_of_circuits M S hS hc f heS
    exact ⟨f, he.trans hEq⟩
  · rintro ⟨e, he⟩
    have hem : e.val ∈ matroidComponentSupport M e :=
      (mem_matroidComponentSupport_iff M e e).mpr (Or.inl rfl)
    have heS : e.val ∈ S := hA (he.symm ▸ hem)
    let f : (M ↾ S).E := ⟨e.val, by simpa using heS⟩
    have hEq : matroidComponentSupport (M ↾ S) f =
        matroidComponentSupport M e :=
      whitney_componentSupport_restrict_eq_of_circuits M S hS hc e heS
    exact ⟨f, he.trans hEq.symm⟩

end SeparatingRestrictionMaximality

end Theorie.Matroides
namespace Theorie.Matroides
open scoped Matroid
section WhitneyMaximalConnectedRestrictionTransport
variable {α β : Type*}
theorem whitney_maximalConnectedRestriction_mapEquiv
    (M : Matroid α) (f : α ≃ β) (S : Set α)
    (hS : IsMaximalConnectedRestriction M S) :
    IsMaximalConnectedRestriction (M.mapEquiv f) (Set.image f S) := by
  classical
  obtain ⟨hne, hsub, hc, hmax⟩ := hS
  refine ⟨hne.image f, ?_, ?_, ?_⟩
  · rw [Matroid.mapEquiv_ground_eq]
    exact Set.image_mono hsub
  · rw [← matroid_mapEquiv_restrict_eq]
    exact (matroid_mapEmbedding_connected_iff _ f.toEmbedding).mpr hc
  · intro T hST hTE hTc
    let U : Set α := Set.preimage f T
    have hSU : S ⊆ U := by
      intro x hx
      exact hST ⟨x, hx, rfl⟩
    have hUE : U ⊆ M.E := by
      intro x hx
      have hy := hTE hx
      rw [Matroid.mapEquiv_ground_eq] at hy
      obtain ⟨z, hz, heq⟩ := hy
      exact (f.injective heq) ▸ hz
    have hUT : Set.image f U = T := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨f.symm y, by simpa [U] using hy, f.apply_symm_apply y⟩
    have hUc : MatroidCircuitConnected (M ↾ U) := by
      apply (matroid_mapEmbedding_connected_iff _ f.toEmbedding).mp
      change MatroidCircuitConnected ((M ↾ U).mapEquiv f)
      rw [matroid_mapEquiv_restrict_eq, hUT]
      exact hTc
    have hUS := hmax U hSU hUE hUc
    rw [← hUT, hUS]

end WhitneyMaximalConnectedRestrictionTransport
end Theorie.Matroides

namespace Theorie.Matroides
open scoped Matroid
section WhitneyMaximalConnectedRestrictionEquivalence
variable {α β : Type*}
theorem whitney_maximalConnectedRestriction_mapEquiv_iff
    (M : Matroid α) (f : α ≃ β) (S : Set α) :
    IsMaximalConnectedRestriction M S ↔
      IsMaximalConnectedRestriction (M.mapEquiv f) (Set.image f S) := by
  constructor
  · exact whitney_maximalConnectedRestriction_mapEquiv M f S
  · intro h
    have hr := whitney_maximalConnectedRestriction_mapEquiv
      (M.mapEquiv f) f.symm (Set.image f S) h
    rw [Theorie.Reseaux.whitney_mapEquiv_symm_eq M (M.mapEquiv f) f rfl] at hr
    simpa using hr

end WhitneyMaximalConnectedRestrictionEquivalence
end Theorie.Matroides

namespace Theorie.Matroides
open scoped Matroid
section WhitneyComponentReferenceChange
variable {α : Type*}
theorem whitney_distinct_maximalConnectedRestriction_disjoint
    (M : Matroid α) [M.Finite] (P Q : Set α)
    (hP : IsMaximalConnectedRestriction M P)
    (hQ : IsMaximalConnectedRestriction M Q) (hne : P ≠ Q) :
    Disjoint P Q := by
  obtain ⟨e, he⟩ := (isMaximalConnectedRestriction_iff_componentSupport M P).mp hP
  obtain ⟨f, hf⟩ := (isMaximalConnectedRestriction_iff_componentSupport M Q).mp hQ
  rcases matroidComponent_eq_or_disjoint M e f with h | h
  · exfalso
    apply hne
    rw [he, hf]
    unfold matroidComponentSupport
    rw [h]
  · rw [he, hf]
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have heq : b = a := Subtype.ext hab
    exact Set.disjoint_left.mp h ha (heq ▸ hb)

end WhitneyComponentReferenceChange
end Theorie.Matroides

namespace Theorie.Matroides
open scoped Matroid
section WhitneySingletonComponents
variable {α : Type*}

theorem whitney_indep_ground_of_singleton_components
    (M : Matroid α)
    (hl : ∀ e : M.E, ¬ M.IsLoop e.val)
    (hs : ∀ e : M.E, matroidComponentSupport M e = {e.val}) :
    M.Indep M.E := by
  classical
  apply (Matroid.indep_iff_forall_subset_not_isCircuit (M := M) (Set.Subset.rfl)).mpr
  intro C hCE hC
  obtain ⟨x, hx⟩ := hC.nonempty
  let e : M.E := ⟨x, hCE hx⟩
  have hsub : C ⊆ matroidComponentSupport M e := by
    intro y hy
    let g : M.E := ⟨y, hCE hy⟩
    exact (mem_matroidComponentSupport_iff M e g).mpr (Or.inr ⟨C, hC, hx, hy⟩)
  rw [hs e] at hsub
  have hEq : C = ({x} : Set α) := by
    apply Set.Subset.antisymm hsub
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    simpa only [hyx] using hx
  rw [hEq, Matroid.singleton_isCircuit] at hC
  exact hl e hC

end WhitneySingletonComponents
end Theorie.Matroides
namespace Theorie.Matroides
open scoped Matroid
section WhitneyUniqueCircuit
variable {α : Type*}

theorem whitney_ground_isCircuit_of_unique_circuit
    (M : Matroid α) (hc : MatroidCircuitConnected M)
    (C : Set α) (hC : M.IsCircuit C)
    (hu : ∀ D : Set α, M.IsCircuit D → D = C) :
    M.IsCircuit M.E := by
  obtain ⟨x, hx⟩ := hC.nonempty
  let e : M.E := ⟨x, hC.subset_ground hx⟩
  have heq : M.E = C := by
    apply Set.Subset.antisymm _ hC.subset_ground
    intro y hy
    let g : M.E := ⟨y, hy⟩
    rcases hc e g with heg | ⟨D, hD, _, hyD⟩
    · have hxy : x = y := congrArg Subtype.val heg
      exact hxy ▸ hx
    · rw [hu D hD] at hyD
      exact hyD
  rw [heq]
  exact hC

end WhitneyUniqueCircuit
end Theorie.Matroides

namespace Theorie.Matroides
open scoped Matroid
section WhitneyCorankOne
variable {α : Type*}

theorem whitney_ground_isCircuit_of_dual_rank_one
    (M : Matroid α) (hc : MatroidCircuitConnected M)
    (hr : M✶.eRank = 1) :
    M.IsCircuit M.E := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hn : (M.E \ B).encard = 1 := hB.encard_compl_eq.trans hr
  obtain ⟨e, he⟩ := Set.encard_eq_one.mp hn
  have hem : e ∈ M.E \ B := by rw [he]; simp
  have hcl : e ∈ M.closure B := by rw [hB.closure_eq]; exact hem.1
  have hC := hB.indep.fundCircuit_isCircuit hcl hem.2
  apply whitney_ground_isCircuit_of_unique_circuit M hc (M.fundCircuit e B) hC
  intro D hD
  apply hD.eq_fundCircuit_of_subset hB.indep
  intro x hx
  have hxE := hD.subset_ground hx
  by_cases hxB : x ∈ B
  · exact Set.mem_insert_of_mem e hxB
  · have hxd : x ∈ M.E \ B := ⟨hxE, hxB⟩
    rw [he] at hxd
    exact Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp hxd))

end WhitneyCorankOne
end Theorie.Matroides
