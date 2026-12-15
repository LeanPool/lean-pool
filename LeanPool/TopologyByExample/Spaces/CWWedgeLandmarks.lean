/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Topology.Covering.Quotient
public import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Spaces.CountableBouquetOfCircles
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.CWComplexExclusions
public import LeanPool.TopologyByExample.Theorems.CWComplexOperators
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
public import LeanPool.TopologyByExample.Theorems.SingularHomologyMayerVietoris

/-!
# 1-dimensional CW-complex wedge landmarks: bouquets of circles and the tadpole

This file constructs four connected 1-dimensional non-simply-connected CW-complex landmarks and
establishes their complete profiles across the connected CW-complexes study:

1. **`FigureEight` (`Bouquet Bool`, $S^1 \vee S^1$)**: compact, separable, 1-dimensional,
   aspherical CW-complex with non-abelian finitely generated torsion-free fundamental group $F_2$,
   not an H-space, finitely generated torsion-free homology with $\chi = 1 - 2 = -1 \ne 0$, no
   fixed-point property, homeomorphism fixed-point property (every autohomeomorphism fixes the
   wedge point), finitely many orbits, not homogeneous, not rigid, compact-open homeomorphism
   group.
2. **`CountableBouquet` (`CountableBouquet ≃ₜ Bouquet ℤ`)**: separable, non-locally-compact,
   1-dimensional, aspherical CW-complex with infinitely generated non-abelian torsion-free
   fundamental group $F_{\mathbb{Z}}$, non-finitely-generated torsion-free homology, no fixed-point
   property, homeomorphism fixed-point property, finitely many orbits, compact-open homeomorphism
   group.
3. **`UncountableBouquet` (`Bouquet OmegaOne`)**: the non-separable counterpart of
   `CountableBouquet`.
4. **`Tadpole` ($S^1 \vee [0, 1]$)**: compact, separable, 1-dimensional, aspherical CW-complex
   homotopy equivalent to $S^1$ (hence admitting an H-space structure, abelian finitely generated
   torsion-free fundamental group $\mathbb{Z}$, and $\chi = 0$), yet not homogeneous, not admitting
   a topological group structure, having the homeomorphism fixed-point property (every
   autohomeomorphism fixes the branch point), finitely many orbits, and no fixed-point property.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function Metric CategoryTheory
open scoped unitInterval

universe u

namespace TopologyByExample

/-! ### Part 1: Free group algebra helpers -/

section FreeGroupHelpers

/-- Reversing multiplication via inversion gives `Gᵐᵒᵖ ≃* G` for any group `G`. -/
def mulOppositeInvEquiv (G : Type*) [Group G] : Gᵐᵒᵖ ≃* G where
  toFun g := g.unop⁻¹
  invFun g := MulOpposite.op g⁻¹
  left_inv g := by simp
  right_inv g := by simp
  map_mul' a b := by simp [mul_inv_rev]

/-- A reduced word predicate: no two adjacent letters are mutual inverses. -/
private def IsReducedWord {ι : Type*} : List (ι × Bool) → Prop
  | [] => True
  | [_] => True
  | (a, b) :: (c, d) :: tl => ¬(a = c ∧ b = !d) ∧ IsReducedWord ((c, d) :: tl)

private lemma isReducedWord_of_reduce_eq {ι : Type*} [DecidableEq ι]
    {L : List (ι × Bool)} (h : FreeGroup.reduce L = L) : IsReducedWord L := by
  induction L with
  | nil => trivial
  | cons p tl ih =>
    cases tl with
    | nil => trivial
    | cons q tl' =>
      rcases p with ⟨a, b⟩
      rcases q with ⟨c, d⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl, rfl⟩
        have h' : FreeGroup.reduce ((a, !d) :: (a, d) :: tl') =
            [] ++ (a, !d) :: (a, !(!d)) :: tl' := by
          rw [Bool.not_not, List.nil_append]; exact h
        exact FreeGroup.reduce.not h'
      · apply ih
        by_contra hne
        have hstep : ∃ L', FreeGroup.Red.Step ((c, d) :: tl') L' := by
          rcases Relation.ReflTransGen.cases_head (FreeGroup.reduce.red (L := (c, d) :: tl')) with
            heq | ⟨L', h1, _⟩
          · exact (hne heq.symm).elim
          · exact ⟨L', h1⟩
        obtain ⟨L', hL'⟩ := hstep
        have hstep2 : FreeGroup.Red.Step ((a, b) :: (c, d) :: tl') ((a, b) :: L') :=
          FreeGroup.Red.Step.cons hL'
        have hred2 : FreeGroup.Red (FreeGroup.reduce ((a, b) :: (c, d) :: tl')) ((a, b) :: L') := by
          rw [h]; exact hstep2.to_red
        have heq := FreeGroup.reduce.min hred2
        have hlen := hL'.length
        have hlen2 := congrArg List.length (h.symm.trans heq)
        simp only [List.length_cons] at hlen hlen2
        omega

private lemma not_step_of_isReducedWord {ι : Type*} {L L' : List (ι × Bool)}
    (h : IsReducedWord L) : ¬FreeGroup.Red.Step L L' := by
  induction L generalizing L' with
  | nil => exact FreeGroup.Red.not_step_nil
  | cons p tl ih =>
    cases tl with
    | nil => exact FreeGroup.Red.not_step_singleton
    | cons q tl' =>
      rcases p with ⟨a, b⟩
      rcases q with ⟨c, d⟩
      intro hstep
      rw [FreeGroup.Red.Step.cons_left_iff] at hstep
      rcases hstep with ⟨M, hM, _⟩ | heq
      · exact ih h.2 hM
      · injection heq with hpq _
        rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
        exact h.1 ⟨rfl, (Bool.not_not b).symm⟩

private lemma reduce_eq_of_isReducedWord {ι : Type*} [DecidableEq ι]
    {L : List (ι × Bool)} (h : IsReducedWord L) : FreeGroup.reduce L = L := by
  rcases Relation.ReflTransGen.cases_head (FreeGroup.reduce.red (L := L)) with heq | ⟨L', h1, _⟩
  · exact heq.symm
  · exact (not_step_of_isReducedWord h h1).elim

private lemma isReducedWord_append {ι : Type*} {L₁ L₂ : List (ι × Bool)}
    (h1 : IsReducedWord L₁) (h2 : IsReducedWord L₂)
    (hmid : ∀ (p q : ι × Bool), L₁.getLast? = some p → L₂.head? = some q →
      ¬(p.1 = q.1 ∧ p.2 = !q.2)) : IsReducedWord (L₁ ++ L₂) := by
  induction L₁ with
  | nil => simpa using h2
  | cons p tl ih =>
    cases tl with
    | nil =>
      cases L₂ with
      | nil => trivial
      | cons q tl₂ =>
        rcases p with ⟨a, b⟩
        rcases q with ⟨c, d⟩
        exact ⟨hmid (a, b) (c, d) rfl rfl, h2⟩
    | cons r tl' =>
      rcases p with ⟨a, b⟩
      rcases r with ⟨c, d⟩
      refine ⟨h1.1, ih h1.2 fun p' q' hp' hq' ↦ hmid p' q' ?_ hq'⟩
      simpa using hp'

private lemma isReducedWord_append_left {ι : Type*} {L₁ L₂ : List (ι × Bool)}
    (h : IsReducedWord (L₁ ++ L₂)) : IsReducedWord L₁ := by
  induction L₁ with
  | nil => trivial
  | cons p tl ih =>
    cases tl with
    | nil => trivial
    | cons q tl' =>
      rcases p with ⟨a, b⟩
      rcases q with ⟨c, d⟩
      exact ⟨h.1, ih h.2⟩

private lemma isReducedWord_append_right {ι : Type*} {L₁ L₂ : List (ι × Bool)}
    (h : IsReducedWord (L₁ ++ L₂)) : IsReducedWord L₂ := by
  induction L₁ with
  | nil => simpa using h
  | cons p tl ih =>
    cases tl with
    | nil =>
      cases L₂ with
      | nil => trivial
      | cons q tl₂ => exact h.2
    | cons q tl' => exact ih h.2

private lemma isReducedWord_replicate_flatten {ι : Type*} {w : List (ι × Bool)}
    (hw : IsReducedWord w)
    (hcyc : ∀ (p q : ι × Bool), w.getLast? = some p → w.head? = some q →
      ¬(p.1 = q.1 ∧ p.2 = !q.2)) :
    ∀ n : ℕ, IsReducedWord (List.replicate n w).flatten
  | 0 => trivial
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons]
    refine isReducedWord_append hw (isReducedWord_replicate_flatten hw hcyc n) ?_
    intro p q hp hq
    cases n with
    | zero => simp at hq
    | succ m =>
      rw [List.replicate_succ, List.flatten_cons] at hq
      cases hw' : w with
      | nil => rw [hw'] at hp; simp at hp
      | cons hd tl =>
        rw [hw', List.cons_append] at hq
        exact hcyc p q hp (by simpa [hw'] using hq)

/-- Every free group `FreeGroup ι` is torsion-free. -/
theorem freeGroup_torsionFree {ι : Type*} (g : FreeGroup ι) (n : ℕ) (hn : n ≠ 0)
    (hgn : g ^ n = 1) : g = 1 := by
  classical
  suffices ∀ k : ℕ, ∀ x : FreeGroup ι, x.toWord.length ≤ k → x ^ n = 1 → x = 1 from
    this g.toWord.length g le_rfl hgn
  intro k
  induction k with
  | zero =>
    intro x hlen _
    have h0 : x.toWord = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact FreeGroup.toWord_eq_nil_iff.mp h0
  | succ k ih =>
    intro x hlen hxn
    by_cases hx1 : x = 1
    · exact hx1
    · have hwne : x.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hx1
      have hwred : IsReducedWord x.toWord := isReducedWord_of_reduce_eq (FreeGroup.reduce_toWord x)
      cases hcons : x.toWord with
      | nil => exact (hwne hcons).elim
      | cons hd tl =>
        cases hrev : tl.reverse with
        | nil =>
          have htl : tl = [] := List.reverse_eq_nil_iff.mp hrev
          subst htl
          have hcyc : ∀ p q : ι × Bool, x.toWord.getLast? = some p → x.toWord.head? = some q →
              ¬(p.1 = q.1 ∧ p.2 = !q.2) := by
            intro p q hp hq
            rw [hcons] at hp hq
            simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at hp hq
            subst hp; subst hq
            rintro ⟨_, hnot⟩
            cases hd.2 <;> simp at hnot
          have hflat := reduce_eq_of_isReducedWord (isReducedWord_replicate_flatten hwred hcyc n)
          have hpow := FreeGroup.toWord_pow x n
          rw [hxn, FreeGroup.toWord_one, hflat] at hpow
          cases n with
          | zero => exact (hn rfl).elim
          | succ m =>
            rw [List.replicate_succ, List.flatten_cons, hcons] at hpow
            simp at hpow
        | cons last rmid =>
          have htl_eq : tl = rmid.reverse ++ [last] := by
            have := congrArg List.reverse hrev
            simpa using this
          by_cases hmatch : last.1 = hd.1 ∧ last.2 = !hd.2
          · let m : List (ι × Bool) := rmid.reverse
            have hw_eq : x.toWord = [hd] ++ m ++ [last] := by
              rw [hcons, htl_eq]; simp [m]
            let a : FreeGroup ι := FreeGroup.mk [hd]
            let y : FreeGroup ι := FreeGroup.mk m
            have hlast_eq : FreeGroup.mk [last] = a⁻¹ := by
              have hinv : FreeGroup.mk [hd] * FreeGroup.mk [last] = 1 := by
                change FreeGroup.mk ([hd] ++ [last]) = FreeGroup.mk []
                rw [List.singleton_append]
                apply FreeGroup.Red.exact.mpr
                refine ⟨[], ?_, FreeGroup.Red.refl⟩
                have : last = (hd.1, !hd.2) := Prod.ext hmatch.1 hmatch.2
                rw [this]
                exact FreeGroup.Red.Step.cons_not.to_red
              exact eq_inv_of_mul_eq_one_right hinv
            have hx_conj : x = a * y * a⁻¹ := by
              rw [← FreeGroup.mk_toWord (x := x), hw_eq]
              rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hlast_eq]
            have hyn : y ^ n = 1 := by
              have hpow : x ^ n = a * y ^ n * a⁻¹ := by
                rw [hx_conj, conj_pow]
              rw [hxn] at hpow
              have h1 : a * y ^ n = a := by
                have := congrArg (· * a) hpow.symm
                simpa [mul_assoc] using this
              exact mul_left_cancel (h1.trans (mul_one a).symm)
            have hmred : IsReducedWord m := by
              have h1 : IsReducedWord ([hd] ++ m) :=
                isReducedWord_append_left (L₂ := [last]) (by simpa [hw_eq] using hwred)
              exact isReducedWord_append_right h1
            have hy_word : y.toWord = m := reduce_eq_of_isReducedWord hmred
            have hylen : y.toWord.length ≤ k := by
              rw [hy_word]
              have hwl : x.toWord.length = m.length + 2 := by
                rw [hw_eq]; simp
              omega
            have hy1 : y = 1 := ih y hylen hyn
            have hm_nil : m = [] := by
              rw [← hy_word, hy1, FreeGroup.toWord_one]
            rw [hm_nil, List.append_nil] at hw_eq
            have hbad : IsReducedWord [hd, last] := by
              have hw2 : x.toWord = [hd, last] := hw_eq
              rwa [hw2] at hwred
            rcases hd with ⟨a', b'⟩
            rcases last with ⟨c', d'⟩
            have hbd : b' = !d' := by
              have : d' = !b' := hmatch.2
              rw [this, Bool.not_not]
            exact (hbad.1 ⟨hmatch.1.symm, hbd⟩).elim
          · have hcyc : ∀ p q : ι × Bool, x.toWord.getLast? = some p → x.toWord.head? = some q →
                ¬(p.1 = q.1 ∧ p.2 = !q.2) := by
              intro p q hp hq
              have hp' : p = last := by
                rw [hcons, htl_eq, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
                  at hp
                simpa using hp.symm
              have hq' : q = hd := by
                rw [hcons] at hq
                simpa using hq.symm
              rw [hp', hq']
              exact hmatch
            have hflat := reduce_eq_of_isReducedWord (isReducedWord_replicate_flatten hwred hcyc n)
            have hpow := FreeGroup.toWord_pow x n
            rw [hxn, FreeGroup.toWord_one, hflat] at hpow
            cases n with
            | zero => exact (hn rfl).elim
            | succ m =>
              rw [List.replicate_succ, List.flatten_cons, hcons] at hpow
              simp at hpow

/-- Every free group on at least two generators is non-abelian. -/
theorem freeGroup_not_abelian {ι : Type*} [Nontrivial ι] :
    ∃ a b : FreeGroup ι, a * b ≠ b * a := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine ⟨FreeGroup.of i, FreeGroup.of j, fun h ↦ ?_⟩
  have hw := congrArg FreeGroup.toWord h
  have h1 : (FreeGroup.of i * FreeGroup.of j).toWord = [(i, true), (j, true)] := by
    rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, FreeGroup.toWord_of]
    simp [FreeGroup.reduce]
  have h2 : (FreeGroup.of j * FreeGroup.of i).toWord = [(j, true), (i, true)] := by
    rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, FreeGroup.toWord_of]
    simp [FreeGroup.reduce]
  rw [h1, h2] at hw
  exact hij (congrArg Prod.fst (List.cons.inj hw).1)

/-- A free group on a finite generating set is finitely generated. -/
theorem freeGroup_fg_of_finite {ι : Type*} [Finite ι] : Group.FG (FreeGroup ι) := by
  classical
  rw [Group.fg_iff]
  refine ⟨range FreeGroup.of, ?_, finite_range FreeGroup.of⟩
  rw [eq_top_iff]
  intro g _
  have hgen : ∀ x : FreeGroup ι, x ∈ Subgroup.closure (range FreeGroup.of) := fun x ↦ by
    induction x using FreeGroup.induction_on with
    | one => exact Subgroup.one_mem _
    | of i => exact Subgroup.subset_closure ⟨i, rfl⟩
    | inv_of i => exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, rfl⟩)
    | mul a b ha hb => exact Subgroup.mul_mem _ ha hb
  exact hgen g

/-- A free group on an infinite generating set is not finitely generated. -/
theorem freeGroup_not_fg_of_infinite {ι : Type*} [Infinite ι] : ¬Group.FG (FreeGroup ι) := by
  classical
  intro hfg
  rw [Group.fg_iff] at hfg
  obtain ⟨S, hSgen, hSfin⟩ := hfg
  let used : Set ι := ⋃ g ∈ S, (g.toWord.map Prod.fst).toFinset
  have hused_fin : used.Finite :=
    hSfin.biUnion fun g _ ↦ Finset.finite_toSet _
  obtain ⟨i₀, hi₀⟩ := hused_fin.exists_notMem
  let φ : FreeGroup ι →* Multiplicative ℤ :=
    FreeGroup.lift fun i ↦ if i = i₀ then Multiplicative.ofAdd (1 : ℤ) else 1
  have hSker : S ⊆ (φ.ker : Set (FreeGroup ι)) := by
    intro g hg
    change φ g = 1
    rw [← FreeGroup.mk_toWord (x := g)]
    have hnot : ∀ p ∈ g.toWord, p.1 ≠ i₀ := by
      intro p hp heq
      apply hi₀
      refine mem_biUnion hg ?_
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨p, hp, heq⟩
    generalize g.toWord = L at hnot ⊢
    induction L with
    | nil =>
      change φ 1 = 1
      exact map_one φ
    | cons p tl ih =>
      have hmk : FreeGroup.mk (p :: tl) = FreeGroup.mk [p] * FreeGroup.mk tl := rfl
      rw [hmk, map_mul, ih (fun q hq ↦ hnot q (List.mem_cons_of_mem p hq)), mul_one]
      have hpne : p.1 ≠ i₀ := hnot p List.mem_cons_self
      rcases p with ⟨j, b⟩
      cases b
      · have hmk' : FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ := rfl
        rw [hmk', map_inv]
        simp [φ, hpne]
      · have hmk' : FreeGroup.mk [(j, true)] = FreeGroup.of j := rfl
        rw [hmk']
        simp [φ, hpne]
  have htop : φ.ker = ⊤ := eq_top_iff.mpr (hSgen ▸ (Subgroup.closure_le φ.ker).mpr hSker)
  have h1 : φ (FreeGroup.of i₀) = 1 := by
    change FreeGroup.of i₀ ∈ φ.ker
    rw [htop]; trivial
  have hne : φ (FreeGroup.of i₀) = Multiplicative.ofAdd (1 : ℤ) := by simp [φ]
  rw [hne] at h1
  exact one_ne_zero (congrArg (fun z : Multiplicative ℤ ↦ Multiplicative.toAdd z) h1)

/-- The abelianization of `FreeGroup ι` is isomorphic to `Multiplicative (ι →₀ ℤ)`. -/
def freeGroupAbelianizationEquiv (ι : Type*) :
    Group.Abelianization (FreeGroup ι) ≃* Multiplicative (ι →₀ ℤ) := by
  let toFun : Group.Abelianization (FreeGroup ι) →* Multiplicative (ι →₀ ℤ) :=
    Group.Abelianization.lift
      (FreeGroup.lift fun i ↦ Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)))
  let invAdd : (ι →₀ ℤ) →+ Additive (Group.Abelianization (FreeGroup ι)) :=
    Finsupp.liftAddHom fun i ↦
      zmultiplesHom (Additive (Group.Abelianization (FreeGroup ι)))
        (Additive.ofMul (Group.Abelianization.of (FreeGroup.of i)))
  let invFun : Multiplicative (ι →₀ ℤ) →* Group.Abelianization (FreeGroup ι) :=
    { toFun := fun x ↦ Additive.toMul (invAdd (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun a b ↦ by simp }
  refine
    { toFun := toFun
      invFun := invFun
      map_mul' := toFun.map_mul
      left_inv := fun x ↦ by
        obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of (FreeGroup ι) x
        induction g using FreeGroup.induction_on with
        | one => simp [toFun, invFun]
        | of i =>
          have ht : toFun (Group.Abelianization.of (FreeGroup.of i)) =
              Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) := by simp [toFun]
          rw [ht]
          simp [invFun, invAdd]
        | inv_of i =>
          have h1 : Group.Abelianization.of (FreeGroup.of i)⁻¹ =
              (Group.Abelianization.of (FreeGroup.of i))⁻¹ := map_inv _ _
          have h2 : invFun (toFun (Group.Abelianization.of (FreeGroup.of i))) =
              Group.Abelianization.of (FreeGroup.of i) := by
            have ht : toFun (Group.Abelianization.of (FreeGroup.of i)) =
                Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) := by simp [toFun]
            rw [ht]
            simp [invFun, invAdd]
          rw [h1, map_inv, map_inv, h2]
        | mul a b iha ihb =>
          have h1 : Group.Abelianization.of (a * b) =
              Group.Abelianization.of a * Group.Abelianization.of b := map_mul _ _ _
          rw [h1, map_mul, map_mul, iha, ihb]
      right_inv := fun x ↦ by
        suffices h : ∀ f : ι →₀ ℤ,
            Multiplicative.toAdd (toFun (invFun (Multiplicative.ofAdd f))) = f by
          exact congrArg Multiplicative.ofAdd (h (Multiplicative.toAdd x))
        intro f
        induction f using Finsupp.induction_linear with
        | zero => simp [invFun]
        | add f₁ f₂ ih₁ ih₂ =>
          have h1 : Multiplicative.ofAdd (f₁ + f₂) =
              Multiplicative.ofAdd f₁ * Multiplicative.ofAdd f₂ := rfl
          rw [h1, map_mul, map_mul]
          change Multiplicative.toAdd (toFun (invFun (Multiplicative.ofAdd f₁))) +
            Multiplicative.toAdd (toFun (invFun (Multiplicative.ofAdd f₂))) = f₁ + f₂
          rw [ih₁, ih₂]
        | single i n =>
          have h1 : invFun (Multiplicative.ofAdd (Finsupp.single i n)) =
              (Group.Abelianization.of (FreeGroup.of i)) ^ n := by
            change Additive.toMul (invAdd (Finsupp.single i n)) = _
            simp [invAdd]
          rw [h1, map_zpow]
          have h2 : toFun (Group.Abelianization.of (FreeGroup.of i)) =
              Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) := by simp [toFun]
          rw [h2]
          change n • Finsupp.single i (1 : ℤ) = Finsupp.single i n
          simp }

/-- Multiplying a free-group element on the right by a generator either appends `(i, true)` or
cancels a trailing `(i, false)`. -/
private lemma freeGroup_mul_of_toWord {ι : Type*} [DecidableEq ι] (g : FreeGroup ι) (i : ι) :
    (g * FreeGroup.of i).toWord = g.toWord ++ [(i, true)] ∨
      g.toWord = (g * FreeGroup.of i).toWord ++ [(i, false)] := by
  have hred : IsReducedWord g.toWord := isReducedWord_of_reduce_eq (FreeGroup.reduce_toWord g)
  cases hrev : g.toWord.reverse with
  | nil =>
    have hnil : g.toWord = [] := List.reverse_eq_nil_iff.mp hrev
    have hg1 : g = 1 := FreeGroup.toWord_eq_nil_iff.mp hnil
    left; simp [hg1]
  | cons last rinit =>
    have hw : g.toWord = rinit.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    by_cases hlast : last = (i, false)
    · right
      have hstep : FreeGroup.Red.Step (g.toWord ++ [(i, true)]) rinit.reverse := by
        rw [hw, hlast, List.append_assoc]
        simpa using (FreeGroup.Red.Step.not (L₁ := rinit.reverse) (L₂ := []) (x := i) (b := false))
      have hinit_red : IsReducedWord rinit.reverse :=
        isReducedWord_append_left (L₂ := [last]) (hw ▸ hred)
      have hword : (g * FreeGroup.of i).toWord = rinit.reverse := by
        rw [FreeGroup.toWord_mul, FreeGroup.toWord_of,
          FreeGroup.reduce.Step.eq hstep, reduce_eq_of_isReducedWord hinit_red]
      rw [hword, hw, hlast]
    · left
      have hmid : ∀ p q : ι × Bool, g.toWord.getLast? = some p →
          [(i, true)].head? = some q → ¬(p.1 = q.1 ∧ p.2 = !q.2) := by
        intro p q hp hq
        have hp' : p = last := by rw [hw] at hp; simpa using hp.symm
        have hq' : q = (i, true) := by simpa using hq.symm
        rw [hp', hq']
        rintro ⟨h1, h2⟩
        exact hlast (Prod.ext h1 (by simpa using h2))
      have happ_red : IsReducedWord (g.toWord ++ [(i, true)]) :=
        isReducedWord_append hred trivial hmid
      rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, reduce_eq_of_isReducedWord happ_red]

end FreeGroupHelpers

/-! ### Part 2: `Bouquet ι` — CW-wedge of circles `⋁_{i : ι} S¹` -/

/-- The CW-bouquet (wedge) of circles indexed by `ι`: `center` is the central wedge point and
`pt i r` (`r ∈ (0, 1)`) is the interior point at parameter `r` on petal `i`. -/
inductive Bouquet (ι : Type*) : Type _
  | center : Bouquet ι
  | pt (i : ι) (r : Set.Ioo (0 : ℝ) 1) : Bouquet ι

/-- The figure-eight space `S¹ ∨ S¹ = Bouquet Bool`. -/
abbrev FigureEight : Type := Bouquet Bool

/-- The uncountable CW-bouquet of circles `⋁_{α : ω₁} S¹ = Bouquet OmegaOne`. -/
abbrev UncountableBouquet : Type := Bouquet OmegaOne

namespace Bouquet

variable {ι : Type*}

/-- The characteristic petal map `I → Bouquet ι` sending `0, 1 ↦ center` and `t ∈ (0, 1)` to
`pt i t`. -/
def petal (i : ι) (t : I) : Bouquet ι :=
  if h : 0 < t.val ∧ t.val < 1 then pt i ⟨t.val, h.1, h.2⟩ else center

/-- Petal map sends `0` to `center`. -/
lemma petal_zero (i : ι) : petal i 0 = center := by
  simp [petal]

/-- Petal map sends `1` to `center`. -/
lemma petal_one (i : ι) : petal i 1 = center := by
  simp [petal]

/-- Petal map on the open unit interval `(0, 1)`. -/
lemma petal_of_mem_Ioo (i : ι) {t : I} (h0 : 0 < t.val) (h1 : t.val < 1) :
    petal i t = pt i ⟨t.val, h0, h1⟩ := by
  unfold petal; exact dite_eq_left ⟨h0, h1⟩

/-- Petal map sends endpoints outside `(0, 1)` to `center`. -/
lemma petal_of_not_mem_Ioo (i : ι) {t : I} (h : ¬(0 < t.val ∧ t.val < 1)) :
    petal i t = center := by
  unfold petal; exact dite_eq_right h

/-- The midpoint `pt i (1/2)` of petal `i`. -/
def midpoint (i : ι) : Bouquet ι := pt i ⟨1 / 2, by norm_num, by norm_num⟩

/-- Petal map sends `1/2` to `midpoint i`. -/
lemma petal_half (i : ι) : petal i ⟨1 / 2, by norm_num, by norm_num⟩ = midpoint i := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  exact petal_of_mem_Ioo i h0 h1

/-- The CW (weak) topology on `Bouquet ι` coinduced by all petal maps `petal i : I → Bouquet ι`. -/
instance instTopologicalSpace : TopologicalSpace (Bouquet ι) :=
  ⨆ i : ι, TopologicalSpace.coinduced (petal i) inferInstance

/-- A set in `Bouquet ι` is open iff its preimage under every `petal i` is open in `I`. -/
lemma isOpen_iff (U : Set (Bouquet ι)) :
    IsOpen U ↔ ∀ i : ι, IsOpen (petal i ⁻¹' U) := by
  simp [isOpen_iSup_iff, isOpen_coinduced]

/-- A set in `Bouquet ι` is closed iff its preimage under every `petal i` is closed in `I`. -/
lemma isClosed_iff (F : Set (Bouquet ι)) :
    IsClosed F ↔ ∀ i : ι, IsClosed (petal i ⁻¹' F) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

/-- Each petal characteristic map `petal i : I → Bouquet ι` is continuous. -/
lemma continuous_petal (i : ι) : Continuous (petal i) := by
  rw [continuous_def]
  intro U hU
  exact (isOpen_iff U).mp hU i

/-- A map out of `Bouquet ι` is continuous iff its composition with every `petal i` is continuous.
-/
lemma continuous_iff {Z : Type*} [TopologicalSpace Z] (f : Bouquet ι → Z) :
    Continuous f ↔ ∀ i : ι, Continuous (f ∘ petal i) := by
  constructor
  · intro hf i; exact hf.comp (continuous_petal i)
  · intro hf
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff]
    intro i
    exact (hf i).isOpen_preimage U hU

/-- The open petal `{pt i r | r ∈ (0, 1)}`. -/
def openPetal (i : ι) : Set (Bouquet ι) := {x | ∃ r, x = pt i r}

/-- Each open petal `openPetal i` is open in `Bouquet ι`. -/
lemma isOpen_openPetal (i : ι) : IsOpen (openPetal i) := by
  classical
  rw [isOpen_iff]
  intro j
  by_cases hj : j = i
  · subst hj
    have heq : petal j ⁻¹' openPetal j = {t : I | 0 < t.val ∧ t.val < 1} := by
      ext t
      simp only [mem_preimage, openPetal, mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr⟩
        by_contra hnot
        rw [petal_of_not_mem_Ioo j hnot] at hr
        exact nomatch hr
      · rintro ⟨h0, h1⟩
        exact ⟨⟨t.val, h0, h1⟩, petal_of_mem_Ioo j h0 h1⟩
    rw [heq]
    exact (isOpen_Ioi.preimage continuous_subtype_val).inter
      (isOpen_Iio.preimage continuous_subtype_val)
  · have heq : petal j ⁻¹' openPetal i = ∅ := by
      ext t
      simp only [mem_preimage, openPetal, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_exists]
      intro r hr
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [petal_of_mem_Ioo j ht.1 ht.2] at hr
        exact hj (pt.injEq .. |>.mp hr).1
      · rw [petal_of_not_mem_Ioo j ht] at hr
        exact nomatch hr
    rw [heq]
    exact isOpen_empty

/-- Star neighbourhood around `center` with per-petal radii `δ : ι → ℝ`. -/
def starNbhd (δ : ι → ℝ) : Set (Bouquet ι) :=
  {x | match x with
    | center => True
    | pt i r => r.val < δ i ∨ 1 - δ i < r.val}

/-- Every star neighbourhood with strictly positive radii is open in `Bouquet ι`. -/
lemma isOpen_starNbhd {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) : IsOpen (starNbhd δ) := by
  rw [isOpen_iff]
  intro i
  have heq : petal i ⁻¹' starNbhd δ = {t : I | t.val < δ i ∨ 1 - δ i < t.val} := by
    ext t
    simp only [mem_preimage, starNbhd, mem_ofPred_eq]
    by_cases ht : 0 < t.val ∧ t.val < 1
    · simp [petal, ht]
    · simp only [petal, ht, ↓reduceDIte, true_iff]
      rcases eq_or_lt_of_le t.property.1 with h0 | h0
      · left; linarith [hδ i]
      · right
        have h1 : t.val = 1 := le_antisymm t.property.2 (not_lt.mp fun hlt ↦ ht ⟨h0, hlt⟩)
        linarith [hδ i]
  rw [heq]
  exact (isOpen_Iio.preimage continuous_subtype_val).union
    (isOpen_Ioi.preimage continuous_subtype_val)

/-- Every open neighbourhood of `center` in `Bouquet ι` contains a `starNbhd δ`. -/
lemma exists_starNbhd_subset {U : Set (Bouquet ι)} (hUo : IsOpen U) (hc : center ∈ U) :
    ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ starNbhd δ ⊆ U := by
  have h1 : ∀ i : ι, ∃ d : ℝ, 0 < d ∧
      ∀ t : I, (t.val < d ∨ 1 - d < t.val) → petal i t ∈ U := fun i ↦ by
    have hopen : IsOpen (petal i ⁻¹' U) := (isOpen_iff U).mp hUo i
    have h0 : (0 : I) ∈ petal i ⁻¹' U := by simpa [petal_zero] using hc
    have h1 : (1 : I) ∈ petal i ⁻¹' U := by simpa [petal_one] using hc
    obtain ⟨d₀, hd₀pos, hball₀⟩ := Metric.isOpen_iff.mp hopen 0 h0
    obtain ⟨d₁, hd₁pos, hball₁⟩ := Metric.isOpen_iff.mp hopen 1 h1
    refine ⟨min d₀ d₁, lt_min hd₀pos hd₁pos, fun t ht ↦ ?_⟩
    rcases ht with hlt | hgt
    · apply hball₀
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |t.val - 0| < d₀
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    · apply hball₁
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |t.val - 1| < d₁
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
      have : 1 - t.val < min d₀ d₁ := by linarith
      exact lt_of_lt_of_le this (min_le_right _ _)
  choose δ hδpos hδsub using h1
  refine ⟨δ, hδpos, fun x hx ↦ ?_⟩
  cases x with
  | center => exact hc
  | pt i r =>
    have hsp : petal i ⟨r.val, r.property.1.le, r.property.2.le⟩ = pt i r :=
      petal_of_mem_Ioo i r.property.1 r.property.2
    rw [← hsp]
    exact hδsub i _ hx

/-- Retraction of `Bouquet ι` onto `Circle` along petal `i₀`, collapsing all other petals to `1`. -/
def retractCircle (i₀ : ι) : Bouquet ι → Circle
  | center => 1
  | pt i r =>
    letI := Classical.decEq ι
    if i = i₀ then Circle.exp (2 * Real.pi * r.val) else 1

/-- `retractCircle i₀` maps petal `i₀` via `t ↦ exp(2πt)`. -/
lemma retractCircle_petal_self (i₀ : ι) (t : I) :
    retractCircle i₀ (petal i₀ t) = Circle.exp (2 * Real.pi * t.val) := by
  classical
  by_cases ht : 0 < t.val ∧ t.val < 1
  · simp [petal, ht, retractCircle]
  · simp only [petal, ht, ↓reduceDIte, retractCircle]
    rcases eq_or_lt_of_le t.property.1 with h0 | h0
    · rw [← h0, mul_zero, Circle.exp_zero]
    · have h1 : t.val = 1 := le_antisymm t.property.2 (not_lt.mp fun hlt ↦ ht ⟨h0, hlt⟩)
      rw [h1, mul_one]
      have hper : Circle.exp (0 + 2 * Real.pi) = Circle.exp 0 := Circle.periodic_exp 0
      rw [zero_add, Circle.exp_zero] at hper
      exact hper.symm

/-- `retractCircle i₀` collapses every other petal `i ≠ i₀` to `1 : Circle`. -/
lemma retractCircle_petal_ne {i₀ i : ι} (h : i ≠ i₀) (t : I) :
    retractCircle i₀ (petal i t) = 1 := by
  classical
  by_cases ht : 0 < t.val ∧ t.val < 1
  · rw [petal_of_mem_Ioo i ht.1 ht.2]; simp [retractCircle, h]
  · rw [petal_of_not_mem_Ioo i ht]; rfl

/-- `retractCircle i₀ : Bouquet ι → Circle` is continuous. -/
lemma continuous_retractCircle (i₀ : ι) : Continuous (retractCircle i₀) := by
  classical
  rw [continuous_iff]
  intro i
  by_cases hi : i = i₀
  · subst hi
    have hfun : retractCircle i ∘ petal i = fun t : I ↦ Circle.exp (2 * Real.pi * t.val) :=
      funext (retractCircle_petal_self i)
    rw [hfun]
    fun_prop
  · have hfun : retractCircle i₀ ∘ petal i = fun _ ↦ 1 := funext (retractCircle_petal_ne hi)
    rw [hfun]
    exact continuous_const

private lemma circle_exp_two_pi_ne_one {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Circle.exp (2 * Real.pi * r) ≠ 1 := by
  intro heq
  rw [← Circle.exp_zero, Circle.exp_eq_exp] at heq
  obtain ⟨m, hm⟩ := heq
  rw [zero_add] at hm
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrm : r = (m : ℝ) := by
    have : 2 * Real.pi * r = 2 * Real.pi * (m : ℝ) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  rw [hrm] at h0 h1
  have hm0 : (0 : ℤ) < m := Int.cast_pos.mp h0
  have hm1 : m < (1 : ℤ) := Int.cast_lt.mp (by simpa using h1)
  omega

private lemma circle_exp_two_pi_injOn :
    InjOn (fun r : ℝ ↦ Circle.exp (2 * Real.pi * r)) (Ioo 0 1) := by
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Circle.exp_eq_exp] at heq
  obtain ⟨m, hm⟩ := heq
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiff : r₁ - r₂ = (m : ℝ) := by
    have : 2 * Real.pi * (r₁ - r₂) = 2 * Real.pi * (m : ℝ) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hlt1 : (m : ℝ) < 1 := by linarith [hr₁.2, hr₂.1]
  have hgt : (-1 : ℝ) < (m : ℝ) := by linarith [hr₁.1, hr₂.2]
  have hm1 : m < 1 := Int.cast_lt.mp (by simpa using hlt1)
  have hm2 : -1 < m := Int.cast_lt.mp (by simpa using hgt)
  have hm0 : m = 0 := by omega
  subst hm0
  simp only [Int.cast_zero] at hdiff
  linarith

/-- The quotient map `I → Circle` sending `t ↦ Circle.exp (2πt)`. -/
def unitToCircle (t : I) : Circle := Circle.exp (2 * Real.pi * t.val)

/-- `unitToCircle : I → Circle` is continuous. -/
lemma continuous_unitToCircle : Continuous unitToCircle := by
  unfold unitToCircle; fun_prop

/-- `unitToCircle : I → Circle` is surjective. -/
lemma surjective_unitToCircle : Surjective unitToCircle := by
  intro z
  let θ : ℝ := Complex.arg z
  have hlo : -Real.pi < θ := Complex.neg_pi_lt_arg z
  have hhi : θ ≤ Real.pi := Complex.arg_le_pi z
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  by_cases hθ : 0 ≤ θ
  · let t : I := ⟨θ / (2 * Real.pi), div_nonneg hθ (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
    refine ⟨t, ?_⟩
    simp only [unitToCircle, t]
    have hmul : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := mul_div_cancel₀ θ (by positivity)
    rw [hmul]
    exact Circle.exp_arg z
  · let t : I := ⟨(θ + 2 * Real.pi) / (2 * Real.pi),
      div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
    refine ⟨t, ?_⟩
    simp only [unitToCircle, t]
    have hmul : 2 * Real.pi * ((θ + 2 * Real.pi) / (2 * Real.pi)) = θ + 2 * Real.pi :=
      mul_div_cancel₀ _ (by positivity)
    rw [hmul, Circle.periodic_exp θ]
    exact Circle.exp_arg z

/-- `unitToCircle : I → Circle` is a quotient map. -/
lemma isQuotientMap_unitToCircle : IsQuotientMap unitToCircle :=
  continuous_unitToCircle.isClosedMap.isQuotientMap continuous_unitToCircle surjective_unitToCircle

/-- Two points of `I` have the same image under `unitToCircle` iff they are equal or `{0, 1}`. -/
lemma unitToCircle_eq_iff {t₁ t₂ : I} :
    unitToCircle t₁ = unitToCircle t₂ ↔
      t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
  constructor
  · intro heq
    rw [unitToCircle, unitToCircle, Circle.exp_eq_exp] at heq
    obtain ⟨m, hm⟩ := heq
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hdiff : t₁.val - t₂.val = (m : ℝ) := by
      have : 2 * Real.pi * (t₁.val - t₂.val) = 2 * Real.pi * (m : ℝ) := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have hle1 : (m : ℝ) ≤ 1 := by linarith [t₁.property.2, t₂.property.1]
    have hge : (-1 : ℝ) ≤ (m : ℝ) := by linarith [t₁.property.1, t₂.property.2]
    have hm1 : m ≤ 1 := Int.cast_le.mp (by simpa using hle1)
    have hm2 : -1 ≤ m := Int.cast_le.mp (by simpa using hge)
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left
      simp only [Int.cast_neg, Int.cast_one] at hdiff
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · change t₁.val = 0; linarith [t₁.property.1, t₂.property.2]
      · change t₂.val = 1; linarith [t₁.property.1, t₂.property.2]
    · left
      simp only [Int.cast_zero] at hdiff
      exact Subtype.ext (by linarith)
    · right; right
      simp only [Int.cast_one] at hdiff
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · change t₁.val = 1; linarith [t₁.property.2, t₂.property.1]
      · change t₂.val = 0; linarith [t₁.property.2, t₂.property.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp [unitToCircle]
    · simp [unitToCircle]

/-- Inclusion of `Circle` onto petal `i₀` of `Bouquet ι`, sending `1 ↦ center`. -/
def petalCircle (i₀ : ι) (z : Circle) : Bouquet ι :=
  petal i₀ (surjInv surjective_unitToCircle z)

/-- `petalCircle i₀ ∘ unitToCircle = petal i₀`. -/
lemma petalCircle_unitToCircle (i₀ : ι) (t : I) :
    petalCircle i₀ (unitToCircle t) = petal i₀ t := by
  have heq : unitToCircle (surjInv surjective_unitToCircle (unitToCircle t)) = unitToCircle t :=
    surjInv_eq surjective_unitToCircle (unitToCircle t)
  rcases unitToCircle_eq_iff.mp heq with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [petalCircle, h]
  · dsimp only [petalCircle]; rw [h1, h2, petal_zero, petal_one]
  · dsimp only [petalCircle]; rw [h1, h2, petal_zero, petal_one]

/-- `petalCircle i₀ : Circle → Bouquet ι` is continuous. -/
lemma continuous_petalCircle (i₀ : ι) : Continuous (petalCircle i₀) := by
  rw [isQuotientMap_unitToCircle.continuous_iff]
  have hfun : petalCircle i₀ ∘ unitToCircle = petal i₀ := funext (petalCircle_unitToCircle i₀)
  rw [hfun]
  exact continuous_petal i₀

/-- `retractCircle i₀` is a left inverse to `petalCircle i₀`. -/
lemma retractCircle_petalCircle_self (i₀ : ι) (z : Circle) :
    retractCircle i₀ (petalCircle i₀ z) = z := by
  obtain ⟨t, rfl⟩ := surjective_unitToCircle z
  rw [petalCircle_unitToCircle, retractCircle_petal_self]
  rfl

/-- `retractCircle i₀` collapses every other petal `petalCircle i` (`i ≠ i₀`) to `1`. -/
lemma retractCircle_petalCircle_ne {i₀ i : ι} (h : i ≠ i₀) (z : Circle) :
    retractCircle i₀ (petalCircle i z) = 1 := by
  obtain ⟨t, rfl⟩ := surjective_unitToCircle z
  rw [petalCircle_unitToCircle, retractCircle_petal_ne h]

/-- `Bouquet ι` is Hausdorff: separated by `retractCircle i`. -/
instance instT2Space : T2Space (Bouquet ι) := by
  classical
  refine T2Space.of_injective_continuous (f := fun x : Bouquet ι ↦ fun i : ι ↦ retractCircle i x)
    ?_ (continuous_pi continuous_retractCircle)
  intro x y hxy
  cases x with
  | center =>
    cases y with
    | center => rfl
    | pt j r =>
      have := congrFun hxy j
      simp only [retractCircle, ↓reduceIte] at this
      exact (circle_exp_two_pi_ne_one r.property.1 r.property.2 this.symm).elim
  | pt i r =>
    cases y with
    | center =>
      have := congrFun hxy i
      simp only [retractCircle, ↓reduceIte] at this
      exact (circle_exp_two_pi_ne_one r.property.1 r.property.2 this).elim
    | pt j s =>
      by_cases hij : i = j
      · subst hij
        have := congrFun hxy i
        simp only [retractCircle, ↓reduceIte] at this
        have hr : r.val = s.val := circle_exp_two_pi_injOn r.property s.property this
        exact congrArg (pt i) (Subtype.ext hr)
      · have := congrFun hxy i
        simp only [retractCircle, ↓reduceIte, Ne.symm hij] at this
        exact (circle_exp_two_pi_ne_one r.property.1 r.property.2 this).elim

/-- `Bouquet ι` is nonempty. -/
instance instNonempty : Nonempty (Bouquet ι) := ⟨center⟩

/-- `Bouquet ι` is nontrivial whenever `ι` is nonempty. -/
theorem nontrivial [Nonempty ι] : Nontrivial (Bouquet ι) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨⟨center, midpoint i, by simp [midpoint]⟩⟩

/-- `Bouquet ι` is path-connected. -/
instance instPathConnectedSpace : PathConnectedSpace (Bouquet ι) := by
  refine ⟨⟨center⟩, fun x y ↦ ?_⟩
  have hjoin : ∀ z : Bouquet ι, Joined center z := fun z ↦ by
    cases z with
    | center => exact Joined.refl center
    | pt i r =>
      refine ⟨{
        toFun := fun s ↦ petal i ⟨s.val * r.val,
          mul_nonneg s.property.1 r.property.1.le,
          (mul_le_of_le_one_left r.property.1.le s.property.2).trans r.property.2.le⟩
        continuous_toFun := (continuous_petal i).comp
          ((continuous_subtype_val.mul continuous_const).subtype_mk _)
        source' := by
          have h0 : (⟨((0 : I) : ℝ) * r.val,
              mul_nonneg (0 : I).property.1 r.property.1.le,
              (mul_le_of_le_one_left r.property.1.le (0 : I).property.2).trans
                r.property.2.le⟩ : I) = 0 := Subtype.ext (zero_mul _)
          change petal i _ = center
          rw [h0, petal_zero]
        target' := by
          have h1 : (⟨((1 : I) : ℝ) * r.val,
              mul_nonneg (1 : I).property.1 r.property.1.le,
              (mul_le_of_le_one_left r.property.1.le (1 : I).property.2).trans
                r.property.2.le⟩ : I) = ⟨r.val, r.property.1.le, r.property.2.le⟩ :=
            Subtype.ext (one_mul _)
          change petal i _ = pt i r
          rw [h1, petal_of_mem_Ioo i r.property.1 r.property.2]
      }⟩
  exact (hjoin x).symm.trans (hjoin y)

/-- `Bouquet ι` is compact whenever `ι` is finite. -/
theorem compactSpace [Finite ι] : CompactSpace (Bouquet ι) := by
  rw [← isCompact_univ_iff]
  have huniv : (Set.univ : Set (Bouquet ι)) = {center} ∪ ⋃ i : ι, range (petal i) := by
    ext x
    simp only [mem_univ, mem_union, mem_singleton_iff, mem_iUnion, mem_range, true_iff]
    cases x with
    | center => exact Or.inl rfl
    | pt i r =>
      right
      exact ⟨i, ⟨r.val, r.property.1.le, r.property.2.le⟩,
        petal_of_mem_Ioo i r.property.1 r.property.2⟩
  rw [huniv]
  exact isCompact_singleton.union (isCompact_iUnion fun i ↦ isCompact_range (continuous_petal i))

/-- `Bouquet ι` is locally compact whenever `ι` is finite. -/
theorem locallyCompactSpace [Finite ι] : LocallyCompactSpace (Bouquet ι) := by
  have := compactSpace (ι := ι)
  infer_instance

/-- 0-cell characteristic map for `Bouquet ι` (`center`). -/
private def bouquetCWMap0 : PartialEquiv (Fin 0 → ℝ) (Bouquet ι) where
  toFun := fun _ ↦ center
  invFun := fun _ ↦ Fin.elim0
  source := Metric.ball 0 1
  target := {center}
  map_source' := fun _ _ ↦ rfl
  map_target' := fun _ _ ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have : Fin.elim0 = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
    rw [this, norm_zero]; exact zero_lt_one
  left_inv' := fun _ _ ↦ by ext i; exact i.elim0
  right_inv' := fun _ hx ↦ hx.symm

/-- 1-cell characteristic map for petal `i` of `Bouquet ι`. -/
private def bouquetCWMap1 [DecidableEq ι] (i : ι) : PartialEquiv (Fin 1 → ℝ) (Bouquet ι) where
  toFun := fun v ↦ petal i (Set.projIcc (0 : ℝ) 1 zero_le_one ((v 0 + 1) / 2))
  invFun := fun x ↦ match x with
    | center => fun _ ↦ 0
    | pt j r => if j = i then fun _ ↦ 2 * r.val - 1 else fun _ ↦ 0
  source := Metric.ball 0 1
  target := openPetal i
  map_source' := fun v hv ↦ by
    have hv0 : |v 0| < 1 := by
      have := Metric.mem_ball.mp hv
      rw [dist_zero_right] at this
      exact lt_of_le_of_lt (norm_le_pi_norm v 0) this
    rcases abs_lt.mp hv0 with ⟨h1, h2⟩
    have hmem : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h0 : 0 < (v 0 + 1) / 2 := by linarith
    have hlt1 : (v 0 + 1) / 2 < 1 := by linarith
    refine ⟨⟨(v 0 + 1) / 2, h0, hlt1⟩, ?_⟩
    simp only [Set.projIcc_of_mem zero_le_one hmem]
    exact petal_of_mem_Ioo i h0 hlt1
  map_target' := fun x ⟨r, hxr⟩ ↦ by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
    intro _
    rw [hxr]
    simp only [↓reduceIte]
    exact abs_lt.mpr ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
  left_inv' := fun v hv ↦ by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hv0 : |v 0| < 1 := by
      have := Metric.mem_ball.mp hv
      rw [dist_zero_right] at this
      exact lt_of_le_of_lt (norm_le_pi_norm v 0) this
    rcases abs_lt.mp hv0 with ⟨h1, h2⟩
    have hmem : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h0 : 0 < (v 0 + 1) / 2 := by linarith
    have hlt1 : (v 0 + 1) / 2 < 1 := by linarith
    have hto : petal i (Set.projIcc (0 : ℝ) 1 zero_le_one ((v 0 + 1) / 2)) =
        pt i ⟨(v 0 + 1) / 2, h0, hlt1⟩ := by
      simp only [Set.projIcc_of_mem zero_le_one hmem]
      exact petal_of_mem_Ioo i h0 hlt1
    rw [hto]
    simp only [↓reduceIte]
    ring
  right_inv' := fun x ⟨r, hxr⟩ ↦ by
    rw [hxr]
    simp only [↓reduceIte]
    have heq : ((2 * r.val - 1) + 1) / 2 = r.val := by ring
    have hmem : r.val ∈ Icc (0 : ℝ) 1 := ⟨r.property.1.le, r.property.2.le⟩
    rw [heq, Set.projIcc_of_mem zero_le_one hmem]
    exact petal_of_mem_Ioo i r.property.1 r.property.2

/-- `Bouquet ι` is a CW-complex with one 0-cell `{center}` and `ι`-many 1-cells `openPetal i`. -/
theorem cwComplexSpace : CWComplexSpace (Bouquet ι) := by
  classical
  refine ⟨inferInstance, ⟨?_⟩⟩
  let Cell : ℕ → Type _
    | 0 => PUnit
    | 1 => ι
    | _ + 2 => PEmpty
  let map0 : PUnit → PartialEquiv (Fin 0 → ℝ) (Bouquet ι) := fun _ ↦ bouquetCWMap0
  let map1 : ι → PartialEquiv (Fin 1 → ℝ) (Bouquet ι) := bouquetCWMap1
  let to1 (i : ι) (v : Fin 1 → ℝ) : Bouquet ι := (map1 i) v
  let inv1 (i : ι) (x : Bouquet ι) : Fin 1 → ℝ := (map1 i).symm x
  let mapCell : (n : ℕ) → Cell n → PartialEquiv (Fin n → ℝ) (Bouquet ι)
    | 0 => map0
    | 1 => map1
    | _ + 2 => fun c ↦ c.elim
  have hclosed1 : ∀ i : ι, map1 i '' Metric.closedBall 0 1 = range (petal i) := fun i ↦ by
    ext x
    constructor
    · rintro ⟨v, _, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨fun _ ↦ 2 * t.val - 1, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro _
        exact abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
      · change petal i (Set.projIcc (0 : ℝ) 1 zero_le_one (((2 * t.val - 1) + 1) / 2)) = petal i t
        have heq : ((2 * t.val - 1) + 1) / 2 = t.val := by ring
        simp only [heq, Set.projIcc_of_mem zero_le_one t.property]
  exact Topology.CWComplex.mk
    (cell := Cell)
    (map := mapCell)
    (source_eq := fun n c ↦ by cases n with
      | zero => rfl
      | succ n => cases n with | zero => rfl | succ n => exact c.elim)
    (continuousOn := fun n c ↦ by cases n with
      | zero => exact continuousOn_const
      | succ n => cases n with
        | zero =>
          exact ((continuous_petal c).comp (continuous_projIcc.comp
            (((continuous_apply 0).add continuous_const).div_const 2))).continuousOn
        | succ n => exact c.elim)
    (continuousOn_symm := fun n c ↦ by cases n with
      | zero => exact continuousOn_const
      | succ n => cases n with
        | zero =>
          change ContinuousOn (inv1 c) (openPetal c)
          rw [continuousOn_open_iff (isOpen_openPetal c)]
          intro W hWo
          rw [isOpen_iff]
          intro j
          by_cases hj : j = c
          · subst hj
            have heq : petal j ⁻¹' (openPetal j ∩ inv1 j ⁻¹' W) =
                {t : I | 0 < t.val ∧ t.val < 1} ∩
                  (fun t : I ↦ (fun _ : Fin 1 ↦ 2 * t.val - 1)) ⁻¹' W := by
              ext t
              simp only [mem_preimage, mem_inter_iff, openPetal, mem_ofPred_eq]
              constructor
              · rintro ⟨⟨r, hr⟩, hW⟩
                by_cases ht : 0 < t.val ∧ t.val < 1
                · rw [petal_of_mem_Ioo j ht.1 ht.2] at hW
                  exact ⟨ht, by simpa [inv1, map1, bouquetCWMap1] using hW⟩
                · rw [petal_of_not_mem_Ioo j ht] at hr
                  exact nomatch hr
              · rintro ⟨⟨h0, h1⟩, hW⟩
                rw [petal_of_mem_Ioo j h0 h1]
                exact ⟨⟨⟨t.val, h0, h1⟩, rfl⟩, by simpa [inv1, map1, bouquetCWMap1] using hW⟩
            rw [heq]
            exact ((isOpen_Ioi.preimage continuous_subtype_val).inter
              (isOpen_Iio.preimage continuous_subtype_val)).inter
              (hWo.preimage (continuous_pi fun _ ↦
                (continuous_const.mul continuous_subtype_val).sub continuous_const))
          · have heq : petal j ⁻¹' (openPetal c ∩ inv1 c ⁻¹' W) = ∅ := by
              ext t
              simp only [mem_preimage, mem_inter_iff, openPetal, mem_ofPred_eq,
                mem_empty_iff_false, iff_false]
              rintro ⟨⟨r, hr⟩, _⟩
              by_cases ht : 0 < t.val ∧ t.val < 1
              · rw [petal_of_mem_Ioo j ht.1 ht.2] at hr
                exact hj (pt.injEq .. |>.mp hr).1
              · rw [petal_of_not_mem_Ioo j ht] at hr
                exact nomatch hr
            rw [heq]
            exact isOpen_empty
        | succ n => exact c.elim)
    (pairwiseDisjoint' := by
      rintro ⟨n₁, c₁⟩ _ ⟨n₂, c₂⟩ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro x ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hx₂⟩
      cases n₁ with
      | zero =>
        cases n₂ with
        | zero => exact hne (by cases c₁; cases c₂; rfl)
        | succ n₂ =>
          cases n₂ with
          | zero =>
            obtain ⟨r, hr⟩ := (map1 c₂).map_source hv₂
            have hEq : map1 c₂ v₂ = center := hx₂
            rw [hr] at hEq
            exact nomatch hEq
          | succ _ => exact c₂.elim
      | succ n₁ =>
        cases n₁ with
        | zero =>
          obtain ⟨r₁, hr₁⟩ := (map1 c₁).map_source hv₁
          cases n₂ with
          | zero =>
            have hEq : center = map1 c₁ v₁ := hx₂
            rw [hr₁] at hEq
            exact nomatch hEq
          | succ n₂ =>
            cases n₂ with
            | zero =>
              obtain ⟨r₂, hr₂⟩ := (map1 c₂).map_source hv₂
              have hEq : map1 c₂ v₂ = map1 c₁ v₁ := hx₂
              rw [hr₁, hr₂] at hEq
              simp only [pt.injEq] at hEq
              exact hne (by rw [hEq.1])
            | succ _ => exact c₂.elim
        | succ _ => exact c₁.elim)
    (mapsTo' := fun n c ↦ by
      cases n with
      | zero =>
        refine ⟨fun _ ↦ ∅, fun v hv ↦ ?_⟩
        have hnorm : ‖v‖ = 1 := by rw [Metric.mem_sphere, dist_zero_right] at hv; exact hv
        have h0 : ‖v‖ = 0 := by simp [Pi.norm_def]
        linarith
      | succ n =>
        cases n with
        | zero =>
          let J : (m : ℕ) → Finset (Cell m)
            | 0 => {PUnit.unit}
            | _ + 1 => ∅
          refine ⟨J, fun v hv ↦ ?_⟩
          have hnorm : ‖v‖ = 1 := by rw [Metric.mem_sphere, dist_zero_right] at hv; exact hv
          have hv0 : |v 0| = 1 := by
            have hu : (Finset.univ : Finset (Fin 1)) = {0} := rfl
            have : ‖v‖ = |v 0| := by
              rw [Pi.norm_def, hu, Finset.sup_singleton]; simp
            rw [← this, hnorm]
          refine Set.mem_iUnion₂.mpr ⟨0, zero_lt_one, Set.mem_iUnion₂.mpr ⟨PUnit.unit, by simp [J],
            Fin.elim0, by
              rw [Metric.mem_closedBall, dist_zero_right]
              have : Fin.elim0 = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
              rw [this, norm_zero]; exact zero_le_one, ?_⟩⟩
          change center = petal c (Set.projIcc (0 : ℝ) 1 zero_le_one ((v 0 + 1) / 2))
          rcases (abs_eq zero_le_one).mp hv0 with hpos | hneg
          · have h1 : (v 0 + 1) / 2 = 1 := by linarith
            rw [h1, Set.projIcc_right zero_le_one]; exact (petal_one c).symm
          · have h0 : (v 0 + 1) / 2 = 0 := by linarith
            rw [h0, Set.projIcc_left zero_le_one]; exact (petal_zero c).symm
        | succ _ => exact c.elim)
    (closed' := fun A _ hA ↦ by
      rw [isClosed_iff]
      intro i
      have h1 : IsClosed (A ∩ range (petal i)) := by rw [← hclosed1 i]; exact hA 1 i
      have heq : petal i ⁻¹' A = petal i ⁻¹' (A ∩ range (petal i)) := by ext t; simp
      rw [heq]
      exact h1.preimage (continuous_petal i))
    (union' := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases x with
      | center =>
        refine ⟨0, PUnit.unit, Fin.elim0, ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have : Fin.elim0 = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
        rw [this, norm_zero]; exact zero_le_one
      | pt i r =>
        refine ⟨1, i, fun _ ↦ 2 * r.val - 1, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          intro _
          exact abs_le.mpr ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
        · change petal i (Set.projIcc (0 : ℝ) 1 zero_le_one (((2 * r.val - 1) + 1) / 2)) = pt i r
          have heq : ((2 * r.val - 1) + 1) / 2 = r.val := by ring
          have hmem : r.val ∈ Icc (0 : ℝ) 1 := ⟨r.property.1.le, r.property.2.le⟩
          rw [heq, Set.projIcc_of_mem zero_le_one hmem]
          exact petal_of_mem_Ioo i (t := ⟨r.val, r.property.1.le, r.property.2.le⟩)
            r.property.1 r.property.2)

/-- Helper for `coveringDimLe_one`: refine an open cover on a single petal away from `center`. -/
private lemma coveringDimLe_one_petal {m : ℕ} (U : Fin m → Set (Bouquet ι))
    (hUo : ∀ j, IsOpen (U j))
    (hcov : (⋃ j, U j) = Set.univ) (j₀ : Fin m) {δ : ι → ℝ} (hδpos : ∀ i, 0 < δ i)
    (hδsub : starNbhd δ ⊆ U j₀) (i : ι) :
    let δ' := min (δ i / 2) (1 / 4)
    ∃ V : Fin m → Set (Ioo (0 : ℝ) 1),
      (∀ j, IsOpen (V j)) ∧
      (∀ j, (fun r : Ioo (0 : ℝ) 1 ↦ pt i r) '' V j ⊆ U j) ∧
      (∀ r : Ioo (0 : ℝ) 1, (4 / 5 : ℝ) * δ' ≤ r.val → r.val ≤ 1 - (4 / 5 : ℝ) * δ' →
        ∃ j, r ∈ V j) ∧
      (∀ r : Ioo (0 : ℝ) 1, {j : Fin m | r ∈ V j}.ncard ≤ 2) ∧
      (∀ j (r : Ioo (0 : ℝ) 1), j ≠ j₀ → r ∈ V j →
        (4 / 5 : ℝ) * δ' < r.val ∧ r.val < 1 - (4 / 5 : ℝ) * δ') ∧
      (∀ j (r : Ioo (0 : ℝ) 1), r ∈ V j →
        (3 / 4 : ℝ) * δ' < r.val ∧ r.val < 1 - (3 / 4 : ℝ) * δ') := by
  classical
  dsimp only
  let δ' : ℝ := min (δ i / 2) (1 / 4)
  have hδ'pos : 0 < δ' := lt_min (half_pos (hδpos i)) (by norm_num)
  have hδ'lt : δ' < δ i := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hδpos i))
  have hδ'le : δ' ≤ 1 / 4 := min_le_right _ _
  let a : ℝ := (3 / 4 : ℝ) * δ'
  let b : ℝ := (4 / 5 : ℝ) * δ'
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb_lt : b < δ i := by dsimp [b]; linarith
  have hba : b < 1 - b := by dsimp [b]; linarith
  have h12a : 0 < 1 - 2 * a := by dsimp [a]; linarith
  let emb : I → Ioo (0 : ℝ) 1 := fun t ↦
    ⟨a + (1 - 2 * a) * t.val, by nlinarith [t.property.1], by nlinarith [t.property.2]⟩
  have hemb : Continuous emb :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  let f : I → Bouquet ι := fun t ↦ pt i (emb t)
  have hf : Continuous f := by
    have hfun : f = fun t ↦ petal i ⟨(emb t).val, (emb t).property.1.le, (emb t).property.2.le⟩ :=
      funext fun t ↦ (petal_of_mem_Ioo i (t := ⟨(emb t).val, (emb t).property.1.le,
        (emb t).property.2.le⟩) (emb t).property.1 (emb t).property.2).symm
    rw [hfun]
    exact (continuous_petal i).comp ((continuous_subtype_val.comp hemb).subtype_mk _)
  let U' (j : Fin m) : Set I :=
    if j = j₀ then f ⁻¹' U j
    else (f ⁻¹' U j) ∩ {t : I | b < (emb t).val ∧ (emb t).val < 1 - b}
  have hU'o : ∀ j, IsOpen (U' j) := fun j ↦ by
    dsimp only [U']
    split_ifs
    · exact (hUo j).preimage hf
    · exact ((hUo j).preimage hf).inter
        ((isOpen_Ioi.preimage (continuous_subtype_val.comp hemb)).inter
          (isOpen_Iio.preimage (continuous_subtype_val.comp hemb)))
  have hU'cov : (⋃ j, U' j) = Set.univ := by
    ext t
    simp only [mem_univ, iff_true]
    by_cases htb : (emb t).val ≤ b ∨ 1 - b ≤ (emb t).val
    · refine mem_iUnion.mpr ⟨j₀, ?_⟩
      simp only [U', ↓reduceIte, mem_preimage]
      apply hδsub
      change (emb t).val < δ i ∨ 1 - δ i < (emb t).val
      rcases htb with h1 | h2
      · left; linarith
      · right; linarith
    · push Not at htb
      have hft : f t ∈ ⋃ j, U j := hcov ▸ mem_univ (f t)
      obtain ⟨j, hj⟩ := mem_iUnion.mp hft
      refine mem_iUnion.mpr ⟨j, ?_⟩
      dsimp only [U']
      split_ifs
      · exact hj
      · exact ⟨hj, htb⟩
  have hdimI : CoveringDimLe I 1 := PolishSpaces.unitInterval_dimAtMostOne.out
  obtain ⟨W, hWo, hWsub, hWcov, hWord⟩ := hdimI m U' hU'o hU'cov
  let invI : Ioo (0 : ℝ) 1 → I :=
    fun r ↦ Set.projIcc 0 1 zero_le_one ((r.val - a) / (1 - 2 * a))
  have hinvI : Continuous invI :=
    continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)
  have hemb_inv : ∀ r : Ioo (0 : ℝ) 1, a ≤ r.val → r.val ≤ 1 - a → emb (invI r) = r :=
    fun r hlo hhi ↦ by
      apply Subtype.ext
      have hmem : (r.val - a) / (1 - 2 * a) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) h12a.le, (div_le_one h12a).mpr (by linarith)⟩
      change a + (1 - 2 * a) * (Set.projIcc 0 1 zero_le_one ((r.val - a) / (1 - 2 * a)) : ℝ) = r.val
      rw [Set.projIcc_of_mem zero_le_one hmem, mul_div_cancel₀ _ h12a.ne']
      ring
  let V (j : Fin m) : Set (Ioo (0 : ℝ) 1) :=
    {r | a < r.val ∧ r.val < 1 - a} ∩ (invI ⁻¹' W j)
  refine ⟨V, fun j ↦ ((isOpen_Ioi.preimage continuous_subtype_val).inter
      (isOpen_Iio.preimage continuous_subtype_val)).inter ((hWo j).preimage hinvI),
    ?_, ?_, ?_, ?_, fun _ _ hr ↦ hr.1⟩
  · rintro j _ ⟨r, ⟨⟨hlo, hhi⟩, hrW⟩, rfl⟩
    have hf_eq : f (invI r) = pt i r := by simp [f, hemb_inv r hlo.le hhi.le]
    have hmem := hWsub j hrW
    dsimp only [U'] at hmem
    split_ifs at hmem
    · simpa [hf_eq] using hmem
    · simpa [hf_eq] using hmem.1
  · intro r hlo hhi
    have hmem : invI r ∈ ⋃ j, W j := hWcov ▸ mem_univ (invI r)
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    have hlo' : b ≤ r.val := hlo
    have hhi' : r.val ≤ 1 - b := hhi
    exact ⟨j, ⟨lt_of_lt_of_le hab hlo', lt_of_le_of_lt hhi' (by linarith)⟩, hj⟩
  · intro r
    refine le_trans (Set.ncard_le_ncard (fun j hj ↦ hj.2) (Set.toFinite _)) (hWord (invI r))
  · intro j r hne ⟨⟨hlo, hhi⟩, hrW⟩
    have hmem := hWsub j hrW
    simp only [U', hne, ↓reduceIte, mem_inter_iff, mem_ofPred_eq] at hmem
    rw [hemb_inv r hlo.le hhi.le] at hmem
    exact hmem.2

/-- `Bouquet ι` has covering dimension at most 1. -/
theorem coveringDimLe_one : CoveringDimLe (Bouquet ι) 1 := by
  classical
  intro m U hUo hcov
  have hc : (center : Bouquet ι) ∈ ⋃ j, U j := hcov ▸ mem_univ _
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hc
  obtain ⟨δ, hδpos, hδsub⟩ := exists_starNbhd_subset (hUo j₀) hj₀
  let δ' (i : ι) : ℝ := min (δ i / 2) (1 / 4)
  have hδ'pos : ∀ i, 0 < δ' i := fun i ↦ lt_min (half_pos (hδpos i)) (by norm_num)
  have hδ'lt : ∀ i, δ' i < δ i := fun i ↦ lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hδpos i))
  have hδ'le : ∀ i, δ' i ≤ 1 / 4 := fun i ↦ min_le_right _ _
  choose Vf hVfo hVfsub hVfcov hVford hVfne hVfgt using
    fun i ↦ coveringDimLe_one_petal U hUo hcov j₀ hδpos hδsub i
  let W (j : Fin m) : Set (Bouquet ι) :=
    (if j = j₀ then starNbhd (fun i ↦ (4 / 5 : ℝ) * δ' i) else ∅) ∪
      ⋃ i : ι, (fun r : Ioo (0 : ℝ) 1 ↦ pt i r) '' Vf i j
  have hWo : ∀ j, IsOpen (W j) := fun j ↦ by
    refine IsOpen.union ?_ ?_
    · split_ifs
      · exact isOpen_starNbhd fun i ↦ by linarith [hδ'pos i]
      · exact isOpen_empty
    · rw [isOpen_iff]
      intro i
      let a : ℝ := (3 / 4 : ℝ) * δ' i
      have ha0 : 0 < a := by dsimp [a]; linarith [hδ'pos i]
      have ha1 : a < 1 - a := by dsimp [a]; linarith [hδ'le i]
      let g : I → Ioo (0 : ℝ) 1 := fun t ↦
        ⟨min (max t.val a) (1 - a),
          lt_min (lt_of_lt_of_le ha0 (le_max_right _ _)) (by dsimp [a]; linarith [hδ'le i]),
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      have hg : Continuous g :=
        ((continuous_subtype_val.max continuous_const).min continuous_const).subtype_mk _
      have heq : petal i ⁻¹'
          (⋃ k : ι, (fun r : Ioo (0 : ℝ) 1 ↦ pt k r) '' Vf k j) =
          {t : I | a < t.val ∧ t.val < 1 - a} ∩ (g ⁻¹' Vf i j) := by
        ext t
        simp only [mem_preimage, mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨k, r, hr, hsp⟩
          by_cases ht : 0 < t.val ∧ t.val < 1
          · rw [petal_of_mem_Ioo i ht.1 ht.2] at hsp
            simp only [pt.injEq] at hsp
            rcases hsp with ⟨rfl, hr_eq⟩
            have hgt := hVfgt k j r hr
            have hval : r.val = t.val := congrArg Subtype.val hr_eq
            refine ⟨⟨hval ▸ hgt.1, hval ▸ hgt.2⟩, ?_⟩
            have hg_eq : g t = r := Subtype.ext (by
              change min (max t.val a) (1 - a) = r.val
              rw [max_eq_left (hval ▸ hgt.1.le), min_eq_left (hval ▸ hgt.2.le), hval])
            rwa [hg_eq]
          · rw [petal_of_not_mem_Ioo i ht] at hsp
            exact nomatch hsp
        · rintro ⟨⟨hlo, hhi⟩, hmem⟩
          have h0 : 0 < t.val := lt_trans ha0 hlo
          have h1 : t.val < 1 := lt_trans hhi (by linarith)
          have hg_eq : g t = ⟨t.val, h0, h1⟩ := Subtype.ext (by
            change min (max t.val a) (1 - a) = t.val
            rw [max_eq_left hlo.le, min_eq_left hhi.le])
          rw [hg_eq] at hmem
          exact ⟨i, ⟨t.val, h0, h1⟩, hmem, (petal_of_mem_Ioo i h0 h1).symm⟩
      rw [heq]
      exact ((isOpen_Ioi.preimage continuous_subtype_val).inter
        (isOpen_Iio.preimage continuous_subtype_val)).inter ((hVfo i j).preimage hg)
  refine ⟨W, hWo, ?_, ?_, ?_⟩
  · intro j x hx
    rcases hx with hx1 | hx2
    · by_cases hj : j = j₀
      · subst hj
        simp only [↓reduceIte] at hx1
        apply hδsub
        cases x with
        | center => trivial
        | pt i r =>
          rcases hx1 with h1 | h2
          · left; linarith [hδ'lt i, hδ'pos i]
          · right; linarith [hδ'lt i, hδ'pos i]
      · simp [hj] at hx1
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx2
      exact hVfsub i j hi
  · ext x
    simp only [mem_univ, iff_true]
    cases x with
    | center => exact mem_iUnion.mpr ⟨j₀, Or.inl (by simp [starNbhd])⟩
    | pt i r =>
      by_cases hstar : r.val < (4 / 5 : ℝ) * δ' i ∨ 1 - (4 / 5 : ℝ) * δ' i < r.val
      · exact mem_iUnion.mpr ⟨j₀, Or.inl (by simpa [starNbhd] using hstar)⟩
      · push Not at hstar
        obtain ⟨j, hj⟩ := hVfcov i r hstar.1 hstar.2
        exact mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨i, r, hj, rfl⟩)⟩
  · intro x
    cases x with
    | center =>
      refine le_trans (Set.ncard_le_ncard (t := {j₀}) (fun j hj ↦ ?_) (Set.finite_singleton j₀)) ?_
      · rw [mem_singleton_iff]
        by_contra hne
        rcases hj with h1 | h2
        · simp [hne] at h1
        · obtain ⟨i, hi⟩ := mem_iUnion.mp h2
          obtain ⟨r, _, hEq⟩ := hi
          exact nomatch hEq
      · simp
    | pt i r =>
      by_cases hstar : r.val ≤ (4 / 5 : ℝ) * δ' i ∨ 1 - (4 / 5 : ℝ) * δ' i ≤ r.val
      · refine le_trans
          (Set.ncard_le_ncard (t := {j₀}) (fun j hj ↦ ?_) (Set.finite_singleton j₀)) ?_
        · rw [mem_singleton_iff]
          by_contra hne
          rcases hj with h1 | h2
          · simp [hne] at h1
          · obtain ⟨k, hk⟩ := mem_iUnion.mp h2
            obtain ⟨s, hs, hEq⟩ := hk
            simp only [pt.injEq] at hEq
            rcases hEq with ⟨rfl, rfl⟩
            have hne_bd := hVfne k j s hne hs
            rcases hstar with h1 | h2
            · linarith [hne_bd.1]
            · linarith [hne_bd.2]
        · simp
      · push Not at hstar
        refine le_trans (Set.ncard_le_ncard (t := {j | r ∈ Vf i j}) (fun j hj ↦ ?_)
            (Set.toFinite _)) (hVford i r)
        rcases hj with h1 | h2
        · exfalso
          split_ifs at h1
          · rcases h1 with hlt | hgt <;> linarith
          · exact h1
        · obtain ⟨k, hk⟩ := mem_iUnion.mp h2
          obtain ⟨s, hs, hEq⟩ := hk
          simp only [pt.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact hs

/-- `Bouquet ι` has dimension at most one (`DimAtMostOneSpace`). -/
theorem dimAtMostOneSpace : DimAtMostOneSpace (Bouquet ι) := ⟨coveringDimLe_one⟩

/-- `Bouquet ι` is finite-dimensional. -/
theorem finiteDimensionalSpace : FiniteDimensionalSpace (Bouquet ι) := ⟨1, coveringDimLe_one⟩

/-- Every compact subset of `Bouquet ι` meets only finitely many open petals. -/
theorem isCompact_finite_petals {K : Set (Bouquet ι)} (hK : IsCompact K) :
    {i : ι | ∃ r : Ioo (0 : ℝ) 1, pt i r ∈ K}.Finite := by
  classical
  let S : Set ι := {i : ι | ∃ r : Ioo (0 : ℝ) 1, pt i r ∈ K}
  choose rf hrf using fun i : S ↦ i.property
  let D : Set (Bouquet ι) := range fun i : S ↦ pt i.val (rf i)
  have hD_closed : ∀ T : Set (Bouquet ι), T ⊆ D → IsClosed T := fun T hT ↦ by
    rw [isClosed_iff]
    intro i
    have hsub : (petal i ⁻¹' T).Subsingleton := fun t₁ ht₁ t₂ ht₂ ↦ by
      obtain ⟨j₁, hj₁⟩ := hT ht₁
      obtain ⟨j₂, hj₂⟩ := hT ht₂
      have h1 : 0 < t₁.val ∧ t₁.val < 1 := by
        by_contra h
        rw [petal_of_not_mem_Ioo i h] at hj₁
        exact nomatch hj₁
      have h2 : 0 < t₂.val ∧ t₂.val < 1 := by
        by_contra h
        rw [petal_of_not_mem_Ioo i h] at hj₂
        exact nomatch hj₂
      rw [petal_of_mem_Ioo i h1.1 h1.2] at hj₁
      rw [petal_of_mem_Ioo i h2.1 h2.2] at hj₂
      simp only [pt.injEq] at hj₁ hj₂
      have hji : j₁ = j₂ := Subtype.ext (hj₁.1.trans hj₂.1.symm)
      subst hji
      exact Subtype.ext (congrArg (fun r : Ioo (0 : ℝ) 1 ↦ r.val) (hj₁.2.symm.trans hj₂.2))
    exact hsub.finite.isClosed
  have hD_cmp : IsCompact D := hK.of_isClosed_subset (hD_closed D subset_rfl)
    (range_subset_iff.mpr hrf)
  have hcov : D ⊆ ⋃ i : S, (D \ {pt i.val (rf i)})ᶜ := fun y hy ↦ by
    obtain ⟨i, rfl⟩ := hy
    exact mem_iUnion.mpr ⟨i, fun h ↦ h.2 rfl⟩
  obtain ⟨F, hF⟩ := hD_cmp.elim_finite_subcover (fun i : S ↦ (D \ {pt i.val (rf i)})ᶜ)
    (fun i ↦ (hD_closed _ sdiff_subset).isOpen_compl) hcov
  have hS_eq : (Set.univ : Set S) ⊆ (F : Set S) := fun i _ ↦ by
    have hmem := hF (mem_range_self i)
    simp only [mem_iUnion] at hmem
    obtain ⟨j, hjF, hnot⟩ := hmem
    have heq : pt i.val (rf i) = pt j.val (rf j) := by
      by_contra hne; exact hnot ⟨mem_range_self i, hne⟩
    simp only [pt.injEq] at heq
    have hij : i = j := Subtype.ext heq.1
    exact hij ▸ hjF
  have hfinS : (Set.univ : Set S).Finite := F.finite_toSet.subset hS_eq
  have : Finite S := Set.finite_univ_iff.mp hfinS
  exact Set.toFinite S

/-- When `ι` is infinite, `Bouquet ι` is not locally compact. -/
theorem not_locallyCompactSpace [Infinite ι] : ¬LocallyCompactSpace (Bouquet ι) := by
  intro _
  obtain ⟨K, hKcmp, hKmem⟩ := exists_compact_mem_nhds (center : Bouquet ι)
  obtain ⟨U, hUK, hUo, hcU⟩ := _root_.mem_nhds_iff.mp hKmem
  obtain ⟨δ, hδpos, hδsub⟩ := exists_starNbhd_subset hUo hcU
  obtain ⟨i, hi⟩ := (isCompact_finite_petals hKcmp).exists_notMem
  apply hi
  let r : Ioo (0 : ℝ) 1 :=
    ⟨min (δ i / 2) (1 / 2), lt_min (half_pos (hδpos i)) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  refine ⟨r, hUK (hδsub (Or.inl ?_))⟩
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hδpos i))

/-- When `ι` is infinite, `Bouquet ι` is not compact. -/
theorem not_compactSpace [Infinite ι] : ¬CompactSpace (Bouquet ι) := fun _ ↦
  not_locallyCompactSpace (ι := ι) inferInstance

/-- `Bouquet ι` is separable whenever `ι` is countable. -/
theorem separableSpace [Countable ι] : SeparableSpace (Bouquet ι) := by
  by_cases hemp : IsEmpty ι
  · refine ⟨{center}, countable_singleton _, ?_⟩
    rw [dense_iff_inter_open]
    intro U _ ⟨x, hx⟩
    cases x with
    | center => exact ⟨center, hx, rfl⟩
    | pt i _ => exact (hemp.false i).elim
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨i₀⟩ := hemp
    let f : ι × {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1} → Bouquet ι :=
      fun p ↦ petal p.1 ⟨(p.2.val : ℝ), p.2.property.1, p.2.property.2⟩
    refine ⟨range f, countable_range f, ?_⟩
    rw [dense_iff_inter_open]
    intro U hUo ⟨x, hx⟩
    cases x with
    | center =>
      refine ⟨f (i₀, ⟨0, by norm_num, by norm_num⟩), ?_, ⟨_, rfl⟩⟩
      simpa [f, petal_zero] using hx
    | pt i r =>
      have hopen : IsOpen (petal i ⁻¹' U) := (isOpen_iff U).mp hUo i
      let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
      have hmem : rI ∈ petal i ⁻¹' U := by
        have hpeq : petal i rI = pt i r := petal_of_mem_Ioo i (t := rI) r.property.1 r.property.2
        rwa [mem_preimage, hpeq]
      obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen rI hmem
      have hlo : max (0 : ℝ) (r.val - ε / 2) < r.val := max_lt r.property.1 (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
      have hq0 : (0 : ℝ) ≤ q := le_trans (le_max_left _ _) hq1.le
      have hq_le1 : (q : ℝ) ≤ 1 := hq2.le.trans r.property.2.le
      refine ⟨f (i, ⟨q, hq0, hq_le1⟩), hball ?_, ⟨_, rfl⟩⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : r.val - ε / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- `UncountableBouquet` is not separable: it has `ω₁` pairwise disjoint nonempty open petals. -/
theorem not_separableSpace_uncountableBouquet : ¬SeparableSpace UncountableBouquet := by
  intro ⟨D, hDcnt, hDdense⟩
  have hpick : ∀ α : OmegaOne, ∃ x ∈ D, ∃ r : Ioo (0 : ℝ) 1, x = pt α r := fun α ↦ by
    have hne : (openPetal α).Nonempty := ⟨midpoint α, ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩⟩
    obtain ⟨x, hxU, hxD⟩ := hDdense.inter_open_nonempty _ (isOpen_openPetal α) hne
    exact ⟨x, hxD, hxU⟩
  choose g hgD hgU using hpick
  have hinj : Injective g := fun α β h ↦ by
    obtain ⟨r₁, hr₁⟩ := hgU α
    obtain ⟨r₂, hr₂⟩ := hgU β
    have hpt : pt α r₁ = pt β r₂ := hr₁.symm.trans (h.trans hr₂)
    exact (pt.injEq .. |>.mp hpt).1
  have hcnt : Countable OmegaOne := by
    have : Countable D := hDcnt.to_subtype
    exact Function.Injective.countable (f := fun α ↦ (⟨g α, hgD α⟩ : D))
      fun α β h ↦ hinj (congrArg Subtype.val h)
  exact not_countable_iff.mpr OmegaOne.instUncountable hcnt

end Bouquet

/-! ### Part 3: Universal cover `CayleyTree ι → Bouquet ι` -/

/-- The Cayley tree of `FreeGroup ι`: vertices are elements `g : FreeGroup ι`, and open edges are
indexed by `(g, i)` joining `g` to `g * FreeGroup.of i`. -/
inductive CayleyTree (ι : Type*) : Type _
  | vertex (g : FreeGroup ι) : CayleyTree ι
  | edgePt (g : FreeGroup ι) (i : ι) (r : Set.Ioo (0 : ℝ) 1) : CayleyTree ι

namespace CayleyTree

variable {ι : Type*}

/-- Characteristic map of the edge `(g, i)` from vertex `g` (`t = 0`) to `g * FreeGroup.of i`
(`t = 1`). -/
def edge (g : FreeGroup ι) (i : ι) (t : I) : CayleyTree ι :=
  if h0 : t.val = 0 then vertex g
  else if h1 : t.val = 1 then vertex (g * FreeGroup.of i)
  else edgePt g i ⟨t.val, lt_of_le_of_ne t.property.1 (Ne.symm h0),
    lt_of_le_of_ne t.property.2 h1⟩

/-- Edge `edge g i` starts at `vertex g`. -/
lemma edge_zero (g : FreeGroup ι) (i : ι) : edge g i 0 = vertex g := by
  simp [edge]

/-- Edge `edge g i` ends at `vertex (g * FreeGroup.of i)`. -/
lemma edge_one (g : FreeGroup ι) (i : ι) : edge g i 1 = vertex (g * FreeGroup.of i) := by
  simp [edge]

/-- Edge `edge g i` on the open interval `(0, 1)`. -/
lemma edge_of_mem_Ioo (g : FreeGroup ι) (i : ι) {t : I} (h0 : 0 < t.val) (h1 : t.val < 1) :
    edge g i t = edgePt g i ⟨t.val, h0, h1⟩ := by
  simp [edge, h0.ne', h1.ne]

/-- The CW (weak) topology on `CayleyTree ι` coinduced by all edge maps `edge g i`. -/
instance instTopologicalSpace : TopologicalSpace (CayleyTree ι) :=
  ⨆ p : FreeGroup ι × ι, TopologicalSpace.coinduced (edge p.1 p.2) inferInstance

/-- A set in `CayleyTree ι` is open iff its preimage under every `edge g i` is open in `I`. -/
lemma isOpen_iff (U : Set (CayleyTree ι)) :
    IsOpen U ↔ ∀ (g : FreeGroup ι) (i : ι), IsOpen (edge g i ⁻¹' U) := by
  simp [isOpen_iSup_iff, isOpen_coinduced, Prod.forall]

/-- Every edge characteristic map `edge g i : I → CayleyTree ι` is continuous. -/
lemma continuous_edge (g : FreeGroup ι) (i : ι) : Continuous (edge g i) := by
  rw [continuous_def]
  intro U hU
  exact (isOpen_iff U).mp hU g i

/-- A map out of `CayleyTree ι` is continuous iff its composition with every `edge g i` is
continuous. -/
lemma continuous_iff {Z : Type*} [TopologicalSpace Z] (f : CayleyTree ι → Z) :
    Continuous f ↔ ∀ (g : FreeGroup ι) (i : ι), Continuous (f ∘ edge g i) := by
  constructor
  · intro hf g i; exact hf.comp (continuous_edge g i)
  · intro hf
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff]
    intro g i
    exact (hf g i).isOpen_preimage U hU

/-- Left deck-transformation action of `FreeGroup ι` on `CayleyTree ι`. -/
instance instMulAction : MulAction (FreeGroup ι) (CayleyTree ι) where
  smul h
    | vertex g => vertex (h * g)
    | edgePt g i r => edgePt (h * g) i r
  one_smul x := by
    cases x <;> simp [HSMul.hSMul, SMul.smul]
  mul_smul h₁ h₂ x := by
    cases x <;> simp [HSMul.hSMul, SMul.smul, mul_assoc]

/-- Deck action on a vertex of `CayleyTree ι`. -/
lemma smul_vertex (h g : FreeGroup ι) : h • vertex g = vertex (h * g) := rfl

/-- Deck action on an interior edge point of `CayleyTree ι`. -/
lemma smul_edgePt (h g : FreeGroup ι) (i : ι) (r : Ioo (0 : ℝ) 1) :
    h • edgePt g i r = edgePt (h * g) i r := rfl

/-- Deck action maps `edge g i` to `edge (h * g) i`. -/
lemma smul_edge (h g : FreeGroup ι) (i : ι) (t : I) :
    h • edge g i t = edge (h * g) i t := by
  by_cases h0 : t.val = 0
  · simp [edge, h0, smul_vertex]
  · by_cases h1 : t.val = 1
    · simp [edge, h1, smul_vertex, mul_assoc]
    · simp [edge, h0, h1, smul_edgePt]

/-- Each deck transformation of `CayleyTree ι` is continuous. -/
instance instContinuousConstSMul : ContinuousConstSMul (FreeGroup ι) (CayleyTree ι) := by
  refine ⟨fun h ↦ ?_⟩
  rw [continuous_iff]
  intro g i
  have hfun : (fun x : CayleyTree ι ↦ h • x) ∘ edge g i = edge (h * g) i :=
    funext (smul_edge h g i)
  rw [hfun]
  exact continuous_edge (h * g) i

/-- The covering projection `CayleyTree ι → Bouquet ι`. -/
def proj : CayleyTree ι → Bouquet ι
  | vertex _ => Bouquet.center
  | edgePt _ i r => Bouquet.pt i r

/-- `proj` maps `edge g i` to `Bouquet.petal i`. -/
lemma proj_edge (g : FreeGroup ι) (i : ι) (t : I) :
    proj (edge g i t) = Bouquet.petal i t := by
  by_cases h0 : t.val = 0
  · have ht : t = 0 := Subtype.ext h0
    subst ht; simp [edge_zero, proj, Bouquet.petal_zero]
  · by_cases h1 : t.val = 1
    · have ht : t = 1 := Subtype.ext h1
      subst ht; simp [edge_one, proj, Bouquet.petal_one]
    · have ht0 : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm h0)
      have ht1 : t.val < 1 := lt_of_le_of_ne t.property.2 h1
      simp [edge_of_mem_Ioo g i ht0 ht1, proj, Bouquet.petal_of_mem_Ioo i ht0 ht1]

private lemma freeGroup_of_ne_one (i : ι) : FreeGroup.of i ≠ 1 := by
  classical
  intro h
  have := congrArg FreeGroup.toWord h
  simp at this

/-- Open neighbourhood of a vertex `g` in `CayleyTree ι` whose `FreeGroup ι`-translates are
pairwise disjoint. -/
private def vertexStar (g : FreeGroup ι) : Set (CayleyTree ι) :=
  {x | x = vertex g ∨
    (∃ (i : ι) (r : Ioo (0 : ℝ) 1), r.val < 1 / 3 ∧ x = edgePt g i r) ∨
    (∃ (i : ι) (r : Ioo (0 : ℝ) 1), 2 / 3 < r.val ∧
      x = edgePt (g * (FreeGroup.of i)⁻¹) i r)}

private lemma isOpen_vertexStar (g : FreeGroup ι) : IsOpen (vertexStar g) := by
  classical
  rw [isOpen_iff]
  intro g' i
  by_cases h1 : g' = g
  · subst h1
    have hne1 : g' * FreeGroup.of i ≠ g' := fun h ↦
      freeGroup_of_ne_one i (mul_left_cancel (h.trans (mul_one g').symm))
    have hne2 : g' ≠ g' * (FreeGroup.of i)⁻¹ := fun h ↦
      freeGroup_of_ne_one i (inv_eq_one.mp (mul_left_cancel (h.symm.trans (mul_one g').symm)))
    have heq : edge g' i ⁻¹' vertexStar g' = {t : I | t.val < 1 / 3} := by
      ext t
      simp only [mem_preimage, vertexStar, mem_ofPred_eq]
      constructor
      · intro ht
        by_cases h0 : t.val = 0
        · linarith
        · by_cases ht1 : t.val = 1
          · simp [edge, ht1, hne1] at ht
          · simp only [edge, h0, ht1, ↓reduceDIte, reduceCtorEq, edgePt.injEq, false_or] at ht
            rcases ht with ⟨j, r, hr, _, rfl, hr_eq⟩ | ⟨j, r, _, hgg, rfl, _⟩
            · have : t.val = r.val := congrArg Subtype.val hr_eq
              linarith
            · exact (hne2 hgg).elim
      · intro hlt
        by_cases h0 : t.val = 0
        · left; simp [edge, h0]
        · right; left
          have ht0 : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm h0)
          have ht1 : t.val < 1 := by linarith
          exact ⟨i, ⟨t.val, ht0, ht1⟩, hlt, edge_of_mem_Ioo g' i ht0 ht1⟩
    rw [heq]
    exact isOpen_Iio.preimage continuous_subtype_val
  · by_cases h2 : g' = g * (FreeGroup.of i)⁻¹
    · subst h2
      have heq : edge (g * (FreeGroup.of i)⁻¹) i ⁻¹' vertexStar g = {t : I | 2 / 3 < t.val} := by
        ext t
        simp only [mem_preimage, vertexStar, mem_ofPred_eq]
        constructor
        · intro ht
          by_cases h0 : t.val = 0
          · simp [edge, h0, h1] at ht
          · by_cases ht1 : t.val = 1
            · linarith
            · simp only [edge, h0, ht1, ↓reduceDIte, reduceCtorEq, edgePt.injEq, false_or] at ht
              rcases ht with ⟨j, r, _, hgg, _, _⟩ | ⟨j, r, hr, _, _, hr_eq⟩
              · exact (h1 hgg).elim
              · have : t.val = r.val := congrArg Subtype.val hr_eq
                linarith
        · intro hgt
          by_cases ht1 : t.val = 1
          · left
            have : t = 1 := Subtype.ext ht1
            subst this; simp [edge_one]
          · right; right
            have ht0 : 0 < t.val := by linarith
            have ht1' : t.val < 1 := lt_of_le_of_ne t.property.2 ht1
            exact ⟨i, ⟨t.val, ht0, ht1'⟩, hgt,
              edge_of_mem_Ioo (g * (FreeGroup.of i)⁻¹) i ht0 ht1'⟩
      rw [heq]
      exact isOpen_Ioi.preimage continuous_subtype_val
    · have hne1 : g' * FreeGroup.of i ≠ g := fun h ↦ h2 (eq_mul_inv_of_mul_eq h)
      have heq : edge g' i ⁻¹' vertexStar g = ∅ := by
        ext t
        simp only [mem_preimage, vertexStar, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        by_cases h0 : t.val = 0
        · simp [edge, h0, h1]
        · by_cases ht1 : t.val = 1
          · simp [edge, ht1, hne1]
          · rintro (hc | ⟨j, r, _, heq⟩ | ⟨j, r, _, heq⟩)
            · simp [edge, h0, ht1] at hc
            · simp only [edge, h0, ht1, ↓reduceDIte, edgePt.injEq] at heq
              exact h1 heq.1
            · simp only [edge, h0, ht1, ↓reduceDIte, edgePt.injEq] at heq
              rcases heq with ⟨hgg, rfl, _⟩
              exact h2 hgg
      rw [heq]
      exact isOpen_empty

/-- `proj : CayleyTree ι → Bouquet ι` is a quotient covering map with deck group `FreeGroup ι`. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap (proj (ι := ι)) (FreeGroup ι) := by
  classical
  refine
    { surjective := fun x ↦ by
        cases x with
        | center => exact ⟨vertex 1, rfl⟩
        | pt i r => exact ⟨edgePt 1 i r, rfl⟩
      eq_coinduced := by
        apply TopologicalSpace.ext
        funext U
        exact propext <| by
          rw [isOpen_coinduced, Bouquet.isOpen_iff, isOpen_iff]
          have hcomp : ∀ (g : FreeGroup ι) (i : ι),
              edge g i ⁻¹' (proj ⁻¹' U) = Bouquet.petal i ⁻¹' U := fun g i ↦ by
            ext t; simp [proj_edge]
          simp only [hcomp]
          exact ⟨fun h _ i ↦ h i, fun h i ↦ h 1 i⟩
      continuous_const_smul := instContinuousConstSMul.continuous_const_smul
      apply_eq_iff_mem_orbit := fun {e₁ e₂} ↦ by
        cases e₁ with
        | vertex g₁ =>
          cases e₂ with
          | vertex g₂ =>
            refine ⟨fun _ ↦ ⟨g₁ * g₂⁻¹, ?_⟩, fun _ ↦ rfl⟩
            simp [smul_vertex]
          | edgePt g₂ i₂ r₂ =>
            constructor
            · intro h; cases h
            · rintro ⟨h, hh⟩; simp [smul_edgePt] at hh
        | edgePt g₁ i₁ r₁ =>
          cases e₂ with
          | vertex g₂ =>
            constructor
            · intro h; cases h
            · rintro ⟨h, hh⟩; simp [smul_vertex] at hh
          | edgePt g₂ i₂ r₂ =>
            constructor
            · intro h
              simp only [proj, Bouquet.pt.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨g₁ * g₂⁻¹, by simp [smul_edgePt]⟩
            · rintro ⟨h, hh⟩
              simp only [smul_edgePt, edgePt.injEq] at hh
              rcases hh with ⟨_, rfl, rfl⟩
              rfl
      disjoint := fun e ↦ by
        cases e with
        | edgePt g i r =>
          let U : Set (CayleyTree ι) := {x | ∃ s : Ioo (0 : ℝ) 1, x = edgePt g i s}
          have hUo : IsOpen U := by
            rw [isOpen_iff]
            intro g' i'
            by_cases hgi : g' = g ∧ i' = i
            · rcases hgi with ⟨rfl, rfl⟩
              have heq : edge g' i' ⁻¹' U = {t : I | 0 < t.val ∧ t.val < 1} := by
                ext t
                simp only [mem_preimage, U, mem_ofPred_eq]
                constructor
                · rintro ⟨s, hs⟩
                  by_contra hnot
                  by_cases h0 : t.val = 0
                  · simp [edge, h0] at hs
                  · by_cases h1 : t.val = 1
                    · simp [edge, h1] at hs
                    · exact hnot ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0),
                        lt_of_le_of_ne t.property.2 h1⟩
                · rintro ⟨h0, h1⟩
                  exact ⟨⟨t.val, h0, h1⟩, edge_of_mem_Ioo g' i' h0 h1⟩
              rw [heq]
              exact (isOpen_Ioi.preimage continuous_subtype_val).inter
                (isOpen_Iio.preimage continuous_subtype_val)
            · have heq : edge g' i' ⁻¹' U = ∅ := by
                ext t
                simp only [mem_preimage, U, mem_ofPred_eq, mem_empty_iff_false, iff_false,
                  not_exists]
                intro s hs
                by_cases h0 : t.val = 0
                · simp [edge, h0] at hs
                · by_cases h1 : t.val = 1
                  · simp [edge, h1] at hs
                  · simp only [edge, h0, h1, ↓reduceDIte, edgePt.injEq] at hs
                    exact hgi ⟨hs.1, hs.2.1⟩
              rw [heq]
              exact isOpen_empty
          refine ⟨U, hUo.mem_nhds ⟨r, rfl⟩, fun h hne ↦ ?_⟩
          obtain ⟨_, ⟨_, ⟨s₁, rfl⟩, rfl⟩, ⟨s₂, hs₂⟩⟩ := hne
          simp only [smul_edgePt, edgePt.injEq] at hs₂
          exact mul_right_cancel (hs₂.1.trans (one_mul g).symm)
        | vertex g =>
          refine ⟨vertexStar g, (isOpen_vertexStar g).mem_nhds (Or.inl rfl), fun h hne ↦ ?_⟩
          obtain ⟨_, ⟨x, hxU, rfl⟩, hhxU⟩ := hne
          rcases hxU with rfl | ⟨i, r, hr, rfl⟩ | ⟨i, r, hr, rfl⟩
          · rcases hhxU with hEq | ⟨_, _, _, hEq⟩ | ⟨_, _, _, hEq⟩
            · simp only [smul_vertex, vertex.injEq] at hEq
              exact mul_right_cancel (hEq.trans (one_mul g).symm)
            · simp [smul_vertex] at hEq
            · simp [smul_vertex] at hEq
          · rcases hhxU with hEq | ⟨j, s, _, hEq⟩ | ⟨j, s, hs, hEq⟩
            · simp [smul_edgePt] at hEq
            · simp only [smul_edgePt, edgePt.injEq] at hEq
              exact mul_right_cancel (hEq.1.trans (one_mul g).symm)
            · simp only [smul_edgePt, edgePt.injEq] at hEq
              rcases hEq with ⟨_, rfl, rfl⟩
              linarith
          · rcases hhxU with hEq | ⟨j, s, hs, hEq⟩ | ⟨j, s, _, hEq⟩
            · simp [smul_edgePt] at hEq
            · simp only [smul_edgePt, edgePt.injEq] at hEq
              rcases hEq with ⟨_, rfl, rfl⟩
              linarith
            · simp only [smul_edgePt, edgePt.injEq] at hEq
              rcases hEq with ⟨hmul, rfl, _⟩
              exact mul_right_cancel (hmul.trans (one_mul _).symm) }

/-- Oriented single-edge step in `CayleyTree ι` corresponding to a signed letter `(i, b)`. -/
private def stepEdge (g : FreeGroup ι) (l : ι × Bool) (t : I) : CayleyTree ι :=
  if l.2 then edge g l.1 t else edge (g * (FreeGroup.of l.1)⁻¹) l.1 (σ t)

private lemma continuous_stepEdge (g : FreeGroup ι) (l : ι × Bool) :
    Continuous (stepEdge g l) := by
  unfold stepEdge
  split_ifs
  · exact continuous_edge g l.1
  · exact (continuous_edge _ _).comp unitInterval.continuous_symm

private lemma stepEdge_zero (g : FreeGroup ι) (l : ι × Bool) :
    stepEdge g l 0 = vertex g := by
  rcases l with ⟨i, b⟩
  cases b
  · simp [stepEdge, edge_one]
  · simp [stepEdge, edge_zero]

private lemma stepEdge_one (g : FreeGroup ι) (l : ι × Bool) :
    stepEdge g l 1 = vertex (g * FreeGroup.mk [l]) := by
  rcases l with ⟨i, b⟩
  cases b
  · have hmk : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
    rw [hmk]
    simp [stepEdge, edge_zero]
  · have hmk : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
    rw [hmk]
    simp [stepEdge, edge_one]

/-- Piecewise-linear geodesic path in `CayleyTree ι` starting at vertex `g` and following the
letters of `w` at unit speed, clamped outside `[0, w.length]`. -/
private def wordPath (g : FreeGroup ι) : List (ι × Bool) → ℝ → CayleyTree ι
  | [], _ => vertex g
  | l :: w, u =>
    if u ≤ 1 then stepEdge g l (Set.projIcc 0 1 zero_le_one u)
    else wordPath (g * FreeGroup.mk [l]) w (u - 1)

private lemma wordPath_of_nonpos (g : FreeGroup ι) (w : List (ι × Bool)) {u : ℝ} (hu : u ≤ 0) :
    wordPath g w u = vertex g := by
  cases w with
  | nil => rfl
  | cons l tl =>
    have hu1 : u ≤ 1 := by linarith
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one u = 0 := Set.projIcc_of_le_left zero_le_one hu
    simp [wordPath, hu1, h0, stepEdge_zero]

private lemma wordPath_of_ge_length (g : FreeGroup ι) (w : List (ι × Bool)) {u : ℝ}
    (hu : (w.length : ℝ) ≤ u) :
    wordPath g w u = vertex (g * FreeGroup.mk w) := by
  induction w generalizing g u with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (ι × Bool)) = 1 := rfl
    simp [wordPath, h1]
  | cons l tl ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
    by_cases hu1 : u ≤ 1
    · have htl0 : tl.length = 0 := Nat.cast_nonpos.mp (by linarith : (tl.length : ℝ) ≤ 0)
      have htl : tl = [] := List.eq_nil_of_length_eq_zero htl0
      subst htl
      have heq1 : u = 1 := by simp at hu; linarith
      subst heq1
      simp [wordPath, stepEdge_one]
    · simp only [wordPath, hu1, ↓reduceIte]
      rw [ih (g * FreeGroup.mk [l]) (by linarith)]
      have hmk : FreeGroup.mk (l :: tl) = FreeGroup.mk [l] * FreeGroup.mk tl := rfl
      rw [hmk, mul_assoc]

private lemma continuous_wordPath (g : FreeGroup ι) (w : List (ι × Bool)) :
    Continuous (wordPath g w) := by
  induction w generalizing g with
  | nil => exact continuous_const
  | cons l tl ih =>
    change Continuous fun u : ℝ ↦
      if u ≤ 1 then stepEdge g l (Set.projIcc 0 1 zero_le_one u)
      else wordPath (g * FreeGroup.mk [l]) tl (u - 1)
    refine Continuous.if_le ((continuous_stepEdge g l).comp continuous_projIcc)
      ((ih (g * FreeGroup.mk [l])).comp (continuous_id.sub continuous_const))
      continuous_id continuous_const fun u hu ↦ ?_
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Set.projIcc_right zero_le_one
    rw [hu, sub_self, h1, stepEdge_one, wordPath_of_nonpos _ _ le_rfl]

private lemma wordPath_append (g : FreeGroup ι) (w₁ w₂ : List (ι × Bool)) (u : ℝ) :
    wordPath g (w₁ ++ w₂) u =
      if u ≤ w₁.length then wordPath g w₁ u
      else wordPath (g * FreeGroup.mk w₁) w₂ (u - w₁.length) := by
  induction w₁ generalizing g u with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.cast_zero, sub_zero]
    split_ifs with hu
    · rw [wordPath_of_nonpos _ _ hu]; rfl
    · have h1 : FreeGroup.mk ([] : List (ι × Bool)) = 1 := rfl
      rw [h1, mul_one]
  | cons l tl ih =>
    simp only [List.cons_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases hu1 : u ≤ 1
    · have hle : u ≤ (tl.length : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) tl.length]
      simp [wordPath, hu1, hle]
    · simp only [wordPath, hu1, ↓reduceIte]
      rw [ih (g * FreeGroup.mk [l]) (u - 1)]
      have hiff : u - 1 ≤ (tl.length : ℝ) ↔ u ≤ (tl.length : ℝ) + 1 := by
        constructor <;> intro h <;> linarith
      by_cases h : u ≤ (tl.length : ℝ) + 1
      · simp [h, hiff.mpr h]
      · have h' : ¬(u - 1 ≤ (tl.length : ℝ)) := mt hiff.mp h
        simp only [h, h', ↓reduceIte]
        have hmk : FreeGroup.mk (l :: tl) = FreeGroup.mk [l] * FreeGroup.mk tl := rfl
        rw [hmk, mul_assoc, sub_sub, add_comm]

/-- Helper: continuity of a function `I × (Σ a, X) → Z` follows from continuity on each summand
`I × X`. -/
private lemma continuous_prod_sigma {α X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : Y × (Σ _ : α, X) → Z}
    (hf : ∀ a : α, Continuous fun p : Y × X ↦ f (p.1, ⟨a, p.2⟩)) : Continuous f := by
  let e : Y × (Σ _ : α, X) ≃ₜ (Σ _ : α, Y × X) :=
    { toFun := fun p ↦ ⟨p.2.1, (p.1, p.2.2)⟩
      invFun := fun q ↦ (q.2.1, ⟨q.1, q.2.2⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        rintro ⟨y₀, ⟨a₀, x₀⟩⟩
        rw [ContinuousAt, tendsto_def]
        intro U hU
        obtain ⟨W, hWU, hWo, hmem⟩ := mem_nhds_iff.mp hU
        have hWa : IsOpen (Sigma.mk a₀ ⁻¹' W) := isOpen_sigma_iff.mp hWo a₀
        rw [isOpen_prod_iff] at hWa
        obtain ⟨A, B, hAo, hBo, hy₀A, hx₀B, hAB⟩ := hWa y₀ x₀ hmem
        have hBo' : IsOpen (Sigma.mk (β := fun _ : α ↦ X) a₀ '' B) := by
          rw [isOpen_sigma_iff]
          intro a
          by_cases ha : a = a₀
          · subst ha
            have : Sigma.mk (β := fun _ : α ↦ X) a ⁻¹'
                (Sigma.mk (β := fun _ : α ↦ X) a '' B) = B := by ext; simp
            rw [this]; exact hBo
          · have : Sigma.mk (β := fun _ : α ↦ X) a ⁻¹'
                (Sigma.mk (β := fun _ : α ↦ X) a₀ '' B) = ∅ := by
              ext; simp [Ne.symm ha]
            rw [this]; exact isOpen_empty
        refine Filter.mem_of_superset
          (prod_mem_nhds (hAo.mem_nhds hy₀A) (hBo'.mem_nhds ⟨x₀, hx₀B, rfl⟩)) ?_
        rintro ⟨y, ⟨a, x⟩⟩ ⟨hyA, ⟨x', hx'B, heq⟩⟩
        cases heq
        exact hWU (hAB ⟨hyA, hx'B⟩)
      continuous_invFun := continuous_sigma fun a ↦
        continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd) }
  have hcomp : Continuous (f ∘ e.symm) := continuous_sigma hf
  exact hcomp.comp e.continuous

/-- `CayleyTree ι` is contractible (radial contraction along reduced-word geodesics to `1`). -/
theorem contractibleSpace : ContractibleSpace (CayleyTree ι) := by
  classical
  by_cases hemp : IsEmpty ι
  · have : Subsingleton (CayleyTree ι) := ⟨fun a b ↦ by
      cases a with
      | vertex g₁ =>
        cases b with
        | vertex g₂ =>
          have h1 : g₁ = 1 := by
            rw [← FreeGroup.toWord_eq_nil_iff]
            cases hw : g₁.toWord with
            | nil => rfl
            | cons p _ => exact (hemp.false p.1).elim
          have h2 : g₂ = 1 := by
            rw [← FreeGroup.toWord_eq_nil_iff]
            cases hw : g₂.toWord with
            | nil => rfl
            | cons p _ => exact (hemp.false p.1).elim
          rw [h1, h2]
        | edgePt _ i _ => exact (hemp.false i).elim
      | edgePt _ i _ => exact (hemp.false i).elim⟩
    have : Nonempty (CayleyTree ι) := ⟨vertex 1⟩
    exact CWComplexes.nonempty_subsingleton_contractible
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨i₀⟩ := hemp
    let q : (Σ _ : FreeGroup ι × ι, I) → CayleyTree ι := fun ⟨⟨g, i⟩, t⟩ ↦ edge g i t
    have hq : IsQuotientMap q :=
      { surjective := fun x ↦ by
          cases x with
          | vertex g => exact ⟨⟨⟨g, i₀⟩, 0⟩, edge_zero g i₀⟩
          | edgePt g i r =>
            exact ⟨⟨⟨g, i⟩, ⟨r.val, r.property.1.le, r.property.2.le⟩⟩,
              edge_of_mem_Ioo g i r.property.1 r.property.2⟩
        eq_coinduced := by
          apply TopologicalSpace.ext
          funext U
          exact propext <| by
            rw [isOpen_coinduced, isOpen_sigma_iff, isOpen_iff]
            exact ⟨fun h p ↦ h p.1 p.2, fun h g i ↦ h (g, i)⟩ }
    let Hfun : I × CayleyTree ι → CayleyTree ι := fun ⟨s, x⟩ ↦
      match x with
      | vertex g => wordPath 1 g.toWord (s.val * g.toWord.length)
      | edgePt g i r =>
        if (g * FreeGroup.of i).toWord = g.toWord ++ [(i, true)] then
          wordPath 1 (g * FreeGroup.of i).toWord (s.val * (g.toWord.length + r.val))
        else
          wordPath 1 g.toWord (s.val * ((g * FreeGroup.of i).toWord.length + (1 - r.val)))
    have hH_edge : ∀ (g : FreeGroup ι) (i : ι) (s t : I),
        Hfun (s, edge g i t) =
          if (g * FreeGroup.of i).toWord = g.toWord ++ [(i, true)] then
            wordPath 1 (g * FreeGroup.of i).toWord (s.val * (g.toWord.length + t.val))
          else
            wordPath 1 g.toWord (s.val * ((g * FreeGroup.of i).toWord.length + (1 - t.val))) := by
      intro g i s t
      rcases freeGroup_mul_of_toWord g i with hpos | hneg
      · simp only [hpos, ↓reduceIte]
        by_cases h0 : t.val = 0
        · simp only [edge, h0, ↓reduceDIte, Hfun, add_zero]
          have hle : s.val * (g.toWord.length : ℝ) ≤ g.toWord.length :=
            mul_le_of_le_one_left (Nat.cast_nonneg _) s.property.2
          rw [wordPath_append, ite_eq_left hle]
        · by_cases h1 : t.val = 1
          · have ht1 : t = 1 := Subtype.ext h1
            subst ht1
            rw [edge_one]
            change wordPath 1 (g * FreeGroup.of i).toWord
                (s.val * ((g * FreeGroup.of i).toWord.length : ℝ)) = _
            have hlen : ((g * FreeGroup.of i).toWord.length : ℝ) = (g.toWord.length : ℝ) + 1 := by
              rw [hpos]; simp
            rw [hpos] at hlen ⊢
            rw [hlen]; rfl
          · simp [edge, h0, h1, Hfun, hpos]
      · have hnot : (g * FreeGroup.of i).toWord ≠ g.toWord ++ [(i, true)] := fun heq ↦ by
          have h1 := congrArg List.length hneg
          have h2 := congrArg List.length heq
          simp only [List.length_append, List.length_singleton] at h1 h2
          omega
        simp only [hnot, ↓reduceIte]
        by_cases h0 : t.val = 0
        · simp only [edge, h0, ↓reduceDIte, Hfun, sub_zero]
          have hlen : (g.toWord.length : ℝ) = ((g * FreeGroup.of i).toWord.length : ℝ) + 1 := by
            rw [hneg]; simp
          rw [← hlen]
        · by_cases h1 : t.val = 1
          · have ht1 : t = 1 := Subtype.ext h1
            subst ht1
            rw [edge_one]
            simp only [Hfun, Set.Icc.coe_one, sub_self, add_zero]
            have hle : s.val * ((g * FreeGroup.of i).toWord.length : ℝ) ≤
                (g * FreeGroup.of i).toWord.length :=
              mul_le_of_le_one_left (Nat.cast_nonneg _) s.property.2
            conv_rhs => rw [hneg]
            rw [wordPath_append, ite_eq_left hle]
          · simp [edge, h0, h1, Hfun, hnot]
    have hH_cont : Continuous Hfun := by
      refine hq.continuous_lift_prod_right (continuous_prod_sigma fun ⟨g, i⟩ ↦ ?_)
      have hfun : (fun p : I × I ↦ Hfun (p.1, q ⟨(g, i), p.2⟩)) = fun p : I × I ↦
          if (g * FreeGroup.of i).toWord = g.toWord ++ [(i, true)] then
            wordPath 1 (g * FreeGroup.of i).toWord (p.1.val * (g.toWord.length + p.2.val))
          else
            wordPath 1 g.toWord
              (p.1.val * ((g * FreeGroup.of i).toWord.length + (1 - p.2.val))) :=
        funext fun p ↦ hH_edge g i p.1 p.2
      rw [hfun]
      split_ifs
      · exact (continuous_wordPath 1 _).comp
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_const.add (continuous_subtype_val.comp continuous_snd)))
      · exact (continuous_wordPath 1 _).comp
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_const.add (continuous_const.sub
              (continuous_subtype_val.comp continuous_snd))))
    refine ⟨⟨{
      toFun := ContinuousMap.const _ ()
      invFun := ContinuousMap.const _ (vertex 1)
      left_inv := ⟨{
        toContinuousMap := ⟨Hfun, hH_cont⟩
        map_zero_left := fun x ↦ by
          cases x with
          | vertex g =>
            change wordPath 1 g.toWord ((0 : ℝ) * g.toWord.length) = vertex 1
            rw [zero_mul]
            exact wordPath_of_nonpos 1 _ le_rfl
          | edgePt g i r =>
            change (if _ then wordPath 1 _ ((0 : ℝ) * _) else wordPath 1 _ ((0 : ℝ) * _)) = vertex 1
            split_ifs <;> rw [zero_mul] <;> exact wordPath_of_nonpos 1 _ le_rfl
        map_one_left := fun x ↦ by
          cases x with
          | vertex g =>
            change wordPath 1 g.toWord ((1 : ℝ) * g.toWord.length) = vertex g
            rw [one_mul, wordPath_of_ge_length 1 _ le_rfl, one_mul, FreeGroup.mk_toWord]
          | edgePt g i r =>
            have hsp : edge g i ⟨r.val, r.property.1.le, r.property.2.le⟩ = edgePt g i r :=
              edge_of_mem_Ioo g i r.property.1 r.property.2
            rw [← hsp, hH_edge g i 1]
            rcases freeGroup_mul_of_toWord g i with hpos | hneg
            · simp only [hpos, ↓reduceIte, Set.Icc.coe_one, one_mul]
              rw [wordPath_append]
              have hnot : ¬((g.toWord.length : ℝ) + r.val ≤ g.toWord.length) := by
                linarith [r.property.1]
              simp only [hnot, ↓reduceIte, add_sub_cancel_left, one_mul, FreeGroup.mk_toWord]
              have hle1 : r.val ≤ 1 := r.property.2.le
              simp only [wordPath, hle1, ↓reduceIte, Set.projIcc_of_mem zero_le_one
                ⟨r.property.1.le, r.property.2.le⟩, stepEdge, ↓reduceIte]
              rfl
            · have hnot : (g * FreeGroup.of i).toWord ≠ g.toWord ++ [(i, true)] := fun heq ↦ by
                have h1 := congrArg List.length hneg
                have h2 := congrArg List.length heq
                simp only [List.length_append, List.length_singleton] at h1 h2
                omega
              simp only [hnot, ↓reduceIte, Set.Icc.coe_one, one_mul]
              conv_lhs => rw [hneg]
              rw [wordPath_append]
              have hnot2 : ¬(((g * FreeGroup.of i).toWord.length : ℝ) + (1 - r.val) ≤
                  (g * FreeGroup.of i).toWord.length) := by linarith [r.property.2]
              simp only [hnot2, ↓reduceIte, add_sub_cancel_left, one_mul, FreeGroup.mk_toWord]
              have hle1 : 1 - r.val ≤ 1 := by linarith [r.property.1]
              have hmem : 1 - r.val ∈ Icc (0 : ℝ) 1 := ⟨by linarith [r.property.2], hle1⟩
              simp only [wordPath, hle1, ↓reduceIte, Set.projIcc_of_mem zero_le_one hmem, stepEdge,
                Bool.false_eq_true, ↓reduceIte]
              have hsimp : g * FreeGroup.of i * (FreeGroup.of i)⁻¹ = g := by simp
              have hsig : σ (⟨1 - r.val, hmem⟩ : I) =
                  ⟨r.val, r.property.1.le, r.property.2.le⟩ := by
                ext; simp [unitInterval.coe_symm_eq]
              rw [hsimp, hsig]
              rfl
      }⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

end CayleyTree

namespace Bouquet

variable {ι : Type*}

/-- `Bouquet ι` is aspherical (`π_n = 0` for all `n ≥ 2`), as covered by the contractible
`CayleyTree ι`. -/
theorem asphericalSpace : AsphericalSpace (Bouquet ι) := by
  have : ContractibleSpace (CayleyTree ι) := CayleyTree.contractibleSpace
  have : AsphericalSpace (CayleyTree ι) := CWComplexes.contractible_aspherical
  exact CWComplexes.isCoveringMap_aspherical_of_aspherical
    CayleyTree.isQuotientCoveringMap_proj.isCoveringMap
    CayleyTree.isQuotientCoveringMap_proj.surjective

/-- The fundamental group of `Bouquet ι` at `center` is isomorphic to `FreeGroup ι`. -/
def fundamentalGroupMulEquiv : FundamentalGroup (Bouquet ι) center ≃* FreeGroup ι :=
  haveI : ContractibleSpace (CayleyTree ι) := CayleyTree.contractibleSpace
  haveI : SimplyConnectedSpace (CayleyTree ι) := CWComplexes.contractible_simplyConnected
  (CayleyTree.isQuotientCoveringMap_proj.fundamentalGroupEquiv
    (x := center) ⟨CayleyTree.vertex 1, rfl⟩).trans (mulOppositeInvEquiv (FreeGroup ι))

/-- The fundamental group of `Bouquet ι` at any basepoint `x` is isomorphic to `FreeGroup ι`. -/
def fundamentalGroupMulEquivAt (x : Bouquet ι) :
    FundamentalGroup (Bouquet ι) x ≃* FreeGroup ι :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x center).trans fundamentalGroupMulEquiv

/-- `Bouquet ι` has torsion-free fundamental group. -/
theorem torsionFreeFundamentalGroupSpace : TorsionFreeFundamentalGroupSpace (Bouquet ι) := by
  refine ⟨fun x g n hn hgn ↦ ?_⟩
  let φ := fundamentalGroupMulEquivAt x
  apply φ.injective
  rw [map_one]
  refine freeGroup_torsionFree (φ g) n hn ?_
  rw [← map_pow, hgn, map_one]

/-- When `ι` has at least two elements, `Bouquet ι` has non-abelian fundamental group. -/
theorem not_abelianFundamentalGroupSpace [Nontrivial ι] :
    ¬AbelianFundamentalGroupSpace (Bouquet ι) := by
  intro hab
  obtain ⟨a, b, hne⟩ := freeGroup_not_abelian (ι := ι)
  let φ := fundamentalGroupMulEquiv (ι := ι)
  have h := congrArg φ (hab.out center (φ.symm a) (φ.symm b))
  simp only [map_mul, MulEquiv.apply_symm_apply] at h
  exact hne h

/-- When `ι` has at least two elements, `Bouquet ι` does not admit an H-space structure. -/
theorem not_admitsHSpaceStructure [Nontrivial ι] : ¬AdmitsHSpaceStructure (Bouquet ι) := fun _ ↦
  not_abelianFundamentalGroupSpace (ι := ι)
    CWComplexes.pathConnected_admitsHSpaceStructure_abelianFundamentalGroup

/-- When `ι` is nonempty, `Bouquet ι` does not have finite fundamental group. -/
theorem not_finiteFundamentalGroupSpace [Nonempty ι] :
    ¬FiniteFundamentalGroupSpace (Bouquet ι) := by
  classical
  intro hfin
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Finite (FundamentalGroup (Bouquet ι) center) := hfin.out center
  have : Finite (FreeGroup ι) := Finite.of_equiv _ fundamentalGroupMulEquiv.toEquiv
  have hinj : Injective (fun n : ℕ ↦ (FreeGroup.of i₀) ^ n) := fun m n h ↦ by
    have := congrArg (fun g : FreeGroup ι ↦ g.toWord.length) h
    simp only [FreeGroup.toWord_of_pow, List.length_replicate] at this
    exact this
  have : Infinite (FreeGroup ι) := Infinite.of_injective _ hinj
  exact not_finite (FreeGroup ι)

/-- When `ι` is nonempty, `Bouquet ι` is not simply connected. -/
theorem not_simplyConnectedSpace [Nonempty ι] : ¬SimplyConnectedSpace (Bouquet ι) := fun _ ↦
  not_finiteFundamentalGroupSpace (ι := ι) CWComplexes.simplyConnected_finiteFundamentalGroup

/-- When `ι` is nonempty, `Bouquet ι` is not contractible. -/
theorem not_contractibleSpace [Nonempty ι] : ¬ContractibleSpace (Bouquet ι) := fun _ ↦
  not_simplyConnectedSpace (ι := ι) CWComplexes.contractible_simplyConnected

/-- When `ι` is finite, `Bouquet ι` has finitely generated fundamental group. -/
theorem finitelyGeneratedFundamentalGroupSpace [Finite ι] :
    FinitelyGeneratedFundamentalGroupSpace (Bouquet ι) := by
  refine ⟨fun x ↦ ?_⟩
  have : Group.FG (FreeGroup ι) := freeGroup_fg_of_finite
  exact Group.fg_of_surjective (f := (fundamentalGroupMulEquivAt x).symm.toMonoidHom)
    (fundamentalGroupMulEquivAt x).symm.surjective

/-- When `ι` is infinite, `Bouquet ι` does not have finitely generated fundamental group. -/
theorem not_finitelyGeneratedFundamentalGroupSpace [Infinite ι] :
    ¬FinitelyGeneratedFundamentalGroupSpace (Bouquet ι) := by
  intro hfg
  have : Group.FG (FundamentalGroup (Bouquet ι) center) := hfg.out center
  exact freeGroup_not_fg_of_infinite (ι := ι)
    (Group.fg_of_surjective (f := fundamentalGroupMulEquiv.toMonoidHom)
      fundamentalGroupMulEquiv.surjective)

end Bouquet

/-! ### Part 4: Singular homology and Euler characteristic of `Bouquet ι` -/

section BouquetHomology

/-- Any nonempty open real interval `Ioo a b` (`a < b`) is contractible (by linear contraction to
its midpoint). -/
private theorem contractibleSpace_Ioo {a b : ℝ} (hab : a < b) :
    ContractibleSpace (Ioo a b) := by
  let mid : Ioo a b := ⟨(a + b) / 2, by linarith, by linarith⟩
  refine ⟨⟨{
    toFun := ContinuousMap.const _ ()
    invFun := ContinuousMap.const _ mid
    left_inv := ⟨{
      toContinuousMap := ⟨fun p : I × Ioo a b ↦
        ⟨(1 - p.1.val) * mid.val + p.1.val * p.2.val,
          by
            have hm : a < mid.val := mid.property.1
            have hx : a < p.2.val := p.2.property.1
            by_cases hs : p.1.val = 0
            · rw [hs]; linarith
            · have hspos : 0 < p.1.val := lt_of_le_of_ne p.1.property.1 (Ne.symm hs)
              nlinarith [p.1.property.2],
          by
            have hm : mid.val < b := mid.property.2
            have hx : p.2.val < b := p.2.property.2
            by_cases hs : p.1.val = 0
            · rw [hs]; linarith
            · have hspos : 0 < p.1.val := lt_of_le_of_ne p.1.property.1 (Ne.symm hs)
              nlinarith [p.1.property.2]⟩,
        by
          refine Continuous.subtype_mk ?_ _
          fun_prop⟩
      map_zero_left := fun x ↦ by ext; simp [mid]
      map_one_left := fun x ↦ by ext; simp
    }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

/-- A disjoint union `Σ _ : ι, Y` of copies of a contractible space `Y` has trivial singular
homology in every positive degree `k ≥ 1`. -/
theorem sigma_contractible_singularHomology_subsingleton (R : Type) [CommRing R]
    {ι : Type u} {Y : Type u} [TopologicalSpace Y] [ContractibleSpace Y]
    {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton (SingularHomology R (Σ _ : ι, Y) k) := by
  obtain ⟨y₀, ⟨H⟩⟩ := id_nullhomotopic Y
  let e : ContinuousMap.HomotopyEquiv (Σ _ : ι, Y) (Σ _ : ι, PUnit.{u + 1}) :=
    { toFun := ⟨fun p ↦ ⟨p.1, PUnit.unit⟩,
        continuous_sigma fun i ↦ continuous_sigmaMk.comp continuous_const⟩
      invFun := ⟨fun p ↦ ⟨p.1, y₀⟩,
        continuous_sigma fun i ↦ continuous_sigmaMk.comp continuous_const⟩
      left_inv := ⟨{
        toContinuousMap := ⟨fun q ↦ ⟨q.2.1, H.symm (q.1, q.2.2)⟩,
          CayleyTree.continuous_prod_sigma fun i ↦
            continuous_sigmaMk.comp H.symm.continuous⟩
        map_zero_left := fun ⟨i, y⟩ ↦ by simp
        map_one_left := fun ⟨i, y⟩ ↦ by simp
      }⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }
  have hdisc : DiscreteTopology (Σ _ : ι, PUnit.{u + 1}) := by
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    rw [isOpen_sigma_iff]
    intro i
    exact isOpen_discrete _
  have : TotallyDisconnectedSpace (Σ _ : ι, PUnit.{u + 1}) := inferInstance
  have : Subsingleton (SingularHomology R (Σ _ : ι, PUnit.{u + 1}) k) :=
    totallyDisconnected_singularHomology_subsingleton R hk
  exact (homotopyEquivSingularHomologyEquiv R e k).toEquiv.subsingleton

namespace Bouquet

variable {ι : Type u}

/-- The open subset of `Bouquet ι` obtained by deleting all petal midpoints. -/
private def openMinusMidpoints : Set (Bouquet ι) :=
  {x | ∀ i : ι, x ≠ midpoint i}

private lemma isOpen_openMinusMidpoints : IsOpen (openMinusMidpoints (ι := ι)) := by
  rw [isOpen_iff]
  intro i
  have heq : petal i ⁻¹' openMinusMidpoints = {t : I | t.val ≠ 1 / 2} := by
    ext t
    simp only [mem_preimage, openMinusMidpoints, mem_ofPred_eq]
    constructor
    · intro h ht
      apply h i
      have h0 : 0 < t.val := by linarith
      have h1 : t.val < 1 := by linarith
      rw [petal_of_mem_Ioo i h0 h1]
      exact congrArg (pt i) (Subtype.ext ht)
    · intro ht j heq'
      by_cases hI : 0 < t.val ∧ t.val < 1
      · rw [petal_of_mem_Ioo i hI.1 hI.2] at heq'
        simp only [midpoint, pt.injEq] at heq'
        exact ht (congrArg Subtype.val heq'.2)
      · rw [petal_of_not_mem_Ioo i hI] at heq'
        exact nomatch heq'
  rw [heq]
  exact isOpen_ne.preimage continuous_subtype_val

/-- The open subset of `Bouquet ι` obtained by deleting `center`. -/
private def openMinusCenter : Set (Bouquet ι) := {x | x ≠ center}

private lemma isOpen_openMinusCenter : IsOpen (openMinusCenter (ι := ι)) :=
  isOpen_compl_singleton

private lemma openMinusMidpoints_union_openMinusCenter :
    (openMinusMidpoints (ι := ι)) ∪ openMinusCenter = Set.univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true]
  cases x with
  | center => left; intro i h; exact nomatch h
  | pt i r => right; intro h; exact nomatch h

/-- Coordinate function on petal `i` of `Bouquet ι`, zero elsewhere. -/
private def bouquetCoord [DecidableEq ι] (i : ι) : Bouquet ι → ℝ
  | center => 0
  | pt j t => if j = i then t.val else 0

private lemma continuousOn_bouquetCoord [DecidableEq ι] (i : ι) :
    ContinuousOn (bouquetCoord i) (openPetal i) := by
  rw [continuousOn_open_iff (isOpen_openPetal i)]
  intro W hWo
  rw [isOpen_iff]
  intro j
  by_cases hj : j = i
  · subst hj
    have heq : petal j ⁻¹' (openPetal j ∩ bouquetCoord j ⁻¹' W) =
        {t : I | 0 < t.val ∧ t.val < 1} ∩ ((fun t : I ↦ t.val) ⁻¹' W) := by
      ext t
      simp only [mem_preimage, mem_inter_iff, openPetal, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨s, hs⟩, hW⟩
        by_cases ht : 0 < t.val ∧ t.val < 1
        · rw [petal_of_mem_Ioo j ht.1 ht.2] at hW
          exact ⟨ht, by simpa [bouquetCoord] using hW⟩
        · rw [petal_of_not_mem_Ioo j ht] at hs; exact nomatch hs
      · rintro ⟨⟨h0, h1⟩, hW⟩
        rw [petal_of_mem_Ioo j h0 h1]
        exact ⟨⟨⟨t.val, h0, h1⟩, rfl⟩, by simpa [bouquetCoord] using hW⟩
    rw [heq]
    exact ((isOpen_Ioi.preimage continuous_subtype_val).inter
      (isOpen_Iio.preimage continuous_subtype_val)).inter
      (hWo.preimage continuous_subtype_val)
  · have heq : petal j ⁻¹' (openPetal i ∩ bouquetCoord i ⁻¹' W) = ∅ := by
      ext t
      simp only [mem_preimage, mem_inter_iff, openPetal, mem_ofPred_eq,
        mem_empty_iff_false, iff_false]
      rintro ⟨⟨s, hs⟩, _⟩
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [petal_of_mem_Ioo j ht.1 ht.2] at hs
        exact hj (pt.injEq .. |>.mp hs).1
      · rw [petal_of_not_mem_Ioo j ht] at hs; exact nomatch hs
    rw [heq]
    exact isOpen_empty

/-- `openMinusMidpoints` is contractible (each half-petal contracts radially to `center`). -/
private theorem contractibleSpace_openMinusMidpoints :
    ContractibleSpace (openMinusMidpoints (ι := ι)) := by
  classical
  let scaleU (s : I) (x : Bouquet ι) : Bouquet ι :=
    match x with
    | center => center
    | pt i r =>
      if r.val < 1 / 2 then
        petal i ⟨s.val * r.val,
          mul_nonneg s.property.1 r.property.1.le,
          (mul_le_of_le_one_left r.property.1.le s.property.2).trans r.property.2.le⟩
      else
        petal i ⟨1 - s.val * (1 - r.val),
          by nlinarith [s.property.1, s.property.2, r.property.1, r.property.2],
          by nlinarith [s.property.1, r.property.2]⟩
  have hmemU : ∀ (s : I) (x : openMinusMidpoints (ι := ι)),
      scaleU s x.val ∈ openMinusMidpoints := by
    rintro s ⟨x, hx⟩ j
    cases x with
    | center => intro h; exact nomatch h
    | pt i r =>
      have hrne : r.val ≠ 1 / 2 := fun h ↦ hx i (congrArg (pt i) (Subtype.ext h))
      dsimp only [scaleU]
      split_ifs with hlt
      · intro heq
        by_cases hs : 0 < s.val * r.val ∧ s.val * r.val < 1
        · rw [petal_of_mem_Ioo i hs.1 hs.2] at heq
          simp only [midpoint, pt.injEq] at heq
          have hval : s.val * r.val = 1 / 2 := congrArg Subtype.val heq.2
          have hle : s.val * r.val ≤ r.val := mul_le_of_le_one_left r.property.1.le s.property.2
          linarith
        · rw [petal_of_not_mem_Ioo i hs] at heq
          exact nomatch heq
      · have hgt : 1 / 2 < r.val := lt_of_le_of_ne (not_lt.mp hlt) hrne.symm
        intro heq
        by_cases hs : 0 < 1 - s.val * (1 - r.val) ∧ 1 - s.val * (1 - r.val) < 1
        · rw [petal_of_mem_Ioo i hs.1 hs.2] at heq
          simp only [midpoint, pt.injEq] at heq
          have hval : 1 - s.val * (1 - r.val) = 1 / 2 := congrArg Subtype.val heq.2
          have hle : s.val * (1 - r.val) ≤ 1 - r.val :=
            mul_le_of_le_one_left (by linarith [r.property.2]) s.property.2
          linarith
        · rw [petal_of_not_mem_Ioo i hs] at heq
          exact nomatch heq
  have hcont : Continuous (fun p : I × openMinusMidpoints (ι := ι) ↦ scaleU p.1 p.2.val) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s₀, ⟨x₀, hx₀⟩⟩
    cases x₀ with
    | center =>
      rw [ContinuousAt, tendsto_def]
      intro W hW
      obtain ⟨O, hOW, hOo, hcO⟩ := _root_.mem_nhds_iff.mp hW
      obtain ⟨δ, hδpos, hδsub⟩ := exists_starNbhd_subset hOo hcO
      let δ' (i : ι) : ℝ := min (δ i) (1 / 2)
      have hδ'pos : ∀ i, 0 < δ' i := fun i ↦ lt_min (hδpos i) (by norm_num)
      let N : Set (openMinusMidpoints (ι := ι)) := Subtype.val ⁻¹' starNbhd δ'
      have hNo : IsOpen N := (isOpen_starNbhd hδ'pos).preimage continuous_subtype_val
      refine Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem (hNo.mem_nhds trivial)) ?_
      rintro ⟨s, ⟨x, _⟩⟩ ⟨_, hxN⟩
      apply hOW; apply hδsub
      cases x with
      | center => trivial
      | pt i r =>
        dsimp only [scaleU]
        split_ifs with hlt
        · by_cases hs : 0 < s.val * r.val ∧ s.val * r.val < 1
          · rw [petal_of_mem_Ioo i hs.1 hs.2]
            left
            have hle : s.val * r.val ≤ r.val :=
              mul_le_of_le_one_left r.property.1.le s.property.2
            rcases hxN with h1 | h2
            · exact lt_of_le_of_lt hle (lt_of_lt_of_le h1 (min_le_left _ _))
            · have : 1 - δ' i ≥ 1 / 2 := by linarith [min_le_right (δ i) (1 / 2)]
              linarith
          · rw [petal_of_not_mem_Ioo i hs]; trivial
        · by_cases hs : 0 < 1 - s.val * (1 - r.val) ∧ 1 - s.val * (1 - r.val) < 1
          · rw [petal_of_mem_Ioo i hs.1 hs.2]
            right
            have hge : r.val ≤ 1 - s.val * (1 - r.val) := by
              nlinarith [s.property.2, r.property.2]
            rcases hxN with h1 | h2
            · have : δ' i ≤ 1 / 2 := min_le_right _ _
              linarith
            · have hle : δ' i ≤ δ i := min_le_left _ _
              linarith
          · rw [petal_of_not_mem_Ioo i hs]; trivial
    | pt i r =>
      have hrne : r.val ≠ 1 / 2 := fun h ↦ hx₀ i (congrArg (pt i) (Subtype.ext h))
      let coord : Bouquet ι → ℝ := bouquetCoord i
      have hcoord_on : ContinuousOn coord (openPetal i) := continuousOn_bouquetCoord i
      rcases lt_or_gt_of_ne hrne with hlt | hgt
      · let O : Set (Bouquet ι) := openPetal i ∩ coord ⁻¹' Iio (1 / 2)
        have hOo : IsOpen O :=
          (continuousOn_open_iff (isOpen_openPetal i)).mp hcoord_on _ isOpen_Iio
        have hxO : pt i r ∈ O := ⟨⟨r, rfl⟩, by simpa [coord, bouquetCoord] using hlt⟩
        let N : Set (I × openMinusMidpoints (ι := ι)) :=
          Set.univ ×ˢ (Subtype.val ⁻¹' O)
        have hNo : IsOpen N := isOpen_univ.prod (hOo.preimage continuous_subtype_val)
        have hf_on : ContinuousOn (fun p : I × openMinusMidpoints (ι := ι) ↦
            petal i (Set.projIcc 0 1 zero_le_one (p.1.val * coord p.2.val))) N := by
          refine (continuous_petal i).comp_continuousOn
            (continuous_projIcc.comp_continuousOn ?_)
          refine (continuous_subtype_val.comp continuous_fst).continuousOn.mul ?_
          exact hcoord_on.comp (continuous_subtype_val.comp continuous_snd).continuousOn
            fun p hp ↦ hp.2.1
        have hmemN : (s₀, (⟨pt i r, hx₀⟩ : openMinusMidpoints (ι := ι))) ∈ N := ⟨trivial, hxO⟩
        refine (hf_on.continuousAt (hNo.mem_nhds hmemN)).congr ?_
        filter_upwards [hNo.mem_nhds hmemN] with p hp
        rcases p with ⟨s, ⟨x, _⟩⟩
        obtain ⟨⟨t, rfl⟩, htlt⟩ := hp.2
        have htlt' : t.val < 1 / 2 := by simpa [coord, bouquetCoord] using htlt
        have hct : coord (pt i t) = t.val := by simp [coord, bouquetCoord]
        dsimp only [scaleU]
        rw [ite_eq_left htlt', hct]
        have hmem : s.val * t.val ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg s.property.1 t.property.1.le,
            (mul_le_of_le_one_left t.property.1.le s.property.2).trans t.property.2.le⟩
        congr 1; exact Set.projIcc_of_mem zero_le_one hmem
      · let O : Set (Bouquet ι) := openPetal i ∩ coord ⁻¹' Ioi (1 / 2)
        have hOo : IsOpen O :=
          (continuousOn_open_iff (isOpen_openPetal i)).mp hcoord_on _ isOpen_Ioi
        have hxO : pt i r ∈ O := ⟨⟨r, rfl⟩, by simpa [coord, bouquetCoord] using hgt⟩
        let N : Set (I × openMinusMidpoints (ι := ι)) :=
          Set.univ ×ˢ (Subtype.val ⁻¹' O)
        have hNo : IsOpen N := isOpen_univ.prod (hOo.preimage continuous_subtype_val)
        have hf_on : ContinuousOn (fun p : I × openMinusMidpoints (ι := ι) ↦
            petal i (Set.projIcc 0 1 zero_le_one (1 - p.1.val * (1 - coord p.2.val)))) N := by
          refine (continuous_petal i).comp_continuousOn
            (continuous_projIcc.comp_continuousOn ?_)
          refine continuousOn_const.sub
            ((continuous_subtype_val.comp continuous_fst).continuousOn.mul
              (continuousOn_const.sub ?_))
          exact hcoord_on.comp (continuous_subtype_val.comp continuous_snd).continuousOn
            fun p hp ↦ hp.2.1
        have hmemN : (s₀, (⟨pt i r, hx₀⟩ : openMinusMidpoints (ι := ι))) ∈ N := ⟨trivial, hxO⟩
        refine (hf_on.continuousAt (hNo.mem_nhds hmemN)).congr ?_
        filter_upwards [hNo.mem_nhds hmemN] with p hp
        rcases p with ⟨s, ⟨x, _⟩⟩
        obtain ⟨⟨t, rfl⟩, htgt⟩ := hp.2
        have htgt' : 1 / 2 < t.val := by simpa [coord, bouquetCoord] using htgt
        have hct : coord (pt i t) = t.val := by simp [coord, bouquetCoord]
        dsimp only [scaleU]
        rw [ite_eq_right (not_lt.mpr htgt'.le), hct]
        have hmem : 1 - s.val * (1 - t.val) ∈ Icc (0 : ℝ) 1 :=
          ⟨by nlinarith [s.property.1, s.property.2, t.property.1, t.property.2],
            by nlinarith [s.property.1, t.property.2]⟩
        congr 1; exact Set.projIcc_of_mem zero_le_one hmem
  let c₀ : openMinusMidpoints (ι := ι) := ⟨center, fun _ h ↦ nomatch h⟩
  refine ⟨⟨{
    toFun := ContinuousMap.const _ ()
    invFun := ContinuousMap.const _ c₀
    left_inv := ⟨{
      toContinuousMap := ⟨fun p ↦ ⟨scaleU p.1 p.2.val, hmemU p.1 p.2⟩, hcont.subtype_mk _⟩
      map_zero_left := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        cases x with
        | center => rfl
        | pt i r =>
          dsimp only [scaleU]
          split_ifs
          · have h0 : (⟨((0 : I) : ℝ) * r.val,
                mul_nonneg (0 : I).property.1 r.property.1.le,
                (mul_le_of_le_one_left r.property.1.le (0 : I).property.2).trans
                  r.property.2.le⟩ : I) = 0 := Subtype.ext (zero_mul _)
            rw [h0, petal_zero]; rfl
          · have h1 : (⟨1 - ((0 : I) : ℝ) * (1 - r.val),
                by nlinarith [(0 : I).property.1, (0 : I).property.2, r.property.1, r.property.2],
                by nlinarith [(0 : I).property.1, r.property.2]⟩ : I) = 1 :=
              Subtype.ext (by simp)
            rw [h1, petal_one]; rfl
      map_one_left := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        cases x with
        | center => rfl
        | pt i r =>
          dsimp only [scaleU]
          split_ifs
          · have h1 : (⟨((1 : I) : ℝ) * r.val,
                mul_nonneg (1 : I).property.1 r.property.1.le,
                (mul_le_of_le_one_left r.property.1.le (1 : I).property.2).trans
                  r.property.2.le⟩ : I) = ⟨r.val, r.property.1.le, r.property.2.le⟩ :=
              Subtype.ext (one_mul _)
            rw [h1, petal_of_mem_Ioo i r.property.1 r.property.2]; rfl
          · have h1 : (⟨1 - ((1 : I) : ℝ) * (1 - r.val),
                by nlinarith [(1 : I).property.1, (1 : I).property.2, r.property.1, r.property.2],
                by nlinarith [(1 : I).property.1, r.property.2]⟩ : I) =
                ⟨r.val, r.property.1.le, r.property.2.le⟩ :=
              Subtype.ext (by simp)
            rw [h1, petal_of_mem_Ioo i r.property.1 r.property.2]; rfl
    }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

/-- Homeomorphism between `openMinusCenter` and the disjoint union `Σ _ : ι, Ioo (0 : ℝ) 1`. -/
private def openMinusCenterHomeomorph :
    (openMinusCenter (ι := ι)) ≃ₜ (Σ _ : ι, Ioo (0 : ℝ) 1) where
  toFun x := match hx : x.val with
    | center => absurd hx x.property
    | pt i r => ⟨i, r⟩
  invFun p := ⟨pt p.1 p.2, fun h ↦ nomatch h⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | center => exact absurd rfl hx
    | pt i r => rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  continuous_toFun := by
    rw [continuous_def]
    intro W hWo
    rw [isOpen_induced_iff]
    let O : Set (Bouquet ι) :=
      ⋃ i : ι, (fun r : Ioo (0 : ℝ) 1 ↦ pt i r) ''
        (Sigma.mk (β := fun _ : ι ↦ Ioo (0 : ℝ) 1) i ⁻¹' W)
    refine ⟨O, ?_, ?_⟩
    · rw [isOpen_iff]
      intro i
      have hWi : IsOpen (Sigma.mk i ⁻¹' W) := isOpen_sigma_iff.mp hWo i
      obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp hWi
      have heq : petal i ⁻¹' O =
          {t : I | 0 < t.val ∧ t.val < 1} ∩ ((fun t : I ↦ t.val) ⁻¹' U) := by
        ext t
        simp only [mem_preimage, O, mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨j, r, hrW, hsp⟩
          by_cases ht : 0 < t.val ∧ t.val < 1
          · rw [petal_of_mem_Ioo i ht.1 ht.2] at hsp
            simp only [pt.injEq] at hsp
            rcases hsp with ⟨rfl, hr_eq⟩
            have hval : r.val = t.val := congrArg Subtype.val hr_eq
            have hrU : r.val ∈ U := by
              have : r ∈ Subtype.val ⁻¹' U := hUeq.symm ▸ hrW
              exact this
            exact ⟨ht, hval ▸ hrU⟩
          · rw [petal_of_not_mem_Ioo i ht] at hsp; exact nomatch hsp
        · rintro ⟨⟨h0, h1⟩, htU⟩
          refine ⟨i, ⟨t.val, h0, h1⟩, ?_, (petal_of_mem_Ioo i h0 h1).symm⟩
          exact (Set.ext_iff.mp hUeq ⟨t.val, h0, h1⟩).mp htU
      rw [heq]
      exact ((isOpen_Ioi.preimage continuous_subtype_val).inter
        (isOpen_Iio.preimage continuous_subtype_val)).inter
        (hUo.preimage continuous_subtype_val)
    · ext ⟨x, hx⟩
      cases x with
      | center => exact absurd rfl hx
      | pt i r =>
        simp only [mem_preimage, O, mem_iUnion, mem_image]
        constructor
        · rintro ⟨j, s, hsW, hEq⟩
          simp only [pt.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact hsW
        · intro hrW
          exact ⟨i, r, hrW, rfl⟩
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_sigma fun i ↦ ?_) _
    have hfun : (fun r : Ioo (0 : ℝ) 1 ↦ pt i r) =
        fun r ↦ petal i ⟨r.val, r.property.1.le, r.property.2.le⟩ :=
      funext fun r ↦ (petal_of_mem_Ioo i (t := ⟨r.val, r.property.1.le, r.property.2.le⟩)
        r.property.1 r.property.2).symm
    rw [hfun]
    exact (continuous_petal i).comp (continuous_subtype_val.subtype_mk _)

/-- Homeomorphism between `openMinusMidpoints ∩ openMinusCenter` and the disjoint union
`Σ _ : ι × Bool, Ioo (0 : ℝ) (1 / 2)`. -/
private def openInterHomeomorph :
    (openMinusMidpoints (ι := ι) ∩ openMinusCenter : Set (Bouquet ι)) ≃ₜ
      (Σ _ : ι × Bool, Ioo (0 : ℝ) (1 / 2)) where
  toFun x := match hx : x.val with
    | center => absurd hx x.property.2
    | pt i r =>
      if hlt : r.val < 1 / 2 then ⟨(i, false), ⟨r.val, r.property.1, hlt⟩⟩
      else
        have hrne : r.val ≠ 1 / 2 := fun h ↦ x.property.1 i (hx ▸ congrArg (pt i) (Subtype.ext h))
        ⟨(i, true), ⟨r.val - 1 / 2, by linarith [lt_of_le_of_ne (not_lt.mp hlt) hrne.symm],
          by linarith [r.property.2]⟩⟩
  invFun p :=
    match p with
    | ⟨(i, false), r⟩ =>
      ⟨pt i ⟨r.val, r.property.1, by linarith [r.property.2]⟩,
        ⟨fun j heq ↦ by
          simp only [midpoint, pt.injEq] at heq
          linarith [r.property.2, congrArg Subtype.val heq.2],
         fun h ↦ nomatch h⟩⟩
    | ⟨(i, true), r⟩ =>
      ⟨pt i ⟨r.val + 1 / 2, by linarith [r.property.1], by linarith [r.property.2]⟩,
        ⟨fun j heq ↦ by
          simp only [midpoint, pt.injEq] at heq
          linarith [r.property.1, congrArg Subtype.val heq.2],
         fun h ↦ nomatch h⟩⟩
  left_inv x := by
    rcases x with ⟨x, hxU, hxV⟩
    cases x with
    | center => exact absurd rfl hxV
    | pt i r =>
      apply Subtype.ext
      dsimp only
      split_ifs with hlt
      · rfl
      · apply congrArg (pt i); apply Subtype.ext; dsimp; ring
  right_inv p := by
    rcases p with ⟨⟨i, b⟩, r⟩
    cases b
    · dsimp only
      rw [dite_eq_left r.property.2]
    · dsimp only
      have hnot : ¬(r.val + 1 / 2 < 1 / 2) := by linarith [r.property.1]
      rw [dite_eq_right hnot]
      congr 1; apply Subtype.ext; dsimp; ring
  continuous_toFun := by
    rw [continuous_def]
    intro W hWo
    rw [isOpen_induced_iff]
    let O : Set (Bouquet ι) :=
      (⋃ i : ι, (fun r : Ioo (0 : ℝ) (1 / 2) ↦
          pt i ⟨r.val, r.property.1, by linarith [r.property.2]⟩) ''
        (Sigma.mk (β := fun _ : ι × Bool ↦ Ioo (0 : ℝ) (1 / 2)) (i, false) ⁻¹' W)) ∪
      (⋃ i : ι, (fun r : Ioo (0 : ℝ) (1 / 2) ↦
          pt i ⟨r.val + 1 / 2, by linarith [r.property.1], by linarith [r.property.2]⟩) ''
        (Sigma.mk (β := fun _ : ι × Bool ↦ Ioo (0 : ℝ) (1 / 2)) (i, true) ⁻¹' W))
    refine ⟨O, ?_, ?_⟩
    · rw [isOpen_iff]
      intro i
      have hWf : IsOpen (Sigma.mk (i, false) ⁻¹' W) := isOpen_sigma_iff.mp hWo (i, false)
      have hWt : IsOpen (Sigma.mk (i, true) ⁻¹' W) := isOpen_sigma_iff.mp hWo (i, true)
      obtain ⟨Uf, hUfo, hUfeq⟩ := isOpen_induced_iff.mp hWf
      obtain ⟨Ut, hUto, hUteq⟩ := isOpen_induced_iff.mp hWt
      have heq : petal i ⁻¹' O =
          ({t : I | 0 < t.val ∧ t.val < 1 / 2} ∩ ((fun t : I ↦ t.val) ⁻¹' Uf)) ∪
          ({t : I | 1 / 2 < t.val ∧ t.val < 1} ∩ ((fun t : I ↦ t.val - 1 / 2) ⁻¹' Ut)) := by
        ext t
        simp only [mem_preimage, O, mem_union, mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro (⟨j, r, hrW, hsp⟩ | ⟨j, r, hrW, hsp⟩)
          · by_cases ht : 0 < t.val ∧ t.val < 1
            · rw [petal_of_mem_Ioo i ht.1 ht.2] at hsp
              simp only [pt.injEq] at hsp
              rcases hsp with ⟨rfl, hr_eq⟩
              have hval : r.val = t.val := congrArg Subtype.val hr_eq
              have hrU : r.val ∈ Uf := (Set.ext_iff.mp hUfeq r).mpr hrW
              left; exact ⟨⟨ht.1, hval ▸ r.property.2⟩, hval ▸ hrU⟩
            · rw [petal_of_not_mem_Ioo i ht] at hsp; exact nomatch hsp
          · by_cases ht : 0 < t.val ∧ t.val < 1
            · rw [petal_of_mem_Ioo i ht.1 ht.2] at hsp
              simp only [pt.injEq] at hsp
              rcases hsp with ⟨rfl, hr_eq⟩
              have hval : r.val + 1 / 2 = t.val := congrArg Subtype.val hr_eq
              have hrU : r.val ∈ Ut := (Set.ext_iff.mp hUteq r).mpr hrW
              right
              refine ⟨⟨by linarith [r.property.1], ht.2⟩, ?_⟩
              have : t.val - 1 / 2 = r.val := by linarith
              rwa [this]
            · rw [petal_of_not_mem_Ioo i ht] at hsp; exact nomatch hsp
        · rintro (⟨⟨h0, hlt⟩, htU⟩ | ⟨⟨hgt, h1⟩, htU⟩)
          · left
            refine ⟨i, ⟨t.val, h0, hlt⟩, (Set.ext_iff.mp hUfeq ⟨t.val, h0, hlt⟩).mp htU, ?_⟩
            exact (petal_of_mem_Ioo i h0 (by linarith)).symm
          · right
            refine ⟨i, ⟨t.val - 1 / 2, by linarith, by linarith⟩,
              (Set.ext_iff.mp hUteq ⟨t.val - 1 / 2, by linarith, by linarith⟩).mp htU, ?_⟩
            have h0 : 0 < t.val := by linarith
            rw [petal_of_mem_Ioo i h0 h1]
            apply congrArg (pt i); apply Subtype.ext; dsimp; ring
      rw [heq]
      exact (((isOpen_Ioi.preimage continuous_subtype_val).inter
          (isOpen_Iio.preimage continuous_subtype_val)).inter
          (hUfo.preimage continuous_subtype_val)).union
        (((isOpen_Ioi.preimage continuous_subtype_val).inter
          (isOpen_Iio.preimage continuous_subtype_val)).inter
          (hUto.preimage (continuous_subtype_val.sub continuous_const)))
    · ext p
      rcases p with ⟨x, hx⟩
      have hxU : x ∈ openMinusMidpoints := hx.1
      have hxV : x ∈ openMinusCenter := hx.2
      cases x with
      | center => exact absurd rfl hxV
      | pt i r =>
        simp only [mem_preimage, O, mem_union, mem_iUnion, mem_image]
        have hrne : r.val ≠ 1 / 2 := fun h ↦ hxU i (congrArg (pt i) (Subtype.ext h))
        constructor
        · rintro (⟨j, s, hsW, hEq⟩ | ⟨j, s, hsW, hEq⟩)
          · simp only [pt.injEq] at hEq
            rcases hEq with ⟨rfl, hr_eq⟩
            have hval : s.val = r.val := congrArg Subtype.val hr_eq
            have hlt : r.val < 1 / 2 := hval ▸ s.property.2
            change (if hlt' : r.val < 1 / 2 then _ else _) ∈ W
            rw [dite_eq_left hlt]
            have hseq : (⟨r.val, r.property.1, hlt⟩ : Ioo (0 : ℝ) (1 / 2)) = s :=
              Subtype.ext hval.symm
            rwa [hseq]
          · simp only [pt.injEq] at hEq
            rcases hEq with ⟨rfl, hr_eq⟩
            have hval : s.val + 1 / 2 = r.val := congrArg Subtype.val hr_eq
            have hnot : ¬(r.val < 1 / 2) := by linarith [s.property.1]
            change (if hlt' : r.val < 1 / 2 then _ else _) ∈ W
            rw [dite_eq_right hnot]
            have hseq : (⟨r.val - 1 / 2, by linarith [s.property.1],
                by linarith [r.property.2]⟩ : Ioo (0 : ℝ) (1 / 2)) = s :=
              Subtype.ext (by dsimp; linarith)
            rwa [hseq]
        · intro hmem
          change (if hlt' : r.val < 1 / 2 then _ else _) ∈ W at hmem
          by_cases hlt : r.val < 1 / 2
          · rw [dite_eq_left hlt] at hmem
            left
            exact ⟨i, ⟨r.val, r.property.1, hlt⟩, hmem, rfl⟩
          · rw [dite_eq_right hlt] at hmem
            right
            refine ⟨i, ⟨r.val - 1 / 2, by linarith [lt_of_le_of_ne (not_lt.mp hlt) hrne.symm],
              by linarith [r.property.2]⟩, hmem, ?_⟩
            apply congrArg (pt i); apply Subtype.ext; dsimp; ring
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_sigma fun ⟨i, b⟩ ↦ ?_) _
    cases b
    · have hfun : (fun r : Ioo (0 : ℝ) (1 / 2) ↦
          pt i ⟨r.val, r.property.1, by linarith [r.property.2]⟩) =
          fun r ↦ petal i ⟨r.val, r.property.1.le, by linarith [r.property.2]⟩ :=
        funext fun r ↦ (petal_of_mem_Ioo i
          (t := ⟨r.val, r.property.1.le, by linarith [r.property.2]⟩)
          r.property.1 (by linarith [r.property.2])).symm
      rw [hfun]
      exact (continuous_petal i).comp (continuous_subtype_val.subtype_mk _)
    · have hfun : (fun r : Ioo (0 : ℝ) (1 / 2) ↦
          pt i ⟨r.val + 1 / 2, by linarith [r.property.1], by linarith [r.property.2]⟩) =
          fun r ↦ petal i ⟨r.val + 1 / 2, by linarith [r.property.1], by linarith [r.property.2]⟩ :=
        funext fun r ↦ (petal_of_mem_Ioo i
          (t := ⟨r.val + 1 / 2, by linarith [r.property.1], by linarith [r.property.2]⟩)
          (by linarith [r.property.1]) (by linarith [r.property.2])).symm
      rw [hfun]
      exact (continuous_petal i).comp
        ((continuous_subtype_val.add continuous_const).subtype_mk _)

/-- For any commutative ring `R`, any index type `ι`, and every `n ≥ 2`, the `n`-th singular
homology of `Bouquet ι` vanishes. -/
theorem singularHomology_ge_two_subsingleton (R : Type) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (SingularHomology R (Bouquet ι) n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let U : Set (Bouquet ι) := openMinusMidpoints
  let V : Set (Bouquet ι) := openMinusCenter
  have hU : IsOpen U := isOpen_openMinusMidpoints
  have hV : IsOpen V := isOpen_openMinusCenter
  have hUV : U ∪ V = Set.univ := openMinusMidpoints_union_openMinusCenter
  have hU_sub : Subsingleton (SingularHomology R (U : Set (Bouquet ι)) (m + 1)) := by
    have : ContractibleSpace (U : Set (Bouquet ι)) := contractibleSpace_openMinusMidpoints
    exact contractible_singularHomology_subsingleton R (by omega)
  have hV_sub : Subsingleton (SingularHomology R (V : Set (Bouquet ι)) (m + 1)) := by
    have : ContractibleSpace (ULift.{u} (Ioo (0 : ℝ) 1)) :=
      (Homeomorph.contractibleSpace_iff Homeomorph.ulift).mpr (contractibleSpace_Ioo zero_lt_one)
    have hsig := sigma_contractible_singularHomology_subsingleton R (ι := ι)
      (Y := ULift.{u} (Ioo (0 : ℝ) 1)) (k := m + 1) (by omega)
    let eLift : (Σ _ : ι, Ioo (0 : ℝ) 1) ≃ₜ (Σ _ : ι, ULift.{u} (Ioo (0 : ℝ) 1)) :=
      { toFun := fun ⟨i, r⟩ ↦ ⟨i, ULift.up r⟩
        invFun := fun ⟨i, r⟩ ↦ ⟨i, r.down⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        continuous_toFun := continuous_sigma fun i ↦
          continuous_sigmaMk.comp Homeomorph.ulift.symm.continuous
        continuous_invFun := continuous_sigma fun i ↦
          continuous_sigmaMk.comp Homeomorph.ulift.continuous }
    exact (homotopyEquivSingularHomologyEquiv R
      (openMinusCenterHomeomorph.trans eLift).toHomotopyEquiv (m + 1)).toEquiv.subsingleton
  have hUV_sub : Subsingleton (SingularHomology R (U ∩ V : Set (Bouquet ι)) m) := by
    have : ContractibleSpace (ULift.{u} (Ioo (0 : ℝ) (1 / 2))) :=
      (Homeomorph.contractibleSpace_iff Homeomorph.ulift).mpr
        (contractibleSpace_Ioo (by norm_num))
    have hsig := sigma_contractible_singularHomology_subsingleton R (ι := ι × Bool)
      (Y := ULift.{u} (Ioo (0 : ℝ) (1 / 2))) (k := m) hm
    let eLift : (Σ _ : ι × Bool, Ioo (0 : ℝ) (1 / 2)) ≃ₜ
        (Σ _ : ι × Bool, ULift.{u} (Ioo (0 : ℝ) (1 / 2))) :=
      { toFun := fun ⟨p, r⟩ ↦ ⟨p, ULift.up r⟩
        invFun := fun ⟨p, r⟩ ↦ ⟨p, r.down⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        continuous_toFun := continuous_sigma fun p ↦
          continuous_sigmaMk.comp Homeomorph.ulift.symm.continuous
        continuous_invFun := continuous_sigma fun p ↦
          continuous_sigmaMk.comp Homeomorph.ulift.continuous }
    exact (homotopyEquivSingularHomologyEquiv R
      (openInterHomeomorph.trans eLift).toHomotopyEquiv m).toEquiv.subsingleton
  refine ⟨fun a b ↦ ?_⟩
  have hdiff : mayerVietorisBoundary R hU hV hUV m (a - b) = 0 := Subsingleton.elim _ _
  obtain ⟨p, hp⟩ := (mayerVietoris_exact_right R hU hV hUV m (a - b)).mp hdiff
  have hp0 : p = 0 := Subsingleton.elim p 0
  rw [hp0, map_zero] at hp
  exact sub_eq_zero.mp hp.symm

/-- First integral singular homology of `Bouquet ι` is linearly equivalent to `ι →₀ ℤ`
(via the Hurewicz isomorphism and `π₁(Bouquet ι) ≃* FreeGroup ι`). -/
def singularHomologyOneIntEquiv : SingularHomology ℤ (Bouquet ι) 1 ≃ₗ[ℤ] (ι →₀ ℤ) :=
  let eMul : Multiplicative (SingularHomology ℤ (Bouquet ι) 1) ≃* Multiplicative (ι →₀ ℤ) :=
    (hurewiczH1 (X := Bouquet ι) center).symm.trans <|
      (fundamentalGroupMulEquiv.abelianizationCongr).trans (freeGroupAbelianizationEquiv ι)
  (MulEquiv.toAdditive eMul).toIntLinearEquiv

/-- `Bouquet ι` has torsion-free integral homology in every degree. -/
theorem torsionFreeHomologySpace : TorsionFreeHomologySpace (Bouquet ι) := by
  refine ⟨fun n x k hk hkx ↦ ?_⟩
  match n with
  | 0 =>
    let φ := pathConnectedSingularHomologyZeroEquiv ℤ (X := Bouquet ι)
    apply φ.injective
    rw [map_zero]
    have h0 : k • φ x = 0 := by rw [← map_nsmul, hkx, map_zero]
    rw [nsmul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hk)
  | 1 =>
    let φ := singularHomologyOneIntEquiv (ι := ι)
    apply φ.injective
    rw [map_zero]
    have h0 : k • φ x = 0 := by rw [← map_nsmul, hkx, map_zero]
    ext i
    have hi := Finsupp.ext_iff.mp h0 i
    simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply, nsmul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hk)
  | m + 2 =>
    have := singularHomology_ge_two_subsingleton (ι := ι) ℤ (n := m + 2) (by omega)
    exact Subsingleton.elim x 0

/-- When `ι` is nonempty, `Bouquet ι` does not have trivial first integral homology. -/
theorem not_trivialFirstHomologySpace [Nonempty ι] :
    ¬TrivialFirstHomologySpace (Bouquet ι) := by
  intro htriv
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Subsingleton (SingularHomology ℤ (Bouquet ι) 1) := htriv.out
  have : Subsingleton (ι →₀ ℤ) := singularHomologyOneIntEquiv.symm.toEquiv.subsingleton
  have h0 : (Finsupp.single i₀ (1 : ℤ)) = 0 := Subsingleton.elim _ _
  have h1 := Finsupp.ext_iff.mp h0 i₀
  simp at h1

/-- When `ι` is nonempty, `Bouquet ι` is not integrally acyclic. -/
theorem not_acyclicSpace [Nonempty ι] : ¬AcyclicSpace (Bouquet ι) := fun _ ↦
  not_trivialFirstHomologySpace (ι := ι) CWComplexes.acyclic_trivialFirstHomology

/-- When `ι` is nonempty (`ι : Type`), `Bouquet ι` is not rationally acyclic. -/
theorem not_rationallyAcyclicSpace {ι : Type} [Nonempty ι] :
    ¬RationallyAcyclicSpace (Bouquet ι) := by
  intro hrat
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsub : Subsingleton (SingularHomology ℚ (Bouquet ι) 1) := hrat.vanish 1 le_rfl
  let incl : C(Circle, Bouquet ι) := ⟨petalCircle i₀, continuous_petalCircle i₀⟩
  let retr : C(Bouquet ι, Circle) := ⟨retractCircle i₀, continuous_retractCircle i₀⟩
  have hcomp : retr.comp incl = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z ↦ retractCircle_petalCircle_self i₀ z
  have hmap : singularHomologyMap ℚ incl 1 ≫ singularHomologyMap ℚ retr 1 =
      𝟙 (SingularHomology ℚ Circle 1) := by
    rw [← singularHomologyMap_comp, hcomp, singularHomologyMap_id]
  let eC := (singularHomologyCircleEquiv ℚ).2.1
  let c : SingularHomology ℚ Circle 1 := eC.symm 1
  have hc0 : singularHomologyMap ℚ incl 1 c = 0 := Subsingleton.elim _ _
  have h1 : c = 0 := by
    have := congrArg (fun f : SingularHomology ℚ Circle 1 ⟶ _ ↦ f c) hmap
    simpa [hc0] using this.symm
  have hne : eC c = 1 := eC.apply_symm_apply 1
  rw [h1, map_zero] at hne
  exact zero_ne_one hne

/-- When `ι` is finite, `Bouquet ι` has finitely generated total integral homology. -/
theorem finitelyGeneratedHomologySpace [Finite ι] :
    FinitelyGeneratedHomologySpace (Bouquet ι) := by
  refine ⟨⟨2, fun n hn ↦ singularHomology_ge_two_subsingleton ℤ hn⟩, fun n ↦ ?_⟩
  match n with
  | 0 => exact Module.Finite.equiv (pathConnectedSingularHomologyZeroEquiv ℤ (X := Bouquet ι)).symm
  | 1 =>
    have : Module.Finite ℤ (ι →₀ ℤ) :=
      Module.Finite.equiv (Finsupp.linearEquivFunOnFinite ℤ ℤ ι).symm
    exact Module.Finite.equiv (singularHomologyOneIntEquiv (ι := ι)).symm
  | m + 2 =>
    have := singularHomology_ge_two_subsingleton (ι := ι) ℤ (n := m + 2) (by omega)
    exact ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩

/-- When `ι` is infinite, `Bouquet ι` does not have finitely generated integral homology. -/
theorem not_finitelyGeneratedHomologySpace [Infinite ι] :
    ¬FinitelyGeneratedHomologySpace (Bouquet ι) := by
  classical
  intro hfg
  have : Module.Finite ℤ (SingularHomology ℤ (Bouquet ι) 1) := hfg.fg 1
  have hfin : Module.Finite ℤ (ι →₀ ℤ) := Module.Finite.equiv singularHomologyOneIntEquiv
  obtain ⟨S, hS⟩ := hfin.fg_top
  let used : Set ι := ⋃ f ∈ S, (f.support : Set ι)
  have hused_fin : used.Finite := S.finite_toSet.biUnion fun f _ ↦ f.support.finite_toSet
  obtain ⟨i₀, hi₀⟩ := hused_fin.exists_notMem
  have hmem : Finsupp.single i₀ (1 : ℤ) ∈ Submodule.span ℤ (S : Set (ι →₀ ℤ)) := by
    rw [hS]; trivial
  have hzero : ∀ g ∈ Submodule.span ℤ (S : Set (ι →₀ ℤ)), g i₀ = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · intro f hf
      by_contra hne
      exact hi₀ (mem_biUnion hf (Finsupp.mem_support_iff.mpr hne))
    · simp
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro c a _ ha; simp [ha]
  have h1 := hzero _ hmem
  simp at h1

/-- When `ι` is infinite (`ι : Type`), `Bouquet ι` has infinite-dimensional first rational homology
and hence does not have vanishing Euler characteristic. -/
theorem not_eulerCharacteristicZeroSpace_of_infinite {ι : Type} [Infinite ι] :
    ¬EulerCharacteristicZeroSpace (Bouquet ι) := by
  classical
  intro heul
  obtain ⟨_, _, hfin, _⟩ := heul.out
  have hfin1 : Module.Finite ℚ (SingularHomology ℚ (Bouquet ι) 1) := hfin 1
  let eC := (singularHomologyCircleEquiv ℚ).2.1
  let c : SingularHomology ℚ Circle 1 := eC.symm 1
  let incl (i : ι) : C(Circle, Bouquet ι) := ⟨petalCircle i, continuous_petalCircle i⟩
  let retr (i : ι) : C(Bouquet ι, Circle) := ⟨retractCircle i, continuous_retractCircle i⟩
  let v (i : ι) : SingularHomology ℚ (Bouquet ι) 1 := singularHomologyMap ℚ (incl i) 1 c
  let φ (i : ι) : SingularHomology ℚ (Bouquet ι) 1 →ₗ[ℚ] ℚ :=
    eC.toLinearMap.comp (singularHomologyMap ℚ (retr i) 1).hom
  have hφ_self : ∀ i : ι, φ i (v i) = 1 := fun i ↦ by
    have hcomp : (retr i).comp (incl i) = ContinuousMap.id Circle :=
      ContinuousMap.ext fun z ↦ retractCircle_petalCircle_self i z
    have hmap : singularHomologyMap ℚ (incl i) 1 ≫ singularHomologyMap ℚ (retr i) 1 =
        𝟙 (SingularHomology ℚ Circle 1) := by
      rw [← singularHomologyMap_comp, hcomp, singularHomologyMap_id]
    have h1 := congrArg (fun f : SingularHomology ℚ Circle 1 ⟶ _ ↦ f c) hmap
    change eC ((singularHomologyMap ℚ (incl i) 1 ≫ singularHomologyMap ℚ (retr i) 1) c) = 1
    rw [h1]
    exact eC.apply_symm_apply 1
  have hφ_ne : ∀ i j : ι, j ≠ i → φ i (v j) = 0 := fun i j hji ↦ by
    have hcomp : (retr i).comp (incl j) = ContinuousMap.const Circle (1 : Circle) :=
      ContinuousMap.ext fun z ↦ retractCircle_petalCircle_ne hji z
    let p : C(Circle, PUnit) := ContinuousMap.const Circle PUnit.unit
    let q : C(PUnit, Circle) := ContinuousMap.const PUnit (1 : Circle)
    have hfac : (retr i).comp (incl j) = q.comp p := hcomp
    have hmap : singularHomologyMap ℚ (incl j) 1 ≫ singularHomologyMap ℚ (retr i) 1 =
        singularHomologyMap ℚ p 1 ≫ singularHomologyMap ℚ q 1 := by
      rw [← singularHomologyMap_comp, ← singularHomologyMap_comp, hfac]
    have hsub : Subsingleton (SingularHomology ℚ PUnit 1) :=
      totallyDisconnected_singularHomology_subsingleton ℚ le_rfl
    have hp0 : singularHomologyMap ℚ p 1 c = 0 := Subsingleton.elim _ _
    change eC ((singularHomologyMap ℚ (incl j) 1 ≫ singularHomologyMap ℚ (retr i) 1) c) = 0
    rw [hmap]
    change eC (singularHomologyMap ℚ q 1 (singularHomologyMap ℚ p 1 c)) = 0
    rw [hp0, map_zero, map_zero]
  have hli : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have h0 := congrArg (φ i) hsum
    rw [map_sum, map_zero] at h0
    have hterm : ∑ j ∈ s, φ i (g j • v j) = g i := by
      rw [Finset.sum_eq_single i]
      · rw [map_smul, hφ_self, smul_eq_mul, mul_one]
      · intro j _ hji; rw [map_smul, hφ_ne i j hji, smul_zero]
      · intro hnot; exact (hnot hi).elim
    rw [hterm] at h0
    exact h0
  let f : (ι →₀ ℚ) →ₗ[ℚ] SingularHomology ℚ (Bouquet ι) 1 := Finsupp.linearCombination ℚ v
  have hfin_range : Module.Finite ℚ (LinearMap.range f) := inferInstance
  have hfin_fs : Module.Finite ℚ (ι →₀ ℚ) :=
    Module.Finite.equiv (LinearEquiv.ofInjective f hli).symm
  obtain ⟨S, hS⟩ := hfin_fs.fg_top
  let used : Set ι := ⋃ g ∈ S, (g.support : Set ι)
  have hused_fin : used.Finite := S.finite_toSet.biUnion fun g _ ↦ g.support.finite_toSet
  obtain ⟨i₀, hi₀⟩ := hused_fin.exists_notMem
  have hmem : Finsupp.single i₀ (1 : ℚ) ∈ Submodule.span ℚ (S : Set (ι →₀ ℚ)) := by
    rw [hS]; trivial
  have hzero : ∀ g ∈ Submodule.span ℚ (S : Set (ι →₀ ℚ)), g i₀ = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · intro k hk
      by_contra hne
      exact hi₀ (mem_biUnion hk (Finsupp.mem_support_iff.mpr hne))
    · simp
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro c a _ ha; simp [ha]
  have h1 := hzero _ hmem
  simp at h1

/-- First rational Betti number of `FigureEight = Bouquet Bool` is `2`, computed via
Mayer–Vietoris rank-nullity. -/
theorem finrank_singularHomology_rat_one_figureEight :
    Module.finrank ℚ (SingularHomology ℚ FigureEight 1) = 2 := by
  let U : Set FigureEight := openMinusMidpoints
  let V : Set FigureEight := openMinusCenter
  have hU : IsOpen U := isOpen_openMinusMidpoints
  have hV : IsOpen V := isOpen_openMinusCenter
  have hUV : U ∪ V = Set.univ := openMinusMidpoints_union_openMinusCenter
  have hU_cnt : ContractibleSpace (U : Set FigureEight) := contractibleSpace_openMinusMidpoints
  have hU_pc : PathConnectedSpace (U : Set FigureEight) := inferInstance
  have hIoo1 : ContractibleSpace (Ioo (0 : ℝ) 1) := contractibleSpace_Ioo zero_lt_one
  have hIoo2 : ContractibleSpace (Ioo (0 : ℝ) (1 / 2)) := contractibleSpace_Ioo (by norm_num)
  -- `H_0(U; ℚ) ≃ ℚ` (dim 1), `H_0(V; ℚ) ≃ ℚ × ℚ` (dim 2), `H_0(U ∩ V; ℚ) ≃ ℚ⁴` (dim 4).
  let eU0 : SingularHomology ℚ (U : Set FigureEight) 0 ≃ₗ[ℚ] ℚ :=
    pathConnectedSingularHomologyZeroEquiv ℚ
  let eV_homeo : (V : Set FigureEight) ≃ₜ Bool × Ioo (0 : ℝ) 1 :=
    openMinusCenterHomeomorph.trans
      { toFun := fun ⟨b, r⟩ ↦ (b, r)
        invFun := fun ⟨b, r⟩ ↦ ⟨b, r⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        continuous_toFun := continuous_sigma fun _ ↦ continuous_const.prodMk continuous_id
        continuous_invFun := by
          rw [continuous_iff_continuousAt]
          rintro ⟨b₀, r₀⟩
          refine ContinuousAt.congr
            (f := fun p : Bool × Ioo (0 : ℝ) 1 ↦ (⟨b₀, p.2⟩ : Σ _ : Bool, _))
            (continuous_sigmaMk.comp continuous_snd).continuousAt ?_
          filter_upwards [(isOpen_discrete {b₀}).prod isOpen_univ |>.mem_nhds ⟨rfl, trivial⟩]
            with ⟨b, r⟩ ⟨hb, _⟩
          cases hb; rfl }
  let eV0 : SingularHomology ℚ (V : Set FigureEight) 0 ≃ₗ[ℚ] ℚ × ℚ :=
    (homotopyEquivSingularHomologyEquiv ℚ eV_homeo.toHomotopyEquiv 0).trans <|
      (boolProdSingularHomologyEquiv ℚ (Ioo (0 : ℝ) 1) 0).symm.trans <|
        (pathConnectedSingularHomologyZeroEquiv ℚ).prodCongr
          (pathConnectedSingularHomologyZeroEquiv ℚ)
  let eUV_homeo : (U ∩ V : Set FigureEight) ≃ₜ Bool × (Bool × Ioo (0 : ℝ) (1 / 2)) :=
    openInterHomeomorph.trans
      { toFun := fun ⟨⟨b₁, b₂⟩, r⟩ ↦ (b₁, (b₂, r))
        invFun := fun ⟨b₁, ⟨b₂, r⟩⟩ ↦ ⟨(b₁, b₂), r⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        continuous_toFun := continuous_sigma fun _ ↦
          continuous_const.prodMk (continuous_const.prodMk continuous_id)
        continuous_invFun := by
          rw [continuous_iff_continuousAt]
          rintro ⟨b₁, ⟨b₂, r₀⟩⟩
          refine ContinuousAt.congr
            (f := fun p : Bool × (Bool × Ioo (0 : ℝ) (1 / 2)) ↦
              (⟨(b₁, b₂), p.2.2⟩ : Σ _ : Bool × Bool, _))
            (continuous_sigmaMk.comp (continuous_snd.comp continuous_snd)).continuousAt ?_
          have hopen : IsOpen (({b₁} : Set Bool) ×ˢ
              (({b₂} : Set Bool) ×ˢ (Set.univ : Set (Ioo (0 : ℝ) (1 / 2))))) :=
            (isOpen_discrete _).prod ((isOpen_discrete _).prod isOpen_univ)
          filter_upwards [hopen.mem_nhds ⟨rfl, rfl, trivial⟩] with ⟨a₁, ⟨a₂, r⟩⟩ ⟨h1, h2, _⟩
          cases h1; cases h2; rfl }
  let eUV0 : SingularHomology ℚ (U ∩ V : Set FigureEight) 0 ≃ₗ[ℚ] (ℚ × ℚ) × (ℚ × ℚ) :=
    (homotopyEquivSingularHomologyEquiv ℚ eUV_homeo.toHomotopyEquiv 0).trans <|
      (boolProdSingularHomologyEquiv ℚ (Bool × Ioo (0 : ℝ) (1 / 2)) 0).symm.trans <|
        ((boolProdSingularHomologyEquiv ℚ (Ioo (0 : ℝ) (1 / 2)) 0).symm.trans <|
          (pathConnectedSingularHomologyZeroEquiv ℚ).prodCongr
            (pathConnectedSingularHomologyZeroEquiv ℚ)).prodCongr
        ((boolProdSingularHomologyEquiv ℚ (Ioo (0 : ℝ) (1 / 2)) 0).symm.trans <|
          (pathConnectedSingularHomologyZeroEquiv ℚ).prodCongr
            (pathConnectedSingularHomologyZeroEquiv ℚ))
  let eX0 : SingularHomology ℚ FigureEight 0 ≃ₗ[ℚ] ℚ :=
    pathConnectedSingularHomologyZeroEquiv ℚ
  have hfinU0 : Module.Finite ℚ (SingularHomology ℚ (U : Set FigureEight) 0) :=
    Module.Finite.equiv eU0.symm
  have hfinV0 : Module.Finite ℚ (SingularHomology ℚ (V : Set FigureEight) 0) :=
    Module.Finite.equiv eV0.symm
  have hfinUV0 : Module.Finite ℚ (SingularHomology ℚ (U ∩ V : Set FigureEight) 0) :=
    Module.Finite.equiv eUV0.symm
  have hfinX0 : Module.Finite ℚ (SingularHomology ℚ FigureEight 0) :=
    Module.Finite.equiv eX0.symm
  have hdimU0 : Module.finrank ℚ (SingularHomology ℚ (U : Set FigureEight) 0) = 1 := by
    rw [eU0.finrank_eq]; exact Module.finrank_self ℚ
  have hdimV0 : Module.finrank ℚ (SingularHomology ℚ (V : Set FigureEight) 0) = 2 := by
    rw [eV0.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hdimUV0 : Module.finrank ℚ (SingularHomology ℚ (U ∩ V : Set FigureEight) 0) = 4 := by
    rw [eUV0.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  have hdimX0 : Module.finrank ℚ (SingularHomology ℚ FigureEight 0) = 1 := by
    rw [eX0.finrank_eq]; exact Module.finrank_self ℚ
  -- `H_1(U; ℚ) = 0` and `H_1(V; ℚ) = 0`, so `δ : H_1(X; ℚ) → H_0(U ∩ V; ℚ)` is injective.
  have hU1_sub : Subsingleton (SingularHomology ℚ (U : Set FigureEight) 1) :=
    contractible_singularHomology_subsingleton ℚ le_rfl
  have hV1_sub : Subsingleton (SingularHomology ℚ (V : Set FigureEight) 1) := by
    have hsig := sigma_contractible_singularHomology_subsingleton ℚ (ι := Bool)
      (Y := Ioo (0 : ℝ) 1) (k := 1) le_rfl
    exact (homotopyEquivSingularHomologyEquiv ℚ
      openMinusCenterHomeomorph.toHomotopyEquiv 1).toEquiv.subsingleton
  let fIn := mayerVietorisIn ℚ U V 0
  let fOut := mayerVietorisOut ℚ U V 0
  let fDel := mayerVietorisBoundary ℚ hU hV hUV 0
  have hdel_inj : Injective fDel := fun x y hxy ↦ by
    have h0 : fDel (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨p, hp⟩ := (mayerVietoris_exact_right ℚ hU hV hUV 0 (x - y)).mp h0
    have hp0 : p = 0 := Subsingleton.elim p 0
    rw [hp0, map_zero] at hp
    exact sub_eq_zero.mp hp.symm
  have hdel_range : LinearMap.range fDel = LinearMap.ker fIn := by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ (mayerVietoris_exact_left ℚ hU hV hUV 0 y).mpr ⟨x, hx⟩,
      fun hy ↦ (mayerVietoris_exact_left ℚ hU hV hUV 0 y).mp hy⟩
  have hin_range : LinearMap.range fIn = LinearMap.ker fOut := by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ (mayerVietoris_exact_mid ℚ hU hV hUV 0 y).mpr ⟨x, hx⟩,
      fun hy ↦ (mayerVietoris_exact_mid ℚ hU hV hUV 0 y).mp hy⟩
  have hout_range : LinearMap.range fOut = ⊤ :=
    LinearMap.range_eq_top.mpr (mayerVietoris_surjective_zero ℚ hU hV hUV)
  have hrn_out := LinearMap.finrank_range_add_finrank_ker fOut
  have hrn_in := LinearMap.finrank_range_add_finrank_ker fIn
  have hdim_rout : Module.finrank ℚ (LinearMap.range fOut) = 1 := by
    rw [hout_range, finrank_top, hdimX0]
  have hdim_kout : Module.finrank ℚ (LinearMap.ker fOut) = 2 := by
    rw [Module.finrank_prod, hdimU0, hdimV0, hdim_rout] at hrn_out
    omega
  have hdim_kin : Module.finrank ℚ (LinearMap.ker fIn) = 2 := by
    rw [hin_range, hdim_kout, hdimUV0] at hrn_in
    omega
  have hfdel : Module.finrank ℚ (SingularHomology ℚ FigureEight 1) =
      Module.finrank ℚ (LinearMap.range fDel) :=
    (LinearEquiv.ofInjective fDel hdel_inj).finrank_eq
  rw [hfdel, hdel_range, hdim_kin]

/-- `FigureEight` does not have vanishing Euler characteristic (`χ = 1 - 2 = -1 ≠ 0`). -/
theorem not_eulerCharacteristicZeroSpace_figureEight :
    ¬EulerCharacteristicZeroSpace FigureEight := by
  intro ⟨N, hvan, _, hsum⟩
  have hdim0 : Module.finrank ℚ (SingularHomology ℚ FigureEight 0) = 1 := by
    rw [(pathConnectedSingularHomologyZeroEquiv ℚ (X := FigureEight)).finrank_eq]
    exact Module.finrank_self ℚ
  have hdim1 : Module.finrank ℚ (SingularHomology ℚ FigureEight 1) = 2 :=
    finrank_singularHomology_rat_one_figureEight
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have h1N : N ≤ 1 := by omega
    have hsub1 : Subsingleton (SingularHomology ℚ FigureEight 1) := hvan 1 h1N
    have h0 : Module.finrank ℚ (SingularHomology ℚ FigureEight 1) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  have hsplit : ∑ n ∈ Finset.range N,
      (-1 : ℤ) ^ n * (Module.finrank ℚ (SingularHomology ℚ FigureEight n) : ℤ) =
      ∑ n ∈ Finset.range 2,
      (-1 : ℤ) ^ n * (Module.finrank ℚ (SingularHomology ℚ FigureEight n) : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono hN2) fun n _ hn2 ↦ ?_
    have hge : 2 ≤ n := by
      simp only [Finset.mem_range, not_lt] at hn2; exact hn2
    have : Subsingleton (SingularHomology ℚ FigureEight n) :=
      singularHomology_ge_two_subsingleton ℚ hge
    simp [Module.finrank_zero_of_subsingleton]
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one, hdim0, hdim1] at hsum
  norm_num at hsum

end Bouquet

end BouquetHomology

/-! ### Part 5: Fixed-point and homeomorphism-group properties of `Bouquet ι` -/

namespace Bouquet

variable {ι : Type*}

/-- When `ι` is nonempty, `Bouquet ι` does not have the fixed-point property (retract onto one
petal and shift by `1/2`). -/
theorem not_fixedPointProperty [Nonempty ι] : ¬FixedPointProperty (Bouquet ι) := by
  classical
  intro hfpp
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let f : Bouquet ι → Bouquet ι
    | center => midpoint i₀
    | pt i r =>
      if i = i₀ then
        if hlt : r.val < 1 / 2 then pt i₀ ⟨r.val + 1 / 2, by linarith [r.property.1], by linarith⟩
        else if hgt : 1 / 2 < r.val then
          pt i₀ ⟨r.val - 1 / 2, by linarith, by linarith [r.property.2]⟩
        else center
      else midpoint i₀
  have hf : Continuous f := by
    rw [continuous_iff]
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hfun : f ∘ petal i = fun t : I ↦
          if t.val ≤ 1 / 2 then
            petal i (Set.projIcc 0 1 zero_le_one (t.val + 1 / 2))
          else
            petal i (Set.projIcc 0 1 zero_le_one (t.val - 1 / 2)) := by
        funext t
        dsimp only [Function.comp_apply]
        by_cases ht : 0 < t.val ∧ t.val < 1
        · rw [petal_of_mem_Ioo i ht.1 ht.2]
          dsimp only [f]
          rw [ite_eq_left rfl]
          rcases lt_trichotomy t.val (1 / 2) with hlt | heq | hgt
          · have hle : t.val ≤ 1 / 2 := hlt.le
            rw [dite_eq_left hlt, ite_eq_left hle]
            have hmem : t.val + 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
            rw [Set.projIcc_of_mem zero_le_one hmem]
            exact (petal_of_mem_Ioo i (t := ⟨t.val + 1 / 2, hmem.1, hmem.2⟩)
              (by linarith [ht.1]) (by linarith)).symm
          · have hnot : ¬(t.val < 1 / 2) := by linarith
            have hnot2 : ¬(1 / 2 < t.val) := by linarith
            have hle : t.val ≤ 1 / 2 := heq.le
            rw [dite_eq_right hnot, dite_eq_right hnot2, ite_eq_left hle]
            have h1 : t.val + 1 / 2 = 1 := by linarith
            rw [h1, Set.projIcc_right zero_le_one]
            exact (petal_one i).symm
          · have hnot : ¬(t.val < 1 / 2) := by linarith
            have hnotle : ¬(t.val ≤ 1 / 2) := not_le.mpr hgt
            rw [dite_eq_right hnot, dite_eq_left hgt, ite_eq_right hnotle]
            have hmem : t.val - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
            rw [Set.projIcc_of_mem zero_le_one hmem]
            exact (petal_of_mem_Ioo i (t := ⟨t.val - 1 / 2, hmem.1, hmem.2⟩)
              (by linarith) (by linarith [ht.2])).symm
        · rw [petal_of_not_mem_Ioo i ht]
          dsimp only [f]
          rcases eq_or_lt_of_le t.property.1 with h0 | h0
          · have hle : t.val ≤ 1 / 2 := by linarith
            rw [ite_eq_left hle, ← h0, zero_add]
            have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
            rw [Set.projIcc_of_mem zero_le_one hmem]
            exact (petal_half i).symm
          · have h1 : t.val = 1 := le_antisymm t.property.2 (not_lt.mp fun hlt ↦ ht ⟨h0, hlt⟩)
            have hnotle : ¬(t.val ≤ 1 / 2) := by linarith
            rw [ite_eq_right hnotle, h1]
            have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
            have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
            rw [hhalf, Set.projIcc_of_mem zero_le_one hmem]
            exact (petal_half i).symm
      rw [hfun]
      refine Continuous.if_le
        ((continuous_petal i).comp
          (continuous_projIcc.comp (continuous_subtype_val.add continuous_const)))
        ((continuous_petal i).comp
          (continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)))
        continuous_subtype_val continuous_const fun t ht ↦ ?_
      have h1 : t.val + 1 / 2 = 1 := by linarith
      have h0 : t.val - 1 / 2 = 0 := by linarith
      rw [h1, h0, Set.projIcc_right zero_le_one, Set.projIcc_left zero_le_one]
      exact (petal_one i).trans (petal_zero i).symm
    · have hfun : f ∘ petal i = fun _ ↦ midpoint i₀ := by
        funext t
        dsimp only [Function.comp_apply]
        by_cases ht : 0 < t.val ∧ t.val < 1
        · rw [petal_of_mem_Ioo i ht.1 ht.2]; simp [f, hi]
        · rw [petal_of_not_mem_Ioo i ht]
      rw [hfun]
      exact continuous_const
  obtain ⟨x, hx⟩ := hfpp.out f hf
  cases x with
  | center => exact nomatch hx
  | pt i r =>
    dsimp only [f] at hx
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl] at hx
      by_cases hlt : r.val < 1 / 2
      · rw [dite_eq_left hlt] at hx
        simp only [pt.injEq] at hx
        linarith [congrArg Subtype.val hx.2]
      · rw [dite_eq_right hlt] at hx
        by_cases hgt : 1 / 2 < r.val
        · rw [dite_eq_left hgt] at hx
          simp only [pt.injEq] at hx
          linarith [congrArg Subtype.val hx.2]
        · rw [dite_eq_right hgt] at hx
          exact nomatch hx
    · rw [ite_eq_right hi] at hx
      simp only [midpoint, pt.injEq] at hx
      exact hi hx.1.symm

/-- For `[Nontrivial ι]`, removing `center` disconnects `Bouquet ι`. -/
private lemma not_isPreconnected_compl_center [Nontrivial ι] :
    ¬IsPreconnected ({center}ᶜ : Set (Bouquet ι)) := by
  intro hconn
  obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne ι
  let U : Set (Bouquet ι) := openPetal i₁
  let V : Set (Bouquet ι) := ⋃ j ≠ i₁, openPetal j
  have hUo : IsOpen U := isOpen_openPetal i₁
  have hVo : IsOpen V := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ isOpen_openPetal j
  have hcov : ({center}ᶜ : Set (Bouquet ι)) ⊆ U ∪ V := fun x hx ↦ by
    cases x with
    | center => exact (hx rfl).elim
    | pt j r =>
      by_cases hj : j = i₁
      · subst hj; exact Or.inl ⟨r, rfl⟩
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, hj, ⟨r, rfl⟩⟩)
  have hU_ne : (({center}ᶜ : Set (Bouquet ι)) ∩ U).Nonempty :=
    ⟨midpoint i₁, ⟨by simp [midpoint], ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩⟩⟩
  have hV_ne : (({center}ᶜ : Set (Bouquet ι)) ∩ V).Nonempty :=
    ⟨midpoint i₂, ⟨by simp [midpoint],
      mem_iUnion₂.mpr ⟨i₂, hne.symm, ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩⟩⟩⟩
  obtain ⟨z, _, ⟨r₁, hz1⟩, hzV⟩ := hconn U V hUo hVo hcov hU_ne hV_ne
  obtain ⟨j, hji, r₂, hz2⟩ := mem_iUnion₂.mp hzV
  exact hji (pt.injEq .. |>.mp (hz2.symm.trans hz1)).1

/-- Removing any non-center point `pt i₀ r₀` leaves a connected subspace of `Bouquet ι`. -/
private lemma isPreconnected_compl_pt (i₀ : ι) (r₀ : Ioo (0 : ℝ) 1) :
    IsPreconnected ({pt i₀ r₀}ᶜ : Set (Bouquet ι)) := by
  have hjoin : ∀ x ∈ ({pt i₀ r₀}ᶜ : Set (Bouquet ι)),
      JoinedIn ({pt i₀ r₀}ᶜ : Set (Bouquet ι)) center x := by
    intro x hx
    cases x with
    | center => exact JoinedIn.refl (fun h ↦ nomatch h)
    | pt j s =>
      by_cases hj : j = i₀
      · subst hj
        have hsne : s.val ≠ r₀.val := fun h ↦ hx (congrArg (pt j) (Subtype.ext h))
        rcases lt_or_gt_of_ne hsne with hlt | hgt
        · refine ⟨{
            toFun := fun t ↦ petal j ⟨t.val * s.val,
              mul_nonneg t.property.1 s.property.1.le,
              (mul_le_of_le_one_left s.property.1.le t.property.2).trans s.property.2.le⟩
            continuous_toFun := (continuous_petal j).comp
              ((continuous_subtype_val.mul continuous_const).subtype_mk _)
            source' := by
              have h0 : (⟨((0 : I) : ℝ) * s.val,
                  mul_nonneg (0 : I).property.1 s.property.1.le,
                  (mul_le_of_le_one_left s.property.1.le (0 : I).property.2).trans
                    s.property.2.le⟩ : I) = 0 := Subtype.ext (zero_mul _)
              change petal j _ = center; rw [h0, petal_zero]
            target' := by
              have h1 : (⟨((1 : I) : ℝ) * s.val,
                  mul_nonneg (1 : I).property.1 s.property.1.le,
                  (mul_le_of_le_one_left s.property.1.le (1 : I).property.2).trans
                    s.property.2.le⟩ : I) = ⟨s.val, s.property.1.le, s.property.2.le⟩ :=
                Subtype.ext (one_mul _)
              change petal j _ = pt j s; rw [h1, petal_of_mem_Ioo j s.property.1 s.property.2]
          }, fun t heq ↦ ?_⟩
          dsimp only [Path.coe_mk_mk, mem_singleton_iff] at heq
          by_cases hI : 0 < t.val * s.val ∧ t.val * s.val < 1
          · rw [petal_of_mem_Ioo j hI.1 hI.2] at heq
            have hval : t.val * s.val = r₀.val := congrArg Subtype.val (pt.injEq .. |>.mp heq).2
            have hle : t.val * s.val ≤ s.val := mul_le_of_le_one_left s.property.1.le t.property.2
            linarith
          · rw [petal_of_not_mem_Ioo j hI] at heq; exact nomatch heq
        · refine ⟨{
            toFun := fun t ↦ petal j ⟨1 - t.val * (1 - s.val),
              by nlinarith [t.property.1, t.property.2, s.property.1, s.property.2],
              by nlinarith [t.property.1, s.property.2]⟩
            continuous_toFun := (continuous_petal j).comp
              ((continuous_const.sub (continuous_subtype_val.mul continuous_const)).subtype_mk _)
            source' := by
              have h1 : (⟨1 - ((0 : I) : ℝ) * (1 - s.val),
                  by nlinarith [(0 : I).property.1, (0 : I).property.2, s.property.1, s.property.2],
                  by nlinarith [(0 : I).property.1, s.property.2]⟩ : I) = 1 :=
                Subtype.ext (by simp)
              change petal j _ = center; rw [h1, petal_one]
            target' := by
              have h1 : (⟨1 - ((1 : I) : ℝ) * (1 - s.val),
                  by nlinarith [(1 : I).property.1, (1 : I).property.2, s.property.1, s.property.2],
                  by nlinarith [(1 : I).property.1, s.property.2]⟩ : I) =
                  ⟨s.val, s.property.1.le, s.property.2.le⟩ := Subtype.ext (by simp)
              change petal j _ = pt j s; rw [h1, petal_of_mem_Ioo j s.property.1 s.property.2]
          }, fun t heq ↦ ?_⟩
          dsimp only [Path.coe_mk_mk, mem_singleton_iff] at heq
          by_cases hI : 0 < 1 - t.val * (1 - s.val) ∧ 1 - t.val * (1 - s.val) < 1
          · rw [petal_of_mem_Ioo j hI.1 hI.2] at heq
            have hval : 1 - t.val * (1 - s.val) = r₀.val :=
              congrArg Subtype.val (pt.injEq .. |>.mp heq).2
            have hle : t.val * (1 - s.val) ≤ 1 - s.val :=
              mul_le_of_le_one_left (by linarith [s.property.2]) t.property.2
            linarith
          · rw [petal_of_not_mem_Ioo j hI] at heq; exact nomatch heq
      · refine ⟨{
          toFun := fun t ↦ petal j ⟨t.val * s.val,
            mul_nonneg t.property.1 s.property.1.le,
            (mul_le_of_le_one_left s.property.1.le t.property.2).trans s.property.2.le⟩
          continuous_toFun := (continuous_petal j).comp
            ((continuous_subtype_val.mul continuous_const).subtype_mk _)
          source' := by
            have h0 : (⟨((0 : I) : ℝ) * s.val,
                mul_nonneg (0 : I).property.1 s.property.1.le,
                (mul_le_of_le_one_left s.property.1.le (0 : I).property.2).trans
                  s.property.2.le⟩ : I) = 0 := Subtype.ext (zero_mul _)
            change petal j _ = center; rw [h0, petal_zero]
          target' := by
            have h1 : (⟨((1 : I) : ℝ) * s.val,
                mul_nonneg (1 : I).property.1 s.property.1.le,
                (mul_le_of_le_one_left s.property.1.le (1 : I).property.2).trans
                  s.property.2.le⟩ : I) = ⟨s.val, s.property.1.le, s.property.2.le⟩ :=
              Subtype.ext (one_mul _)
            change petal j _ = pt j s; rw [h1, petal_of_mem_Ioo j s.property.1 s.property.2]
        }, fun t heq ↦ ?_⟩
        dsimp only [Path.coe_mk_mk, mem_singleton_iff] at heq
        by_cases hI : 0 < t.val * s.val ∧ t.val * s.val < 1
        · rw [petal_of_mem_Ioo j hI.1 hI.2] at heq
          exact hj (pt.injEq .. |>.mp heq).1
        · rw [petal_of_not_mem_Ioo j hI] at heq; exact nomatch heq
  have hpc : IsPathConnected ({pt i₀ r₀}ᶜ : Set (Bouquet ι)) :=
    ⟨center, ⟨by simp, hjoin⟩⟩
  exact hpc.isConnected.isPreconnected

/-- Every autohomeomorphism of `Bouquet ι` (`[Nontrivial ι]`) fixes `center` (the unique cut point).
-/
theorem homeo_fixes_center [Nontrivial ι] (h : Bouquet ι ≃ₜ Bouquet ι) :
    h center = center := by
  cases hx : h center with
  | center => rfl
  | pt i₀ r₀ =>
    exfalso
    have himg : h '' ({center}ᶜ : Set (Bouquet ι)) = ({pt i₀ r₀}ᶜ : Set (Bouquet ι)) := by
      ext y
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro ⟨x, hxne, rfl⟩ heq
        exact hxne (h.injective (heq.trans hx.symm))
      · intro hy
        refine ⟨h.symm y, fun hEq ↦ hy ?_, h.apply_symm_apply y⟩
        rw [← h.apply_symm_apply y, hEq, hx]
    have hconn : IsPreconnected ({center}ᶜ : Set (Bouquet ι)) := by
      have h1 : h.symm '' ({pt i₀ r₀}ᶜ : Set (Bouquet ι)) = ({center}ᶜ : Set (Bouquet ι)) := by
        rw [← himg, Set.image_image]
        simp
      rw [← h1]
      exact (isPreconnected_compl_pt i₀ r₀).image h.symm h.symm.continuous.continuousOn
    exact not_isPreconnected_compl_center hconn

/-- When `ι` has at least two elements, `Bouquet ι` has the homeomorphism fixed-point property. -/
theorem homeomorphismFixedPointProperty [Nontrivial ι] :
    HomeomorphismFixedPointProperty (Bouquet ι) :=
  ⟨fun h ↦ ⟨center, homeo_fixes_center h⟩⟩

/-- When `ι` has at least two elements, `Bouquet ι` is not homogeneous. -/
theorem not_homogeneousSpace [Nontrivial ι] : ¬HomogeneousSpace (Bouquet ι) := by
  intro hhom
  obtain ⟨i₀⟩ := ‹Nontrivial ι›.to_nonempty
  obtain ⟨h, hh⟩ := hhom.out center (midpoint i₀)
  rw [homeo_fixes_center h] at hh
  exact nomatch hh

/-- When `ι` has at least two elements, `Bouquet ι` does not admit a topological group structure. -/
theorem not_admitsTopologicalGroupStructure [Nontrivial ι] :
    ¬AdmitsTopologicalGroupStructure (Bouquet ι) := by
  intro ⟨hgrp, htop⟩
  let _ : Group (Bouquet ι) := hgrp
  have _ : IsTopologicalGroup (Bouquet ι) := htop
  apply not_homogeneousSpace (ι := ι)
  refine ⟨fun x y ↦ ⟨Homeomorph.mulLeft (y * x⁻¹), ?_⟩⟩
  simp

/-- When `ι` has at least two elements, `Bouquet ι` is not strongly locally homogeneous. -/
theorem not_stronglyLocallyHomogeneousSpace [Nontrivial ι] :
    ¬StronglyLocallyHomogeneousSpace (Bouquet ι) := by
  intro hslh
  obtain ⟨U, hUo, hcU, _, htrans⟩ := hslh.out center Set.univ isOpen_univ trivial
  obtain ⟨δ, hδpos, hδsub⟩ := exists_starNbhd_subset hUo hcU
  obtain ⟨i₀⟩ := ‹Nontrivial ι›.to_nonempty
  let r : Ioo (0 : ℝ) 1 :=
    ⟨min (δ i₀ / 2) (1 / 2), lt_min (half_pos (hδpos i₀)) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hrU : pt i₀ r ∈ U :=
    hδsub (Or.inl (lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hδpos i₀))))
  obtain ⟨h, hh, _⟩ := htrans center hcU (pt i₀ r) hrU
  rw [homeo_fixes_center h] at hh
  exact nomatch hh

/-- Permuting petals induces an autohomeomorphism of `Bouquet ι`. -/
def permHomeo (e : ι ≃ ι) : Bouquet ι ≃ₜ Bouquet ι where
  toFun
    | center => center
    | pt i r => pt (e i) r
  invFun
    | center => center
    | pt i r => pt (e.symm i) r
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  continuous_toFun := by
    rw [continuous_iff]
    intro i
    have hfun : (fun t : I ↦ match petal i t with | center => center | pt j r => pt (e j) r) =
        petal (e i) := by
      funext t
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [petal_of_mem_Ioo i ht.1 ht.2, petal_of_mem_Ioo (e i) ht.1 ht.2]
      · rw [petal_of_not_mem_Ioo i ht, petal_of_not_mem_Ioo (e i) ht]
    change Continuous (fun t : I ↦ match petal i t with | center => center | pt j r => pt (e j) r)
    rw [hfun]
    exact continuous_petal (e i)
  continuous_invFun := by
    rw [continuous_iff]
    intro i
    have hfun : (fun t : I ↦ match petal i t with | center => center | pt j r => pt (e.symm j) r) =
        petal (e.symm i) := by
      funext t
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [petal_of_mem_Ioo i ht.1 ht.2, petal_of_mem_Ioo (e.symm i) ht.1 ht.2]
      · rw [petal_of_not_mem_Ioo i ht, petal_of_not_mem_Ioo (e.symm i) ht]
    change Continuous
      (fun t : I ↦ match petal i t with | center => center | pt j r => pt (e.symm j) r)
    rw [hfun]
    exact continuous_petal (e.symm i)

/-- Re-parametrizing every petal by an endpoint-fixing homeomorphism `φ : I ≃ₜ I`. -/
def radialHomeo (φ : I ≃ₜ I) (h0 : φ 0 = 0) (h1 : φ 1 = 1) : Bouquet ι ≃ₜ Bouquet ι where
  toFun
    | center => center
    | pt i r => petal i (φ ⟨r.val, r.property.1.le, r.property.2.le⟩)
  invFun
    | center => center
    | pt i r => petal i (φ.symm ⟨r.val, r.property.1.le, r.property.2.le⟩)
  left_inv x := by
    cases x with
    | center => rfl
    | pt i r =>
      let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
      have hne0 : φ rI ≠ 0 := fun h ↦
        r.property.1.ne' (congrArg Subtype.val (φ.injective (h.trans h0.symm)))
      have hne1 : φ rI ≠ 1 := fun h ↦
        r.property.2.ne (congrArg Subtype.val (φ.injective (h.trans h1.symm)))
      have hgt : 0 < (φ rI).val :=
        lt_of_le_of_ne (φ rI).property.1 (Ne.symm fun h ↦ hne0 (Subtype.ext h))
      have hlt : (φ rI).val < 1 := lt_of_le_of_ne (φ rI).property.2 (fun h ↦ hne1 (Subtype.ext h))
      dsimp only
      rw [petal_of_mem_Ioo i (t := φ rI) hgt hlt]
      have hsub : (⟨(φ rI).val, hgt.le, hlt.le⟩ : I) = φ rI := Subtype.ext rfl
      dsimp only
      rw [hsub, φ.symm_apply_apply]
      exact petal_of_mem_Ioo i (t := rI) r.property.1 r.property.2
  right_inv x := by
    cases x with
    | center => rfl
    | pt i r =>
      let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
      have h0' : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h0.symm
      have h1' : φ.symm 1 = 1 := φ.symm_apply_eq.mpr h1.symm
      have hne0 : φ.symm rI ≠ 0 := fun h ↦
        r.property.1.ne' (congrArg Subtype.val (φ.symm.injective (h.trans h0'.symm)))
      have hne1 : φ.symm rI ≠ 1 := fun h ↦
        r.property.2.ne (congrArg Subtype.val (φ.symm.injective (h.trans h1'.symm)))
      have hgt : 0 < (φ.symm rI).val :=
        lt_of_le_of_ne (φ.symm rI).property.1 (Ne.symm fun h ↦ hne0 (Subtype.ext h))
      have hlt : (φ.symm rI).val < 1 :=
        lt_of_le_of_ne (φ.symm rI).property.2 (fun h ↦ hne1 (Subtype.ext h))
      dsimp only
      rw [petal_of_mem_Ioo i (t := φ.symm rI) hgt hlt]
      have hsub : (⟨(φ.symm rI).val, hgt.le, hlt.le⟩ : I) = φ.symm rI := Subtype.ext rfl
      dsimp only
      rw [hsub, φ.apply_symm_apply]
      exact petal_of_mem_Ioo i (t := rI) r.property.1 r.property.2
  continuous_toFun := by
    rw [continuous_iff]
    intro i
    have hfun : (fun t : I ↦ match petal i t with
        | center => center | pt j r => petal j (φ ⟨r.val, r.property.1.le, r.property.2.le⟩)) =
        fun t ↦ petal i (φ t) := by
      funext t
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [petal_of_mem_Ioo i ht.1 ht.2]
      · rw [petal_of_not_mem_Ioo i ht]
        rcases eq_or_lt_of_le t.property.1 with h0t | h0t
        · have ht0 : t = 0 := Subtype.ext h0t.symm
          subst ht0; rw [h0, petal_zero]
        · have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (not_lt.mp fun h ↦ ht ⟨h0t, h⟩))
          subst ht1; rw [h1, petal_one]
    change Continuous (fun t : I ↦ match petal i t with
      | center => center | pt j r => petal j (φ ⟨r.val, r.property.1.le, r.property.2.le⟩))
    rw [hfun]
    exact (continuous_petal i).comp φ.continuous
  continuous_invFun := by
    have h0' : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h0.symm
    have h1' : φ.symm 1 = 1 := φ.symm_apply_eq.mpr h1.symm
    rw [continuous_iff]
    intro i
    have hfun : (fun t : I ↦ match petal i t with
        | center => center | pt j r => petal j (φ.symm ⟨r.val, r.property.1.le, r.property.2.le⟩)) =
        fun t ↦ petal i (φ.symm t) := by
      funext t
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [petal_of_mem_Ioo i ht.1 ht.2]
      · rw [petal_of_not_mem_Ioo i ht]
        rcases eq_or_lt_of_le t.property.1 with h0t | h0t
        · have ht0 : t = 0 := Subtype.ext h0t.symm
          subst ht0; rw [h0', petal_zero]
        · have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (not_lt.mp fun h ↦ ht ⟨h0t, h⟩))
          subst ht1; rw [h1', petal_one]
    change Continuous (fun t : I ↦ match petal i t with
      | center => center | pt j r => petal j (φ.symm ⟨r.val, r.property.1.le, r.property.2.le⟩))
    rw [hfun]
    exact (continuous_petal i).comp φ.symm.continuous

/-- Piecewise-linear endpoint-fixing homeomorphism of `I` mapping `1/2 ↦ r` for `r ∈ (0, 1)`. -/
private def intervalMidHomeo (r : Ioo (0 : ℝ) 1) : I ≃ₜ I :=
  let φfun (t : I) : I :=
    if h : t.val ≤ 1 / 2 then ⟨2 * r.val * t.val, by nlinarith [r.property.1, t.property.1],
      by nlinarith [r.property.2, t.property.1]⟩
    else ⟨r.val + 2 * (1 - r.val) * (t.val - 1 / 2),
      by nlinarith [r.property.1, r.property.2, t.property.2],
      by nlinarith [r.property.1, r.property.2, t.property.2]⟩
  let ψfun (s : I) : I :=
    if h : s.val ≤ r.val then ⟨s.val / (2 * r.val),
      div_nonneg s.property.1 (by linarith [r.property.1]),
      (div_le_one (by linarith [r.property.1])).mpr (by linarith [r.property.1])⟩
    else ⟨1 / 2 + (s.val - r.val) / (2 * (1 - r.val)),
      by have : 0 ≤ (s.val - r.val) / (2 * (1 - r.val)) :=
          div_nonneg (by linarith) (by linarith [r.property.2]); linarith,
      by have : (s.val - r.val) / (2 * (1 - r.val)) ≤ 1 / 2 :=
          (div_le_div_iff₀ (by linarith [r.property.2]) zero_lt_two).mpr
            (by linarith [s.property.2])
         linarith⟩
  { toFun := φfun
    invFun := ψfun
    left_inv := fun t ↦ by
      apply Subtype.ext
      dsimp only [φfun, ψfun]
      have hrpos : 0 < r.val := r.property.1
      have h1mr : 0 < 1 - r.val := by linarith [r.property.2]
      by_cases ht : t.val ≤ 1 / 2
      · rw [dite_eq_left ht]
        have hle : 2 * r.val * t.val ≤ r.val := by nlinarith
        rw [dite_eq_left hle]; field_simp
      · rw [dite_eq_right ht]
        have hgt : ¬(r.val + 2 * (1 - r.val) * (t.val - 1 / 2) ≤ r.val) := by nlinarith
        rw [dite_eq_right hgt]; field_simp; ring
    right_inv := fun s ↦ by
      apply Subtype.ext
      dsimp only [φfun, ψfun]
      have hrpos : 0 < r.val := r.property.1
      have h1mr : 0 < 1 - r.val := by linarith [r.property.2]
      by_cases hs : s.val ≤ r.val
      · rw [dite_eq_left hs]
        have hle : s.val / (2 * r.val) ≤ 1 / 2 :=
          (div_le_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith)
        rw [dite_eq_left hle]; field_simp
      · rw [dite_eq_right hs]
        have hgt : ¬(1 / 2 + (s.val - r.val) / (2 * (1 - r.val)) ≤ 1 / 2) := by
          have : 0 < (s.val - r.val) / (2 * (1 - r.val)) :=
            div_pos (by linarith) (by linarith)
          linarith
        rw [dite_eq_right hgt]; field_simp; ring
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hfun : (fun t : I ↦ (φfun t : ℝ)) = fun t ↦
          if t.val ≤ 1 / 2 then 2 * r.val * t.val
          else r.val + 2 * (1 - r.val) * (t.val - 1 / 2) := by
        funext t; dsimp [φfun]; split_ifs <;> rfl
      change Continuous (fun t : I ↦ (φfun t : ℝ))
      rw [hfun]
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val
        continuous_const fun t ht ↦ by rw [ht]; ring
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      have hfun : (fun s : I ↦ (ψfun s : ℝ)) = fun s ↦
          if s.val ≤ r.val then s.val / (2 * r.val)
          else 1 / 2 + (s.val - r.val) / (2 * (1 - r.val)) := by
        funext s; dsimp [ψfun]; split_ifs <;> rfl
      change Continuous (fun s : I ↦ (ψfun s : ℝ))
      rw [hfun]
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val
        continuous_const fun s hs ↦ by
          have hrne : r.val ≠ 0 := r.property.1.ne'
          rw [hs]; field_simp; ring }

private lemma intervalMidHomeo_zero (r : Ioo (0 : ℝ) 1) : intervalMidHomeo r 0 = 0 := by
  apply Subtype.ext
  have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
  change (if h : ((0 : I) : ℝ) ≤ 1 / 2 then
      (⟨2 * r.val * ((0 : I) : ℝ), by nlinarith [r.property.1, (0 : I).property.1],
        by nlinarith [r.property.2, (0 : I).property.1]⟩ : I)
    else ⟨r.val + 2 * (1 - r.val) * (((0 : I) : ℝ) - 1 / 2),
      by nlinarith [r.property.1, r.property.2, (0 : I).property.2],
      by nlinarith [r.property.1, r.property.2, (0 : I).property.2]⟩).val = 0
  rw [dite_eq_left hle]
  change 2 * r.val * 0 = 0
  ring

private lemma intervalMidHomeo_one (r : Ioo (0 : ℝ) 1) : intervalMidHomeo r 1 = 1 := by
  apply Subtype.ext
  have hnot : ¬(((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
  change (if h : ((1 : I) : ℝ) ≤ 1 / 2 then
      (⟨2 * r.val * ((1 : I) : ℝ), by nlinarith [r.property.1, (1 : I).property.1],
        by nlinarith [r.property.2, (1 : I).property.1]⟩ : I)
    else ⟨r.val + 2 * (1 - r.val) * (((1 : I) : ℝ) - 1 / 2),
      by nlinarith [r.property.1, r.property.2, (1 : I).property.2],
      by nlinarith [r.property.1, r.property.2, (1 : I).property.2]⟩).val = 1
  rw [dite_eq_right hnot]
  change r.val + 2 * (1 - r.val) * (1 - 1 / 2) = 1
  ring

private lemma intervalMidHomeo_half (r : Ioo (0 : ℝ) 1) :
    intervalMidHomeo r ⟨1 / 2, by norm_num, by norm_num⟩ =
      ⟨r.val, r.property.1.le, r.property.2.le⟩ := by
  apply Subtype.ext
  let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : halfI.val = 1 / 2 := rfl
  have hle : halfI.val ≤ 1 / 2 := le_rfl
  change (if h : halfI.val ≤ 1 / 2 then
      (⟨2 * r.val * halfI.val, by nlinarith [r.property.1, halfI.property.1],
        by rw [hhalf]; linarith [r.property.2]⟩ : I)
    else ⟨r.val + 2 * (1 - r.val) * (halfI.val - 1 / 2),
      by rw [hhalf]; linarith [r.property.1],
      by rw [hhalf]; linarith [r.property.2]⟩).val = r.val
  rw [dite_eq_left hle]
  change 2 * r.val * (1 / 2) = r.val
  ring

/-- `Bouquet ι` has finitely many homeomorphism orbits (at most 2: `{center}` and all open petals).
-/
theorem finitelyManyOrbitsSpace : FinitelyManyOrbitsSpace (Bouquet ι) := by
  classical
  by_cases hemp : IsEmpty ι
  · rw [finitelyManyOrbitsSpace_iff_exists_finite_set]
    refine ⟨{center}, finite_singleton _, fun x ↦ ?_⟩
    cases x with
    | center => exact ⟨center, rfl, Homeomorph.refl _, rfl⟩
    | pt i _ => exact (hemp.false i).elim
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨i₀⟩ := hemp
    rw [finitelyManyOrbitsSpace_iff_exists_finite_set]
    refine ⟨{center, midpoint i₀}, (finite_singleton _).insert _, fun x ↦ ?_⟩
    cases x with
    | center => exact ⟨center, Or.inl rfl, Homeomorph.refl _, rfl⟩
    | pt i r =>
      let φ := intervalMidHomeo r
      let h : Bouquet ι ≃ₜ Bouquet ι :=
        (radialHomeo φ (intervalMidHomeo_zero r) (intervalMidHomeo_one r)).trans
          (permHomeo (Equiv.swap i₀ i))
      refine ⟨midpoint i₀, Or.inr rfl, h, ?_⟩
      change permHomeo (Equiv.swap i₀ i)
        (petal i₀ (φ ⟨1 / 2, by norm_num, by norm_num⟩)) = pt i r
      rw [intervalMidHomeo_half r,
        petal_of_mem_Ioo i₀ (t := ⟨r.val, r.property.1.le, r.property.2.le⟩)
          r.property.1 r.property.2]
      simp [permHomeo]

/-- When `ι` is nonempty, `Bouquet ι` is not rigid. -/
theorem not_rigidSpace [Nonempty ι] : ¬RigidSpace (Bouquet ι) := by
  have := cwComplexSpace (ι := ι)
  have := finiteDimensionalSpace (ι := ι)
  have hnt := nontrivial (ι := ι)
  have hns : ¬Subsingleton (Bouquet ι) := not_subsingleton_iff_nontrivial.mpr hnt
  exact CWComplexes.cw_connected_finiteDimensional_not_subsingleton_not_rigid hns

/-- When `ι` is finite, `Homeo(Bouquet ι)` with the compact-open topology is a topological group.
-/
theorem compactOpenHomeoGroup_of_finite [Finite ι] : CompactOpenHomeoGroup (Bouquet ι) := by
  have := cwComplexSpace (ι := ι)
  have := locallyCompactSpace (ι := ι)
  exact CWComplexes.cw_locallyCompact_compactOpenHomeoGroup

/-- Every autohomeomorphism of `Bouquet ι` (`[Nontrivial ι]`) maps each closed petal bijectively
onto a unique closed petal. -/
private lemma homeo_maps_petal [Nontrivial ι] (h : Bouquet ι ≃ₜ Bouquet ι) (i : ι) :
    ∃ j : ι, h '' range (petal i) = range (petal j) := by
  have hmid : h (midpoint i) ≠ center := fun hc ↦ by
    have := h.injective (hc.trans (homeo_fixes_center h).symm)
    exact nomatch this
  cases hmid_eq : h (midpoint i) with
  | center => exact (hmid hmid_eq).elim
  | pt j r₀ =>
    have hmap_sub : ∀ (k : Bouquet ι ≃ₜ Bouquet ι) (a b : ι) (s₀ : Ioo (0 : ℝ) 1),
        k (midpoint a) = pt b s₀ → k '' range (petal a) ⊆ range (petal b) := by
      rintro k a b s₀ hka _ ⟨_, ⟨t, rfl⟩, rfl⟩
      by_cases ht : 0 < t.val ∧ t.val < 1
      · have hSconn : IsConnected (openPetal a) := by
          have heq : openPetal a =
              (fun r : Ioo (0 : ℝ) 1 ↦ pt a r) '' Set.univ := by ext x; simp [openPetal, eq_comm]
          have hcont : Continuous (fun r : Ioo (0 : ℝ) 1 ↦ pt a r) := by
            have hfun : (fun r : Ioo (0 : ℝ) 1 ↦ pt a r) =
                fun r ↦ petal a ⟨r.val, r.property.1.le, r.property.2.le⟩ :=
              funext fun r ↦ (petal_of_mem_Ioo a
                (t := ⟨r.val, r.property.1.le, r.property.2.le⟩)
                r.property.1 r.property.2).symm
            rw [hfun]
            exact (continuous_petal a).comp (continuous_subtype_val.subtype_mk _)
          rw [heq]
          have : ContractibleSpace (Ioo (0 : ℝ) 1) := contractibleSpace_Ioo zero_lt_one
          exact (isConnected_univ (α := Ioo (0 : ℝ) 1)).image _ hcont.continuousOn
        have himg : IsConnected (k '' openPetal a) := hSconn.image k k.continuous.continuousOn
        let Ub : Set (Bouquet ι) := openPetal b
        let Vb : Set (Bouquet ι) := ⋃ c ≠ b, openPetal c
        have hcov : k '' openPetal a ⊆ Ub ∪ Vb := by
          rintro _ ⟨x, hxS, rfl⟩
          have hne : k x ≠ center := fun hc ↦ by
            have hx0 : x = center := k.injective (hc.trans (homeo_fixes_center k).symm)
            rcases hxS with ⟨r, rfl⟩
            exact nomatch hx0
          cases hkx : k x with
          | center => exact (hne hkx).elim
          | pt c s =>
            by_cases hcb : c = b
            · subst hcb; exact Or.inl ⟨s, rfl⟩
            · exact Or.inr (mem_iUnion₂.mpr ⟨c, hcb, ⟨s, rfl⟩⟩)
        have hdisj : Disjoint Ub Vb := by
          rw [Set.disjoint_left]
          rintro _ ⟨r₁, rfl⟩ hv
          obtain ⟨c, hcb, r₂, hEq⟩ := mem_iUnion₂.mp hv
          exact hcb (pt.injEq .. |>.mp hEq.symm).1
        have hmeetU : (k '' openPetal a ∩ Ub).Nonempty :=
          ⟨k (midpoint a), ⟨midpoint a, ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩, rfl⟩,
            ⟨s₀, hka⟩⟩
        have hsubU : k '' openPetal a ⊆ Ub := by
          by_contra hnot
          obtain ⟨y, hyS, hyU⟩ := Set.not_subset.mp hnot
          have hyV : y ∈ Vb := (hcov hyS).resolve_left hyU
          obtain ⟨z, _, hzU, hzV⟩ := himg.isPreconnected Ub Vb (isOpen_openPetal b)
            (isOpen_iUnion fun c ↦ isOpen_iUnion fun _ ↦ isOpen_openPetal c)
            hcov hmeetU ⟨y, hyS, hyV⟩
          exact Set.disjoint_left.mp hdisj hzU hzV
        have hmemS : petal a t ∈ openPetal a := ⟨⟨t.val, ht.1, ht.2⟩, petal_of_mem_Ioo a ht.1 ht.2⟩
        obtain ⟨r, hr⟩ := hsubU ⟨petal a t, hmemS, rfl⟩
        exact ⟨⟨r.val, r.property.1.le, r.property.2.le⟩,
          (petal_of_mem_Ioo b (t := ⟨r.val, r.property.1.le, r.property.2.le⟩)
            r.property.1 r.property.2).trans hr.symm⟩
      · rw [petal_of_not_mem_Ioo a ht, homeo_fixes_center k]
        exact ⟨0, petal_zero b⟩
    refine ⟨j, subset_antisymm (hmap_sub h i j r₀ hmid_eq) ?_⟩
    -- For the reverse inclusion, show `h.symm (midpoint j) ∈ openPetal i`.
    have hsym_pt : h.symm (pt j r₀) = midpoint i := by
      rw [← hmid_eq, h.symm_apply_apply]
    have hsym_mid : ∃ s₀, h.symm (midpoint j) = pt i s₀ := by
      have hSconn : IsConnected (openPetal j) := by
        have heq : openPetal j = (fun r : Ioo (0 : ℝ) 1 ↦ pt j r) '' Set.univ := by
          ext x; simp [openPetal, eq_comm]
        have hcont : Continuous (fun r : Ioo (0 : ℝ) 1 ↦ pt j r) := by
          have hfun : (fun r : Ioo (0 : ℝ) 1 ↦ pt j r) =
              fun r ↦ petal j ⟨r.val, r.property.1.le, r.property.2.le⟩ :=
            funext fun r ↦ (petal_of_mem_Ioo j
              (t := ⟨r.val, r.property.1.le, r.property.2.le⟩)
              r.property.1 r.property.2).symm
          rw [hfun]
          exact (continuous_petal j).comp (continuous_subtype_val.subtype_mk _)
        rw [heq]
        have : ContractibleSpace (Ioo (0 : ℝ) 1) := contractibleSpace_Ioo zero_lt_one
        exact (isConnected_univ (α := Ioo (0 : ℝ) 1)).image _ hcont.continuousOn
      have himg : IsConnected (h.symm '' openPetal j) :=
        hSconn.image h.symm h.symm.continuous.continuousOn
      let Ui : Set (Bouquet ι) := openPetal i
      let Vi : Set (Bouquet ι) := ⋃ c ≠ i, openPetal c
      have hcov : h.symm '' openPetal j ⊆ Ui ∪ Vi := by
        rintro _ ⟨x, hxS, rfl⟩
        have hne : h.symm x ≠ center := fun hc ↦ by
          have hx0 : x = center := h.symm.injective (hc.trans (homeo_fixes_center h.symm).symm)
          rcases hxS with ⟨r, rfl⟩; exact nomatch hx0
        cases hkx : h.symm x with
        | center => exact (hne hkx).elim
        | pt c s =>
          by_cases hci : c = i
          · subst hci; exact Or.inl ⟨s, rfl⟩
          · exact Or.inr (mem_iUnion₂.mpr ⟨c, hci, ⟨s, rfl⟩⟩)
      have hdisj : Disjoint Ui Vi := by
        rw [Set.disjoint_left]
        rintro _ ⟨r₁, rfl⟩ hv
        obtain ⟨c, hci, r₂, hEq⟩ := mem_iUnion₂.mp hv
        exact hci (pt.injEq .. |>.mp hEq.symm).1
      have hmeetU : (h.symm '' openPetal j ∩ Ui).Nonempty :=
        ⟨midpoint i, ⟨pt j r₀, ⟨r₀, rfl⟩, hsym_pt⟩, ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩⟩
      have hsubU : h.symm '' openPetal j ⊆ Ui := by
        by_contra hnot
        obtain ⟨y, hyS, hyU⟩ := Set.not_subset.mp hnot
        have hyV : y ∈ Vi := (hcov hyS).resolve_left hyU
        obtain ⟨z, _, hzU, hzV⟩ := himg.isPreconnected Ui Vi (isOpen_openPetal i)
          (isOpen_iUnion fun c ↦ isOpen_iUnion fun _ ↦ isOpen_openPetal c)
          hcov hmeetU ⟨y, hyS, hyV⟩
        exact Set.disjoint_left.mp hdisj hzU hzV
      exact hsubU ⟨midpoint j, ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩, rfl⟩
    obtain ⟨s₀, hs₀⟩ := hsym_mid
    intro y hy
    have hmem := hmap_sub h.symm j i s₀ hs₀ ⟨y, hy, rfl⟩
    exact ⟨h.symm y, hmem, h.apply_symm_apply y⟩

/-- Helper for `compactOpenHomeoGroup_of_infinite`: lock petal images on a finite petal set. -/
private lemma homeo_petal_lock [Nontrivial ι] (F : Finset ι) (h₀ : Bouquet ι ≃ₜ Bouquet ι) :
    let : TopologicalSpace (Bouquet ι ≃ₜ Bouquet ι) := compactOpenHomeoTopology (Bouquet ι)
    ∃ N : Set (Bouquet ι ≃ₜ Bouquet ι), IsOpen N ∧ h₀ ∈ N ∧
      ∀ h ∈ N, ∀ i ∈ F, h '' range (petal i) = h₀ '' range (petal i) := by
  classical
  let : TopologicalSpace (Bouquet ι ≃ₜ Bouquet ι) := compactOpenHomeoTopology (Bouquet ι)
  choose tau htau using fun i ↦ homeo_maps_petal h₀ i
  let N : Set (Bouquet ι ≃ₜ Bouquet ι) :=
    ⋂ i ∈ F, Homeomorph.asContinuousMap ⁻¹'
      {f : C(Bouquet ι, Bouquet ι) | MapsTo f {midpoint i} (openPetal (tau i))}
  refine ⟨N, isOpen_biInter_finset fun i _ ↦
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton (isOpen_openPetal (tau i))).preimage
      continuous_induced_dom, ?_, ?_⟩
  · refine mem_biInter fun i _ ↦ ?_
    intro y hy
    rw [mem_singleton_iff.mp hy]
    change h₀ (midpoint i) ∈ openPetal (tau i)
    have hmem : h₀ (midpoint i) ∈ range (petal (tau i)) :=
      htau i ▸ ⟨midpoint i, ⟨⟨1 / 2, by norm_num, by norm_num⟩, petal_half i⟩, rfl⟩
    obtain ⟨t, ht⟩ := hmem
    have hne : h₀ (midpoint i) ≠ center := fun hc ↦ by
      have := h₀.injective (hc.trans (homeo_fixes_center h₀).symm)
      exact nomatch this
    have hI : 0 < t.val ∧ t.val < 1 := by
      by_contra hnot
      rw [petal_of_not_mem_Ioo (tau i) hnot] at ht
      exact hne ht.symm
    exact ⟨⟨t.val, hI.1, hI.2⟩, ht.symm.trans (petal_of_mem_Ioo (tau i) hI.1 hI.2)⟩
  · intro h hhN i hiF
    obtain ⟨j, hj⟩ := homeo_maps_petal h i
    have hmid_in : h (midpoint i) ∈ openPetal (tau i) :=
      (Set.mem_iInter₂.mp hhN i hiF) (mem_singleton (midpoint i))
    have hmid_j : h (midpoint i) ∈ range (petal j) :=
      hj ▸ ⟨midpoint i, ⟨⟨1 / 2, by norm_num, by norm_num⟩, petal_half i⟩, rfl⟩
    obtain ⟨r, hr⟩ := hmid_in
    obtain ⟨t, ht⟩ := hmid_j
    have hI : 0 < t.val ∧ t.val < 1 := by
      by_contra hnot
      rw [petal_of_not_mem_Ioo j hnot] at ht
      exact nomatch (ht.trans hr)
    rw [petal_of_mem_Ioo j hI.1 hI.2] at ht
    have hjtau : j = tau i := (pt.injEq .. |>.mp (ht.trans hr)).1
    rw [hj, hjtau, ← htau i]

/-- For any infinite `ι`, `Homeo(Bouquet ι)` with the compact-open topology is a topological group.
-/
theorem compactOpenHomeoGroup_of_infinite [Infinite ι] : CompactOpenHomeoGroup (Bouquet ι) := by
  classical
  let : TopologicalSpace (Bouquet ι ≃ₜ Bouquet ι) := compactOpenHomeoTopology (Bouquet ι)
  constructor
  · rw [continuous_induced_rng, ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hK, U, hU, rfl⟩
    rw [isOpen_iff_mem_nhds]
    rintro ⟨f₀, g₀⟩ hfg₀
    let F : Finset ι := (isCompact_finite_petals hK).toFinset
    let SF : Set (Bouquet ι) := {center} ∪ ⋃ i ∈ F, range (petal i)
    have hKsub : K ⊆ SF := fun x hx ↦ by
      cases x with
      | center => exact Or.inl rfl
      | pt i r =>
        right
        refine mem_biUnion ((Finite.mem_toFinset _).mpr ⟨r, hx⟩) ?_
        exact ⟨⟨r.val, r.property.1.le, r.property.2.le⟩,
          petal_of_mem_Ioo i (t := ⟨r.val, r.property.1.le, r.property.2.le⟩)
            r.property.1 r.property.2⟩
    have hSF_cmp : IsCompact SF :=
      isCompact_singleton.union (F.finite_toSet.isCompact_biUnion fun i _ ↦
        isCompact_range (continuous_petal i))
    obtain ⟨Nf, hNfo, hf₀Nf, hfLock⟩ := homeo_petal_lock F f₀
    let L : Set (Bouquet ι) := f₀ '' SF
    have hLcmp : IsCompact L := hSF_cmp.image f₀.continuous
    have hK1 : IsCompact (f₀ '' K) := hK.image f₀.continuous
    have hK1_sub : f₀ '' K ⊆ g₀ ⁻¹' U := by rintro _ ⟨x, hx, rfl⟩; exact hfg₀ hx
    have hdisj : Disjoint (f₀ '' K) (L \ g₀ ⁻¹' U) :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy2.2 (hK1_sub hy1)
    have hK2_cmp : IsCompact (L \ g₀ ⁻¹' U) := hLcmp.diff (hU.preimage g₀.continuous)
    obtain ⟨V, W, hVo, hWo, hsubV, hsubW, hVW⟩ :=
      SeparatedNhds.of_isCompact_isCompact hK1 hK2_cmp hdisj
    let K₂ : Set (Bouquet ι) := L \ W
    have hK₂cmp : IsCompact K₂ := hLcmp.diff hWo
    have hVLK₂ : V ∩ L ⊆ K₂ := fun y ⟨hyV, hyL⟩ ↦ ⟨hyL, fun hyW ↦ Set.disjoint_left.mp hVW hyV hyW⟩
    have hg₀K₂U : MapsTo g₀ K₂ U := fun y ⟨hyL, hyW⟩ ↦ by
      by_contra hnotU; exact hyW (hsubW ⟨hyL, hnotU⟩)
    let Af : Set (Bouquet ι ≃ₜ Bouquet ι) :=
      Nf ∩ (Homeomorph.asContinuousMap ⁻¹' {f : C(Bouquet ι, Bouquet ι) | MapsTo f K V})
    let Bg : Set (Bouquet ι ≃ₜ Bouquet ι) :=
      Homeomorph.asContinuousMap ⁻¹' {g : C(Bouquet ι, Bouquet ι) | MapsTo g K₂ U}
    have hAfo : IsOpen Af := hNfo.inter
      ((ContinuousMap.isOpen_setOfPred_mapsTo hK hVo).preimage continuous_induced_dom)
    have hBgo : IsOpen Bg :=
      (ContinuousMap.isOpen_setOfPred_mapsTo hK₂cmp hU).preimage continuous_induced_dom
    refine Filter.mem_of_superset
      (prod_mem_nhds (hAfo.mem_nhds ⟨hf₀Nf, fun x hx ↦ hsubV ⟨x, hx, rfl⟩⟩)
        (hBgo.mem_nhds hg₀K₂U)) ?_
    rintro ⟨f, g⟩ ⟨⟨hfNf, hfKV⟩, hgK₂U⟩ x hxK
    have hfxL : f x ∈ L := by
      rcases hKsub hxK with rfl | hmem
      · rw [homeo_fixes_center f]
        exact ⟨center, Or.inl rfl, homeo_fixes_center f₀⟩
      · obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.mp hmem
        have hmem_img : f x ∈ f₀ '' range (petal i) := by
          rw [← hfLock f hfNf i hiF]; exact ⟨x, hxi, rfl⟩
        obtain ⟨y, hy, hyf⟩ := hmem_img
        exact ⟨y, Or.inr (mem_biUnion hiF hy), hyf⟩
    exact hgK₂U (hVLK₂ ⟨hfKV hxK, hfxL⟩)
  · rw [continuous_induced_rng, ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hK, U, hU, rfl⟩
    rw [isOpen_iff_mem_nhds]
    intro f₀ hf₀KU
    have hK'cmp : IsCompact (f₀.symm '' K) := hK.image f₀.symm.continuous
    let F : Finset ι := (isCompact_finite_petals hK'cmp).toFinset
    let SF : Set (Bouquet ι) := {center} ∪ ⋃ i ∈ F, range (petal i)
    have hSF_cmp : IsCompact SF :=
      isCompact_singleton.union (F.finite_toSet.isCompact_biUnion fun i _ ↦
        isCompact_range (continuous_petal i))
    have hK'sub : f₀.symm '' K ⊆ SF := fun y hy ↦ by
      cases y with
      | center => exact Or.inl rfl
      | pt i r =>
        right
        refine mem_biUnion ((Finite.mem_toFinset _).mpr ⟨r, hy⟩) ?_
        exact ⟨⟨r.val, r.property.1.le, r.property.2.le⟩,
          petal_of_mem_Ioo i (t := ⟨r.val, r.property.1.le, r.property.2.le⟩)
            r.property.1 r.property.2⟩
    obtain ⟨Nf, hNfo, hf₀Nf, hfLock⟩ := homeo_petal_lock F f₀
    let Kbad : Set (Bouquet ι) := SF \ U
    have hKbad_cmp : IsCompact Kbad := hSF_cmp.diff hU
    have hf₀_bad : MapsTo f₀ Kbad Kᶜ := fun y ⟨_, hyU⟩ hfyK ↦ by
      have : f₀.symm (f₀ y) ∈ U := hf₀KU hfyK
      rw [f₀.symm_apply_apply] at this
      exact hyU this
    let A : Set (Bouquet ι ≃ₜ Bouquet ι) :=
      Nf ∩ (Homeomorph.asContinuousMap ⁻¹' {f : C(Bouquet ι, Bouquet ι) | MapsTo f Kbad Kᶜ})
    have hAo : IsOpen A := hNfo.inter
      ((ContinuousMap.isOpen_setOfPred_mapsTo hKbad_cmp hK.isClosed.isOpen_compl).preimage
        continuous_induced_dom)
    refine Filter.mem_of_superset (hAo.mem_nhds ⟨hf₀Nf, hf₀_bad⟩) ?_
    rintro f ⟨hfNf, hfbad⟩ x hxK
    have hx_img : x ∈ f '' SF := by
      have hx0 : x ∈ f₀ '' SF := ⟨f₀.symm x, hK'sub ⟨x, hxK, rfl⟩, f₀.apply_symm_apply x⟩
      obtain ⟨y, hySF, rfl⟩ := hx0
      rcases hySF with rfl | hmem
      · rw [homeo_fixes_center f₀]; exact ⟨center, Or.inl rfl, homeo_fixes_center f⟩
      · obtain ⟨i, hiF, hyi⟩ := mem_iUnion₂.mp hmem
        have : f₀ y ∈ f '' range (petal i) := by
          rw [hfLock f hfNf i hiF]; exact ⟨y, hyi, rfl⟩
        obtain ⟨z, hzi, hfz⟩ := this
        exact ⟨z, Or.inr (mem_biUnion hiF hzi), hfz⟩
    obtain ⟨y, hySF, hfy⟩ := hx_img
    have hsym : f.symm x = y := by rw [← hfy, f.symm_apply_apply]
    change f.symm x ∈ U
    rw [hsym]
    by_contra hyU
    exact hfbad ⟨hySF, hyU⟩ (hfy ▸ hxK)

end Bouquet

/-! ### Part 6: `CountableBouquet ≃ₜ Bouquet ℤ` and full profiles for the three bouquets -/

/-- The countable bouquet of circles `ℝ / ℤ` is homeomorphic to `Bouquet ℤ`. -/
def countableBouquetHomeomorph : CountableBouquet ≃ₜ Bouquet ℤ := by
  let realToBouquet (x : ℝ) : Bouquet ℤ :=
    Bouquet.petal ⌊x⌋ ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hreal_int : ∀ n : ℤ, realToBouquet (n : ℝ) = Bouquet.center := fun n ↦ by
    have h0 : (⟨Int.fract (n : ℝ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I) = 0 :=
      Subtype.ext (Int.fract_intCast n)
    simp only [realToBouquet, h0, Bouquet.petal_zero]
  have hreal_cont : Continuous realToBouquet := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ∃ n : ℤ, (n : ℝ) = x
    · obtain ⟨n, rfl⟩ := hx
      rw [ContinuousAt, hreal_int n, tendsto_def]
      intro W hW
      obtain ⟨O, hOW, hOo, hcO⟩ := _root_.mem_nhds_iff.mp hW
      obtain ⟨δ, hδpos, hδsub⟩ := Bouquet.exists_starNbhd_subset hOo hcO
      let ε : ℝ := min (min (δ n) (δ (n - 1))) (1 / 2)
      have hεpos : 0 < ε := lt_min (lt_min (hδpos n) (hδpos (n - 1))) (by norm_num)
      refine Filter.mem_of_superset (Metric.ball_mem_nhds (n : ℝ) hεpos) fun y hy ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rcases abs_lt.mp hy with ⟨hlo, hhi⟩
      have hε_le : ε ≤ 1 / 2 := min_le_right _ _
      have hε_n : ε ≤ δ n := (min_le_left _ _).trans (min_le_left _ _)
      have hε_nm1 : ε ≤ δ (n - 1) := (min_le_left _ _).trans (min_le_right _ _)
      apply hOW; apply hδsub
      rcases lt_trichotomy y (n : ℝ) with hlt | rfl | hgt
      · have hfl : ⌊y⌋ = n - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hfr : Int.fract y = y - ((n - 1 : ℤ) : ℝ) := by rw [Int.fract, hfl]
        have h0 : 0 < Int.fract y := by rw [hfr]; push_cast; linarith
        have h1 : Int.fract y < 1 := Int.fract_lt_one y
        dsimp only [realToBouquet]
        rw [hfl, Bouquet.petal_of_mem_Ioo (n - 1)
          (t := ⟨Int.fract y, Int.fract_nonneg y, h1.le⟩) h0 h1]
        right
        change 1 - δ (n - 1) < Int.fract y
        rw [hfr]; push_cast; linarith
      · rw [hreal_int n]; trivial
      · have hfl : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨hgt.le, by linarith⟩
        have hfr : Int.fract y = y - (n : ℝ) := by rw [Int.fract, hfl]
        have h0 : 0 < Int.fract y := by rw [hfr]; linarith
        have h1 : Int.fract y < 1 := Int.fract_lt_one y
        dsimp only [realToBouquet]
        rw [hfl, Bouquet.petal_of_mem_Ioo n (t := ⟨Int.fract y, Int.fract_nonneg y, h1.le⟩) h0 h1]
        left
        change Int.fract y < δ n
        rw [hfr]; linarith
    · let n : ℤ := ⌊x⌋
      have hlo : (n : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (fun h ↦ hx ⟨n, h⟩)
      have hhi : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
      let O : Set ℝ := Ioo (n : ℝ) ((n : ℝ) + 1)
      have hcont_n : Continuous (fun y : ℝ ↦
          Bouquet.petal n (Set.projIcc 0 1 zero_le_one (y - (n : ℝ)))) :=
        (Bouquet.continuous_petal n).comp
          (continuous_projIcc.comp (continuous_id.sub continuous_const))
      refine hcont_n.continuousAt.congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩] with y ⟨hy1, hy2⟩
      have hfl : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨hy1.le, hy2⟩
      have hfr : Int.fract y = y - (n : ℝ) := by rw [Int.fract, hfl]
      have hmem : y - (n : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      dsimp only [realToBouquet]
      rw [hfl, Set.projIcc_of_mem zero_le_one hmem]
      congr 1; exact Subtype.ext hfr.symm
  let toFun : CountableBouquet → Bouquet ℤ :=
    Quotient.lift realToBouquet fun a b hab ↦ by
      rcases hab with rfl | ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
      · rfl
      · rw [hreal_int m, hreal_int n]
  let invFun : Bouquet ℤ → CountableBouquet
    | Bouquet.center => Collapse.mk integerPoints 0
    | Bouquet.pt n r => Collapse.mk integerPoints ((n : ℝ) + r.val)
  have hinv_petal : ∀ (n : ℤ) (t : I),
      invFun (Bouquet.petal n t) = Collapse.mk integerPoints ((n : ℝ) + t.val) := fun n t ↦ by
    by_cases ht : 0 < t.val ∧ t.val < 1
    · rw [Bouquet.petal_of_mem_Ioo n ht.1 ht.2]
    · rw [Bouquet.petal_of_not_mem_Ioo n ht]
      rcases eq_or_lt_of_le t.property.1 with h0 | h0
      · rw [← h0, add_zero]
        exact Collapse.mk_eq_mk_of_mem ⟨0, by simp⟩ ⟨n, rfl⟩
      · have h1 : t.val = 1 := le_antisymm t.property.2 (not_lt.mp fun h ↦ ht ⟨h0, h⟩)
        rw [h1]
        exact Collapse.mk_eq_mk_of_mem ⟨0, by simp⟩ ⟨n + 1, by push_cast; rfl⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := Collapse.surjective_mk q
        change invFun (realToBouquet x) = Collapse.mk integerPoints x
        rw [hinv_petal, Int.floor_add_fract]
      right_inv := fun y ↦ by
        cases y with
        | center =>
          change realToBouquet 0 = Bouquet.center
          simpa using hreal_int 0
        | pt n r =>
          change realToBouquet ((n : ℝ) + r.val) = Bouquet.pt n r
          have hfl : ⌊(n : ℝ) + r.val⌋ = n :=
            Int.floor_eq_iff.mpr ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
          have hfr : Int.fract ((n : ℝ) + r.val) = r.val := by
            rw [Int.fract, hfl]; ring
          have ht_eq : (⟨Int.fract ((n : ℝ) + r.val), Int.fract_nonneg _,
              (Int.fract_lt_one _).le⟩ : I) = ⟨r.val, r.property.1.le, r.property.2.le⟩ :=
            Subtype.ext hfr
          dsimp only [realToBouquet]
          rw [hfl, ht_eq, Bouquet.petal_of_mem_Ioo n
            (t := ⟨r.val, r.property.1.le, r.property.2.le⟩) r.property.1 r.property.2]
      continuous_toFun := hreal_cont.quotient_lift _
      continuous_invFun := by
        rw [Bouquet.continuous_iff]
        intro n
        have hfun : invFun ∘ Bouquet.petal n = fun t : I ↦
            Collapse.mk integerPoints ((n : ℝ) + t.val) := funext (hinv_petal n)
        rw [hfun]
        exact Collapse.continuous_mk.comp (continuous_const.add continuous_subtype_val) }

/-! #### Full study profiles for `FigureEight`, `CountableBouquet`, and `UncountableBouquet` -/

namespace FigureEight

/-- `FigureEight` is a CW-complex. -/
theorem cwComplexSpace : CWComplexSpace FigureEight := Bouquet.cwComplexSpace
/-- `FigureEight` is compact. -/
theorem compactSpace : CompactSpace FigureEight := Bouquet.compactSpace
/-- `FigureEight` is locally compact. -/
theorem locallyCompactSpace : LocallyCompactSpace FigureEight := Bouquet.locallyCompactSpace
/-- `FigureEight` is separable. -/
theorem separableSpace : SeparableSpace FigureEight := Bouquet.separableSpace
/-- `FigureEight` has covering dimension at most 1. -/
theorem dimAtMostOneSpace : DimAtMostOneSpace FigureEight := Bouquet.dimAtMostOneSpace
/-- `FigureEight` is finite-dimensional. -/
theorem finiteDimensionalSpace : FiniteDimensionalSpace FigureEight :=
  Bouquet.finiteDimensionalSpace
/-- `FigureEight` is aspherical. -/
theorem asphericalSpace : AsphericalSpace FigureEight := Bouquet.asphericalSpace
/-- `FigureEight` has finitely generated fundamental group. -/
theorem finitelyGeneratedFundamentalGroupSpace :
    FinitelyGeneratedFundamentalGroupSpace FigureEight :=
  Bouquet.finitelyGeneratedFundamentalGroupSpace
/-- `FigureEight` has torsion-free fundamental group. -/
theorem torsionFreeFundamentalGroupSpace : TorsionFreeFundamentalGroupSpace FigureEight :=
  Bouquet.torsionFreeFundamentalGroupSpace
/-- `FigureEight` does not have abelian fundamental group. -/
theorem not_abelianFundamentalGroupSpace : ¬AbelianFundamentalGroupSpace FigureEight :=
  Bouquet.not_abelianFundamentalGroupSpace
/-- `FigureEight` does not have finite fundamental group. -/
theorem not_finiteFundamentalGroupSpace : ¬FiniteFundamentalGroupSpace FigureEight :=
  Bouquet.not_finiteFundamentalGroupSpace
/-- `FigureEight` is not simply connected. -/
theorem not_simplyConnectedSpace : ¬SimplyConnectedSpace FigureEight :=
  Bouquet.not_simplyConnectedSpace
/-- `FigureEight` is not contractible. -/
theorem not_contractibleSpace : ¬ContractibleSpace FigureEight := Bouquet.not_contractibleSpace
/-- `FigureEight` does not admit an H-space structure. -/
theorem not_admitsHSpaceStructure : ¬AdmitsHSpaceStructure FigureEight :=
  Bouquet.not_admitsHSpaceStructure
/-- `FigureEight` does not admit a topological group structure. -/
theorem not_admitsTopologicalGroupStructure : ¬AdmitsTopologicalGroupStructure FigureEight :=
  Bouquet.not_admitsTopologicalGroupStructure
/-- `FigureEight` has torsion-free homology. -/
theorem torsionFreeHomologySpace : TorsionFreeHomologySpace FigureEight :=
  Bouquet.torsionFreeHomologySpace
/-- `FigureEight` has finitely generated homology. -/
theorem finitelyGeneratedHomologySpace : FinitelyGeneratedHomologySpace FigureEight :=
  Bouquet.finitelyGeneratedHomologySpace
/-- `FigureEight` does not have trivial first homology. -/
theorem not_trivialFirstHomologySpace : ¬TrivialFirstHomologySpace FigureEight :=
  Bouquet.not_trivialFirstHomologySpace
/-- `FigureEight` is not acyclic. -/
theorem not_acyclicSpace : ¬AcyclicSpace FigureEight := Bouquet.not_acyclicSpace
/-- `FigureEight` is not rationally acyclic. -/
theorem not_rationallyAcyclicSpace : ¬RationallyAcyclicSpace FigureEight :=
  Bouquet.not_rationallyAcyclicSpace
/-- `FigureEight` does not have vanishing Euler characteristic (`χ = -1`). -/
theorem not_eulerCharacteristicZeroSpace : ¬EulerCharacteristicZeroSpace FigureEight :=
  Bouquet.not_eulerCharacteristicZeroSpace_figureEight
/-- `FigureEight` does not have the fixed-point property. -/
theorem not_fixedPointProperty : ¬FixedPointProperty FigureEight := Bouquet.not_fixedPointProperty
/-- `FigureEight` has the homeomorphism fixed-point property. -/
theorem homeomorphismFixedPointProperty : HomeomorphismFixedPointProperty FigureEight :=
  Bouquet.homeomorphismFixedPointProperty
/-- `FigureEight` has finitely many homeomorphism orbits. -/
theorem finitelyManyOrbitsSpace : FinitelyManyOrbitsSpace FigureEight :=
  Bouquet.finitelyManyOrbitsSpace
/-- `FigureEight` is not homogeneous. -/
theorem not_homogeneousSpace : ¬HomogeneousSpace FigureEight := Bouquet.not_homogeneousSpace
/-- `FigureEight` is not strongly locally homogeneous. -/
theorem not_stronglyLocallyHomogeneousSpace : ¬StronglyLocallyHomogeneousSpace FigureEight :=
  Bouquet.not_stronglyLocallyHomogeneousSpace
/-- `FigureEight` is not rigid. -/
theorem not_rigidSpace : ¬RigidSpace FigureEight := Bouquet.not_rigidSpace
/-- `FigureEight` has a compact-open topological homeomorphism group. -/
theorem compactOpenHomeoGroup : CompactOpenHomeoGroup FigureEight :=
  Bouquet.compactOpenHomeoGroup_of_finite

end FigureEight

namespace CountableBouquet

/-- `CountableBouquet` is a CW-complex. -/
theorem cwComplexSpace : CWComplexSpace CountableBouquet :=
  (Homeomorph.cwComplexSpace_iff countableBouquetHomeomorph).mpr Bouquet.cwComplexSpace
/-- `CountableBouquet` is not compact. -/
theorem not_compactSpace : ¬CompactSpace CountableBouquet := fun _ ↦
  Bouquet.not_compactSpace (ι := ℤ)
    ((Homeomorph.compactSpace_iff countableBouquetHomeomorph).mp inferInstance)
/-- `CountableBouquet` is not locally compact. -/
theorem not_locallyCompactSpace : ¬LocallyCompactSpace CountableBouquet := fun _ ↦
  Bouquet.not_locallyCompactSpace (ι := ℤ)
    ((Homeomorph.locallyCompactSpace_iff countableBouquetHomeomorph).mp inferInstance)
/-- `CountableBouquet` is separable. -/
theorem separableSpace : SeparableSpace CountableBouquet :=
  (Homeomorph.separableSpace_iff countableBouquetHomeomorph).mpr Bouquet.separableSpace
/-- `CountableBouquet` has covering dimension at most 1. -/
theorem dimAtMostOneSpace : DimAtMostOneSpace CountableBouquet :=
  (Homeomorph.dimAtMostOneSpace_iff countableBouquetHomeomorph).mpr Bouquet.dimAtMostOneSpace
/-- `CountableBouquet` is finite-dimensional. -/
theorem finiteDimensionalSpace : FiniteDimensionalSpace CountableBouquet :=
  (Homeomorph.finiteDimensionalSpace_iff countableBouquetHomeomorph).mpr
    Bouquet.finiteDimensionalSpace
/-- `CountableBouquet` is aspherical. -/
theorem asphericalSpace : AsphericalSpace CountableBouquet :=
  (Homeomorph.asphericalSpace_iff countableBouquetHomeomorph).mpr Bouquet.asphericalSpace
/-- `CountableBouquet` does not have finitely generated fundamental group. -/
theorem not_finitelyGeneratedFundamentalGroupSpace :
    ¬FinitelyGeneratedFundamentalGroupSpace CountableBouquet := fun h ↦
  Bouquet.not_finitelyGeneratedFundamentalGroupSpace (ι := ℤ)
    ((Homeomorph.finitelyGeneratedFundamentalGroupSpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` has torsion-free fundamental group. -/
theorem torsionFreeFundamentalGroupSpace : TorsionFreeFundamentalGroupSpace CountableBouquet :=
  (Homeomorph.torsionFreeFundamentalGroupSpace_iff countableBouquetHomeomorph).mpr
    Bouquet.torsionFreeFundamentalGroupSpace
/-- `CountableBouquet` does not have abelian fundamental group. -/
theorem not_abelianFundamentalGroupSpace : ¬AbelianFundamentalGroupSpace CountableBouquet := fun h ↦
  Bouquet.not_abelianFundamentalGroupSpace (ι := ℤ)
    ((Homeomorph.abelianFundamentalGroupSpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` does not have finite fundamental group. -/
theorem not_finiteFundamentalGroupSpace : ¬FiniteFundamentalGroupSpace CountableBouquet := fun h ↦
  Bouquet.not_finiteFundamentalGroupSpace (ι := ℤ)
    ((Homeomorph.finiteFundamentalGroupSpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` is not simply connected. -/
theorem not_simplyConnectedSpace : ¬SimplyConnectedSpace CountableBouquet := fun h ↦
  Bouquet.not_simplyConnectedSpace (ι := ℤ)
    ((Homeomorph.simplyConnectedSpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` is not contractible. -/
theorem not_contractibleSpace : ¬ContractibleSpace CountableBouquet := fun h ↦
  Bouquet.not_contractibleSpace (ι := ℤ)
    ((Homeomorph.contractibleSpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` does not admit an H-space structure. -/
theorem not_admitsHSpaceStructure : ¬AdmitsHSpaceStructure CountableBouquet := fun h ↦
  Bouquet.not_admitsHSpaceStructure (ι := ℤ)
    ((Homeomorph.admitsHSpaceStructure_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` does not admit a topological group structure. -/
theorem not_admitsTopologicalGroupStructure : ¬AdmitsTopologicalGroupStructure CountableBouquet :=
  fun h ↦ Bouquet.not_admitsTopologicalGroupStructure (ι := ℤ)
    ((Homeomorph.admitsTopologicalGroupStructure_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` has torsion-free homology. -/
theorem torsionFreeHomologySpace : TorsionFreeHomologySpace CountableBouquet :=
  (Homeomorph.torsionFreeHomologySpace_iff countableBouquetHomeomorph).mpr
    Bouquet.torsionFreeHomologySpace
/-- `CountableBouquet` does not have finitely generated homology. -/
theorem not_finitelyGeneratedHomologySpace : ¬FinitelyGeneratedHomologySpace CountableBouquet :=
  fun h ↦ Bouquet.not_finitelyGeneratedHomologySpace (ι := ℤ)
    ((Homeomorph.finitelyGeneratedHomologySpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` does not have trivial first homology. -/
theorem not_trivialFirstHomologySpace : ¬TrivialFirstHomologySpace CountableBouquet := fun h ↦
  Bouquet.not_trivialFirstHomologySpace (ι := ℤ)
    ((Homeomorph.trivialFirstHomologySpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` is not acyclic. -/
theorem not_acyclicSpace : ¬AcyclicSpace CountableBouquet := fun h ↦
  Bouquet.not_acyclicSpace (ι := ℤ)
    ((Homeomorph.acyclicSpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` is not rationally acyclic. -/
theorem not_rationallyAcyclicSpace : ¬RationallyAcyclicSpace CountableBouquet := fun h ↦
  Bouquet.not_rationallyAcyclicSpace (ι := ℤ)
    ((Homeomorph.rationallyAcyclicSpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` does not have vanishing Euler characteristic. -/
theorem not_eulerCharacteristicZeroSpace : ¬EulerCharacteristicZeroSpace CountableBouquet :=
  fun h ↦ Bouquet.not_eulerCharacteristicZeroSpace_of_infinite (ι := ℤ)
    ((Homeomorph.eulerCharacteristicZeroSpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` does not have the fixed-point property. -/
theorem not_fixedPointProperty : ¬FixedPointProperty CountableBouquet := fun h ↦
  Bouquet.not_fixedPointProperty (ι := ℤ)
    ((Homeomorph.fixedPointProperty_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` has the homeomorphism fixed-point property. -/
theorem homeomorphismFixedPointProperty : HomeomorphismFixedPointProperty CountableBouquet :=
  (Homeomorph.homeomorphismFixedPointProperty_iff countableBouquetHomeomorph).mpr
    Bouquet.homeomorphismFixedPointProperty
/-- `CountableBouquet` has finitely many homeomorphism orbits. -/
theorem finitelyManyOrbitsSpace : FinitelyManyOrbitsSpace CountableBouquet :=
  (Homeomorph.finitelyManyOrbitsSpace_iff countableBouquetHomeomorph).mpr
    Bouquet.finitelyManyOrbitsSpace
/-- `CountableBouquet` is not homogeneous. -/
theorem not_homogeneousSpace : ¬HomogeneousSpace CountableBouquet := fun h ↦
  Bouquet.not_homogeneousSpace (ι := ℤ)
    ((Homeomorph.homogeneousSpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` is not strongly locally homogeneous. -/
theorem not_stronglyLocallyHomogeneousSpace :
    ¬StronglyLocallyHomogeneousSpace CountableBouquet := fun h ↦
  Bouquet.not_stronglyLocallyHomogeneousSpace (ι := ℤ)
    ((Homeomorph.stronglyLocallyHomogeneousSpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` is not rigid. -/
theorem not_rigidSpace : ¬RigidSpace CountableBouquet := fun h ↦
  Bouquet.not_rigidSpace (ι := ℤ)
    ((Homeomorph.rigidSpace_iff countableBouquetHomeomorph).mp h)
/-- `CountableBouquet` has a compact-open topological homeomorphism group. -/
theorem compactOpenHomeoGroup : CompactOpenHomeoGroup CountableBouquet :=
  (Homeomorph.compactOpenHomeoGroup_iff countableBouquetHomeomorph).mpr
    Bouquet.compactOpenHomeoGroup_of_infinite

end CountableBouquet

namespace UncountableBouquet

/-- `UncountableBouquet` is a CW-complex. -/
theorem cwComplexSpace : CWComplexSpace UncountableBouquet := Bouquet.cwComplexSpace
/-- `UncountableBouquet` is not compact. -/
theorem not_compactSpace : ¬CompactSpace UncountableBouquet := Bouquet.not_compactSpace
/-- `UncountableBouquet` is not locally compact. -/
theorem not_locallyCompactSpace : ¬LocallyCompactSpace UncountableBouquet :=
  Bouquet.not_locallyCompactSpace
/-- `UncountableBouquet` is not separable. -/
theorem not_separableSpace : ¬SeparableSpace UncountableBouquet :=
  Bouquet.not_separableSpace_uncountableBouquet
/-- `UncountableBouquet` has covering dimension at most 1. -/
theorem dimAtMostOneSpace : DimAtMostOneSpace UncountableBouquet := Bouquet.dimAtMostOneSpace
/-- `UncountableBouquet` is finite-dimensional. -/
theorem finiteDimensionalSpace : FiniteDimensionalSpace UncountableBouquet :=
  Bouquet.finiteDimensionalSpace
/-- `UncountableBouquet` is aspherical. -/
theorem asphericalSpace : AsphericalSpace UncountableBouquet := Bouquet.asphericalSpace
/-- `UncountableBouquet` does not have finitely generated fundamental group. -/
theorem not_finitelyGeneratedFundamentalGroupSpace :
    ¬FinitelyGeneratedFundamentalGroupSpace UncountableBouquet :=
  Bouquet.not_finitelyGeneratedFundamentalGroupSpace
/-- `UncountableBouquet` has torsion-free fundamental group. -/
theorem torsionFreeFundamentalGroupSpace :
    TorsionFreeFundamentalGroupSpace UncountableBouquet :=
  Bouquet.torsionFreeFundamentalGroupSpace
/-- `UncountableBouquet` does not have abelian fundamental group. -/
theorem not_abelianFundamentalGroupSpace : ¬AbelianFundamentalGroupSpace UncountableBouquet :=
  Bouquet.not_abelianFundamentalGroupSpace
/-- `UncountableBouquet` does not have finite fundamental group. -/
theorem not_finiteFundamentalGroupSpace : ¬FiniteFundamentalGroupSpace UncountableBouquet :=
  Bouquet.not_finiteFundamentalGroupSpace
/-- `UncountableBouquet` is not simply connected. -/
theorem not_simplyConnectedSpace : ¬SimplyConnectedSpace UncountableBouquet :=
  Bouquet.not_simplyConnectedSpace
/-- `UncountableBouquet` is not contractible. -/
theorem not_contractibleSpace : ¬ContractibleSpace UncountableBouquet :=
  Bouquet.not_contractibleSpace
/-- `UncountableBouquet` does not admit an H-space structure. -/
theorem not_admitsHSpaceStructure : ¬AdmitsHSpaceStructure UncountableBouquet :=
  Bouquet.not_admitsHSpaceStructure
/-- `UncountableBouquet` does not admit a topological group structure. -/
theorem not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure UncountableBouquet :=
  Bouquet.not_admitsTopologicalGroupStructure
/-- `UncountableBouquet` has torsion-free homology. -/
theorem torsionFreeHomologySpace : TorsionFreeHomologySpace UncountableBouquet :=
  Bouquet.torsionFreeHomologySpace
/-- `UncountableBouquet` does not have finitely generated homology. -/
theorem not_finitelyGeneratedHomologySpace : ¬FinitelyGeneratedHomologySpace UncountableBouquet :=
  Bouquet.not_finitelyGeneratedHomologySpace
/-- `UncountableBouquet` does not have trivial first homology. -/
theorem not_trivialFirstHomologySpace : ¬TrivialFirstHomologySpace UncountableBouquet :=
  Bouquet.not_trivialFirstHomologySpace
/-- `UncountableBouquet` is not acyclic. -/
theorem not_acyclicSpace : ¬AcyclicSpace UncountableBouquet := Bouquet.not_acyclicSpace
/-- `UncountableBouquet` is not rationally acyclic. -/
theorem not_rationallyAcyclicSpace : ¬RationallyAcyclicSpace UncountableBouquet :=
  Bouquet.not_rationallyAcyclicSpace
/-- `UncountableBouquet` does not have vanishing Euler characteristic. -/
theorem not_eulerCharacteristicZeroSpace : ¬EulerCharacteristicZeroSpace UncountableBouquet :=
  Bouquet.not_eulerCharacteristicZeroSpace_of_infinite
/-- `UncountableBouquet` does not have the fixed-point property. -/
theorem not_fixedPointProperty : ¬FixedPointProperty UncountableBouquet :=
  Bouquet.not_fixedPointProperty
/-- `UncountableBouquet` has the homeomorphism fixed-point property. -/
theorem homeomorphismFixedPointProperty : HomeomorphismFixedPointProperty UncountableBouquet :=
  Bouquet.homeomorphismFixedPointProperty
/-- `UncountableBouquet` has finitely many homeomorphism orbits. -/
theorem finitelyManyOrbitsSpace : FinitelyManyOrbitsSpace UncountableBouquet :=
  Bouquet.finitelyManyOrbitsSpace
/-- `UncountableBouquet` is not homogeneous. -/
theorem not_homogeneousSpace : ¬HomogeneousSpace UncountableBouquet := Bouquet.not_homogeneousSpace
/-- `UncountableBouquet` is not strongly locally homogeneous. -/
theorem not_stronglyLocallyHomogeneousSpace :
    ¬StronglyLocallyHomogeneousSpace UncountableBouquet :=
  Bouquet.not_stronglyLocallyHomogeneousSpace
/-- `UncountableBouquet` is not rigid. -/
theorem not_rigidSpace : ¬RigidSpace UncountableBouquet := Bouquet.not_rigidSpace
/-- `UncountableBouquet` has a compact-open topological homeomorphism group. -/
theorem compactOpenHomeoGroup : CompactOpenHomeoGroup UncountableBouquet :=
  Bouquet.compactOpenHomeoGroup_of_infinite

end UncountableBouquet

/-! ### Part 7: The tadpole space `Tadpole` (`S¹ ∨ [0, 1]`) -/

/-- The tadpole space `S¹ ∨ [0, 1]`: a circle with a closed interval (tail/stem) attached at a
single branch point. It is a compact 1-dimensional CW-complex homotopy equivalent to `Circle`
(hence aspherical and an H-space with `χ = 0`), yet non-homogeneous with the homeomorphism
fixed-point property. -/
inductive Tadpole : Type
  | branch : Tadpole
  | loopPt (r : Ioo (0 : ℝ) 1) : Tadpole
  | stemPt (r : Ioc (0 : ℝ) 1) : Tadpole

namespace Tadpole

/-- The characteristic map `I → Tadpole` of the loop, sending `0, 1 ↦ branch`. -/
def loop (t : I) : Tadpole :=
  if h : 0 < t.val ∧ t.val < 1 then loopPt ⟨t.val, h.1, h.2⟩ else branch

/-- The characteristic map `I → Tadpole` of the stem, sending `0 ↦ branch` and `t > 0 ↦ stemPt t`.
-/
def stem (t : I) : Tadpole :=
  if h : 0 < t.val then stemPt ⟨t.val, h, t.property.2⟩ else branch

/-- The free endpoint (`tip`) of the stem of `Tadpole`. -/
def tip : Tadpole := stemPt ⟨1, zero_lt_one, le_rfl⟩

/-- The midpoint of the loop of `Tadpole`. -/
def loopMid : Tadpole := loopPt ⟨1 / 2, by norm_num, by norm_num⟩

/-- The midpoint of the stem of `Tadpole`. -/
def stemMid : Tadpole := stemPt ⟨1 / 2, by norm_num, by norm_num⟩

/-- Loop map sends `0` to `branch`. -/
lemma loop_zero : loop 0 = branch := by simp [loop]
/-- Loop map sends `1` to `branch`. -/
lemma loop_one : loop 1 = branch := by simp [loop]

/-- Loop map on the open unit interval `(0, 1)`. -/
lemma loop_of_mem_Ioo {t : I} (h0 : 0 < t.val) (h1 : t.val < 1) :
    loop t = loopPt ⟨t.val, h0, h1⟩ := by
  unfold loop; exact dite_eq_left ⟨h0, h1⟩

/-- Loop map sends endpoints outside `(0, 1)` to `branch`. -/
lemma loop_of_not_mem_Ioo {t : I} (h : ¬(0 < t.val ∧ t.val < 1)) : loop t = branch := by
  unfold loop; exact dite_eq_right h

/-- Loop map sends `1/2` to `loopMid`. -/
lemma loop_half : loop ⟨1 / 2, by norm_num, by norm_num⟩ = loopMid :=
  loop_of_mem_Ioo (by norm_num) (by norm_num)

/-- Stem map sends `0` to `branch`. -/
lemma stem_zero : stem 0 = branch := by simp [stem]

/-- Stem map on `(0, 1]`. -/
lemma stem_of_pos {t : I} (h0 : 0 < t.val) : stem t = stemPt ⟨t.val, h0, t.property.2⟩ := by
  unfold stem; exact dite_eq_left h0

/-- Stem map sends `1` to `tip`. -/
lemma stem_one : stem 1 = tip := stem_of_pos zero_lt_one

/-- Stem map sends `1/2` to `stemMid`. -/
lemma stem_half : stem ⟨1 / 2, by norm_num, by norm_num⟩ = stemMid := stem_of_pos (by norm_num)

/-- The CW (weak) topology on `Tadpole` coinduced by `loop` and `stem`. -/
instance instTopologicalSpace : TopologicalSpace Tadpole :=
  TopologicalSpace.coinduced loop inferInstance ⊔ TopologicalSpace.coinduced stem inferInstance

/-- A set in `Tadpole` is open iff its preimages under `loop` and `stem` are open in `I`. -/
lemma isOpen_iff (U : Set Tadpole) :
    IsOpen U ↔ IsOpen (loop ⁻¹' U) ∧ IsOpen (stem ⁻¹' U) :=
  Iff.rfl

/-- A set in `Tadpole` is closed iff its preimages under `loop` and `stem` are closed in `I`. -/
lemma isClosed_iff (F : Set Tadpole) :
    IsClosed F ↔ IsClosed (loop ⁻¹' F) ∧ IsClosed (stem ⁻¹' F) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

/-- The loop characteristic map `loop : I → Tadpole` is continuous. -/
lemma continuous_loop : Continuous loop := by
  rw [continuous_def]; intro U hU; exact ((isOpen_iff U).mp hU).1

/-- The stem characteristic map `stem : I → Tadpole` is continuous. -/
lemma continuous_stem : Continuous stem := by
  rw [continuous_def]; intro U hU; exact ((isOpen_iff U).mp hU).2

/-- A map out of `Tadpole` is continuous iff its compositions with `loop` and `stem` are
continuous. -/
lemma continuous_iff {Z : Type*} [TopologicalSpace Z] (f : Tadpole → Z) :
    Continuous f ↔ Continuous (f ∘ loop) ∧ Continuous (f ∘ stem) := by
  constructor
  · intro hf; exact ⟨hf.comp continuous_loop, hf.comp continuous_stem⟩
  · rintro ⟨hl, hs⟩
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff]
    exact ⟨hl.isOpen_preimage U hU, hs.isOpen_preimage U hU⟩

/-- The open loop `{loopPt r | r ∈ (0, 1)}`. -/
def openLoop : Set Tadpole := {x | ∃ r, x = loopPt r}

/-- The open stem `{stemPt r | r ∈ (0, 1]}`. -/
def openStem : Set Tadpole := {x | ∃ r, x = stemPt r}

/-- The open stem interior `{stemPt r | r ∈ (0, 1)}`. -/
def openStemInt : Set Tadpole :=
  {x | ∃ r : Ioo (0 : ℝ) 1, x = stemPt ⟨r.val, r.property.1, r.property.2.le⟩}

/-- `openLoop` is open in `Tadpole`. -/
lemma isOpen_openLoop : IsOpen openLoop := by
  rw [isOpen_iff]
  constructor
  · have heq : loop ⁻¹' openLoop = {t : I | 0 < t.val ∧ t.val < 1} := by
      ext t
      simp only [mem_preimage, openLoop, mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr⟩
        by_contra hnot
        rw [loop_of_not_mem_Ioo hnot] at hr; exact nomatch hr
      · rintro ⟨h0, h1⟩; exact ⟨⟨t.val, h0, h1⟩, loop_of_mem_Ioo h0 h1⟩
    rw [heq]
    exact (isOpen_Ioi.preimage continuous_subtype_val).inter
      (isOpen_Iio.preimage continuous_subtype_val)
  · have heq : stem ⁻¹' openLoop = ∅ := by
      ext t
      simp only [mem_preimage, openLoop, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
      intro r hr
      by_cases ht : 0 < t.val
      · rw [stem_of_pos ht] at hr; exact nomatch hr
      · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
        subst h0; rw [stem_zero] at hr; exact nomatch hr
    rw [heq]; exact isOpen_empty

/-- `openStem` is open in `Tadpole`. -/
lemma isOpen_openStem : IsOpen openStem := by
  rw [isOpen_iff]
  constructor
  · have heq : loop ⁻¹' openStem = ∅ := by
      ext t
      simp only [mem_preimage, openStem, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
      intro r hr
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [loop_of_mem_Ioo ht.1 ht.2] at hr; exact nomatch hr
      · rw [loop_of_not_mem_Ioo ht] at hr; exact nomatch hr
    rw [heq]; exact isOpen_empty
  · have heq : stem ⁻¹' openStem = {t : I | 0 < t.val} := by
      ext t
      simp only [mem_preimage, openStem, mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr⟩
        by_contra hnot
        have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp hnot) t.property.1)
        subst h0; rw [stem_zero] at hr; exact nomatch hr
      · intro h0; exact ⟨⟨t.val, h0, t.property.2⟩, stem_of_pos h0⟩
    rw [heq]; exact isOpen_Ioi.preimage continuous_subtype_val

/-- `openStemInt` is open in `Tadpole`. -/
lemma isOpen_openStemInt : IsOpen openStemInt := by
  rw [isOpen_iff]
  constructor
  · have heq : loop ⁻¹' openStemInt = ∅ := by
      ext t
      simp only [mem_preimage, openStemInt, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_exists]
      intro r hr
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [loop_of_mem_Ioo ht.1 ht.2] at hr; exact nomatch hr
      · rw [loop_of_not_mem_Ioo ht] at hr; exact nomatch hr
    rw [heq]; exact isOpen_empty
  · have heq : stem ⁻¹' openStemInt = {t : I | 0 < t.val ∧ t.val < 1} := by
      ext t
      simp only [mem_preimage, openStemInt, mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr⟩
        by_cases h0 : 0 < t.val
        · rw [stem_of_pos h0] at hr
          have hval : t.val = r.val := congrArg Subtype.val (stemPt.injEq .. |>.mp hr)
          exact ⟨h0, hval ▸ r.property.2⟩
        · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp h0) t.property.1)
          subst ht0; rw [stem_zero] at hr; exact nomatch hr
      · rintro ⟨h0, h1⟩; exact ⟨⟨t.val, h0, h1⟩, stem_of_pos h0⟩
    rw [heq]
    exact (isOpen_Ioi.preimage continuous_subtype_val).inter
      (isOpen_Iio.preimage continuous_subtype_val)

/-- Star neighbourhood around `branch` of radius `δ > 0`. -/
def starNbhd (δ : ℝ) : Set Tadpole :=
  {x | match x with
    | branch => True
    | loopPt r => r.val < δ ∨ 1 - δ < r.val
    | stemPt r => r.val < δ}

/-- Every star neighbourhood of radius `δ > 0` around `branch` is open in `Tadpole`. -/
lemma isOpen_starNbhd {δ : ℝ} (hδ : 0 < δ) : IsOpen (starNbhd δ) := by
  rw [isOpen_iff]
  constructor
  · have heq : loop ⁻¹' starNbhd δ = {t : I | t.val < δ ∨ 1 - δ < t.val} := by
      ext t
      simp only [mem_preimage, starNbhd, mem_ofPred_eq]
      by_cases ht : 0 < t.val ∧ t.val < 1
      · simp [loop, ht]
      · simp only [loop, ht, ↓reduceDIte, true_iff]
        rcases eq_or_lt_of_le t.property.1 with h0 | h0
        · left; linarith
        · have h1 : t.val = 1 := le_antisymm t.property.2 (not_lt.mp fun h ↦ ht ⟨h0, h⟩)
          right; linarith
    rw [heq]
    exact (isOpen_Iio.preimage continuous_subtype_val).union
      (isOpen_Ioi.preimage continuous_subtype_val)
  · have heq : stem ⁻¹' starNbhd δ = {t : I | t.val < δ} := by
      ext t
      simp only [mem_preimage, starNbhd, mem_ofPred_eq]
      by_cases ht : 0 < t.val
      · simp [stem, ht]
      · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
        subst h0; simp [stem_zero, hδ]
    rw [heq]; exact isOpen_Iio.preimage continuous_subtype_val

/-- Every open neighbourhood of `branch` in `Tadpole` contains a `starNbhd δ` (`0 < δ < 1/2`). -/
lemma exists_starNbhd_subset {U : Set Tadpole} (hUo : IsOpen U) (hb : branch ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ starNbhd δ ⊆ U := by
  have h1 : IsOpen (loop ⁻¹' U) := ((isOpen_iff U).mp hUo).1
  have h2 : IsOpen (stem ⁻¹' U) := ((isOpen_iff U).mp hUo).2
  have h0l : (0 : I) ∈ loop ⁻¹' U := by simp [loop_zero, hb]
  have h1l : (1 : I) ∈ loop ⁻¹' U := by simp [loop_one, hb]
  have h0s : (0 : I) ∈ stem ⁻¹' U := by simp [stem_zero, hb]
  obtain ⟨r1, hr1pos, hr1⟩ := Metric.isOpen_iff.mp h1 0 h0l
  obtain ⟨r2, hr2pos, hr2⟩ := Metric.isOpen_iff.mp h1 1 h1l
  obtain ⟨r3, hr3pos, hr3⟩ := Metric.isOpen_iff.mp h2 0 h0s
  let δ : ℝ := min (min (min r1 r2) r3) (1 / 4)
  have hδpos : 0 < δ := lt_min (lt_min (lt_min hr1pos hr2pos) hr3pos) (by norm_num)
  have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨δ, hδpos, hδhalf, fun x hx ↦ ?_⟩
  cases x with
  | branch => exact hb
  | loopPt r =>
    have hδr1 : δ ≤ r1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hδr2 : δ ≤ r2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    rcases hx with hlt | hgt
    · have hmem : (⟨r.val, r.property.1.le, r.property.2.le⟩ : I) ∈ Metric.ball (0 : I) r1 := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        change |r.val - 0| < r1
        rw [sub_zero, abs_of_pos r.property.1]; linarith
      have := hr1 hmem
      rwa [mem_preimage, loop_of_mem_Ioo r.property.1 r.property.2] at this
    · have hmem : (⟨r.val, r.property.1.le, r.property.2.le⟩ : I) ∈ Metric.ball (1 : I) r2 := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        change |r.val - 1| < r2
        rw [abs_of_neg (by linarith [r.property.2])]; linarith
      have := hr2 hmem
      rwa [mem_preimage, loop_of_mem_Ioo r.property.1 r.property.2] at this
  | stemPt r =>
    have hδr3 : δ ≤ r3 := (min_le_left _ _).trans (min_le_right _ _)
    change r.val < δ at hx
    have hmem : (⟨r.val, r.property.1.le, r.property.2⟩ : I) ∈ Metric.ball (0 : I) r3 := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |r.val - 0| < r3
      rw [sub_zero, abs_of_pos r.property.1]; linarith
    have := hr3 hmem
    rwa [mem_preimage, stem_of_pos r.property.1] at this

/-- Retraction `Tadpole → Circle` collapsing the stem to `1` and mapping the loop around `Circle`.
-/
def toCircleFun : Tadpole → Circle
  | branch => 1
  | loopPt r => Circle.exp (2 * Real.pi * r.val)
  | stemPt _ => 1

/-- `toCircleFun : Tadpole → Circle` is continuous. -/
lemma continuous_toCircleFun : Continuous toCircleFun := by
  rw [continuous_iff]
  constructor
  · have hfun : toCircleFun ∘ loop = Bouquet.unitToCircle := by
      funext t
      dsimp only [Function.comp_apply, Bouquet.unitToCircle]
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [loop_of_mem_Ioo ht.1 ht.2]; rfl
      · rw [loop_of_not_mem_Ioo ht]
        rcases eq_or_lt_of_le t.property.1 with h0 | h0
        · rw [← h0]; simp [toCircleFun]
        · have h1 : t.val = 1 := le_antisymm t.property.2 (not_lt.mp fun h ↦ ht ⟨h0, h⟩)
          rw [h1, mul_one]; simp [toCircleFun, Circle.exp_two_pi]
    rw [hfun]; exact Bouquet.continuous_unitToCircle
  · have hfun : toCircleFun ∘ stem = fun _ ↦ (1 : Circle) := by
      funext t
      dsimp only [Function.comp_apply]
      by_cases ht : 0 < t.val
      · rw [stem_of_pos ht]; rfl
      · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
        subst h0; rw [stem_zero]; rfl
    rw [hfun]; exact continuous_const

/-- Continuous retraction `Tadpole → Circle`. -/
def toCircle : C(Tadpole, Circle) := ⟨toCircleFun, continuous_toCircleFun⟩

/-- Inclusion `Circle → Tadpole` mapping `Circle` onto the loop, sending `1 ↦ branch`. -/
def fromCircleFun (z : Circle) : Tadpole :=
  loop (surjInv Bouquet.surjective_unitToCircle z)

/-- `fromCircleFun ∘ Bouquet.unitToCircle = loop`. -/
lemma fromCircleFun_unitToCircle (t : I) : fromCircleFun (Bouquet.unitToCircle t) = loop t := by
  have heq := surjInv_eq Bouquet.surjective_unitToCircle (Bouquet.unitToCircle t)
  rcases Bouquet.unitToCircle_eq_iff.mp heq with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [fromCircleFun, h]
  · dsimp only [fromCircleFun]; rw [h1, h2, loop_zero, loop_one]
  · dsimp only [fromCircleFun]; rw [h1, h2, loop_zero, loop_one]

/-- `fromCircleFun : Circle → Tadpole` is continuous. -/
lemma continuous_fromCircleFun : Continuous fromCircleFun := by
  rw [Bouquet.isQuotientMap_unitToCircle.continuous_iff]
  have hfun : fromCircleFun ∘ Bouquet.unitToCircle = loop := funext fromCircleFun_unitToCircle
  rw [hfun]; exact continuous_loop

/-- Continuous inclusion `Circle → Tadpole` onto the loop. -/
def fromCircle : C(Circle, Tadpole) := ⟨fromCircleFun, continuous_fromCircleFun⟩

/-- `toCircle` is a left inverse to `fromCircle`. -/
lemma toCircle_fromCircle (z : Circle) : toCircle (fromCircle z) = z := by
  obtain ⟨t, rfl⟩ := Bouquet.surjective_unitToCircle z
  change toCircleFun (fromCircleFun (Bouquet.unitToCircle t)) = Bouquet.unitToCircle t
  rw [fromCircleFun_unitToCircle]
  by_cases ht : 0 < t.val ∧ t.val < 1
  · rw [loop_of_mem_Ioo ht.1 ht.2]; rfl
  · rw [loop_of_not_mem_Ioo ht]
    rcases eq_or_lt_of_le t.property.1 with h0 | h0
    · simp [toCircleFun, Bouquet.unitToCircle, ← h0]
    · have h1 : t.val = 1 := le_antisymm t.property.2 (not_lt.mp fun h ↦ ht ⟨h0, h⟩)
      simp [toCircleFun, Bouquet.unitToCircle, h1, Circle.exp_two_pi]

/-- Continuous projection of `Tadpole` onto the stem coordinate `I`, collapsing the loop to `0`. -/
private def stemCoord : Tadpole → I
  | branch => 0
  | loopPt _ => 0
  | stemPt r => ⟨r.val, r.property.1.le, r.property.2⟩

private lemma continuous_stemCoord : Continuous stemCoord := by
  rw [continuous_iff]
  constructor
  · have hfun : stemCoord ∘ loop = fun _ ↦ (0 : I) := by
      funext t
      dsimp only [Function.comp_apply]
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [loop_of_mem_Ioo ht.1 ht.2]; rfl
      · rw [loop_of_not_mem_Ioo ht]; rfl
    rw [hfun]; exact continuous_const
  · have hfun : stemCoord ∘ stem = id := by
      funext t
      dsimp only [Function.comp_apply, id_eq]
      by_cases ht : 0 < t.val
      · rw [stem_of_pos ht]; rfl
      · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
        subst h0; rw [stem_zero]; rfl
    rw [hfun]; exact continuous_id

/-- `Tadpole` is Hausdorff (injects continuously into `Circle × I`). -/
instance instT2Space : T2Space Tadpole := by
  refine T2Space.of_injective_continuous (f := fun x : Tadpole ↦ (toCircleFun x, stemCoord x)) ?_
    (continuous_toCircleFun.prodMk continuous_stemCoord)
  intro x y hxy
  rcases Prod.mk.inj hxy with ⟨hc, hs⟩
  cases x with
  | branch =>
    cases y with
    | branch => rfl
    | loopPt r =>
      exact (Bouquet.circle_exp_two_pi_ne_one r.property.1 r.property.2 hc.symm).elim
    | stemPt r =>
      have : (0 : ℝ) = r.val := congrArg Subtype.val hs
      linarith [r.property.1]
  | loopPt r =>
    cases y with
    | branch =>
      exact (Bouquet.circle_exp_two_pi_ne_one r.property.1 r.property.2 hc).elim
    | loopPt s =>
      exact congrArg loopPt (Subtype.ext (Bouquet.circle_exp_two_pi_injOn r.property s.property hc))
    | stemPt s =>
      have : (0 : ℝ) = s.val := congrArg Subtype.val hs
      linarith [s.property.1]
  | stemPt r =>
    cases y with
    | branch =>
      have : r.val = 0 := congrArg Subtype.val hs
      linarith [r.property.1]
    | loopPt s =>
      have : r.val = 0 := congrArg Subtype.val hs
      linarith [r.property.1]
    | stemPt s =>
      have hval : r.val = s.val :=
        congrArg (fun t : I ↦ t.val) (show (⟨r.val, r.property.1.le, r.property.2⟩ : I) =
          ⟨s.val, s.property.1.le, s.property.2⟩ from hs)
      exact congrArg stemPt (Subtype.ext hval)

/-- `Tadpole` is nonempty. -/
instance instNonempty : Nonempty Tadpole := ⟨branch⟩

/-- `Tadpole` is nontrivial. -/
theorem nontrivial : Nontrivial Tadpole := ⟨⟨branch, tip, by simp [tip]⟩⟩

/-- `Tadpole` is path-connected. -/
instance instPathConnectedSpace : PathConnectedSpace Tadpole := by
  refine ⟨⟨branch⟩, fun x y ↦ ?_⟩
  have hjoin : ∀ z : Tadpole, Joined branch z := fun z ↦ by
    cases z with
    | branch => exact Joined.refl branch
    | loopPt r =>
      refine ⟨{
        toFun := fun s ↦ loop ⟨s.val * r.val,
          mul_nonneg s.property.1 r.property.1.le,
          (mul_le_of_le_one_left r.property.1.le s.property.2).trans r.property.2.le⟩
        continuous_toFun := continuous_loop.comp
          ((continuous_subtype_val.mul continuous_const).subtype_mk _)
        source' := (congrArg loop (Subtype.ext (zero_mul r.val))).trans loop_zero
        target' := (congrArg loop (Subtype.ext (one_mul r.val))).trans
          (loop_of_mem_Ioo (t := ⟨r.val, r.property.1.le, r.property.2.le⟩)
            r.property.1 r.property.2)
      }⟩
    | stemPt r =>
      refine ⟨{
        toFun := fun s ↦ stem ⟨s.val * r.val,
          mul_nonneg s.property.1 r.property.1.le,
          (mul_le_of_le_one_left r.property.1.le s.property.2).trans r.property.2⟩
        continuous_toFun := continuous_stem.comp
          ((continuous_subtype_val.mul continuous_const).subtype_mk _)
        source' := (congrArg stem (Subtype.ext (zero_mul r.val))).trans stem_zero
        target' := (congrArg stem (Subtype.ext (one_mul r.val))).trans
          (stem_of_pos (t := ⟨r.val, r.property.1.le, r.property.2⟩) r.property.1)
      }⟩
  exact (hjoin x).symm.trans (hjoin y)

/-- `Tadpole` is compact. -/
theorem compactSpace : CompactSpace Tadpole := by
  rw [← isCompact_univ_iff]
  have huniv : (Set.univ : Set Tadpole) = range loop ∪ range stem := by
    ext x
    simp only [mem_univ, mem_union, mem_range, true_iff]
    cases x with
    | branch => exact Or.inl ⟨0, loop_zero⟩
    | loopPt r =>
      exact Or.inl ⟨⟨r.val, r.property.1.le, r.property.2.le⟩,
        loop_of_mem_Ioo r.property.1 r.property.2⟩
    | stemPt r =>
      exact Or.inr ⟨⟨r.val, r.property.1.le, r.property.2⟩, stem_of_pos r.property.1⟩
  rw [huniv]
  exact (isCompact_range continuous_loop).union (isCompact_range continuous_stem)

/-- `Tadpole` is locally compact. -/
theorem locallyCompactSpace : LocallyCompactSpace Tadpole := by
  have := compactSpace
  infer_instance

/-- 0-cell characteristic maps for `Tadpole` (`false ↦ branch`, `true ↦ tip`). -/
private def cwMap0 : Bool → PartialEquiv (Fin 0 → ℝ) Tadpole
  | false =>
    { toFun := fun _ ↦ branch
      invFun := fun _ ↦ Fin.elim0
      source := Metric.ball 0 1
      target := {branch}
      map_source' := fun _ _ ↦ rfl
      map_target' := fun _ _ ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have : Fin.elim0 = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
        rw [this, norm_zero]; exact zero_lt_one
      left_inv' := fun _ _ ↦ by ext i; exact i.elim0
      right_inv' := fun _ hx ↦ hx.symm }
  | true =>
    { toFun := fun _ ↦ tip
      invFun := fun _ ↦ Fin.elim0
      source := Metric.ball 0 1
      target := {tip}
      map_source' := fun _ _ ↦ rfl
      map_target' := fun _ _ ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have : Fin.elim0 = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
        rw [this, norm_zero]; exact zero_lt_one
      left_inv' := fun _ _ ↦ by ext i; exact i.elim0
      right_inv' := fun _ hx ↦ hx.symm }

/-- 1-cell characteristic maps for `Tadpole` (`false ↦ loop`, `true ↦ stem`). -/
private def cwMap1 : Bool → PartialEquiv (Fin 1 → ℝ) Tadpole
  | false =>
    { toFun := fun v ↦ loop (Set.projIcc (0 : ℝ) 1 zero_le_one ((v 0 + 1) / 2))
      invFun := fun x ↦ match x with | loopPt r => fun _ ↦ 2 * r.val - 1 | _ => fun _ ↦ 0
      source := Metric.ball 0 1
      target := openLoop
      map_source' := fun v hv ↦ by
        have hv0 : |v 0| < 1 := by
          have := Metric.mem_ball.mp hv; rw [dist_zero_right] at this
          exact lt_of_le_of_lt (norm_le_pi_norm v 0) this
        rcases abs_lt.mp hv0 with ⟨h1, h2⟩
        have hmem : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨⟨(v 0 + 1) / 2, by linarith, by linarith⟩, ?_⟩
        rw [Set.projIcc_of_mem zero_le_one hmem]
        exact loop_of_mem_Ioo (by linarith) (by linarith)
      map_target' := fun x ⟨r, hxr⟩ ↦ by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
        intro _; rw [hxr]; dsimp only
        exact abs_lt.mpr ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
      left_inv' := fun v hv ↦ by
        ext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
        have hv0 : |v 0| < 1 := by
          have := Metric.mem_ball.mp hv; rw [dist_zero_right] at this
          exact lt_of_le_of_lt (norm_le_pi_norm v 0) this
        rcases abs_lt.mp hv0 with ⟨h1, h2⟩
        have hmem : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [Set.projIcc_of_mem zero_le_one hmem,
          loop_of_mem_Ioo (by linarith) (by linarith)]
        dsimp only; ring
      right_inv' := fun x ⟨r, hxr⟩ ↦ by
        rw [hxr]; dsimp only
        have heq : ((2 * r.val - 1) + 1) / 2 = r.val := by ring
        have hmem : r.val ∈ Icc (0 : ℝ) 1 := ⟨r.property.1.le, r.property.2.le⟩
        rw [heq, Set.projIcc_of_mem zero_le_one hmem]
        exact loop_of_mem_Ioo r.property.1 r.property.2 }
  | true =>
    { toFun := fun v ↦ stem (Set.projIcc (0 : ℝ) 1 zero_le_one ((v 0 + 1) / 2))
      invFun := fun x ↦ match x with | stemPt r => fun _ ↦ 2 * r.val - 1 | _ => fun _ ↦ 0
      source := Metric.ball 0 1
      target := openStemInt
      map_source' := fun v hv ↦ by
        have hv0 : |v 0| < 1 := by
          have := Metric.mem_ball.mp hv; rw [dist_zero_right] at this
          exact lt_of_le_of_lt (norm_le_pi_norm v 0) this
        rcases abs_lt.mp hv0 with ⟨h1, h2⟩
        have hmem : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨⟨(v 0 + 1) / 2, by linarith, by linarith⟩, ?_⟩
        rw [Set.projIcc_of_mem zero_le_one hmem]
        exact stem_of_pos (by linarith)
      map_target' := fun x ⟨r, hxr⟩ ↦ by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
        intro _; rw [hxr]; dsimp only
        exact abs_lt.mpr ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
      left_inv' := fun v hv ↦ by
        ext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
        have hv0 : |v 0| < 1 := by
          have := Metric.mem_ball.mp hv; rw [dist_zero_right] at this
          exact lt_of_le_of_lt (norm_le_pi_norm v 0) this
        rcases abs_lt.mp hv0 with ⟨h1, h2⟩
        have hmem : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [Set.projIcc_of_mem zero_le_one hmem, stem_of_pos (by linarith)]
        dsimp only; ring
      right_inv' := fun x ⟨r, hxr⟩ ↦ by
        rw [hxr]; dsimp only
        have heq : ((2 * r.val - 1) + 1) / 2 = r.val := by ring
        have hmem : r.val ∈ Icc (0 : ℝ) 1 := ⟨r.property.1.le, r.property.2.le⟩
        rw [heq, Set.projIcc_of_mem zero_le_one hmem]
        exact stem_of_pos r.property.1 }

private lemma cwMap1_closedBall_false : cwMap1 false '' Metric.closedBall 0 1 = range loop := by
  ext x
  constructor
  · rintro ⟨v, _, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨fun _ ↦ 2 * t.val - 1, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; exact abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    · change loop (Set.projIcc (0 : ℝ) 1 zero_le_one (((2 * t.val - 1) + 1) / 2)) = loop t
      have heq : ((2 * t.val - 1) + 1) / 2 = t.val := by ring
      rw [heq, Set.projIcc_of_mem zero_le_one t.property]

private lemma cwMap1_closedBall_true : cwMap1 true '' Metric.closedBall 0 1 = range stem := by
  ext x
  constructor
  · rintro ⟨v, _, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨fun _ ↦ 2 * t.val - 1, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; exact abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    · change stem (Set.projIcc (0 : ℝ) 1 zero_le_one (((2 * t.val - 1) + 1) / 2)) = stem t
      have heq : ((2 * t.val - 1) + 1) / 2 = t.val := by ring
      rw [heq, Set.projIcc_of_mem zero_le_one t.property]

private lemma cwMap1_continuousOn_symm (c : Bool) :
    ContinuousOn (cwMap1 c).symm (cwMap1 c).target := by
  cases c
  · change ContinuousOn (cwMap1 false).symm openLoop
    rw [continuousOn_open_iff isOpen_openLoop]
    intro W hWo; rw [isOpen_iff]
    constructor
    · have heq : loop ⁻¹' (openLoop ∩ (cwMap1 false).symm ⁻¹' W) =
          {t : I | 0 < t.val ∧ t.val < 1} ∩
            (fun t : I ↦ (fun _ : Fin 1 ↦ 2 * t.val - 1)) ⁻¹' W := by
        ext t; simp only [mem_preimage, mem_inter_iff, openLoop, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨r, hr⟩, hW⟩
          by_cases ht : 0 < t.val ∧ t.val < 1
          · rw [loop_of_mem_Ioo ht.1 ht.2] at hW
            exact ⟨ht, by simpa [cwMap1] using hW⟩
          · rw [loop_of_not_mem_Ioo ht] at hr; exact nomatch hr
        · rintro ⟨⟨h0, h1⟩, hW⟩
          rw [loop_of_mem_Ioo h0 h1]
          exact ⟨⟨⟨t.val, h0, h1⟩, rfl⟩, by simpa [cwMap1] using hW⟩
      rw [heq]
      exact ((isOpen_Ioi.preimage continuous_subtype_val).inter
        (isOpen_Iio.preimage continuous_subtype_val)).inter
        (hWo.preimage (continuous_pi fun _ ↦
          (continuous_const.mul continuous_subtype_val).sub continuous_const))
    · have heq : stem ⁻¹' (openLoop ∩ (cwMap1 false).symm ⁻¹' W) = ∅ := by
        ext t; simp only [mem_preimage, mem_inter_iff, openLoop, mem_ofPred_eq,
          mem_empty_iff_false, iff_false]
        rintro ⟨⟨r, hr⟩, _⟩
        by_cases ht : 0 < t.val
        · rw [stem_of_pos ht] at hr; exact nomatch hr
        · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
          subst h0; rw [stem_zero] at hr; exact nomatch hr
      rw [heq]; exact isOpen_empty
  · change ContinuousOn (cwMap1 true).symm openStemInt
    rw [continuousOn_open_iff isOpen_openStemInt]
    intro W hWo; rw [isOpen_iff]
    constructor
    · have heq : loop ⁻¹' (openStemInt ∩ (cwMap1 true).symm ⁻¹' W) = ∅ := by
        ext t; simp only [mem_preimage, mem_inter_iff, openStemInt, mem_ofPred_eq,
          mem_empty_iff_false, iff_false]
        rintro ⟨⟨r, hr⟩, _⟩
        by_cases ht : 0 < t.val ∧ t.val < 1
        · rw [loop_of_mem_Ioo ht.1 ht.2] at hr; exact nomatch hr
        · rw [loop_of_not_mem_Ioo ht] at hr; exact nomatch hr
      rw [heq]; exact isOpen_empty
    · have heq : stem ⁻¹' (openStemInt ∩ (cwMap1 true).symm ⁻¹' W) =
          {t : I | 0 < t.val ∧ t.val < 1} ∩
            (fun t : I ↦ (fun _ : Fin 1 ↦ 2 * t.val - 1)) ⁻¹' W := by
        ext t; simp only [mem_preimage, mem_inter_iff, openStemInt, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨r, hr⟩, hW⟩
          by_cases ht : 0 < t.val
          · rw [stem_of_pos ht] at hr hW
            have hval : t.val = r.val := congrArg Subtype.val (stemPt.injEq .. |>.mp hr)
            exact ⟨⟨ht, hval ▸ r.property.2⟩, by simpa [cwMap1] using hW⟩
          · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
            subst h0; rw [stem_zero] at hr; exact nomatch hr
        · rintro ⟨⟨h0, h1⟩, hW⟩
          rw [stem_of_pos h0]
          exact ⟨⟨⟨t.val, h0, h1⟩, rfl⟩, by simpa [cwMap1] using hW⟩
      rw [heq]
      exact ((isOpen_Ioi.preimage continuous_subtype_val).inter
        (isOpen_Iio.preimage continuous_subtype_val)).inter
        (hWo.preimage (continuous_pi fun _ ↦
          (continuous_const.mul continuous_subtype_val).sub continuous_const))

/-- `Tadpole` is a CW-complex with two 0-cells (`branch`, `tip`) and two 1-cells (`openLoop`,
`openStemInt`). -/
theorem cwComplexSpace : CWComplexSpace Tadpole := by
  classical
  refine ⟨inferInstance, ⟨?_⟩⟩
  let Cell : ℕ → Type
    | 0 => Bool
    | 1 => Bool
    | _ + 2 => PEmpty
  let mapCell : (n : ℕ) → Cell n → PartialEquiv (Fin n → ℝ) Tadpole
    | 0 => cwMap0
    | 1 => cwMap1
    | _ + 2 => fun c ↦ c.elim
  exact Topology.CWComplex.mk
    (cell := Cell)
    (map := mapCell)
    (source_eq := fun n c ↦ by cases n with
      | zero => cases c <;> rfl
      | succ n => cases n with | zero => cases c <;> rfl | succ n => exact c.elim)
    (continuousOn := fun n c ↦ by cases n with
      | zero => cases c <;> exact continuousOn_const
      | succ n => cases n with
        | zero =>
          cases c
          · exact (continuous_loop.comp (continuous_projIcc.comp
              (((continuous_apply 0).add continuous_const).div_const 2))).continuousOn
          · exact (continuous_stem.comp (continuous_projIcc.comp
              (((continuous_apply 0).add continuous_const).div_const 2))).continuousOn
        | succ n => exact c.elim)
    (continuousOn_symm := fun n c ↦ by cases n with
      | zero => cases c <;> exact continuousOn_const
      | succ n => cases n with
        | zero => exact cwMap1_continuousOn_symm c
        | succ n => exact c.elim)
    (pairwiseDisjoint' := by
      rintro ⟨n₁, c₁⟩ _ ⟨n₂, c₂⟩ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro x ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hx₂⟩
      cases n₁ with
      | zero =>
        cases n₂ with
        | zero =>
          cases c₁ <;> cases c₂
          · exact hne rfl
          · exact nomatch hx₂
          · exact nomatch hx₂
          · exact hne rfl
        | succ n₂ =>
          cases n₂ with
          | zero =>
            cases c₁ <;> cases c₂
            · obtain ⟨r, hr⟩ := (cwMap1 false).map_source hv₂
              rw [hx₂] at hr; exact nomatch hr
            · obtain ⟨r, hr⟩ := (cwMap1 true).map_source hv₂
              rw [hx₂] at hr; exact nomatch hr
            · obtain ⟨r, hr⟩ := (cwMap1 false).map_source hv₂
              rw [hx₂] at hr; exact nomatch hr
            · obtain ⟨r, hr⟩ := (cwMap1 true).map_source hv₂
              rw [hx₂] at hr
              have hval : (1 : ℝ) = r.val := congrArg Subtype.val (stemPt.injEq .. |>.mp hr)
              linarith [r.property.2]
          | succ n₂ => exact c₂.elim
      | succ n₁ =>
        cases n₁ with
        | zero =>
          cases n₂ with
          | zero =>
            cases c₁ <;> cases c₂
            · obtain ⟨r, hr⟩ := (cwMap1 false).map_source hv₁
              rw [← hx₂] at hr; exact nomatch hr
            · obtain ⟨r, hr⟩ := (cwMap1 false).map_source hv₁
              rw [← hx₂] at hr; exact nomatch hr
            · obtain ⟨r, hr⟩ := (cwMap1 true).map_source hv₁
              rw [← hx₂] at hr; exact nomatch hr
            · obtain ⟨r, hr⟩ := (cwMap1 true).map_source hv₁
              rw [← hx₂] at hr
              have hval : (1 : ℝ) = r.val := congrArg Subtype.val (stemPt.injEq .. |>.mp hr)
              linarith [r.property.2]
          | succ n₂ =>
            cases n₂ with
            | zero =>
              cases c₁ <;> cases c₂
              · exact hne rfl
              · obtain ⟨r, hr⟩ := (cwMap1 false).map_source hv₁
                obtain ⟨s, hs⟩ := (cwMap1 true).map_source hv₂
                rw [← hx₂] at hr; rw [hr] at hs; exact nomatch hs
              · obtain ⟨r, hr⟩ := (cwMap1 true).map_source hv₁
                obtain ⟨s, hs⟩ := (cwMap1 false).map_source hv₂
                rw [← hx₂] at hr; rw [hr] at hs; exact nomatch hs
              · exact hne rfl
            | succ n₂ => exact c₂.elim
        | succ n₁ => exact c₁.elim)
    (mapsTo' := fun n c ↦ by
      cases n with
      | zero =>
        refine ⟨fun _ ↦ ∅, ?_⟩
        intro v hv
        rw [Metric.mem_sphere, dist_zero_right] at hv
        have : v = 0 := Subsingleton.elim v 0
        rw [this, norm_zero] at hv; norm_num at hv
      | succ n =>
        cases n with
        | zero =>
          let I0 : (m : ℕ) → Finset (Cell m)
            | 0 => {false, true}
            | _ + 1 => ∅
          refine ⟨I0, ?_⟩
          intro v hv
          rw [Metric.mem_sphere, dist_zero_right] at hv
          have hv0 : |v 0| = 1 := by
            have hle : |v 0| ≤ 1 := by rw [← hv]; exact norm_le_pi_norm v 0
            have hge : 1 ≤ |v 0| := by
              rw [← hv, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
              intro j; rw [Fin.eq_zero j]; rfl
            exact le_antisymm hle hge
          cases c
          · refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by omega,
              mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨by simp [I0], ?_⟩⟩⟩⟩
            rcases (abs_eq zero_le_one).mp hv0 with h1 | hm1
            · refine ⟨0, by simp [Metric.mem_closedBall], ?_⟩
              change branch = loop (Set.projIcc (0 : ℝ) 1 zero_le_one ((v 0 + 1) / 2))
              have hval : (v 0 + 1) / 2 = 1 := by linarith
              rw [hval, Set.projIcc_right zero_le_one]; exact loop_one.symm
            · refine ⟨0, by simp [Metric.mem_closedBall], ?_⟩
              change branch = loop (Set.projIcc (0 : ℝ) 1 zero_le_one ((v 0 + 1) / 2))
              have hval : (v 0 + 1) / 2 = 0 := by linarith
              rw [hval, Set.projIcc_left zero_le_one]; exact loop_zero.symm
          · rcases (abs_eq zero_le_one).mp hv0 with h1 | hm1
            · refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by omega,
                mem_iUnion.mpr ⟨true, mem_iUnion.mpr ⟨by simp [I0],
                  ⟨0, by simp [Metric.mem_closedBall], ?_⟩⟩⟩⟩⟩
              change tip = stem (Set.projIcc (0 : ℝ) 1 zero_le_one ((v 0 + 1) / 2))
              have hval : (v 0 + 1) / 2 = 1 := by linarith
              rw [hval, Set.projIcc_right zero_le_one]; exact stem_one.symm
            · refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by omega,
                mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨by simp [I0],
                  ⟨0, by simp [Metric.mem_closedBall], ?_⟩⟩⟩⟩⟩
              change branch = stem (Set.projIcc (0 : ℝ) 1 zero_le_one ((v 0 + 1) / 2))
              have hval : (v 0 + 1) / 2 = 0 := by linarith
              rw [hval, Set.projIcc_left zero_le_one]; exact stem_zero.symm
        | succ n => exact c.elim)
    (closed' := fun F _ hF ↦ by
      rw [isClosed_iff]
      constructor
      · have hcl : IsClosed (F ∩ range loop) := by
          simpa [mapCell, cwMap1_closedBall_false] using hF 1 false
        have hpre : loop ⁻¹' (F ∩ range loop) = loop ⁻¹' F := by ext t; simp
        rw [← hpre]; exact hcl.preimage continuous_loop
      · have hcl : IsClosed (F ∩ range stem) := by
          simpa [mapCell, cwMap1_closedBall_true] using hF 1 true
        have hpre : stem ⁻¹' (F ∩ range stem) = stem ⁻¹' F := by ext t; simp
        rw [← hpre]; exact hcl.preimage continuous_stem)
    (union' := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      cases x with
      | branch => exact ⟨0, false, 0, by simp [Metric.mem_closedBall], rfl⟩
      | loopPt r =>
        refine ⟨1, false, ?_⟩
        rw [show mapCell 1 false '' Metric.closedBall 0 1 = range loop from cwMap1_closedBall_false]
        exact ⟨⟨r.val, r.property.1.le, r.property.2.le⟩, loop_of_mem_Ioo r.property.1 r.property.2⟩
      | stemPt r =>
        refine ⟨1, true, ?_⟩
        rw [show mapCell 1 true '' Metric.closedBall 0 1 = range stem from cwMap1_closedBall_true]
        exact ⟨⟨r.val, r.property.1.le, r.property.2⟩, stem_of_pos r.property.1⟩)

/-- `Tadpole` is separable. -/
theorem separableSpace : SeparableSpace Tadpole := by
  have := cwComplexSpace
  have := compactSpace
  exact CWComplexes.cw_compact_separable

/-- `Homeo(Tadpole)` with the compact-open topology is a topological group. -/
theorem compactOpenHomeoGroup : CompactOpenHomeoGroup Tadpole := by
  have := cwComplexSpace
  have := locallyCompactSpace
  exact CWComplexes.cw_locallyCompact_compactOpenHomeoGroup

/-- Continuous closed embedding of `Tadpole` into `FigureEight` (`loop ↦ petal false`,
`stem ↦ first half of petal true`). -/
private def embedFigureEight : Tadpole → FigureEight
  | branch => Bouquet.center
  | loopPt r => Bouquet.pt false r
  | stemPt r => Bouquet.pt true ⟨r.val / 2, by linarith [r.property.1], by linarith [r.property.2]⟩

private lemma continuous_embedFigureEight : Continuous embedFigureEight := by
  rw [continuous_iff]
  constructor
  · have hfun : embedFigureEight ∘ loop = Bouquet.petal false := by
      funext t; dsimp only [Function.comp_apply]
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [loop_of_mem_Ioo ht.1 ht.2, Bouquet.petal_of_mem_Ioo false ht.1 ht.2]; rfl
      · rw [loop_of_not_mem_Ioo ht, Bouquet.petal_of_not_mem_Ioo false ht]; rfl
    rw [hfun]; exact Bouquet.continuous_petal false
  · have hfun : embedFigureEight ∘ stem = fun t : I ↦
        Bouquet.petal true ⟨t.val / 2, by linarith [t.property.1], by linarith [t.property.2]⟩ := by
      funext t; dsimp only [Function.comp_apply]
      by_cases ht : 0 < t.val
      · rw [stem_of_pos ht,
          Bouquet.petal_of_mem_Ioo true (t := ⟨t.val / 2, by linarith [t.property.1],
            by linarith [t.property.2]⟩) (by linarith) (by linarith [t.property.2])]
        rfl
      · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
        subst h0
        have hzero : (⟨((0 : I) : ℝ) / 2, by norm_num, by norm_num⟩ : I) = 0 :=
          Subtype.ext (by simp)
        rw [stem_zero, hzero, Bouquet.petal_zero]; rfl
    rw [hfun]
    exact (Bouquet.continuous_petal true).comp
      ((continuous_subtype_val.div_const 2).subtype_mk _)

private lemma injective_embedFigureEight : Function.Injective embedFigureEight := by
  intro x y hxy
  cases x with
  | branch =>
    cases y with
    | branch => rfl
    | loopPt _ => exact nomatch hxy
    | stemPt _ => exact nomatch hxy
  | loopPt r =>
    cases y with
    | branch => exact nomatch hxy
    | loopPt s => exact congrArg loopPt (Bouquet.pt.injEq .. |>.mp hxy).2
    | stemPt s => exact Bool.noConfusion (Bouquet.pt.injEq .. |>.mp hxy).1
  | stemPt r =>
    cases y with
    | branch => exact nomatch hxy
    | loopPt s => exact Bool.noConfusion (Bouquet.pt.injEq .. |>.mp hxy).1
    | stemPt s =>
      have hval := congrArg Subtype.val (Bouquet.pt.injEq .. |>.mp hxy).2
      exact congrArg stemPt (Subtype.ext (by linarith))

/-- `Tadpole` has covering dimension at most 1 (as a closed subspace of `FigureEight`). -/
theorem coveringDimLe_one : CoveringDimLe Tadpole 1 := by
  have := compactSpace
  have hclMap : IsClosedMap embedFigureEight := continuous_embedFigureEight.isClosedMap
  have hclEmb : Topology.IsClosedEmbedding embedFigureEight :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      continuous_embedFigureEight injective_embedFigureEight hclMap
  intro m U hUo hUcov
  cases m with
  | zero =>
    exfalso
    have hmem : branch ∈ ⋃ j : Fin 0, U j := hUcov ▸ mem_univ branch
    obtain ⟨j, _⟩ := mem_iUnion.mp hmem
    exact Fin.elim0 j
  | succ m =>
    choose V hVo hVeq using fun j ↦ hclEmb.isInducing.isOpen_iff.mp (hUo j)
    let V' : Fin (m + 1) → Set FigureEight := fun j ↦
      if j = 0 then V 0 ∪ (range embedFigureEight)ᶜ else V j
    have hV'o : ∀ j, IsOpen (V' j) := fun j ↦ by
      dsimp only [V']
      split_ifs
      · exact (hVo 0).union hclEmb.isClosed_range.isOpen_compl
      · exact hVo j
    have hV'cov : (⋃ j, V' j) = Set.univ := by
      ext y
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hy : y ∈ range embedFigureEight
      · obtain ⟨x, rfl⟩ := hy
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hUcov ▸ mem_univ x)
        refine ⟨j, ?_⟩
        dsimp only [V']
        split_ifs with h0
        · subst h0; left; rw [← hVeq 0] at hj; exact hj
        · rw [← hVeq j] at hj; exact hj
      · exact ⟨0, by simp [V', hy]⟩
    obtain ⟨W, hWo, hWsub, hWcov, hWord⟩ :=
      Bouquet.coveringDimLe_one (ι := Bool) (m + 1) V' hV'o hV'cov
    refine ⟨fun j ↦ embedFigureEight ⁻¹' W j, fun j ↦ (hWo j).preimage continuous_embedFigureEight,
      fun j x hx ↦ ?_, ?_, fun x ↦ hWord (embedFigureEight x)⟩
    · have hmem := hWsub j hx
      dsimp only [V'] at hmem
      split_ifs at hmem with h0
      · subst h0
        rcases hmem with hV0 | hnot
        · rw [← hVeq 0]; exact hV0
        · exact (hnot ⟨x, rfl⟩).elim
      · rw [← hVeq j]; exact hmem
    · ext x
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact mem_iUnion.mp (hWcov ▸ mem_univ (embedFigureEight x))

/-- `Tadpole` has covering dimension at most 1. -/
theorem dimAtMostOneSpace : DimAtMostOneSpace Tadpole := ⟨coveringDimLe_one⟩

/-- `Tadpole` is finite-dimensional. -/
theorem finiteDimensionalSpace : FiniteDimensionalSpace Tadpole := ⟨1, coveringDimLe_one⟩

/-- `Tadpole` is not rigid. -/
theorem not_rigidSpace : ¬RigidSpace Tadpole := by
  have := cwComplexSpace
  have := finiteDimensionalSpace
  have hns : ¬Subsingleton Tadpole := not_subsingleton_iff_nontrivial.mpr nontrivial
  exact CWComplexes.cw_connected_finiteDimensional_not_subsingleton_not_rigid hns

/-- Quotient map `I ⊕ I → Tadpole` given by `loop` on the left and `stem` on the right. -/
def sumMap : I ⊕ I → Tadpole := Sum.elim loop stem

/-- `sumMap : I ⊕ I → Tadpole` is a quotient map. -/
lemma isQuotientMap_sumMap : Topology.IsQuotientMap sumMap := by
  refine
    { eq_coinduced := by
        apply TopologicalSpace.ext
        funext U
        exact propext (by rw [isOpen_coinduced, isOpen_iff, isOpen_sum_iff]; rfl)
      surjective := fun x ↦ by
        cases x with
        | branch => exact ⟨Sum.inl 0, loop_zero⟩
        | loopPt r =>
          exact ⟨Sum.inl ⟨r.val, r.property.1.le, r.property.2.le⟩,
            loop_of_mem_Ioo r.property.1 r.property.2⟩
        | stemPt r =>
          exact ⟨Sum.inr ⟨r.val, r.property.1.le, r.property.2⟩, stem_of_pos r.property.1⟩ }

/-- Continuity criterion on `I × Tadpole` via the loop and stem characteristic maps. -/
lemma continuous_prod {Z : Type*} [TopologicalSpace Z] (f : I × Tadpole → Z)
    (hl : Continuous fun p : I × I ↦ f (p.1, loop p.2))
    (hs : Continuous fun p : I × I ↦ f (p.1, stem p.2)) : Continuous f := by
  let e : I × (I ⊕ I) ≃ₜ I × I ⊕ I × I := Homeomorph.prodSumDistrib
  have hcomp : Continuous (fun p : I × (I ⊕ I) ↦ f (p.1, sumMap p.2)) := by
    have heq : (fun p : I × (I ⊕ I) ↦ f (p.1, sumMap p.2)) =
        (Sum.elim (fun p : I × I ↦ f (p.1, loop p.2)) (fun p : I × I ↦ f (p.1, stem p.2))) ∘ e := by
      funext ⟨s, q⟩; cases q <;> rfl
    rw [heq]
    exact (Continuous.sumElim hl hs).comp e.continuous
  exact isQuotientMap_sumMap.continuous_lift_prod_right hcomp

/-- Strong deformation retraction of `Tadpole` onto its loop (`fromCircle ∘ toCircle ≃ id`). -/
def retractHomotopy : (fromCircle.comp toCircle).Homotopy (ContinuousMap.id Tadpole) where
  toContinuousMap :=
    ⟨fun p ↦ match p.2 with
      | branch => branch
      | loopPt r => loopPt r
      | stemPt r => stem ⟨p.1.val * r.val,
          mul_nonneg p.1.property.1 r.property.1.le,
          (mul_le_of_le_one_left r.property.1.le p.1.property.2).trans r.property.2⟩,
     continuous_prod _
      (by
        have hfun : (fun p : I × I ↦ match loop p.2 with
            | branch => branch
            | loopPt r => loopPt r
            | stemPt r => stem ⟨p.1.val * r.val,
                mul_nonneg p.1.property.1 r.property.1.le,
                (mul_le_of_le_one_left r.property.1.le p.1.property.2).trans r.property.2⟩) =
            fun p : I × I ↦ loop p.2 := by
          funext ⟨s, t⟩
          by_cases ht : 0 < t.val ∧ t.val < 1
          · rw [loop_of_mem_Ioo ht.1 ht.2]
          · rw [loop_of_not_mem_Ioo ht]
        rw [hfun]; exact continuous_loop.comp continuous_snd)
      (by
        have hfun : (fun p : I × I ↦ match stem p.2 with
            | branch => branch
            | loopPt r => loopPt r
            | stemPt r => stem ⟨p.1.val * r.val,
                mul_nonneg p.1.property.1 r.property.1.le,
                (mul_le_of_le_one_left r.property.1.le p.1.property.2).trans r.property.2⟩) =
            fun p : I × I ↦ stem ⟨p.1.val * p.2.val,
              mul_nonneg p.1.property.1 p.2.property.1,
              by nlinarith [p.1.property.1, p.1.property.2, p.2.property.1, p.2.property.2]⟩ := by
          funext ⟨s, t⟩
          by_cases ht : 0 < t.val
          · rw [stem_of_pos ht]
          · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
            subst h0
            have hzero : (⟨s.val * ((0 : I) : ℝ), mul_nonneg s.property.1 (0 : I).property.1,
                by nlinarith [s.property.1, s.property.2, (0 : I).property.1, (0 : I).property.2]⟩ :
                I) = 0 := Subtype.ext (mul_zero _)
            rw [stem_zero, hzero, stem_zero]
        rw [hfun]
        exact continuous_stem.comp
          (((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _) )⟩
  map_zero_left x := by
    cases x with
    | branch =>
      change branch = fromCircleFun 1
      have h0 : (1 : Circle) = Bouquet.unitToCircle 0 := by simp [Bouquet.unitToCircle]
      rw [h0, fromCircleFun_unitToCircle, loop_zero]
    | loopPt r =>
      change loopPt r =
        fromCircleFun (Bouquet.unitToCircle ⟨r.val, r.property.1.le, r.property.2.le⟩)
      rw [fromCircleFun_unitToCircle, loop_of_mem_Ioo r.property.1 r.property.2]
    | stemPt r =>
      change stem _ = fromCircleFun 1
      have h1 : (1 : Circle) = Bouquet.unitToCircle 0 := by simp [Bouquet.unitToCircle]
      rw [h1, fromCircleFun_unitToCircle, loop_zero]
      exact (congrArg stem (Subtype.ext (zero_mul r.val))).trans stem_zero
  map_one_left x := by
    cases x with
    | branch => rfl
    | loopPt r => rfl
    | stemPt r =>
      change stem _ = stemPt r
      exact (congrArg stem (Subtype.ext (one_mul r.val))).trans
        (stem_of_pos (t := ⟨r.val, r.property.1.le, r.property.2⟩) r.property.1)

/-- Homotopy equivalence `Tadpole ≃ₕ Circle`. -/
def homotopyEquivCircle : ContinuousMap.HomotopyEquiv Tadpole Circle where
  toFun := toCircle
  invFun := fromCircle
  left_inv := ⟨retractHomotopy⟩
  right_inv := ⟨by
    have hcomp : toCircle.comp fromCircle = ContinuousMap.id Circle :=
      ContinuousMap.ext toCircle_fromCircle
    rw [hcomp]
    exact ContinuousMap.Homotopy.refl _⟩

/-- `Tadpole` admits an H-space structure (pulled back from `Circle` via the deformation retraction
`retractHomotopy`). -/
theorem admitsHSpaceStructure : AdmitsHSpaceStructure Tadpole := by
  let hmul : C(Tadpole × Tadpole, Tadpole) :=
    ⟨fun p ↦ fromCircle (toCircle p.1 * toCircle p.2),
     fromCircle.continuous.comp
       ((toCircle.continuous.comp continuous_fst).mul (toCircle.continuous.comp continuous_snd))⟩
  have hbranch : fromCircle (toCircle branch) = branch := by
    change fromCircleFun 1 = branch
    have h0 : (1 : Circle) = Bouquet.unitToCircle 0 := by simp [Bouquet.unitToCircle]
    rw [h0, fromCircleFun_unitToCircle, loop_zero]
  have hmul_ee : hmul (branch, branch) = branch := by
    change fromCircle (toCircle branch * toCircle branch) = branch
    have hb : toCircle branch = 1 := rfl
    rw [hb, mul_one]; exact hbranch
  refine ⟨⟨{
    hmul := hmul
    e := branch
    hmul_e_e := hmul_ee
    eHmul := {
      toContinuousMap := retractHomotopy.toContinuousMap
      map_zero_left := fun x ↦ by
        have hb : toCircle branch = 1 := rfl
        simp [hmul, hb]
      map_one_left := fun x ↦ retractHomotopy.map_one_left x
      prop' := fun s x hx ↦ by
        rw [mem_singleton_iff] at hx; subst hx
        have hb : toCircle branch = 1 := rfl
        change branch = hmul (branch, branch)
        simpa [hmul, hb] using hbranch.symm
    }
    hmulE := {
      toContinuousMap := retractHomotopy.toContinuousMap
      map_zero_left := fun x ↦ by
        have hb : toCircle branch = 1 := rfl
        simp [hmul, hb]
      map_one_left := fun x ↦ retractHomotopy.map_one_left x
      prop' := fun s x hx ↦ by
        rw [mem_singleton_iff] at hx; subst hx
        have hb : toCircle branch = 1 := rfl
        change branch = hmul (branch, branch)
        simpa [hmul, hb] using hbranch.symm
    }
  }⟩⟩

/-- `Tadpole` has torsion-free integral homology (homotopy equivalent to `Circle`). -/
theorem torsionFreeHomologySpace : TorsionFreeHomologySpace Tadpole := by
  rw [CWComplexes.torsionFreeHomologySpace_iff_of_homotopyEquiv homotopyEquivCircle]
  refine ⟨fun n x k hk hkx ↦ ?_⟩
  match n with
  | 0 =>
    let φ := (singularHomologyCircleEquiv ℤ).1
    apply φ.injective
    rw [map_zero]
    have h0 : k • φ x = 0 := by rw [← map_nsmul, hkx, map_zero]
    rw [nsmul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hk)
  | 1 =>
    let φ := (singularHomologyCircleEquiv ℤ).2.1
    apply φ.injective
    rw [map_zero]
    have h0 : k • φ x = 0 := by rw [← map_nsmul, hkx, map_zero]
    rw [nsmul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hk)
  | m + 2 =>
    have := (singularHomologyCircleEquiv ℤ).2.2 (m + 2) (by omega)
    exact Subsingleton.elim x 0

/-- `Tadpole` has finitely generated integral homology (homotopy equivalent to `Circle`). -/
theorem finitelyGeneratedHomologySpace : FinitelyGeneratedHomologySpace Tadpole := by
  rw [CWComplexes.finitelyGeneratedHomologySpace_iff_of_homotopyEquiv homotopyEquivCircle]
  refine ⟨⟨2, fun n hn ↦ (singularHomologyCircleEquiv ℤ).2.2 n hn⟩, fun n ↦ ?_⟩
  match n with
  | 0 => exact Module.Finite.equiv (singularHomologyCircleEquiv ℤ).1.symm
  | 1 => exact Module.Finite.equiv (singularHomologyCircleEquiv ℤ).2.1.symm
  | m + 2 =>
    have := (singularHomologyCircleEquiv ℤ).2.2 (m + 2) (by omega)
    exact ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩

/-- `Tadpole` does not have trivial first integral homology. -/
theorem not_trivialFirstHomologySpace : ¬TrivialFirstHomologySpace Tadpole := by
  rw [CWComplexes.trivialFirstHomologySpace_iff_of_homotopyEquiv homotopyEquivCircle]
  intro htriv
  have hsub := htriv.out
  let e := (singularHomologyCircleEquiv ℤ).2.1
  have h0 : e (e.symm 1) = e 0 := congrArg e (Subsingleton.elim _ _)
  rw [e.apply_symm_apply, map_zero] at h0
  exact one_ne_zero h0

/-- `Tadpole` is not integrally acyclic. -/
theorem not_acyclicSpace : ¬AcyclicSpace Tadpole := fun _ ↦
  not_trivialFirstHomologySpace CWComplexes.acyclic_trivialFirstHomology

/-- `Tadpole` is not rationally acyclic. -/
theorem not_rationallyAcyclicSpace : ¬RationallyAcyclicSpace Tadpole := by
  rw [CWComplexes.rationallyAcyclicSpace_iff_of_homotopyEquiv homotopyEquivCircle]
  intro hrat
  have hsub := hrat.vanish 1 le_rfl
  let e := (singularHomologyCircleEquiv ℚ).2.1
  have h0 : e (e.symm 1) = e 0 := congrArg e (Subsingleton.elim _ _)
  rw [e.apply_symm_apply, map_zero] at h0
  exact one_ne_zero h0

/-- `Tadpole` has vanishing Euler characteristic (`χ(S¹ ∨ [0, 1]) = χ(S¹) = 1 - 1 = 0`). -/
theorem eulerCharacteristicZeroSpace : EulerCharacteristicZeroSpace Tadpole := by
  rw [CWComplexes.eulerCharacteristicZeroSpace_iff_of_homotopyEquiv homotopyEquivCircle]
  refine ⟨⟨2, fun n hn ↦ (singularHomologyCircleEquiv ℚ).2.2 n hn, fun n ↦ ?_, ?_⟩⟩
  · match n with
    | 0 => exact Module.Finite.equiv (singularHomologyCircleEquiv ℚ).1.symm
    | 1 => exact Module.Finite.equiv (singularHomologyCircleEquiv ℚ).2.1.symm
    | m + 2 =>
      have := (singularHomologyCircleEquiv ℚ).2.2 (m + 2) (by omega)
      exact ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩
  · have h0 : Module.finrank ℚ (SingularHomology ℚ Circle 0) = 1 := by
      rw [LinearEquiv.finrank_eq (singularHomologyCircleEquiv ℚ).1, Module.finrank_self]
    have h1 : Module.finrank ℚ (SingularHomology ℚ Circle 1) = 1 := by
      rw [LinearEquiv.finrank_eq (singularHomologyCircleEquiv ℚ).2.1, Module.finrank_self]
    simp [Finset.sum_range_succ, h0, h1]

end Tadpole

/-! #### Universal cover `TadpoleCover` of `Tadpole`, asphericity, and `π₁(Tadpole) ≃ ℤ` -/

/-- The universal cover of `Tadpole`: the real line `ℝ` with a unit interval stem `[0, 1]` attached
at every integer point `n ∈ ℤ`. -/
inductive TadpoleCover : Type
  | linePt (x : ℝ) : TadpoleCover
  | stemPt (n : ℤ) (r : Ioc (0 : ℝ) 1) : TadpoleCover

namespace TadpoleCover

/-- Characteristic map `I → TadpoleCover` of the stem attached at integer `n ∈ ℤ`. -/
def stemCover (n : ℤ) (t : I) : TadpoleCover :=
  if h : 0 < t.val then stemPt n ⟨t.val, h, t.property.2⟩ else linePt (n : ℝ)

/-- The stem characteristic map at `n` sends `0` to `linePt n`. -/
lemma stemCover_zero (n : ℤ) : stemCover n 0 = linePt (n : ℝ) := by simp [stemCover]

/-- The stem characteristic map at `n` on `(0, 1]`. -/
lemma stemCover_of_pos (n : ℤ) {t : I} (h0 : 0 < t.val) :
    stemCover n t = stemPt n ⟨t.val, h0, t.property.2⟩ := by
  unfold stemCover; exact dite_eq_left h0

/-- The CW (weak) topology on `TadpoleCover` coinduced by `linePt` and all `stemCover n`. -/
instance instTopologicalSpace : TopologicalSpace TadpoleCover :=
  TopologicalSpace.coinduced linePt inferInstance ⊔
    ⨆ n : ℤ, TopologicalSpace.coinduced (stemCover n) inferInstance

/-- A set in `TadpoleCover` is open iff its preimages under `linePt` and all `stemCover n` are
open. -/
lemma isOpen_iff (U : Set TadpoleCover) :
    IsOpen U ↔ IsOpen (linePt ⁻¹' U) ∧ ∀ n : ℤ, IsOpen (stemCover n ⁻¹' U) := by
  change (IsOpen[TopologicalSpace.coinduced linePt inferInstance] U ∧
      IsOpen[⨆ n : ℤ, TopologicalSpace.coinduced (stemCover n) inferInstance] U) ↔ _
  simp [isOpen_iSup_iff, isOpen_coinduced]

/-- The base-line map `linePt : ℝ → TadpoleCover` is continuous. -/
lemma continuous_linePt : Continuous linePt := by
  rw [continuous_def]; intro U hU; exact ((isOpen_iff U).mp hU).1

/-- Each lifted stem map `stemCover n : I → TadpoleCover` is continuous. -/
lemma continuous_stemCover (n : ℤ) : Continuous (stemCover n) := by
  rw [continuous_def]; intro U hU; exact ((isOpen_iff U).mp hU).2 n

/-- A map out of `TadpoleCover` is continuous iff its compositions with `linePt` and every
`stemCover n` are continuous. -/
lemma continuous_iff {Z : Type*} [TopologicalSpace Z] (f : TadpoleCover → Z) :
    Continuous f ↔ Continuous (f ∘ linePt) ∧ ∀ n : ℤ, Continuous (f ∘ stemCover n) := by
  constructor
  · intro hf; exact ⟨hf.comp continuous_linePt, fun n ↦ hf.comp (continuous_stemCover n)⟩
  · rintro ⟨hl, hs⟩
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff]
    exact ⟨hl.isOpen_preimage U hU, fun n ↦ (hs n).isOpen_preimage U hU⟩

/-- Deck action of `Multiplicative ℤ` on `TadpoleCover` by integer translation. -/
instance instMulAction : MulAction (Multiplicative ℤ) TadpoleCover where
  smul g p :=
    let k : ℤ := Multiplicative.toAdd g
    match p with
    | linePt x => linePt ((k : ℝ) + x)
    | stemPt n r => stemPt (k + n) r
  one_smul p := by
    cases p with
    | linePt x => change linePt ((0 : ℤ) + x) = linePt x; simp
    | stemPt n r => change stemPt (0 + n) r = stemPt n r; simp
  mul_smul g₁ g₂ p := by
    let k₁ : ℤ := Multiplicative.toAdd g₁
    let k₂ : ℤ := Multiplicative.toAdd g₂
    cases p with
    | linePt x =>
      change linePt (((k₁ + k₂ : ℤ) : ℝ) + x) = linePt ((k₁ : ℝ) + ((k₂ : ℝ) + x))
      push_cast; ring_nf
    | stemPt n r =>
      change stemPt (k₁ + k₂ + n) r = stemPt (k₁ + (k₂ + n)) r
      rw [add_assoc]

/-- Each deck transformation of `TadpoleCover` is continuous. -/
instance instContinuousConstSMul : ContinuousConstSMul (Multiplicative ℤ) TadpoleCover := by
  constructor
  intro g
  rw [continuous_iff]
  let k : ℤ := Multiplicative.toAdd g
  constructor
  · have hfun : ((g • ·) : TadpoleCover → TadpoleCover) ∘ linePt =
        fun x : ℝ ↦ linePt ((k : ℝ) + x) :=
      rfl
    rw [hfun]
    exact continuous_linePt.comp (continuous_const.add continuous_id)
  · intro n
    have hfun : ((g • ·) : TadpoleCover → TadpoleCover) ∘ stemCover n = stemCover (k + n) := by
      funext t
      dsimp only [Function.comp_apply]
      by_cases ht : 0 < t.val
      · rw [stemCover_of_pos n ht, stemCover_of_pos (k + n) ht]; rfl
      · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
        subst h0
        rw [stemCover_zero n, stemCover_zero (k + n)]
        change linePt ((k : ℝ) + (n : ℝ)) = linePt (((k + n : ℤ) : ℝ))
        push_cast; rfl
    rw [hfun]
    exact continuous_stemCover (k + n)

/-- Covering projection `TadpoleCover → Tadpole`. -/
def proj : TadpoleCover → Tadpole
  | linePt x => Tadpole.loop ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  | stemPt _ r => Tadpole.stemPt r

/-- `proj` maps every integer point `linePt n` to `Tadpole.branch`. -/
lemma proj_linePt_int (n : ℤ) : proj (linePt (n : ℝ)) = Tadpole.branch := by
  have h0 : (⟨Int.fract (n : ℝ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I) = 0 :=
    Subtype.ext (Int.fract_intCast n)
  change Tadpole.loop _ = Tadpole.branch
  rw [h0, Tadpole.loop_zero]

/-- On `I ⊆ ℝ`, `proj ∘ linePt` agrees with `Tadpole.loop`. -/
lemma proj_linePt_I (t : I) : proj (linePt t.val) = Tadpole.loop t := by
  by_cases h1 : t.val < 1
  · have hfl : ⌊t.val⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using t.property.1, by simpa using h1⟩
    have hfr : Int.fract t.val = t.val := by rw [Int.fract, hfl]; simp
    have ht : (⟨Int.fract t.val, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I) = t :=
      Subtype.ext hfr
    change Tadpole.loop _ = Tadpole.loop t
    rw [ht]
  · have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (not_lt.mp h1))
    subst ht1
    have h1' : ((1 : I) : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
    rw [h1', proj_linePt_int 1, Tadpole.loop_one]

/-- `proj ∘ stemCover n = Tadpole.stem`. -/
lemma proj_stemCover (n : ℤ) (t : I) : proj (stemCover n t) = Tadpole.stem t := by
  by_cases ht : 0 < t.val
  · rw [stemCover_of_pos n ht, Tadpole.stem_of_pos ht]; rfl
  · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
    subst h0
    rw [stemCover_zero n, proj_linePt_int n, Tadpole.stem_zero]

/-- The covering projection `proj : TadpoleCover → Tadpole` is continuous. -/
lemma continuous_proj : Continuous proj := by
  rw [continuous_iff]
  constructor
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ∃ n : ℤ, (n : ℝ) = x
    · obtain ⟨n, rfl⟩ := hx
      rw [ContinuousAt, Function.comp_apply, proj_linePt_int n, tendsto_def]
      intro W hW
      obtain ⟨O, hOW, hOo, hbO⟩ := _root_.mem_nhds_iff.mp hW
      obtain ⟨δ, hδpos, hδhalf, hδsub⟩ := Tadpole.exists_starNbhd_subset hOo hbO
      refine Filter.mem_of_superset (Metric.ball_mem_nhds (n : ℝ) hδpos) fun y hy ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rcases abs_lt.mp hy with ⟨hlo, hhi⟩
      apply hOW; apply hδsub
      rcases lt_trichotomy y (n : ℝ) with hlt | rfl | hgt
      · have hfl : ⌊y⌋ = n - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hfr : Int.fract y = y - ((n - 1 : ℤ) : ℝ) := by rw [Int.fract, hfl]
        have h0 : 0 < Int.fract y := by rw [hfr]; push_cast; linarith
        have h1 : Int.fract y < 1 := Int.fract_lt_one y
        change Tadpole.loop ⟨Int.fract y, Int.fract_nonneg y, h1.le⟩ ∈ Tadpole.starNbhd δ
        rw [Tadpole.loop_of_mem_Ioo (t := ⟨Int.fract y, Int.fract_nonneg y, h1.le⟩) h0 h1]
        right; change 1 - δ < Int.fract y; rw [hfr]; push_cast; linarith
      · change proj (linePt (n : ℝ)) ∈ Tadpole.starNbhd δ
        rw [proj_linePt_int n]; trivial
      · have hfl : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨hgt.le, by linarith⟩
        have hfr : Int.fract y = y - (n : ℝ) := by rw [Int.fract, hfl]
        have h0 : 0 < Int.fract y := by rw [hfr]; linarith
        have h1 : Int.fract y < 1 := Int.fract_lt_one y
        change Tadpole.loop ⟨Int.fract y, Int.fract_nonneg y, h1.le⟩ ∈ Tadpole.starNbhd δ
        rw [Tadpole.loop_of_mem_Ioo (t := ⟨Int.fract y, Int.fract_nonneg y, h1.le⟩) h0 h1]
        left; change Int.fract y < δ; rw [hfr]; linarith
    · let n : ℤ := ⌊x⌋
      have hlo : (n : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun h ↦ hx ⟨n, h⟩
      have hhi : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
      have hcont : Continuous (fun y : ℝ ↦
          Tadpole.loop (Set.projIcc (0 : ℝ) 1 zero_le_one (y - (n : ℝ)))) :=
        Tadpole.continuous_loop.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))
      refine hcont.continuousAt.congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩] with y ⟨hy1, hy2⟩
      have hfl : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨hy1.le, hy2⟩
      have hfr : Int.fract y = y - (n : ℝ) := by rw [Int.fract, hfl]
      have hmem : y - (n : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      change Tadpole.loop (Set.projIcc (0 : ℝ) 1 zero_le_one (y - (n : ℝ))) =
        Tadpole.loop ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
      rw [Set.projIcc_of_mem zero_le_one hmem]
      congr 1; exact Subtype.ext hfr.symm
  · intro n
    have hfun : proj ∘ stemCover n = Tadpole.stem := funext (proj_stemCover n)
    rw [hfun]; exact Tadpole.continuous_stem

/-- `proj` is invariant under the deck action of `Multiplicative ℤ`. -/
lemma proj_smul (g : Multiplicative ℤ) (p : TadpoleCover) : proj (g • p) = proj p := by
  let k : ℤ := Multiplicative.toAdd g
  cases p with
  | linePt x =>
    have hfr : Int.fract ((k : ℝ) + x) = Int.fract x := by
      rw [add_comm, Int.fract_add_intCast]
    change Tadpole.loop _ = Tadpole.loop _
    congr 1; exact Subtype.ext hfr
  | stemPt n r => rfl

/-- Wandering neighbourhood around every point of `TadpoleCover` for the `ℤ` deck action. -/
private lemma isQuotientCoveringMap_proj_disjoint (p : TadpoleCover) :
    ∃ U ∈ 𝓝 p, ∀ g : Multiplicative ℤ, ((fun x ↦ g • x) '' U ∩ U).Nonempty → g = 1 := by
  have hnbhd_int : ∀ n : ℤ,
      let U : Set TadpoleCover :=
        linePt '' Ioo ((n : ℝ) - 1 / 3) ((n : ℝ) + 1 / 3) ∪ range (stemCover n)
      IsOpen U ∧ linePt (n : ℝ) ∈ U ∧ (∀ r, stemPt n r ∈ U) ∧
        ∀ g : Multiplicative ℤ, g ≠ 1 → Disjoint U ((fun x ↦ g • x) '' U) := fun n ↦ by
    let U : Set TadpoleCover :=
      linePt '' Ioo ((n : ℝ) - 1 / 3) ((n : ℝ) + 1 / 3) ∪ range (stemCover n)
    refine ⟨?_, Or.inl ⟨(n : ℝ), ⟨by linarith, by linarith⟩, rfl⟩,
      fun r ↦ Or.inr ⟨⟨r.val, r.property.1.le, r.property.2⟩, stemCover_of_pos n r.property.1⟩,
      fun g hg ↦ ?_⟩
    · rw [isOpen_iff]
      constructor
      · have heq : linePt ⁻¹' U = Ioo ((n : ℝ) - 1 / 3) ((n : ℝ) + 1 / 3) := by
          ext x
          simp only [mem_preimage, U, mem_union, mem_image, mem_range]
          constructor
          · rintro (⟨y, hy, hEq⟩ | ⟨t, ht⟩)
            · cases hEq; exact hy
            · by_cases h0 : 0 < t.val
              · rw [stemCover_of_pos n h0] at ht; exact nomatch ht
              · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp h0) t.property.1)
                subst ht0; rw [stemCover_zero n] at ht
                cases ht; exact ⟨by linarith, by linarith⟩
          · intro hx; exact Or.inl ⟨x, hx, rfl⟩
        rw [heq]; exact isOpen_Ioo
      · intro m
        by_cases hm : m = n
        · subst hm
          have heq : stemCover m ⁻¹' U = Set.univ := by ext t; simp [U]
          rw [heq]; exact isOpen_univ
        · have heq : stemCover m ⁻¹' U = ∅ := by
            ext t
            simp only [mem_preimage, U, mem_union, mem_image, mem_range, mem_empty_iff_false,
              iff_false]
            rintro (⟨y, ⟨hy1, hy2⟩, hyEq⟩ | ⟨s, hs⟩)
            · by_cases h0 : 0 < t.val
              · rw [stemCover_of_pos m h0] at hyEq; exact nomatch hyEq
              · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp h0) t.property.1)
                subst ht0; rw [stemCover_zero m] at hyEq
                have hmn : (m : ℝ) = y := (linePt.injEq .. |>.mp hyEq).symm
                have hlt : |(m : ℝ) - (n : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
                have hge : (1 : ℝ) ≤ |(m - n : ℤ)| := by
                  have hne : m - n ≠ 0 := sub_ne_zero.mpr hm
                  exact_mod_cast Int.one_le_abs hne
                push_cast at hge; linarith
            · by_cases h0t : 0 < t.val
              · rw [stemCover_of_pos m h0t] at hs
                by_cases h0s : 0 < s.val
                · rw [stemCover_of_pos n h0s] at hs
                  exact hm (stemPt.injEq .. |>.mp hs).1.symm
                · have hs0 : s = 0 := Subtype.ext (le_antisymm (not_lt.mp h0s) s.property.1)
                  subst hs0; rw [stemCover_zero n] at hs; exact nomatch hs
              · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp h0t) t.property.1)
                subst ht0; rw [stemCover_zero m] at hs
                by_cases h0s : 0 < s.val
                · rw [stemCover_of_pos n h0s] at hs; exact nomatch hs
                · have hs0 : s = 0 := Subtype.ext (le_antisymm (not_lt.mp h0s) s.property.1)
                  subst hs0; rw [stemCover_zero n] at hs
                  exact hm (Int.cast_injective (linePt.injEq .. |>.mp hs).symm)
          rw [heq]; exact isOpen_empty
    · rw [Set.disjoint_left]
      rintro q hq1 ⟨p', hp', rfl⟩
      let k : ℤ := Multiplicative.toAdd g
      have hk : k ≠ 0 := fun h ↦ hg (by simpa [k] using h)
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      cases p' with
      | linePt x =>
        have hx : (n : ℝ) - 1 / 3 < x ∧ x < (n : ℝ) + 1 / 3 := by
          rcases hp' with ⟨y, hy, hyEq⟩ | ⟨t, ht⟩
          · cases hyEq; exact hy
          · by_cases h0 : 0 < t.val
            · rw [stemCover_of_pos n h0] at ht; exact nomatch ht
            · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp h0) t.property.1)
              subst ht0; rw [stemCover_zero n] at ht
              have hx_eq : x = (n : ℝ) := (linePt.injEq .. |>.mp ht).symm
              rw [hx_eq]; exact ⟨by linarith, by linarith⟩
        have hkx : (n : ℝ) - 1 / 3 < (k : ℝ) + x ∧ (k : ℝ) + x < (n : ℝ) + 1 / 3 := by
          rcases hq1 with ⟨y, hy, hyEq⟩ | ⟨t, ht⟩
          · cases hyEq; exact hy
          · by_cases h0 : 0 < t.val
            · rw [stemCover_of_pos n h0] at ht; exact nomatch ht
            · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp h0) t.property.1)
              subst ht0; rw [stemCover_zero n] at ht
              have hkx_eq : (k : ℝ) + x = (n : ℝ) := (linePt.injEq .. |>.mp ht).symm
              rw [hkx_eq]; exact ⟨by linarith, by linarith⟩
        have habs : |(k : ℝ)| < 2 / 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
      | stemPt m r =>
        have hmn : m = n := by
          rcases hp' with ⟨_, _, hEq⟩ | ⟨t, ht⟩
          · exact nomatch hEq
          · by_cases h0 : 0 < t.val
            · rw [stemCover_of_pos n h0] at ht; exact (stemPt.injEq .. |>.mp ht).1.symm
            · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp h0) t.property.1)
              subst ht0; rw [stemCover_zero n] at ht; exact nomatch ht
        have hkm : k + m = n := by
          rcases hq1 with ⟨_, _, hEq⟩ | ⟨t, ht⟩
          · exact nomatch hEq
          · by_cases h0 : 0 < t.val
            · rw [stemCover_of_pos n h0] at ht; exact (stemPt.injEq .. |>.mp ht).1.symm
            · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp h0) t.property.1)
              subst ht0; rw [stemCover_zero n] at ht; exact nomatch ht
        omega
  cases p with
  | stemPt n r =>
    obtain ⟨hUo, _, hrU, hdisj⟩ := hnbhd_int n
    refine ⟨_, hUo.mem_nhds (hrU r), fun g ⟨q, hqg, hq⟩ ↦ ?_⟩
    by_contra hg
    exact Set.disjoint_left.mp (hdisj g hg) hq hqg
  | linePt x =>
    by_cases hx : ∃ n : ℤ, (n : ℝ) = x
    · obtain ⟨n, rfl⟩ := hx
      obtain ⟨hUo, hnU, _, hdisj⟩ := hnbhd_int n
      refine ⟨_, hUo.mem_nhds hnU, fun g ⟨q, hqg, hq⟩ ↦ ?_⟩
      by_contra hg
      exact Set.disjoint_left.mp (hdisj g hg) hq hqg
    · let n : ℤ := ⌊x⌋
      have hlo : (n : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun h ↦ hx ⟨n, h⟩
      have hhi : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
      let U : Set TadpoleCover := linePt '' Ioo (n : ℝ) ((n : ℝ) + 1)
      have hUo : IsOpen U := by
        rw [isOpen_iff]
        constructor
        · have heq : linePt ⁻¹' U = Ioo (n : ℝ) ((n : ℝ) + 1) := by ext y; simp [U]
          rw [heq]; exact isOpen_Ioo
        · intro m
          have heq : stemCover m ⁻¹' U = ∅ := by
            ext t
            simp only [mem_preimage, U, mem_image, mem_empty_iff_false, iff_false, not_exists]
            rintro y ⟨⟨hy1, hy2⟩, hyEq⟩
            by_cases h0 : 0 < t.val
            · rw [stemCover_of_pos m h0] at hyEq; exact nomatch hyEq
            · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp h0) t.property.1)
              subst ht0; rw [stemCover_zero m] at hyEq
              have hmy : y = (m : ℝ) := linePt.injEq .. |>.mp hyEq
              rw [hmy] at hy1 hy2
              have hlt1 : n < m := by exact_mod_cast hy1
              have hlt2 : m < n + 1 := by exact_mod_cast hy2
              omega
          rw [heq]; exact isOpen_empty
      refine ⟨U, hUo.mem_nhds ⟨x, ⟨hlo, hhi⟩, rfl⟩, fun g ⟨q, hqg, hq⟩ ↦ ?_⟩
      by_contra hg
      obtain ⟨y₁, ⟨hy1a, hy1b⟩, rfl⟩ := hq
      obtain ⟨_, ⟨y₂, ⟨hy2a, hy2b⟩, rfl⟩, hEq⟩ := hqg
      let k : ℤ := Multiplicative.toAdd g
      have hk : k ≠ 0 := fun h ↦ hg (by simpa [k] using h)
      have hval : (k : ℝ) + y₂ = y₁ := linePt.injEq .. |>.mp hEq
      have habs : |(k : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      linarith

/-- `proj : TadpoleCover → Tadpole` is a quotient covering map with deck group `Multiplicative ℤ`.
-/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap proj (Multiplicative ℤ) := by
  refine
    { surjective := fun y ↦ by
        cases y with
        | branch => exact ⟨linePt 0, by simpa using proj_linePt_int 0⟩
        | loopPt r =>
          refine ⟨linePt r.val, ?_⟩
          have hI := proj_linePt_I ⟨r.val, r.property.1.le, r.property.2.le⟩
          rwa [Tadpole.loop_of_mem_Ioo r.property.1 r.property.2] at hI
        | stemPt r => exact ⟨stemPt 0 r, rfl⟩
      eq_coinduced := by
        apply TopologicalSpace.ext
        funext U
        exact propext <| by
          rw [isOpen_coinduced]
          constructor
          · intro hU; exact hU.preimage continuous_proj
          · intro hpre
            rw [Tadpole.isOpen_iff]
            constructor
            · have hpre_eq : Tadpole.loop ⁻¹' U = (fun t : I ↦ linePt t.val) ⁻¹' (proj ⁻¹' U) := by
                ext t; simp [proj_linePt_I]
              rw [hpre_eq]
              exact hpre.preimage (continuous_linePt.comp continuous_subtype_val)
            · have hpre_eq : Tadpole.stem ⁻¹' U = stemCover 0 ⁻¹' (proj ⁻¹' U) := by
                ext t; simp [proj_stemCover]
              rw [hpre_eq]
              exact hpre.preimage (continuous_stemCover 0)
      continuous_const_smul := instContinuousConstSMul.continuous_const_smul
      apply_eq_iff_mem_orbit := fun {p q} ↦ by
        constructor
        · intro hpq
          cases p with
          | linePt x =>
            cases q with
            | linePt y =>
              have hfr : Int.fract x = Int.fract y := by
                by_cases hx : 0 < Int.fract x
                · have hx1 : Int.fract x < 1 := Int.fract_lt_one x
                  change Tadpole.loop _ = Tadpole.loop _ at hpq
                  rw [Tadpole.loop_of_mem_Ioo
                    (t := ⟨Int.fract x, Int.fract_nonneg x, hx1.le⟩) hx hx1] at hpq
                  by_cases hy : 0 < Int.fract y
                  · have hy1 : Int.fract y < 1 := Int.fract_lt_one y
                    rw [Tadpole.loop_of_mem_Ioo
                      (t := ⟨Int.fract y, Int.fract_nonneg y, hy1.le⟩) hy hy1] at hpq
                    exact congrArg Subtype.val (Tadpole.loopPt.injEq .. |>.mp hpq)
                  · have hy0 : Int.fract y = 0 := le_antisymm (not_lt.mp hy) (Int.fract_nonneg y)
                    have hnot : ¬(0 < Int.fract y ∧ Int.fract y < 1) := fun h ↦ by linarith [h.1]
                    rw [Tadpole.loop_of_not_mem_Ioo
                      (t := ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩) hnot]
                      at hpq
                    exact nomatch hpq
                · have hx0 : Int.fract x = 0 := le_antisymm (not_lt.mp hx) (Int.fract_nonneg x)
                  have hnotx : ¬(0 < Int.fract x ∧ Int.fract x < 1) := fun h ↦ by linarith [h.1]
                  change Tadpole.loop _ = Tadpole.loop _ at hpq
                  rw [Tadpole.loop_of_not_mem_Ioo
                    (t := ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩) hnotx]
                    at hpq
                  by_cases hy : 0 < Int.fract y
                  · have hy1 : Int.fract y < 1 := Int.fract_lt_one y
                    rw [Tadpole.loop_of_mem_Ioo
                      (t := ⟨Int.fract y, Int.fract_nonneg y, hy1.le⟩) hy hy1] at hpq
                    exact nomatch hpq
                  · have hy0 : Int.fract y = 0 := le_antisymm (not_lt.mp hy) (Int.fract_nonneg y)
                    linarith
              refine ⟨Multiplicative.ofAdd (⌊x⌋ - ⌊y⌋), ?_⟩
              change linePt (((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) + y) = linePt x
              apply congrArg linePt
              have hx_eq : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
              have hy_eq : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
              push_cast; linarith
            | stemPt _ _ =>
              change Tadpole.loop _ = Tadpole.stemPt _ at hpq
              by_cases h0 : 0 < Int.fract x ∧ Int.fract x < 1
              · rw [Tadpole.loop_of_mem_Ioo
                  (t := ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩)
                  h0.1 h0.2] at hpq
                exact nomatch hpq
              · rw [Tadpole.loop_of_not_mem_Ioo
                  (t := ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩) h0] at hpq
                exact nomatch hpq
          | stemPt n r =>
            cases q with
            | linePt y =>
              change Tadpole.stemPt r = Tadpole.loop _ at hpq
              by_cases h0 : 0 < Int.fract y ∧ Int.fract y < 1
              · rw [Tadpole.loop_of_mem_Ioo
                  (t := ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩)
                  h0.1 h0.2] at hpq
                exact nomatch hpq
              · rw [Tadpole.loop_of_not_mem_Ioo
                  (t := ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩) h0] at hpq
                exact nomatch hpq
            | stemPt m s =>
              have hrs : r = s := Tadpole.stemPt.injEq .. |>.mp hpq
              subst hrs
              refine ⟨Multiplicative.ofAdd (n - m), ?_⟩
              change stemPt ((n - m) + m) r = stemPt n r
              rw [sub_add_cancel]
        · rintro ⟨g, rfl⟩; exact proj_smul g q
      disjoint := isQuotientCoveringMap_proj_disjoint }

/-- Quotient map `ℝ ⊕ (Σ _ : ℤ, I) → TadpoleCover`. -/
private def coverSum : ℝ ⊕ (Σ _ : ℤ, I) → TadpoleCover :=
  Sum.elim linePt (fun p ↦ stemCover p.1 p.2)

private lemma isQuotientMap_coverSum : Topology.IsQuotientMap coverSum := by
  refine
    { eq_coinduced := by
        apply TopologicalSpace.ext
        funext U
        exact propext (by rw [isOpen_coinduced, isOpen_iff, isOpen_sum_iff, isOpen_sigma_iff]; rfl)
      surjective := fun p ↦ by
        cases p with
        | linePt x => exact ⟨Sum.inl x, rfl⟩
        | stemPt n r =>
          exact ⟨Sum.inr ⟨n, ⟨r.val, r.property.1.le, r.property.2⟩⟩,
            stemCover_of_pos n r.property.1⟩ }

private lemma continuous_prod {Z : Type*} [TopologicalSpace Z] (f : I × TadpoleCover → Z)
    (hl : Continuous fun p : I × ℝ ↦ f (p.1, linePt p.2))
    (hs : ∀ n : ℤ, Continuous fun p : I × I ↦ f (p.1, stemCover n p.2)) : Continuous f := by
  let e : I × (ℝ ⊕ (Σ _ : ℤ, I)) ≃ₜ I × ℝ ⊕ I × (Σ _ : ℤ, I) := Homeomorph.prodSumDistrib
  have hcomp : Continuous (fun p : I × (ℝ ⊕ (Σ _ : ℤ, I)) ↦ f (p.1, coverSum p.2)) := by
    have heq : (fun p : I × (ℝ ⊕ (Σ _ : ℤ, I)) ↦ f (p.1, coverSum p.2)) =
        (Sum.elim (fun p : I × ℝ ↦ f (p.1, linePt p.2))
          (fun p : I × (Σ _ : ℤ, I) ↦ f (p.1, stemCover p.2.1 p.2.2))) ∘ e := by
      funext ⟨s, q⟩; cases q <;> rfl
    rw [heq]
    exact (Continuous.sumElim hl (CayleyTree.continuous_prod_sigma hs)).comp e.continuous
  exact isQuotientMap_coverSum.continuous_lift_prod_right hcomp

/-- `TadpoleCover` is contractible (first retract all stems onto `ℝ`, then contract `ℝ` to `0`).
-/
theorem contractibleSpace : ContractibleSpace TadpoleCover := by
  let Hfun : I × TadpoleCover → TadpoleCover := fun p ↦
    if h : p.1.val ≤ 1 / 2 then
      match p.2 with
      | linePt x => linePt x
      | stemPt n r => stemCover n ⟨(1 - 2 * p.1.val) * r.val,
          mul_nonneg (by linarith) r.property.1.le,
          by nlinarith [p.1.property.1, r.property.1, r.property.2]⟩
    else
      match p.2 with
      | linePt x => linePt ((2 - 2 * p.1.val) * x)
      | stemPt n _ => linePt ((2 - 2 * p.1.val) * (n : ℝ))
  have hH_cont : Continuous Hfun := by
    refine continuous_prod Hfun ?_ fun n ↦ ?_
    · have hfun : (fun p : I × ℝ ↦ Hfun (p.1, linePt p.2)) = fun p : I × ℝ ↦
          if p.1.val ≤ 1 / 2 then linePt p.2 else linePt ((2 - 2 * p.1.val) * p.2) := by
        funext ⟨s, x⟩; dsimp only [Hfun]; split_ifs <;> rfl
      rw [hfun]
      refine Continuous.if_le (continuous_linePt.comp continuous_snd)
        (continuous_linePt.comp (((continuous_const.sub
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul continuous_snd)))
        (continuous_subtype_val.comp continuous_fst) continuous_const fun ⟨s, x⟩ hs ↦ ?_
      change linePt x = linePt ((2 - 2 * s.val) * x)
      rw [hs]; ring_nf
    · have hfun : (fun p : I × I ↦ Hfun (p.1, stemCover n p.2)) = fun p : I × I ↦
          if p.1.val ≤ 1 / 2 then
            stemCover n (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - 2 * p.1.val) * p.2.val))
          else
            linePt ((2 - 2 * p.1.val) * (n : ℝ)) := by
        funext ⟨s, t⟩
        dsimp only [Hfun]
        by_cases hs : s.val ≤ 1 / 2
        · rw [dite_eq_left hs, ite_eq_left hs]
          by_cases ht : 0 < t.val
          · rw [stemCover_of_pos n ht]
            have hmem : (1 - 2 * s.val) * t.val ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg (by linarith) t.property.1,
               by nlinarith [s.property.1, t.property.1, t.property.2]⟩
            rw [Set.projIcc_of_mem zero_le_one hmem]
          · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
            subst ht0
            have h0 : (1 - 2 * s.val) * ((0 : I) : ℝ) = 0 := by simp
            have h0I : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
            rw [stemCover_zero n, h0, h0I, stemCover_zero n]
        · rw [dite_eq_right hs, ite_eq_right hs]
          by_cases ht : 0 < t.val
          · rw [stemCover_of_pos n ht]
          · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
            subst ht0; rw [stemCover_zero n]
      rw [hfun]
      refine Continuous.if_le
        ((continuous_stemCover n).comp (continuous_projIcc.comp
          ((continuous_const.sub
            (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
            (continuous_subtype_val.comp continuous_snd))))
        (continuous_linePt.comp ((continuous_const.sub
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
            continuous_const))
        (continuous_subtype_val.comp continuous_fst) continuous_const fun ⟨s, t⟩ hs ↦ ?_
      have h0 : (1 - 2 * s.val) * t.val = 0 := by rw [hs]; ring
      have h1 : (2 - 2 * s.val) * (n : ℝ) = (n : ℝ) := by rw [hs]; ring
      have h0I : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
      rw [h0, h0I, stemCover_zero n, h1]
  refine ⟨⟨{
    toFun := ContinuousMap.const TadpoleCover PUnit.unit
    invFun := ContinuousMap.const PUnit (linePt 0)
    left_inv := ⟨{
      toContinuousMap := ⟨fun p ↦ Hfun (unitInterval.symm p.1, p.2),
        hH_cont.comp (unitInterval.continuous_symm.prodMap continuous_id)⟩
      map_zero_left := fun p ↦ by
        simp only [ContinuousMap.comp_apply, ContinuousMap.const_apply, unitInterval.symm_zero]
        have hnot : ¬(((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
        dsimp only [Hfun]
        rw [dite_eq_right hnot]
        cases p with
        | linePt x => dsimp only; congr 1; change (2 - 2 * 1) * x = 0; ring
        | stemPt n r => dsimp only; congr 1; change (2 - 2 * 1) * (n : ℝ) = 0; ring
      map_one_left := fun p ↦ by
        simp only [ContinuousMap.id_apply, unitInterval.symm_one]
        have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
        dsimp only [Hfun]
        rw [dite_eq_left hle]
        cases p with
        | linePt x => rfl
        | stemPt n r =>
          dsimp only
          exact (congrArg (stemCover n)
            (Subtype.ext (by change (1 - 2 * (0 : ℝ)) * r.val = r.val; ring))).trans
            (stemCover_of_pos n (t := ⟨r.val, r.property.1.le, r.property.2⟩) r.property.1)
    }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

end TadpoleCover

namespace Tadpole

/-- `Tadpole` is aspherical (covered by the contractible space `TadpoleCover`). -/
theorem asphericalSpace : AsphericalSpace Tadpole := by
  have : ContractibleSpace TadpoleCover := TadpoleCover.contractibleSpace
  have : AsphericalSpace TadpoleCover := CWComplexes.contractible_aspherical
  exact CWComplexes.isCoveringMap_aspherical_of_aspherical
    TadpoleCover.isQuotientCoveringMap_proj.isCoveringMap
    TadpoleCover.isQuotientCoveringMap_proj.surjective

/-- The fundamental group of `Tadpole` at `branch` is isomorphic to `Multiplicative ℤ`. -/
def fundamentalGroupMulEquiv : FundamentalGroup Tadpole branch ≃* Multiplicative ℤ :=
  haveI : ContractibleSpace TadpoleCover := TadpoleCover.contractibleSpace
  haveI : SimplyConnectedSpace TadpoleCover := CWComplexes.contractible_simplyConnected
  (TadpoleCover.isQuotientCoveringMap_proj.fundamentalGroupEquiv (x := branch)
    ⟨TadpoleCover.linePt 0, by simpa using TadpoleCover.proj_linePt_int 0⟩).trans
    (mulOppositeInvEquiv (Multiplicative ℤ))

/-- The fundamental group of `Tadpole` at any basepoint is isomorphic to `Multiplicative ℤ`. -/
def fundamentalGroupMulEquivAt (x : Tadpole) :
    FundamentalGroup Tadpole x ≃* Multiplicative ℤ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x branch).trans fundamentalGroupMulEquiv

/-- `Tadpole` has abelian fundamental group (`π₁(Tadpole) ≃ ℤ`). -/
theorem abelianFundamentalGroupSpace : AbelianFundamentalGroupSpace Tadpole := by
  refine ⟨fun x a b ↦ ?_⟩
  let e := fundamentalGroupMulEquivAt x
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

/-- `Tadpole` has finitely generated fundamental group (`π₁(Tadpole) ≃ ℤ`). -/
theorem finitelyGeneratedFundamentalGroupSpace :
    FinitelyGeneratedFundamentalGroupSpace Tadpole := by
  refine ⟨fun x ↦ ?_⟩
  have : Group.FG (FreeGroup PUnit.{1}) := freeGroup_fg_of_finite
  let f : FreeGroup PUnit.{1} →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have hf0 : f (FreeGroup.of PUnit.unit) = Multiplicative.ofAdd (1 : ℤ) := by simp [f]
  have hf : Surjective f := fun g ↦
    ⟨(FreeGroup.of PUnit.unit) ^ (Multiplicative.toAdd g), by
      rw [map_zpow, hf0]
      change Multiplicative.ofAdd (Multiplicative.toAdd g • (1 : ℤ)) = g
      simp⟩
  have : Group.FG (Multiplicative ℤ) := Group.fg_of_surjective (f := f) hf
  exact Group.fg_of_surjective (f := (fundamentalGroupMulEquivAt x).symm.toMonoidHom)
    (fundamentalGroupMulEquivAt x).symm.surjective

/-- `Tadpole` has torsion-free fundamental group (`π₁(Tadpole) ≃ ℤ`). -/
theorem torsionFreeFundamentalGroupSpace : TorsionFreeFundamentalGroupSpace Tadpole := by
  refine ⟨fun x g n hn hgn ↦ ?_⟩
  let e := fundamentalGroupMulEquivAt x
  apply e.injective
  have hpow : (e g) ^ n = 1 := by rw [← map_pow, hgn, map_one]
  have hmul : (n : ℤ) * Multiplicative.toAdd (e g) = 0 := by
    have h1 : Multiplicative.toAdd ((e g) ^ n) = 0 := by rw [hpow]; rfl
    simpa [toAdd_pow] using h1
  have h0 : Multiplicative.toAdd (e g) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hn)
  exact Multiplicative.toAdd.injective (by simpa using h0)

/-- `Tadpole` does not have finite fundamental group (`π₁(Tadpole) ≃ ℤ` is infinite). -/
theorem not_finiteFundamentalGroupSpace : ¬FiniteFundamentalGroupSpace Tadpole := by
  intro hfin
  have : Finite (FundamentalGroup Tadpole branch) := hfin.out branch
  have : Finite (Multiplicative ℤ) := Finite.of_equiv _ fundamentalGroupMulEquiv.toEquiv
  exact not_finite (Multiplicative ℤ)

/-- `Tadpole` is not simply connected. -/
theorem not_simplyConnectedSpace : ¬SimplyConnectedSpace Tadpole := fun _ ↦
  not_finiteFundamentalGroupSpace CWComplexes.simplyConnected_finiteFundamentalGroup

/-- `Tadpole` is not contractible. -/
theorem not_contractibleSpace : ¬ContractibleSpace Tadpole := fun _ ↦
  not_simplyConnectedSpace CWComplexes.contractible_simplyConnected

/-! #### Fixed-point, homeomorphism-group, and orbit properties of `Tadpole` -/

/-- `Tadpole` does not have the fixed-point property (retract the stem onto the loop and rotate by
half a turn). -/
theorem not_fixedPointProperty : ¬FixedPointProperty Tadpole := by
  intro hfpp
  let f : Tadpole → Tadpole
    | branch => loopMid
    | stemPt _ => loopMid
    | loopPt r =>
      if hlt : r.val < 1 / 2 then loopPt ⟨r.val + 1 / 2, by linarith [r.property.1], by linarith⟩
      else if hgt : 1 / 2 < r.val then
        loopPt ⟨r.val - 1 / 2, by linarith, by linarith [r.property.2]⟩
      else branch
  have hf : Continuous f := by
    rw [continuous_iff]
    constructor
    · have hfun : f ∘ loop = fun t : I ↦
          if t.val ≤ 1 / 2 then loop (Set.projIcc (0 : ℝ) 1 zero_le_one (t.val + 1 / 2))
          else loop (Set.projIcc (0 : ℝ) 1 zero_le_one (t.val - 1 / 2)) := by
        funext t
        dsimp only [Function.comp_apply]
        by_cases ht : 0 < t.val ∧ t.val < 1
        · rw [loop_of_mem_Ioo ht.1 ht.2]; dsimp only [f]
          rcases lt_trichotomy t.val (1 / 2) with hlt | heq | hgt
          · have hle : t.val ≤ 1 / 2 := hlt.le
            rw [dite_eq_left hlt, ite_eq_left hle]
            have hmem : t.val + 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
            rw [Set.projIcc_of_mem zero_le_one hmem]
            exact (loop_of_mem_Ioo (t := ⟨t.val + 1 / 2, hmem.1, hmem.2⟩)
              (by linarith [ht.1]) (by linarith)).symm
          · have hnot : ¬(t.val < 1 / 2) := by linarith
            have hnot2 : ¬(1 / 2 < t.val) := by linarith
            have hle : t.val ≤ 1 / 2 := heq.le
            rw [dite_eq_right hnot, dite_eq_right hnot2, ite_eq_left hle]
            have h1 : t.val + 1 / 2 = 1 := by linarith
            rw [h1, Set.projIcc_right zero_le_one]; exact loop_one.symm
          · have hnot : ¬(t.val < 1 / 2) := by linarith
            have hnotle : ¬(t.val ≤ 1 / 2) := not_le.mpr hgt
            rw [dite_eq_right hnot, dite_eq_left hgt, ite_eq_right hnotle]
            have hmem : t.val - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
            rw [Set.projIcc_of_mem zero_le_one hmem]
            exact (loop_of_mem_Ioo (t := ⟨t.val - 1 / 2, hmem.1, hmem.2⟩)
              (by linarith) (by linarith [ht.2])).symm
        · rw [loop_of_not_mem_Ioo ht]; dsimp only [f]
          rcases eq_or_lt_of_le t.property.1 with h0 | h0
          · have hle : t.val ≤ 1 / 2 := by linarith
            rw [ite_eq_left hle, ← h0, zero_add]
            have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
            rw [Set.projIcc_of_mem zero_le_one hmem]; exact loop_half.symm
          · have h1 : t.val = 1 := le_antisymm t.property.2 (not_lt.mp fun h ↦ ht ⟨h0, h⟩)
            have hnotle : ¬(t.val ≤ 1 / 2) := by linarith
            rw [ite_eq_right hnotle, h1]
            have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
            have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
            rw [hhalf, Set.projIcc_of_mem zero_le_one hmem]; exact loop_half.symm
      rw [hfun]
      refine Continuous.if_le
        (continuous_loop.comp
          (continuous_projIcc.comp (continuous_subtype_val.add continuous_const)))
        (continuous_loop.comp
          (continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)))
        continuous_subtype_val continuous_const fun t ht ↦ ?_
      have h1 : t.val + 1 / 2 = 1 := by linarith
      have h0 : t.val - 1 / 2 = 0 := by linarith
      rw [h1, h0, Set.projIcc_right zero_le_one, Set.projIcc_left zero_le_one]
      exact loop_one.trans loop_zero.symm
    · have hfun : f ∘ stem = fun _ ↦ loopMid := by
        funext t; dsimp only [Function.comp_apply]
        by_cases ht : 0 < t.val
        · rw [stem_of_pos ht]
        · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
          subst h0; rw [stem_zero]
      rw [hfun]; exact continuous_const
  obtain ⟨x, hx⟩ := hfpp.out f hf
  cases x with
  | branch => exact nomatch hx
  | stemPt r => exact nomatch hx
  | loopPt r =>
    dsimp only [f] at hx
    by_cases hlt : r.val < 1 / 2
    · rw [dite_eq_left hlt] at hx
      linarith [congrArg Subtype.val (loopPt.injEq .. |>.mp hx)]
    · rw [dite_eq_right hlt] at hx
      by_cases hgt : 1 / 2 < r.val
      · rw [dite_eq_left hgt] at hx
        linarith [congrArg Subtype.val (loopPt.injEq .. |>.mp hx)]
      · rw [dite_eq_right hgt] at hx; exact nomatch hx

/-- Removing `branch` from `Tadpole` yields a space homeomorphic to `(0, 1) ⊕ (0, 1]`. -/
private def complBranchHomeomorph :
    ({branch}ᶜ : Set Tadpole) ≃ₜ Ioo (0 : ℝ) 1 ⊕ Ioc (0 : ℝ) 1 where
  toFun x := match hx : x.val with
    | branch => absurd hx x.property
    | loopPt r => Sum.inl r
    | stemPt r => Sum.inr r
  invFun := Sum.elim (fun r ↦ ⟨loopPt r, by simp⟩) (fun r ↦ ⟨stemPt r, by simp⟩)
  left_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | branch => exact absurd rfl hx
    | loopPt r => rfl
    | stemPt r => rfl
  right_inv p := by cases p <;> rfl
  continuous_toFun := by
    rw [continuous_def]
    intro W hWo
    rw [isOpen_sum_iff] at hWo
    obtain ⟨U1, hU1o, hU1eq⟩ := isOpen_induced_iff.mp hWo.1
    obtain ⟨U2, hU2o, hU2eq⟩ := isOpen_induced_iff.mp hWo.2
    rw [isOpen_induced_iff]
    let O : Set Tadpole :=
      (loopPt '' (Sum.inl ⁻¹' W)) ∪ (stemPt '' (Sum.inr ⁻¹' W))
    refine ⟨O, ?_, ?_⟩
    · rw [isOpen_iff]
      constructor
      · have heq : loop ⁻¹' O =
            {t : I | 0 < t.val ∧ t.val < 1} ∩ ((fun t : I ↦ t.val) ⁻¹' U1) := by
          ext t
          simp only [mem_preimage, O, mem_union, mem_image, mem_inter_iff, mem_ofPred_eq]
          constructor
          · rintro (⟨r, hrW, hrEq⟩ | ⟨r, _, hrEq⟩)
            · by_cases ht : 0 < t.val ∧ t.val < 1
              · rw [loop_of_mem_Ioo ht.1 ht.2] at hrEq
                have hval : r.val = t.val := congrArg Subtype.val (loopPt.injEq .. |>.mp hrEq)
                exact ⟨ht, hval ▸ (Set.ext_iff.mp hU1eq r).mpr hrW⟩
              · rw [loop_of_not_mem_Ioo ht] at hrEq; exact nomatch hrEq
            · by_cases ht : 0 < t.val ∧ t.val < 1
              · rw [loop_of_mem_Ioo ht.1 ht.2] at hrEq; exact nomatch hrEq
              · rw [loop_of_not_mem_Ioo ht] at hrEq; exact nomatch hrEq
          · rintro ⟨⟨h0, h1⟩, htU⟩
            left
            exact ⟨⟨t.val, h0, h1⟩, (Set.ext_iff.mp hU1eq ⟨t.val, h0, h1⟩).mp htU,
              (loop_of_mem_Ioo h0 h1).symm⟩
        rw [heq]
        exact ((isOpen_Ioi.preimage continuous_subtype_val).inter
          (isOpen_Iio.preimage continuous_subtype_val)).inter
          (hU1o.preimage continuous_subtype_val)
      · have heq : stem ⁻¹' O =
            {t : I | 0 < t.val} ∩ ((fun t : I ↦ t.val) ⁻¹' U2) := by
          ext t
          simp only [mem_preimage, O, mem_union, mem_image, mem_inter_iff, mem_ofPred_eq]
          constructor
          · rintro (⟨r, _, hrEq⟩ | ⟨r, hrW, hrEq⟩)
            · by_cases ht : 0 < t.val
              · rw [stem_of_pos ht] at hrEq; exact nomatch hrEq
              · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
                subst h0; rw [stem_zero] at hrEq; exact nomatch hrEq
            · by_cases ht : 0 < t.val
              · rw [stem_of_pos ht] at hrEq
                have hval : r.val = t.val := congrArg Subtype.val (stemPt.injEq .. |>.mp hrEq)
                exact ⟨ht, hval ▸ (Set.ext_iff.mp hU2eq r).mpr hrW⟩
              · have h0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
                subst h0; rw [stem_zero] at hrEq; exact nomatch hrEq
          · rintro ⟨h0, htU⟩
            right
            exact ⟨⟨t.val, h0, t.property.2⟩,
              (Set.ext_iff.mp hU2eq ⟨t.val, h0, t.property.2⟩).mp htU, (stem_of_pos h0).symm⟩
        rw [heq]
        exact (isOpen_Ioi.preimage continuous_subtype_val).inter
          (hU2o.preimage continuous_subtype_val)
    · ext p
      rcases p with ⟨x, hx⟩
      cases x with
      | branch => exact absurd rfl hx
      | loopPt r =>
        simp only [mem_preimage, O, mem_union, mem_image]
        constructor
        · rintro (⟨s, hs, hEq⟩ | ⟨_, _, hEq⟩)
          · cases (loopPt.injEq .. |>.mp hEq); exact hs
          · exact nomatch hEq
        · intro h; exact Or.inl ⟨r, h, rfl⟩
      | stemPt r =>
        simp only [mem_preimage, O, mem_union, mem_image]
        constructor
        · rintro (⟨_, _, hEq⟩ | ⟨s, hs, hEq⟩)
          · exact nomatch hEq
          · cases (stemPt.injEq .. |>.mp hEq); exact hs
        · intro h; exact Or.inr ⟨r, h, rfl⟩
  continuous_invFun := by
    refine Continuous.sumElim (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · have hfun : (fun r : Ioo (0 : ℝ) 1 ↦ loopPt r) =
          fun r ↦ loop ⟨r.val, r.property.1.le, r.property.2.le⟩ :=
        funext fun r ↦ (loop_of_mem_Ioo (t := ⟨r.val, r.property.1.le, r.property.2.le⟩)
          r.property.1 r.property.2).symm
      change Continuous (fun r : Ioo (0 : ℝ) 1 ↦ loopPt r)
      rw [hfun]
      exact continuous_loop.comp (continuous_subtype_val.subtype_mk _)
    · have hfun : (fun r : Ioc (0 : ℝ) 1 ↦ stemPt r) =
          fun r ↦ stem ⟨r.val, r.property.1.le, r.property.2⟩ :=
        funext fun r ↦ (stem_of_pos (t := ⟨r.val, r.property.1.le, r.property.2⟩)
          r.property.1).symm
      change Continuous (fun r : Ioc (0 : ℝ) 1 ↦ stemPt r)
      rw [hfun]
      exact continuous_stem.comp (continuous_subtype_val.subtype_mk _)

/-- Removing `branch` disconnects `Tadpole`. -/
private lemma not_isPreconnected_compl_branch :
    ¬IsPreconnected ({branch}ᶜ : Set Tadpole) := by
  intro hconn
  have hcov : ({branch}ᶜ : Set Tadpole) ⊆ openLoop ∪ openStem := fun x hx ↦ by
    cases x with
    | branch => exact (hx rfl).elim
    | loopPt r => exact Or.inl ⟨r, rfl⟩
    | stemPt r => exact Or.inr ⟨r, rfl⟩
  have hU_ne : (({branch}ᶜ : Set Tadpole) ∩ openLoop).Nonempty :=
    ⟨loopMid, ⟨by simp [loopMid], ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩⟩⟩
  have hV_ne : (({branch}ᶜ : Set Tadpole) ∩ openStem).Nonempty :=
    ⟨tip, ⟨by simp [tip], ⟨⟨1, zero_lt_one, le_rfl⟩, rfl⟩⟩⟩
  obtain ⟨z, _, ⟨r, hz1⟩, ⟨s, hz2⟩⟩ := hconn openLoop openStem isOpen_openLoop isOpen_openStem
    hcov hU_ne hV_ne
  rw [hz1] at hz2; exact nomatch hz2

/-- Removing any loop point `loopPt r₀` leaves a connected subspace of `Tadpole`. -/
private lemma isPreconnected_compl_loopPt (r₀ : Ioo (0 : ℝ) 1) :
    IsPreconnected ({loopPt r₀}ᶜ : Set Tadpole) := by
  have hjoin : ∀ x ∈ ({loopPt r₀}ᶜ : Set Tadpole),
      JoinedIn ({loopPt r₀}ᶜ : Set Tadpole) branch x := by
    intro x hx
    cases x with
    | branch => exact JoinedIn.refl (by simp)
    | stemPt s =>
      refine ⟨{
        toFun := fun t ↦ stem ⟨t.val * s.val,
          mul_nonneg t.property.1 s.property.1.le,
          (mul_le_of_le_one_left s.property.1.le t.property.2).trans s.property.2⟩
        continuous_toFun := continuous_stem.comp
          ((continuous_subtype_val.mul continuous_const).subtype_mk _)
        source' := (congrArg stem (Subtype.ext (zero_mul s.val))).trans stem_zero
        target' := (congrArg stem (Subtype.ext (one_mul s.val))).trans
          (stem_of_pos (t := ⟨s.val, s.property.1.le, s.property.2⟩) s.property.1)
      }, fun t heq ↦ ?_⟩
      dsimp only [Path.coe_mk_mk, mem_singleton_iff] at heq
      by_cases h0 : 0 < t.val * s.val
      · rw [stem_of_pos h0] at heq; exact nomatch heq
      · have ht0 : (⟨t.val * s.val, mul_nonneg t.property.1 s.property.1.le,
            (mul_le_of_le_one_left s.property.1.le t.property.2).trans s.property.2⟩ : I) = 0 :=
          Subtype.ext (le_antisymm (not_lt.mp h0) (mul_nonneg t.property.1 s.property.1.le))
        rw [ht0, stem_zero] at heq; exact nomatch heq
    | loopPt s =>
      have hsne : s.val ≠ r₀.val := fun h ↦ hx (congrArg loopPt (Subtype.ext h))
      rcases lt_or_gt_of_ne hsne with hlt | hgt
      · refine ⟨{
          toFun := fun t ↦ loop ⟨t.val * s.val,
            mul_nonneg t.property.1 s.property.1.le,
            (mul_le_of_le_one_left s.property.1.le t.property.2).trans s.property.2.le⟩
          continuous_toFun := continuous_loop.comp
            ((continuous_subtype_val.mul continuous_const).subtype_mk _)
          source' := (congrArg loop (Subtype.ext (zero_mul s.val))).trans loop_zero
          target' := (congrArg loop (Subtype.ext (one_mul s.val))).trans
            (loop_of_mem_Ioo (t := ⟨s.val, s.property.1.le, s.property.2.le⟩)
              s.property.1 s.property.2)
        }, fun t heq ↦ ?_⟩
        dsimp only [Path.coe_mk_mk, mem_singleton_iff] at heq
        by_cases hI : 0 < t.val * s.val ∧ t.val * s.val < 1
        · rw [loop_of_mem_Ioo hI.1 hI.2] at heq
          have hval : t.val * s.val = r₀.val := congrArg Subtype.val (loopPt.injEq .. |>.mp heq)
          have hle : t.val * s.val ≤ s.val := mul_le_of_le_one_left s.property.1.le t.property.2
          linarith
        · rw [loop_of_not_mem_Ioo hI] at heq; exact nomatch heq
      · refine ⟨{
          toFun := fun t ↦ loop ⟨1 - t.val * (1 - s.val),
            by nlinarith [t.property.1, t.property.2, s.property.1, s.property.2],
            by nlinarith [t.property.1, s.property.2]⟩
          continuous_toFun := continuous_loop.comp
            ((continuous_const.sub (continuous_subtype_val.mul continuous_const)).subtype_mk _)
          source' := (congrArg loop (Subtype.ext
            (by change 1 - (0 : ℝ) * (1 - s.val) = 1; ring))).trans loop_one
          target' := (congrArg loop (Subtype.ext
            (by change 1 - (1 : ℝ) * (1 - s.val) = s.val; ring))).trans
            (loop_of_mem_Ioo (t := ⟨s.val, s.property.1.le, s.property.2.le⟩)
              s.property.1 s.property.2)
        }, fun t heq ↦ ?_⟩
        dsimp only [Path.coe_mk_mk, mem_singleton_iff] at heq
        by_cases hI : 0 < 1 - t.val * (1 - s.val) ∧ 1 - t.val * (1 - s.val) < 1
        · rw [loop_of_mem_Ioo hI.1 hI.2] at heq
          have hval : 1 - t.val * (1 - s.val) = r₀.val :=
            congrArg Subtype.val (loopPt.injEq .. |>.mp heq)
          have hle : t.val * (1 - s.val) ≤ 1 - s.val :=
            mul_le_of_le_one_left (by linarith [s.property.2]) t.property.2
          linarith
        · rw [loop_of_not_mem_Ioo hI] at heq; exact nomatch heq
  have hpc : IsPathConnected ({loopPt r₀}ᶜ : Set Tadpole) := ⟨branch, ⟨by simp, hjoin⟩⟩
  exact hpc.isConnected.isPreconnected

/-- `H₁({branch}ᶜ; ℤ)` vanishes because `{branch}ᶜ ≃ₜ (0, 1) ⊕ (0, 1]` is homotopy equivalent to
the discrete two-point space `Bool`. -/
private lemma singularHomology_compl_branch_one_subsingleton :
    Subsingleton (SingularHomology ℤ ({branch}ᶜ : Set Tadpole) 1) := by
  have h1 : ContractibleSpace (Ioo (0 : ℝ) 1) := contractibleSpace_Ioo zero_lt_one
  have h2 : ContractibleSpace (Ioc (0 : ℝ) 1) := by
    let p1 : Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
    refine ⟨⟨{
      toFun := ContinuousMap.const _ PUnit.unit
      invFun := ContinuousMap.const PUnit p1
      left_inv := ⟨{
        toContinuousMap := ⟨fun q ↦ ⟨(1 - q.1.val) * 1 + q.1.val * q.2.val,
          by
            rcases eq_or_lt_of_le q.1.property.2 with h1 | hlt
            · rw [h1]; linarith [q.2.property.1]
            · nlinarith [q.1.property.1, q.2.property.1],
          by nlinarith [q.1.property.1, q.1.property.2, q.2.property.2]⟩,
          Continuous.subtype_mk (by fun_prop) _⟩
        map_zero_left := fun x ↦ by ext; simp [p1]
        map_one_left := fun x ↦ by ext; simp
      }⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩
  obtain ⟨a₀, ⟨Ha⟩⟩ := id_nullhomotopic (Ioo (0 : ℝ) 1)
  obtain ⟨b₀, ⟨Hb⟩⟩ := id_nullhomotopic (Ioc (0 : ℝ) 1)
  let eSum : ContinuousMap.HomotopyEquiv (Ioo (0 : ℝ) 1 ⊕ Ioc (0 : ℝ) 1) Bool :=
    { toFun := ⟨Sum.elim (fun _ ↦ false) (fun _ ↦ true),
        Continuous.sumElim continuous_const continuous_const⟩
      invFun := ⟨fun b ↦ if b then Sum.inr b₀ else Sum.inl a₀, continuous_of_discreteTopology⟩
      left_inv := ⟨{
        toContinuousMap := ⟨fun p ↦ match p.2 with
          | Sum.inl x => Sum.inl (Ha.symm (p.1, x))
          | Sum.inr y => Sum.inr (Hb.symm (p.1, y)),
          by
            let eDist : I × (Ioo (0 : ℝ) 1 ⊕ Ioc (0 : ℝ) 1) ≃ₜ
                I × Ioo (0 : ℝ) 1 ⊕ I × Ioc (0 : ℝ) 1 := Homeomorph.prodSumDistrib
            have hfun : (fun p : I × (Ioo (0 : ℝ) 1 ⊕ Ioc (0 : ℝ) 1) ↦ match p.2 with
                | Sum.inl x => Sum.inl (Ha.symm (p.1, x))
                | Sum.inr y => Sum.inr (Hb.symm (p.1, y))) =
                (Sum.elim (fun p : I × Ioo (0 : ℝ) 1 ↦ Sum.inl (Ha.symm p))
                  (fun p : I × Ioc (0 : ℝ) 1 ↦ Sum.inr (Hb.symm p))) ∘ eDist := by
              funext ⟨s, q⟩; cases q <;> rfl
            rw [hfun]
            exact (Continuous.sumElim (continuous_inl.comp Ha.symm.continuous)
              (continuous_inr.comp Hb.symm.continuous)).comp eDist.continuous⟩
        map_zero_left := fun q ↦ by cases q <;> simp
        map_one_left := fun q ↦ by cases q <;> simp
      }⟩
      right_inv := ⟨{
        toContinuousMap := ⟨fun p ↦ p.2, continuous_snd⟩
        map_zero_left := fun b ↦ by cases b <;> rfl
        map_one_left := fun b ↦ rfl
      }⟩ }
  let e : ContinuousMap.HomotopyEquiv ({branch}ᶜ : Set Tadpole) Bool :=
    complBranchHomeomorph.toHomotopyEquiv.trans eSum
  have : TotallyDisconnectedSpace Bool := inferInstance
  have hsub : Subsingleton (SingularHomology ℤ Bool 1) :=
    totallyDisconnected_singularHomology_subsingleton ℤ le_rfl
  exact (homotopyEquivSingularHomologyEquiv ℤ e 1).toEquiv.subsingleton

/-- Every autohomeomorphism of `Tadpole` fixes `branch`. -/
theorem homeo_fixes_branch (h : Tadpole ≃ₜ Tadpole) : h branch = branch := by
  cases hx : h branch with
  | branch => rfl
  | loopPt r₀ =>
    exfalso
    have himg : h.symm '' ({loopPt r₀}ᶜ : Set Tadpole) = ({branch}ᶜ : Set Tadpole) := by
      ext y
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro ⟨x, hxne, rfl⟩ heq
        exact hxne (by rw [← h.apply_symm_apply x, heq, hx])
      · intro hy
        refine ⟨h y, fun hEq ↦ hy (h.injective (hEq.trans hx.symm)), h.symm_apply_apply y⟩
    have hconn : IsPreconnected ({branch}ᶜ : Set Tadpole) := by
      rw [← himg]
      exact (isPreconnected_compl_loopPt r₀).image h.symm h.symm.continuous.continuousOn
    exact not_isPreconnected_compl_branch hconn
  | stemPt r₀ =>
    exfalso
    -- `h` induces a homeomorphism `{branch}ᶜ ≃ₜ {stemPt r₀}ᶜ`, yet `H₁({branch}ᶜ; ℤ) = 0` while
    -- `{stemPt r₀}ᶜ` retracts onto `Circle` (which has `H₁(Circle; ℤ) ≃ ℤ ≠ 0`).
    have hmaps : ∀ x : ({branch}ᶜ : Set Tadpole), h x.val ∈ ({stemPt r₀}ᶜ : Set Tadpole) := by
      rintro ⟨x, hxne⟩ hEq
      exact hxne (h.injective (hEq.trans hx.symm))
    have hmaps_symm : ∀ y : ({stemPt r₀}ᶜ : Set Tadpole),
        h.symm y.val ∈ ({branch}ᶜ : Set Tadpole) := by
      rintro ⟨y, hyne⟩ hEq
      exact hyne (by
        change y = stemPt r₀
        rw [← h.apply_symm_apply y, show h.symm y = branch from hEq, hx])
    let eCompl : ({branch}ᶜ : Set Tadpole) ≃ₜ ({stemPt r₀}ᶜ : Set Tadpole) :=
      { toFun := fun x ↦ ⟨h x.val, hmaps x⟩
        invFun := fun y ↦ ⟨h.symm y.val, hmaps_symm y⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (h.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (h.apply_symm_apply y)
        continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    have hsub : Subsingleton (SingularHomology ℤ ({stemPt r₀}ᶜ : Set Tadpole) 1) := by
      have := singularHomology_compl_branch_one_subsingleton
      exact (homotopyEquivSingularHomologyEquiv ℤ
        eCompl.symm.toHomotopyEquiv 1).toEquiv.subsingleton
    have hfrom_mem : ∀ z : Circle, fromCircle z ∈ ({stemPt r₀}ᶜ : Set Tadpole) := fun z hEq ↦ by
      obtain ⟨t, rfl⟩ := Bouquet.surjective_unitToCircle z
      change fromCircleFun (Bouquet.unitToCircle t) = stemPt r₀ at hEq
      rw [fromCircleFun_unitToCircle] at hEq
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [loop_of_mem_Ioo ht.1 ht.2] at hEq; exact nomatch hEq
      · rw [loop_of_not_mem_Ioo ht] at hEq; exact nomatch hEq
    let incl : C(Circle, ({stemPt r₀}ᶜ : Set Tadpole)) :=
      ⟨fun z ↦ ⟨fromCircle z, hfrom_mem z⟩, fromCircle.continuous.subtype_mk _⟩
    let retr : C(({stemPt r₀}ᶜ : Set Tadpole), Circle) :=
      ⟨fun y ↦ toCircle y.val, toCircle.continuous.comp continuous_subtype_val⟩
    have hcomp : retr.comp incl = ContinuousMap.id Circle :=
      ContinuousMap.ext toCircle_fromCircle
    have hmap : singularHomologyMap ℤ incl 1 ≫ singularHomologyMap ℤ retr 1 =
        𝟙 (SingularHomology ℤ Circle 1) := by
      rw [← singularHomologyMap_comp, hcomp, singularHomologyMap_id]
    let eC := (singularHomologyCircleEquiv ℤ).2.1
    let c : SingularHomology ℤ Circle 1 := eC.symm 1
    have hc0 : singularHomologyMap ℤ incl 1 c = 0 := Subsingleton.elim _ _
    have h1 : c = 0 := by
      have := congrArg (fun f : SingularHomology ℤ Circle 1 ⟶ _ ↦ f c) hmap
      simpa [hc0] using this.symm
    have hne : eC c = 1 := eC.apply_symm_apply 1
    rw [h1, map_zero] at hne
    exact zero_ne_one hne

/-- `Tadpole` has the homeomorphism fixed-point property (every autohomeomorphism fixes `branch`).
-/
theorem homeomorphismFixedPointProperty : HomeomorphismFixedPointProperty Tadpole :=
  ⟨fun h ↦ ⟨branch, homeo_fixes_branch h⟩⟩

/-- `Tadpole` is not homogeneous. -/
theorem not_homogeneousSpace : ¬HomogeneousSpace Tadpole := by
  intro hhom
  obtain ⟨h, hh⟩ := hhom.out branch tip
  rw [homeo_fixes_branch h] at hh
  exact nomatch hh

/-- `Tadpole` does not admit a topological group structure. -/
theorem not_admitsTopologicalGroupStructure : ¬AdmitsTopologicalGroupStructure Tadpole := by
  intro ⟨hgrp, htop⟩
  let _ : Group Tadpole := hgrp
  have _ : IsTopologicalGroup Tadpole := htop
  apply not_homogeneousSpace
  refine ⟨fun x y ↦ ⟨Homeomorph.mulLeft (y * x⁻¹), ?_⟩⟩
  simp

/-- `Tadpole` is not strongly locally homogeneous. -/
theorem not_stronglyLocallyHomogeneousSpace : ¬StronglyLocallyHomogeneousSpace Tadpole := by
  intro hslh
  obtain ⟨U, hUo, hbU, _, htrans⟩ := hslh.out branch Set.univ isOpen_univ trivial
  obtain ⟨δ, hδpos, hδhalf, hδsub⟩ := exists_starNbhd_subset hUo hbU
  let r : Ioc (0 : ℝ) 1 := ⟨δ / 2, half_pos hδpos, by linarith⟩
  have hrU : stemPt r ∈ U := hδsub (half_lt_self hδpos)
  obtain ⟨h, hh, _⟩ := htrans branch hbU (stemPt r) hrU
  rw [homeo_fixes_branch h] at hh
  exact nomatch hh

/-- Re-parametrizing the loop of `Tadpole` by an endpoint-fixing `φ : I ≃ₜ I`, fixing the stem. -/
private def loopRadialHomeo (φ : I ≃ₜ I) (h0 : φ 0 = 0) (h1 : φ 1 = 1) : Tadpole ≃ₜ Tadpole where
  toFun
    | branch => branch
    | stemPt r => stemPt r
    | loopPt r => loop (φ ⟨r.val, r.property.1.le, r.property.2.le⟩)
  invFun
    | branch => branch
    | stemPt r => stemPt r
    | loopPt r => loop (φ.symm ⟨r.val, r.property.1.le, r.property.2.le⟩)
  left_inv x := by
    cases x with
    | branch => rfl
    | stemPt r => rfl
    | loopPt r =>
      let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
      have hne0 : φ rI ≠ 0 := fun h ↦
        r.property.1.ne' (congrArg Subtype.val (φ.injective (h.trans h0.symm)))
      have hne1 : φ rI ≠ 1 := fun h ↦
        r.property.2.ne (congrArg Subtype.val (φ.injective (h.trans h1.symm)))
      have hgt : 0 < (φ rI).val :=
        lt_of_le_of_ne (φ rI).property.1 (Ne.symm fun h ↦ hne0 (Subtype.ext h))
      have hlt : (φ rI).val < 1 := lt_of_le_of_ne (φ rI).property.2 (fun h ↦ hne1 (Subtype.ext h))
      dsimp only
      rw [loop_of_mem_Ioo (t := φ rI) hgt hlt]
      have hsub : (⟨(φ rI).val, hgt.le, hlt.le⟩ : I) = φ rI := Subtype.ext rfl
      dsimp only
      rw [hsub, φ.symm_apply_apply]
      exact loop_of_mem_Ioo (t := rI) r.property.1 r.property.2
  right_inv x := by
    cases x with
    | branch => rfl
    | stemPt r => rfl
    | loopPt r =>
      let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
      have h0' : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h0.symm
      have h1' : φ.symm 1 = 1 := φ.symm_apply_eq.mpr h1.symm
      have hne0 : φ.symm rI ≠ 0 := fun h ↦
        r.property.1.ne' (congrArg Subtype.val (φ.symm.injective (h.trans h0'.symm)))
      have hne1 : φ.symm rI ≠ 1 := fun h ↦
        r.property.2.ne (congrArg Subtype.val (φ.symm.injective (h.trans h1'.symm)))
      have hgt : 0 < (φ.symm rI).val :=
        lt_of_le_of_ne (φ.symm rI).property.1 (Ne.symm fun h ↦ hne0 (Subtype.ext h))
      have hlt : (φ.symm rI).val < 1 :=
        lt_of_le_of_ne (φ.symm rI).property.2 (fun h ↦ hne1 (Subtype.ext h))
      dsimp only
      rw [loop_of_mem_Ioo (t := φ.symm rI) hgt hlt]
      have hsub : (⟨(φ.symm rI).val, hgt.le, hlt.le⟩ : I) = φ.symm rI := Subtype.ext rfl
      dsimp only
      rw [hsub, φ.apply_symm_apply]
      exact loop_of_mem_Ioo (t := rI) r.property.1 r.property.2
  continuous_toFun := by
    rw [continuous_iff]
    constructor
    · have hfun : (fun t : I ↦ match loop t with
          | branch => branch | stemPt r => stemPt r
          | loopPt r => loop (φ ⟨r.val, r.property.1.le, r.property.2.le⟩)) =
          fun t ↦ loop (φ t) := by
        funext t
        by_cases ht : 0 < t.val ∧ t.val < 1
        · rw [loop_of_mem_Ioo ht.1 ht.2]
        · rw [loop_of_not_mem_Ioo ht]
          rcases eq_or_lt_of_le t.property.1 with h0t | h0t
          · have ht0 : t = 0 := Subtype.ext h0t.symm; subst ht0; rw [h0, loop_zero]
          · have ht1 : t = 1 :=
              Subtype.ext (le_antisymm t.property.2 (not_lt.mp fun h ↦ ht ⟨h0t, h⟩))
            subst ht1; rw [h1, loop_one]
      change Continuous (fun t : I ↦ match loop t with
        | branch => branch | stemPt r => stemPt r
        | loopPt r => loop (φ ⟨r.val, r.property.1.le, r.property.2.le⟩))
      rw [hfun]; exact continuous_loop.comp φ.continuous
    · have hfun : (fun t : I ↦ match stem t with
          | branch => branch | stemPt r => stemPt r
          | loopPt r => loop (φ ⟨r.val, r.property.1.le, r.property.2.le⟩)) = stem := by
        funext t
        by_cases ht : 0 < t.val
        · rw [stem_of_pos ht]
        · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
          subst ht0; rw [stem_zero]
      change Continuous (fun t : I ↦ match stem t with
        | branch => branch | stemPt r => stemPt r
        | loopPt r => loop (φ ⟨r.val, r.property.1.le, r.property.2.le⟩))
      rw [hfun]; exact continuous_stem
  continuous_invFun := by
    have h0' : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h0.symm
    have h1' : φ.symm 1 = 1 := φ.symm_apply_eq.mpr h1.symm
    rw [continuous_iff]
    constructor
    · have hfun : (fun t : I ↦ match loop t with
          | branch => branch | stemPt r => stemPt r
          | loopPt r => loop (φ.symm ⟨r.val, r.property.1.le, r.property.2.le⟩)) =
          fun t ↦ loop (φ.symm t) := by
        funext t
        by_cases ht : 0 < t.val ∧ t.val < 1
        · rw [loop_of_mem_Ioo ht.1 ht.2]
        · rw [loop_of_not_mem_Ioo ht]
          rcases eq_or_lt_of_le t.property.1 with h0t | h0t
          · have ht0 : t = 0 := Subtype.ext h0t.symm; subst ht0; rw [h0', loop_zero]
          · have ht1 : t = 1 :=
              Subtype.ext (le_antisymm t.property.2 (not_lt.mp fun h ↦ ht ⟨h0t, h⟩))
            subst ht1; rw [h1', loop_one]
      change Continuous (fun t : I ↦ match loop t with
        | branch => branch | stemPt r => stemPt r
        | loopPt r => loop (φ.symm ⟨r.val, r.property.1.le, r.property.2.le⟩))
      rw [hfun]; exact continuous_loop.comp φ.symm.continuous
    · have hfun : (fun t : I ↦ match stem t with
          | branch => branch | stemPt r => stemPt r
          | loopPt r => loop (φ.symm ⟨r.val, r.property.1.le, r.property.2.le⟩)) = stem := by
        funext t
        by_cases ht : 0 < t.val
        · rw [stem_of_pos ht]
        · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
          subst ht0; rw [stem_zero]
      change Continuous (fun t : I ↦ match stem t with
        | branch => branch | stemPt r => stemPt r
        | loopPt r => loop (φ.symm ⟨r.val, r.property.1.le, r.property.2.le⟩))
      rw [hfun]; exact continuous_stem

/-- Re-parametrizing the stem of `Tadpole` by an endpoint-fixing `φ : I ≃ₜ I`, fixing the loop. -/
private def stemRadialHomeo (φ : I ≃ₜ I) (h0 : φ 0 = 0) : Tadpole ≃ₜ Tadpole where
  toFun
    | branch => branch
    | loopPt r => loopPt r
    | stemPt r => stem (φ ⟨r.val, r.property.1.le, r.property.2⟩)
  invFun
    | branch => branch
    | loopPt r => loopPt r
    | stemPt r => stem (φ.symm ⟨r.val, r.property.1.le, r.property.2⟩)
  left_inv x := by
    cases x with
    | branch => rfl
    | loopPt r => rfl
    | stemPt r =>
      let rI : I := ⟨r.val, r.property.1.le, r.property.2⟩
      have hne0 : φ rI ≠ 0 := fun h ↦
        r.property.1.ne' (congrArg Subtype.val (φ.injective (h.trans h0.symm)))
      have hgt : 0 < (φ rI).val :=
        lt_of_le_of_ne (φ rI).property.1 (Ne.symm fun h ↦ hne0 (Subtype.ext h))
      dsimp only
      rw [stem_of_pos (t := φ rI) hgt]
      have hsub : (⟨(φ rI).val, hgt.le, (φ rI).property.2⟩ : I) = φ rI := Subtype.ext rfl
      dsimp only
      rw [hsub, φ.symm_apply_apply]
      exact stem_of_pos (t := rI) r.property.1
  right_inv x := by
    cases x with
    | branch => rfl
    | loopPt r => rfl
    | stemPt r =>
      let rI : I := ⟨r.val, r.property.1.le, r.property.2⟩
      have h0' : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h0.symm
      have hne0 : φ.symm rI ≠ 0 := fun h ↦
        r.property.1.ne' (congrArg Subtype.val (φ.symm.injective (h.trans h0'.symm)))
      have hgt : 0 < (φ.symm rI).val :=
        lt_of_le_of_ne (φ.symm rI).property.1 (Ne.symm fun h ↦ hne0 (Subtype.ext h))
      dsimp only
      rw [stem_of_pos (t := φ.symm rI) hgt]
      have hsub : (⟨(φ.symm rI).val, hgt.le, (φ.symm rI).property.2⟩ : I) = φ.symm rI :=
        Subtype.ext rfl
      dsimp only
      rw [hsub, φ.apply_symm_apply]
      exact stem_of_pos (t := rI) r.property.1
  continuous_toFun := by
    rw [continuous_iff]
    constructor
    · have hfun : (fun t : I ↦ match loop t with
          | branch => branch | loopPt r => loopPt r
          | stemPt r => stem (φ ⟨r.val, r.property.1.le, r.property.2⟩)) = loop := by
        funext t
        by_cases ht : 0 < t.val ∧ t.val < 1
        · rw [loop_of_mem_Ioo ht.1 ht.2]
        · rw [loop_of_not_mem_Ioo ht]
      change Continuous (fun t : I ↦ match loop t with
        | branch => branch | loopPt r => loopPt r
        | stemPt r => stem (φ ⟨r.val, r.property.1.le, r.property.2⟩))
      rw [hfun]; exact continuous_loop
    · have hfun : (fun t : I ↦ match stem t with
          | branch => branch | loopPt r => loopPt r
          | stemPt r => stem (φ ⟨r.val, r.property.1.le, r.property.2⟩)) =
          fun t ↦ stem (φ t) := by
        funext t
        by_cases ht : 0 < t.val
        · rw [stem_of_pos ht]
        · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
          subst ht0; rw [stem_zero, h0, stem_zero]
      change Continuous (fun t : I ↦ match stem t with
        | branch => branch | loopPt r => loopPt r
        | stemPt r => stem (φ ⟨r.val, r.property.1.le, r.property.2⟩))
      rw [hfun]; exact continuous_stem.comp φ.continuous
  continuous_invFun := by
    have h0' : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h0.symm
    rw [continuous_iff]
    constructor
    · have hfun : (fun t : I ↦ match loop t with
          | branch => branch | loopPt r => loopPt r
          | stemPt r => stem (φ.symm ⟨r.val, r.property.1.le, r.property.2⟩)) = loop := by
        funext t
        by_cases ht : 0 < t.val ∧ t.val < 1
        · rw [loop_of_mem_Ioo ht.1 ht.2]
        · rw [loop_of_not_mem_Ioo ht]
      change Continuous (fun t : I ↦ match loop t with
        | branch => branch | loopPt r => loopPt r
        | stemPt r => stem (φ.symm ⟨r.val, r.property.1.le, r.property.2⟩))
      rw [hfun]; exact continuous_loop
    · have hfun : (fun t : I ↦ match stem t with
          | branch => branch | loopPt r => loopPt r
          | stemPt r => stem (φ.symm ⟨r.val, r.property.1.le, r.property.2⟩)) =
          fun t ↦ stem (φ.symm t) := by
        funext t
        by_cases ht : 0 < t.val
        · rw [stem_of_pos ht]
        · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
          subst ht0; rw [stem_zero, h0', stem_zero]
      change Continuous (fun t : I ↦ match stem t with
        | branch => branch | loopPt r => loopPt r
        | stemPt r => stem (φ.symm ⟨r.val, r.property.1.le, r.property.2⟩))
      rw [hfun]; exact continuous_stem.comp φ.symm.continuous

/-- `Tadpole` has finitely many homeomorphism orbits (4 orbits: `{branch}`, `{tip}`, open loop,
and open stem interior). -/
theorem finitelyManyOrbitsSpace : FinitelyManyOrbitsSpace Tadpole := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set]
  refine ⟨{branch, tip, loopMid, stemMid},
    (((finite_singleton _).insert _).insert _).insert _, fun x ↦ ?_⟩
  cases x with
  | branch => exact ⟨branch, by simp, Homeomorph.refl _, rfl⟩
  | loopPt r =>
    let φ := Bouquet.intervalMidHomeo r
    refine ⟨loopMid, by simp,
      loopRadialHomeo φ (Bouquet.intervalMidHomeo_zero r) (Bouquet.intervalMidHomeo_one r), ?_⟩
    change loop (φ ⟨1 / 2, by norm_num, by norm_num⟩) = loopPt r
    rw [Bouquet.intervalMidHomeo_half r,
      loop_of_mem_Ioo (t := ⟨r.val, r.property.1.le, r.property.2.le⟩) r.property.1 r.property.2]
  | stemPt r =>
    rcases eq_or_lt_of_le r.property.2 with h1 | hlt
    · have hr : r = ⟨1, zero_lt_one, le_rfl⟩ := Subtype.ext h1
      subst hr
      exact ⟨tip, by simp, Homeomorph.refl _, rfl⟩
    · let r' : Ioo (0 : ℝ) 1 := ⟨r.val, r.property.1, hlt⟩
      let φ := Bouquet.intervalMidHomeo r'
      refine ⟨stemMid, by simp, stemRadialHomeo φ (Bouquet.intervalMidHomeo_zero r'), ?_⟩
      change stem (φ ⟨1 / 2, by norm_num, by norm_num⟩) = stemPt r
      rw [Bouquet.intervalMidHomeo_half r',
        stem_of_pos (t := ⟨r'.val, r'.property.1.le, r'.property.2.le⟩) r.property.1]

end Tadpole

end TopologyByExample
