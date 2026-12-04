/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Latyshev's spanning lemma

Let `R` be a ring satisfying a multilinear identity of degree `d` whose coefficient at the
identity word `x₀x₁⋯x_{d-1}` is `1`:

  `∑_{σ ∈ S_d} c σ • V (σ 0) ⋯ V (σ (d-1)) = 0` for all `V : Fin d → R`, with `c 1 = 1`.

Call a word `w` over a linearly ordered alphabet **reducible** if it factors as
`w = u · (h₀ t₀) · (h₁ t₁) ⋯ (h_{d-1} t_{d-1})` with block heads `h₀ > h₁ > ⋯ > h_{d-1}`.
Then the identity rewrites `w`, as a function of the substitution `r`, as an integral combination
of its block rearrangements, all of which are lexicographically smaller.  By well-founded induction
every word is an integral combination (as functions of `r`) of *irreducible* rearrangements of
itself.  This is Latyshev's lemma (A. Giambruno, M. Zaicev, *Polynomial Identities and Asymptotic
Methods*, AMS Math. Surveys Monogr. 122, 2005, §4.2; L. H. Rowen, *Polynomial Identities in Ring
Theory*, Academic Press 1980), stated here over `ℤ` — no division is needed because the leading
coefficient is exactly `1`.
-/

@[expose] public section



namespace DartLean

namespace P51

namespace Latyshev

open scoped List

variable {α : Type*} [LinearOrder α]

/-- `w` is **`d`-reducible**: `w = u ++ (h₀ :: t₀) ++ ⋯ ++ (h_{d-1} :: t_{d-1})` with the block
heads strictly decreasing. -/
def Reducible (d : ℕ) (w : List α) : Prop :=
  ∃ (u : List α) (h : Fin d → α) (t : Fin d → List α), StrictAnti h ∧
    w = u ++ (List.ofFn fun i => h i :: t i).flatten

/-- Rearranging blocks with strictly decreasing heads (any nontrivial rearrangement) gives a
lexicographically smaller word. -/
theorem lex_flatMap_lt :
    ∀ (bs bs' : List (α × List α)), bs.Pairwise (fun x y => y.1 < x.1) → bs' ~ bs → bs' ≠ bs →
      List.Lex (· < ·) (bs'.flatMap fun p => p.1 :: p.2) (bs.flatMap fun p => p.1 :: p.2)
  | [], bs', _, hp, hne => absurd (List.perm_nil.mp hp) hne
  | b :: rest, [], _, hp, _ => absurd hp.length_eq (by simp)
  | b :: rest, b' :: rest', hpw, hp, hne => by
    rw [List.pairwise_cons] at hpw
    by_cases hb : b' = b
    · subst hb
      have hr : rest' ~ rest := hp.cons_inv
      have hne' : rest' ≠ rest := fun h => hne (by rw [h])
      have := lex_flatMap_lt rest rest' hpw.2 hr hne'
      simp only [List.flatMap_cons]
      exact List.Lex.append_left _ this _
    · have hmem : b' ∈ rest := by
        have : b' ∈ b :: rest := hp.subset (List.mem_cons_self)
        rcases List.mem_cons.mp this with h | h
        · exact absurd h hb
        · exact h
      have hlt : b'.1 < b.1 := hpw.1 b' hmem
      simp only [List.flatMap_cons, List.cons_append]
      exact List.Lex.rel hlt

/-- The evaluation of a formal `ℤ`-combination of words at the substitution `r`. -/
noncomputable def ev {R : Type*} [Ring R] (r : α → R) : (List α →₀ ℤ) →ₗ[ℤ] R :=
  Finsupp.linearCombination ℤ fun w => (w.map r).prod

omit [LinearOrder α] in
theorem prod_map_flatten_ofFn {R : Type*} [Ring R] (r : α → R) {d : ℕ} (L : Fin d → List α) :
    ((List.ofFn L).flatten.map r).prod = (List.ofFn fun i => ((L i).map r).prod).prod := by
  rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  rfl

omit [LinearOrder α] in
theorem flatMap_ofFn_pair {d : ℕ} (h : Fin d → α) (t : Fin d → List α) :
    ((List.ofFn fun i => (h i, t i)).flatMap fun p => p.1 :: p.2)
      = (List.ofFn fun i => h i :: t i).flatten := by
  rw [List.flatMap_def, List.map_ofFn]
  rfl

variable {R : Type*} [Ring R] {d : ℕ} (c : Equiv.Perm (Fin d) → ℤ)

omit [LinearOrder α] in
/-- The single rewriting step: for a reducible factorization of `w`, the identity expresses `w`
through its nontrivial block rearrangements. -/
theorem rewrite_step (hc1 : c 1 = 1)
    (hc : ∀ V : Fin d → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0)
    (u : List α) (h : Fin d → α) (t : Fin d → List α) (r : α → R) :
    ((u ++ (List.ofFn fun i => h i :: t i).flatten).map r).prod
      = -∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
          c σ • ((u ++ (List.ofFn fun i => h (σ i) :: t (σ i)).flatten).map r).prod := by
  classical
  set V : Fin d → R := fun i => ((h i :: t i).map r).prod with hV
  have key : ∀ σ : Equiv.Perm (Fin d),
      ((u ++ (List.ofFn fun i => h (σ i) :: t (σ i)).flatten).map r).prod
        = (u.map r).prod * (List.ofFn fun i => V (σ i)).prod := by
    intro σ
    rw [List.map_append, List.prod_append,
      prod_map_flatten_ofFn r (fun i => h (σ i) :: t (σ i))]
  have hsum := congrArg (fun x => (u.map r).prod * x) (hc V)
  simp only [mul_zero, Finset.mul_sum, mul_smul_comm] at hsum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), hc1, one_smul] at hsum
  have h1 := key 1
  simp only [Equiv.Perm.one_apply] at h1
  rw [h1, eq_neg_iff_add_eq_zero, ← hsum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [key σ]

/-- **Latyshev's spanning lemma** (list form): every word is, as a function of the substitution,
an integral combination of irreducible rearrangements of itself. -/
theorem span_list (hc1 : c 1 = 1)
    (hc : ∀ V : Fin d → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0) (w : List α) :
    ∃ a : List α →₀ ℤ, (∀ w' ∈ a.support, w' ~ w ∧ ¬ Reducible d w') ∧
      ∀ r : α → R, (w.map r).prod = ev r a := by
  classical
  suffices H : ∀ x : {x : List α // x ~ w}, ∃ a : List α →₀ ℤ,
      (∀ w' ∈ a.support, w' ~ w ∧ ¬ Reducible d w') ∧
        ∀ r : α → R, (x.val.map r).prod = ev r a from H ⟨w, List.Perm.refl w⟩
  have : Finite {x : List α // x ~ w} :=
    Finite.of_injective (β := {x // x ∈ w.permutations.toFinset})
      (fun x => ⟨x.val, List.mem_toFinset.mpr (List.mem_permutations.mpr x.property)⟩)
      (fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :))
  intro x
  induction x using WellFoundedLT.induction with
  | _ x IH =>
  by_cases hred : Reducible d x.val
  · obtain ⟨u, h, t, hanti, hx⟩ := hred
    set word : Equiv.Perm (Fin d) → List α :=
      fun σ => u ++ (List.ofFn fun i => h (σ i) :: t (σ i)).flatten with hword
    have hperm : ∀ σ, word σ ~ x.val := by
      intro σ
      rw [hx, hword]
      refine List.Perm.append_left u ?_
      rw [← flatMap_ofFn_pair, ← flatMap_ofFn_pair]
      exact List.Perm.flatMap_right _
        (Equiv.Perm.ofFn_comp_perm σ fun i => (h i, t i))
    have hlt : ∀ σ, σ ≠ 1 → List.Lex (· < ·) (word σ) x.val := by
      intro σ hσ
      rw [hx, hword]
      refine List.Lex.append_left _ ?_ u
      rw [← flatMap_ofFn_pair, ← flatMap_ofFn_pair]
      refine lex_flatMap_lt _ _ ?_ (Equiv.Perm.ofFn_comp_perm σ fun i => (h i, t i)) ?_
      · rw [List.pairwise_ofFn]
        intro i j hij
        exact hanti hij
      · intro heq
        apply hσ
        have hf := List.ofFn_injective heq
        ext i
        have := congrArg (fun f => (f i).1) hf
        simp only at this
        exact congrArg Fin.val (hanti.injective this)
    have IH' : ∀ σ : Equiv.Perm (Fin d), ∃ a : List α →₀ ℤ, σ ≠ 1 →
        (∀ w' ∈ a.support, w' ~ w ∧ ¬ Reducible d w') ∧
          ∀ r : α → R, ((word σ).map r).prod = ev r a := by
      intro σ
      by_cases hσ : σ = 1
      · exact ⟨0, fun h => absurd hσ h⟩
      · obtain ⟨a, ha⟩ := IH ⟨word σ, (hperm σ).trans x.property⟩ (hlt σ hσ)
        exact ⟨a, fun _ => ha⟩
    choose a ha using IH'
    refine ⟨-∑ σ ∈ Finset.univ.erase 1, c σ • a σ, ?_, ?_⟩
    · intro w' hw'
      rw [Finsupp.support_neg] at hw'
      obtain ⟨σ, hσ, hw'σ⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw')
      exact (ha σ (Finset.ne_of_mem_erase hσ)).1 w' (Finsupp.support_smul hw'σ)
    · intro r
      rw [hx, rewrite_step c hc1 hc u h t r, map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [map_zsmul, ← (ha σ (Finset.ne_of_mem_erase hσ)).2 r]
  · refine ⟨Finsupp.single x.val 1, ?_, ?_⟩
    · intro w' hw'
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hw')]
      exact ⟨x.property, hred⟩
    · intro r
      simp [ev, Finsupp.linearCombination_single]

omit [LinearOrder α] in
/-- A rearrangement of `List.ofFn τ` is itself `List.ofFn σ` for a permutation `σ`. -/
theorem exists_perm_ofFn_eq {m : ℕ} {τ : Equiv.Perm (Fin m)} {w : List (Fin m)}
    (h : w ~ List.ofFn τ) : ∃ σ : Equiv.Perm (Fin m), List.ofFn σ = w := by
  have hlen : w.length = m := by rw [h.length_eq, List.length_ofFn]
  have hnd : w.Nodup := h.nodup_iff.mpr (List.nodup_ofFn.mpr τ.injective)
  let f : Fin m → Fin m := fun i => w.get (Fin.cast hlen.symm i)
  have hf : Function.Injective f := by
    intro i j hij
    have := (List.Nodup.get_inj_iff hnd).mp hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp [f]

omit [LinearOrder α] in
theorem ofFn_perm_injective {m : ℕ} :
    Function.Injective (fun σ : Equiv.Perm (Fin m) => List.ofFn σ) :=
  fun _ _ h => Equiv.coe_fn_injective (List.ofFn_injective h)

/-- **Latyshev's spanning lemma**, permutation form: every ordered product `r (τ 0) ⋯ r (τ (m-1))`
is an integral combination of the ordered products along permutations `σ` whose word is
irreducible, with coefficients independent of `r`. -/
theorem span_perm (hc1 : c 1 = 1)
    (hc : ∀ V : Fin d → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0) {m : ℕ}
    (τ : Equiv.Perm (Fin m)) :
    ∃ a : Equiv.Perm (Fin m) → ℤ, (∀ σ, a σ ≠ 0 → ¬ Reducible d (List.ofFn σ)) ∧
      ∀ r : Fin m → R, (List.ofFn fun t => r (τ t)).prod
        = ∑ σ, a σ • (List.ofFn fun t => r (σ t)).prod := by
  classical
  obtain ⟨A, hA, hev⟩ := span_list c hc1 hc (List.ofFn τ)
  refine ⟨fun σ => A (List.ofFn σ), fun σ hσ => (hA _ (Finsupp.mem_support_iff.mpr hσ)).2, ?_⟩
  intro r
  let S : Finset (List (Fin m)) := (Finset.univ : Finset (Equiv.Perm (Fin m))).map
    ⟨fun σ : Equiv.Perm (Fin m) => List.ofFn σ, ofFn_perm_injective⟩
  have hS : A.support ⊆ S := by
    intro w hw
    obtain ⟨σ, hσ⟩ := exists_perm_ofFn_eq (hA w hw).1
    exact Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, hσ⟩
  have := hev r
  rw [ev, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset A hS (fun i a => a • (List.map r i).prod)
      (fun _ _ => zero_smul _ _), Finset.sum_map] at this
  have e : (List.ofFn fun t => r (τ t)) = List.map r (List.ofFn τ) := by
    rw [List.map_ofFn]; rfl
  rw [e, this]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Function.Embedding.coeFn_mk, List.map_ofFn]
  rfl

end Latyshev

end P51

end DartLean
