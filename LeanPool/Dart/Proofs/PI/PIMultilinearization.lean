/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P51.Def
public import Mathlib.RingTheory.PowerSeries.Basic

/-! # Multilinearization of a monic polynomial identity

This file contains the classical *multilinearization* argument of PI theory
(McConnell–Robson, *Noncommutative Noetherian Rings*, 13.1.9–13.1.11): a ring satisfying a **monic**
identity — one whose coefficient-`1` word has maximal length, which is exactly the nondegeneracy
clause of `P51` — satisfies a **multilinear** identity, i.e. one all of whose words use each of
its variables exactly once.  Multilinear identities are the ones that transfer to central
extensions, which gives `MP12` (`R[X]`) and `MP14` (`R⟦X⟧`) for `P51`.

The route taken here is the "one-shot" version of the classical argument: rather than linearizing
one variable at a time and inducting on `(max word length) − (number of variables)`, we perform a
*single* substitution `xᵢ ↦ ∑ⱼ y_j` (one new variable per **occurrence** of `xᵢ` in the
distinguished word `w₀`) and then blend once.  Concretely, with `d = w₀.length` and
`ψ₀ : Fin d → Fin n` the function reading off the letters of `w₀`, the substitution
`xᵢ ↦ ∑_{ψ₀ k = i} y_k` has the exact coefficient formula

  `(evalPI (substOf ψ₀) P).coeff v = P.coeff (FreeMonoid.map ψ₀ v)`,

so the surviving words are exactly the `ψ₀`-liftings of words of `P`, with lengths unchanged.
Blending in all `d` new variables leaves only words containing every letter, which — together with
the length bound `≤ d` inherited from monicity of `P` — forces every word to be a permutation of
`y₁ ⋯ y_d`.  The word `y₁ ⋯ y_d` itself has coefficient `P.coeff w₀ = 1`.

Substitutions are handled uniformly by `substOf`, indexed by a *partial* relabeling
`ψ : Fin m → Option (Fin n)`; `none` means "this new variable is not used", which is what makes the
blending substitutions `xⱼ ↦ 0` a special case of the same machinery.
-/

@[expose] public section

universe u

namespace DartLean

namespace P51

open MonoidAlgebra

variable {m n d : ℕ}



/-! ### Coefficients as an additive homomorphism -/

/-- Coefficient extraction at a fixed word, packaged as an additive homomorphism so that
`map_sum` / `map_finsuppSum` / `map_zsmul` apply. -/
noncomputable def coeffHom (u : FreeMonoid (Fin m)) : FreeIntAlgebra m →+ ℤ :=
  (FunLike.evalAddMonoidHom (FreeMonoid (Fin m) →₀ ℤ) u).comp (MonoidAlgebra.coeffAddEquiv (R := ℤ)
    (M := FreeMonoid (Fin m))).toAddMonoidHom

@[simp] theorem coeffHom_apply (u : FreeMonoid (Fin m)) (P : FreeIntAlgebra m) :
    coeffHom u P = P.coeff u := by simp [coeffHom]

theorem coeff_finsetSum {ι : Type*} (s : Finset ι) (F : ι → FreeIntAlgebra m)
    (u : FreeMonoid (Fin m)) : (∑ i ∈ s, F i).coeff u = ∑ i ∈ s, (F i).coeff u :=
  by simpa only [coeffHom_apply] using map_sum (coeffHom u) F s

/-! ### Composing substitutions -/

/-- Substituting polynomials for the variables of an identity again gives an identity: evaluation
of a substituted polynomial is evaluation at the substituted tuple. -/
theorem evalPI_evalPI {R : Type*} [Ring R] (r : Fin m → R) (t : Fin n → FreeIntAlgebra m)
    (P : FreeIntAlgebra n) :
    evalPI r (evalPI t P) = evalPI (fun i => evalPI r (t i)) P :=
  evalPI_map (evalPI r) t P

/-! ### The substitutions `xᵢ ↦ ∑_{ψ k = i} y_k` -/

/-- The substitution attached to a partial relabeling `ψ : Fin m → Option (Fin n)` of the *new*
variables: the old variable `xᵢ` is replaced by the sum of all new variables `y_k` with
`ψ k = some i`.  Variables `k` with `ψ k = none` do not occur in the image, and old variables `i`
outside the range of `ψ` are sent to `0`. -/
noncomputable def substOf (ψ : Fin m → Option (Fin n)) (i : Fin n) : FreeIntAlgebra m :=
  ∑ k ∈ Finset.univ.filter (fun k => ψ k = some i), MonoidAlgebra.single (FreeMonoid.of k) (1 : ℤ)

/-- **The coefficient formula for a `substOf` substitution, one word at a time.**  The word `u`
occurs in the expansion of `w` under the substitution exactly when `u` is a `ψ`-lifting of `w`,
and then with coefficient `1`. -/
theorem coeff_lift_substOf (ψ : Fin m → Option (Fin n)) :
    ∀ (w : FreeMonoid (Fin n)) (u : FreeMonoid (Fin m)),
      (FreeMonoid.lift (substOf ψ) w).coeff u =
        if (FreeMonoid.toList u).map ψ = (FreeMonoid.toList w).map some then 1 else 0 := by
  classical
  intro w
  induction w using FreeMonoid.mulRecOn with
  | one =>
    intro u
    rw [map_one]
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [FreeMonoid.toList_one, List.map_nil]
    by_cases h : (FreeMonoid.toList u).map ψ = []
    · have hu : u = 1 := by
        have : FreeMonoid.toList u = [] := by
          simpa using congrArg List.length h
        exact FreeMonoid.ext this
      simp [hu]
    · have hu : u ≠ 1 := by
        rintro rfl
        exact h (by simp [FreeMonoid.toList_one])
      simp [h, hu]
  | of_mul a w ih =>
    intro u
    rw [map_mul, FreeMonoid.lift_eval_of]
    rw [substOf, Finset.sum_mul, coeff_finsetSum]
    induction u using FreeMonoid.mulRecOn with
    | one =>
      have hz : ∀ k : Fin m, (MonoidAlgebra.single (FreeMonoid.of k) (1 : ℤ) *
          FreeMonoid.lift (substOf ψ) w).coeff 1 = 0 := by
        intro k
        refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne _ _ ?_
        intro dd hd
        have := congrArg (fun w => (FreeMonoid.toList w).length) hd
        simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at this
      simp only [hz, Finset.sum_const_zero]
      simp
    | of_mul b u =>
      have key : ∀ k : Fin m, (MonoidAlgebra.single (FreeMonoid.of k) (1 : ℤ) *
          FreeMonoid.lift (substOf ψ) w).coeff (FreeMonoid.of b * u) =
          if k = b then (FreeMonoid.lift (substOf ψ) w).coeff u else 0 := by
        intro k
        by_cases hk : k = b
        · subst hk
          simp
        · rw [ite_eq_right hk]
          refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne _ _ ?_
          intro dd hd
          have := congrArg FreeMonoid.toList hd
          rw [FreeMonoid.toList_of_mul, FreeMonoid.toList_of_mul] at this
          exact hk (List.cons.inj this).1
      rw [Finset.sum_congr rfl (fun k _ => key k), Finset.sum_ite_eq', ih u]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [FreeMonoid.toList_of_mul, FreeMonoid.toList_of_mul, List.map_cons, List.map_cons]
      by_cases hb : ψ b = some a
      · rw [ite_eq_left hb]
        by_cases hu : (FreeMonoid.toList u).map ψ = (FreeMonoid.toList w).map some
        · simp [hb, hu]
        · simp [hb, hu]
      · rw [ite_eq_right hb]
        have : ψ b :: (FreeMonoid.toList u).map ψ ≠
            some a :: (FreeMonoid.toList w).map some := fun h => hb (List.cons.inj h).1
        simp [this]

/-- **The coefficient formula for a `substOf` substitution**, in the case where the word `u` has a
*unique* `ψ`-source `w₀`. -/
theorem coeff_evalPI_substOf (ψ : Fin m → Option (Fin n)) (P : FreeIntAlgebra n)
    (u : FreeMonoid (Fin m)) (w₀ : FreeMonoid (Fin n))
    (h : ∀ w : FreeMonoid (Fin n),
      (FreeMonoid.toList u).map ψ = (FreeMonoid.toList w).map some ↔ w = w₀) :
    (evalPI (substOf ψ) P).coeff u = P.coeff w₀ := by
  classical
  rw [evalPI_apply, ← coeffHom_apply, map_finsuppSum]
  simp only [map_zsmul, coeffHom_apply, coeff_lift_substOf, h, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finsupp.sum_ite_eq' P.coeff w₀ (fun w c => c)]
  by_cases hw : w₀ ∈ P.coeff.support
  · rw [ite_eq_left hw]
  · rw [ite_eq_right hw]
    exact (Finsupp.notMem_support_iff.mp hw).symm

/-- **The coefficient formula for a `substOf` substitution**, in the case where the word `u` has no
`ψ`-source at all. -/
theorem coeff_evalPI_substOf_eq_zero (ψ : Fin m → Option (Fin n)) (P : FreeIntAlgebra n)
    (u : FreeMonoid (Fin m))
    (h : ∀ w : FreeMonoid (Fin n),
      (FreeMonoid.toList u).map ψ ≠ (FreeMonoid.toList w).map some) :
    (evalPI (substOf ψ) P).coeff u = 0 := by
  classical
  rw [evalPI_apply, ← coeffHom_apply, map_finsuppSum]
  simp only [map_zsmul, coeffHom_apply, coeff_lift_substOf, h, ite_false, smul_zero]
  simp

/-! ### Relabeling: the total case -/

theorem coeff_evalPI_map (ψ₀ : Fin m → Fin n) (P : FreeIntAlgebra n) (u : FreeMonoid (Fin m)) :
    (evalPI (substOf (fun k => some (ψ₀ k))) P).coeff u = P.coeff (FreeMonoid.map ψ₀ u) := by
  refine coeff_evalPI_substOf _ _ _ _ fun w => ?_
  constructor
  · intro hw
    refine (FreeMonoid.ext ?_).symm
    refine List.map_injective_iff.mpr (Option.some_injective _) ?_
    rw [← hw, FreeMonoid.toList_map, List.map_map]
    rfl
  · rintro rfl
    rw [FreeMonoid.toList_map, List.map_map]
    rfl

/-! ### Blending: killing the words that miss a variable -/

/-- The partial relabeling implementing `xⱼ ↦ 0`, all other variables fixed. -/
def dropAt (j : Fin m) : Fin m → Option (Fin m) := fun k => if k = j then none else some k

theorem coeff_evalPI_dropAt_of_mem (j : Fin m) (P : FreeIntAlgebra m) (u : FreeMonoid (Fin m))
    (hj : j ∈ FreeMonoid.toList u) : (evalPI (substOf (dropAt j)) P).coeff u = 0 := by
  refine coeff_evalPI_substOf_eq_zero _ _ _ fun w hw => ?_
  have : (none : Option (Fin m)) ∈ (FreeMonoid.toList u).map (dropAt j) :=
    List.mem_map.mpr ⟨j, hj, by simp [dropAt]⟩
  rw [hw] at this
  obtain ⟨x, -, hx⟩ := List.mem_map.mp this
  simp at hx

theorem coeff_evalPI_dropAt_of_notMem (j : Fin m) (P : FreeIntAlgebra m) (u : FreeMonoid (Fin m))
    (hj : j ∉ FreeMonoid.toList u) : (evalPI (substOf (dropAt j)) P).coeff u = P.coeff u := by
  refine coeff_evalPI_substOf _ _ _ _ fun w => ?_
  have hu : (FreeMonoid.toList u).map (dropAt j) = (FreeMonoid.toList u).map some := by
    refine List.map_congr_left fun x hx => ?_
    have : x ≠ j := fun h => hj (h ▸ hx)
    simp [dropAt, this]
  rw [hu]
  constructor
  · intro hw
    exact (FreeMonoid.ext
      (List.map_injective_iff.mpr (Option.some_injective _) hw)).symm
  · rintro rfl; rfl

/-- Blend out the words that do not contain the variable `xⱼ`. -/
noncomputable def blendOne (j : Fin m) (P : FreeIntAlgebra m) : FreeIntAlgebra m :=
  P - evalPI (substOf (dropAt j)) P

theorem coeff_blendOne (j : Fin m) (P : FreeIntAlgebra m) (u : FreeMonoid (Fin m)) :
    (blendOne j P).coeff u = if j ∈ FreeMonoid.toList u then P.coeff u else 0 := by
  classical
  have : (blendOne j P).coeff u = P.coeff u - (evalPI (substOf (dropAt j)) P).coeff u := by
    rw [blendOne, ← coeffHom_apply, map_sub]
    simp only [coeffHom_apply]
  rw [this]
  by_cases hj : j ∈ FreeMonoid.toList u
  · rw [coeff_evalPI_dropAt_of_mem j P u hj, ite_eq_left hj, sub_zero]
  · rw [coeff_evalPI_dropAt_of_notMem j P u hj, ite_eq_right hj, sub_self]

theorem evalPI_blendOne {R : Type*} [Ring R] (j : Fin m) (P : FreeIntAlgebra m)
    (hid : ∀ r : Fin m → R, evalPI r P = 0) (r : Fin m → R) : evalPI r (blendOne j P) = 0 := by
  rw [blendOne, map_sub, hid, evalPI_evalPI, hid, sub_zero]

/-- Blend out the words missing any of the variables in the list `l`. -/
noncomputable def blendList : List (Fin m) → FreeIntAlgebra m → FreeIntAlgebra m
  | [], P => P
  | j :: l, P => blendOne j (blendList l P)

theorem coeff_blendList (l : List (Fin m)) (P : FreeIntAlgebra m) (u : FreeMonoid (Fin m)) :
    (blendList l P).coeff u =
      if ∀ j ∈ l, j ∈ FreeMonoid.toList u then P.coeff u else 0 := by
  classical
  induction l with
  | nil => simp [blendList]
  | cons j l ih =>
    rw [blendList, coeff_blendOne, ih]
    by_cases hj : j ∈ FreeMonoid.toList u
    · rw [ite_eq_left hj]
      by_cases hl : ∀ i ∈ l, i ∈ FreeMonoid.toList u
      · have h' : ∀ i ∈ j :: l, i ∈ FreeMonoid.toList u := by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          exacts [hj, hl i hi]
        rw [ite_eq_left hl, ite_eq_left h']
      · have h' : ¬ ∀ i ∈ j :: l, i ∈ FreeMonoid.toList u :=
          fun h => hl fun i hi => h i (List.mem_cons_of_mem _ hi)
        rw [ite_eq_right hl, ite_eq_right h']
    · have h' : ¬ ∀ i ∈ j :: l, i ∈ FreeMonoid.toList u :=
        fun h => hj (h j List.mem_cons_self)
      rw [ite_eq_right hj, ite_eq_right h']

theorem evalPI_blendList {R : Type*} [Ring R] (l : List (Fin m)) (P : FreeIntAlgebra m)
    (hid : ∀ r : Fin m → R, evalPI r P = 0) : ∀ r : Fin m → R, evalPI r (blendList l P) = 0 := by
  induction l with
  | nil => exact hid
  | cons j l ih => exact fun r => evalPI_blendOne j _ ih r

/-! ### Multilinear polynomials -/

/-- `f : ℤ⟨x₁,…,x_d⟩` is **multilinear**: every word in its support uses each of the `d` variables
exactly once.  (Equivalently: `f` is a `ℤ`-combination of the `d!` permutation words.) -/
def IsMultilinear {d : ℕ} (f : FreeIntAlgebra d) : Prop :=
  ∀ w ∈ f.coeff.support, (FreeMonoid.toList w).Nodup ∧ ∀ i : Fin d, i ∈ FreeMonoid.toList w

theorem IsMultilinear.length_eq {d : ℕ} {f : FreeIntAlgebra d} (hf : IsMultilinear f)
    {w : FreeMonoid (Fin d)} (hw : w ∈ f.coeff.support) : w.toList.length = d := by
  classical
  obtain ⟨hnd, hall⟩ := hf w hw
  have h1 : (FreeMonoid.toList w).toFinset = (Finset.univ : Finset (Fin d)) :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (hall i)
  have h2 : (FreeMonoid.toList w).toFinset.card = (FreeMonoid.toList w).length :=
    List.toFinset_card_of_nodup hnd
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  exact h2.symm

/-- The word `x₁x₂⋯x_d`, the canonical multilinear word on `Fin d`. -/
def stdWord (d : ℕ) : FreeMonoid (Fin d) := FreeMonoid.ofList (List.finRange d)

@[simp] theorem toList_stdWord (d : ℕ) :
    FreeMonoid.toList (stdWord d) = List.finRange d := rfl

theorem length_stdWord (d : ℕ) : (stdWord d).toList.length = d := List.length_finRange

/-- **Multilinearization** (McConnell–Robson 13.1.9): a ring satisfying a *monic* identity
satisfies a *multilinear* identity.

Given a monic identity `P` with distinguished word `w₀` of maximal length `d`, substitute for each
old variable `xᵢ` the sum of the new variables `y_k` indexed by the *positions* `k` of `w₀` carrying
the letter `i`.  By `coeff_evalPI_map`, the resulting polynomial's coefficient at a word `v` over
the new alphabet is `P.coeff (ψ₀ ∘ v)`, so lengths are unchanged and every surviving word has
length `≤ d`.  Blending in all `d` new variables then discards every word missing a variable, so
what survives has length `≤ d` while containing all `d` letters: a permutation of `y₁⋯y_d`.
The word `y₁⋯y_d` itself maps back to `w₀`, so it keeps coefficient `1`. -/
theorem exists_multilinear {R : Type*} [Ring R] (h : P51 R) :
    ∃ (d : ℕ) (f : FreeIntAlgebra d), IsMultilinear f ∧ f.coeff (stdWord d) = 1 ∧
      ∀ r : Fin d → R, evalPI r f = 0 := by
  classical
  obtain ⟨n, P, ⟨w₀, hw₀, hmax⟩, hid⟩ := h
  set l₀ : List (Fin n) := FreeMonoid.toList w₀ with hl₀
  set ψ₀ : Fin l₀.length → Fin n := l₀.get with hψ₀
  set A : FreeIntAlgebra l₀.length := evalPI (substOf fun k => some (ψ₀ k)) P with hA
  set f : FreeIntAlgebra l₀.length := blendList (List.finRange l₀.length) A with hf
  have hcoeff : ∀ v : FreeMonoid (Fin l₀.length), f.coeff v =
      if ∀ j ∈ List.finRange l₀.length, j ∈ FreeMonoid.toList v
        then P.coeff (FreeMonoid.map ψ₀ v) else 0 := by
    intro v
    rw [hf, coeff_blendList, hA, coeff_evalPI_map]
  have hstd : FreeMonoid.map ψ₀ (stdWord l₀.length) = w₀ := by
    apply FreeMonoid.ext
    rw [FreeMonoid.toList_map, toList_stdWord, hψ₀]
    exact List.map_get_finRange l₀
  refine ⟨l₀.length, f, ?_, ?_, ?_⟩
  · intro v hv
    rw [Finsupp.mem_support_iff, hcoeff] at hv
    have hall : ∀ j ∈ List.finRange l₀.length, j ∈ FreeMonoid.toList v := by
      by_contra hc
      rw [ite_eq_right hc] at hv
      exact hv rfl
    rw [ite_eq_left hall] at hv
    have hall' : ∀ j : Fin l₀.length, j ∈ FreeMonoid.toList v :=
      fun j => hall j (List.mem_finRange j)
    -- length bound inherited from monicity of `P`
    have hmem : FreeMonoid.map ψ₀ v ∈ P.coeff.support := Finsupp.mem_support_iff.mpr hv
    have hlen : (FreeMonoid.toList v).length ≤ l₀.length := by
      have := hmax _ hmem
      rwa [P51.length_map] at this
    -- all `d` letters occur, so the support finset is everything
    have h1 : (FreeMonoid.toList v).toFinset = (Finset.univ : Finset (Fin l₀.length)) :=
      Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (hall' i)
    have h2 : l₀.length ≤ (FreeMonoid.toList v).length := by
      have := List.toFinset_card_le (FreeMonoid.toList v)
      rwa [h1, Finset.card_univ, Fintype.card_fin] at this
    have hcard : (FreeMonoid.toList v).toFinset.card = (FreeMonoid.toList v).length := by
      rw [h1, Finset.card_univ, Fintype.card_fin]
      omega
    exact ⟨(Multiset.toFinset_card_eq_card_iff_nodup
      (m := (FreeMonoid.toList v : Multiset (Fin l₀.length)))).mp hcard, hall'⟩
  · have hall : ∀ j ∈ List.finRange l₀.length,
        j ∈ FreeMonoid.toList (stdWord l₀.length) := fun j _ => List.mem_finRange j
    rw [hcoeff, ite_eq_left hall, hstd, hw₀]
  · intro r
    refine evalPI_blendList _ _ (fun r => ?_) r
    rw [hA, evalPI_evalPI, hid]

/-! ### Transfer of a multilinear identity to `R⟦X⟧` (and hence `R[X]`)

The classical statement (McConnell–Robson 13.1.10/13.1.11) is that a multilinear identity passes to
any *central* extension.  The computation below is the coefficient form of that: writing
`pᵢ = ∑ₖ r_{i,k} Xᵏ`, the `X`-degree-`N` coefficient of `f (p₁,…,p_d)` is `∑_κ f (r_{1,κ 1}, …)`
over all `κ` with `∑ κ = N`, because in a multilinear word each variable — hence each of its
`X`-exponents — occurs exactly once, so the exponents can be reindexed from *positions in the word*
to *variables*, uniformly across all words of `f`. -/

/-- The `N`-th coefficient of an ordered product of power series indexed by a **repetition-free**
list of variables, reindexed by variables rather than by positions. -/
theorem coeff_listProd_powerSeries {R : Type*} [Ring R] (p : Fin d → PowerSeries R) :
    ∀ (l : List (Fin d)), l.Nodup → ∀ N : ℕ,
      PowerSeries.coeff N ((l.map p).prod) =
        ∑ κ ∈ Finset.piAntidiag l.toFinset N,
          (l.map fun i => PowerSeries.coeff (κ i) (p i)).prod := by
  classical
  intro l
  induction l with
  | nil =>
    intro _ N
    simp only [List.map_nil, List.prod_nil, List.toFinset_nil]
    rw [PowerSeries.coeff_one]
    by_cases hN : N = 0
    · subst hN; simp
    · rw [ite_eq_right hN, Finset.piAntidiag_empty_of_ne_zero hN, Finset.sum_empty]
  | cons a l ih =>
    intro hnd N
    have ha : a ∉ l := (List.nodup_cons.mp hnd).1
    have hl : l.Nodup := (List.nodup_cons.mp hnd).2
    have ha' : a ∉ l.toFinset := by simpa using ha
    have hcons : (a :: l).toFinset = Finset.cons a l.toFinset ha' := by
      rw [List.toFinset_cons, Finset.cons_eq_insert]
    rw [List.map_cons, List.prod_cons, PowerSeries.coeff_mul, hcons,
      Finset.piAntidiag_cons, Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hterm : ∀ κ ∈ Finset.piAntidiag l.toFinset q.2,
        ((a :: l).map fun i => PowerSeries.coeff
            ((κ + fun t => if t = a then q.1 else 0) i) (p i)).prod =
          PowerSeries.coeff q.1 (p a) *
            (l.map fun i => PowerSeries.coeff (κ i) (p i)).prod := by
      intro κ hκ
      rw [Finset.mem_piAntidiag] at hκ
      have hκa : κ a = 0 := by
        by_contra hc
        exact ha' (hκ.2 a hc)
      rw [List.map_cons, List.prod_cons]
      congr 1
      · simp [hκa]
      · refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
        have : i ≠ a := fun h => ha (h ▸ hi)
        simp [this]
    rw [Finset.sum_map]
    simp only [addRightEmbedding_apply]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih hl q.2]

/-- **A multilinear identity of `R` is an identity of `R⟦X⟧`.** -/
theorem evalPI_powerSeries_eq_zero {R : Type*} [Ring R] {d : ℕ} (f : FreeIntAlgebra d)
    (hf : IsMultilinear f) (hid : ∀ r : Fin d → R, evalPI r f = 0) (p : Fin d → PowerSeries R) :
    evalPI p f = 0 := by
  classical
  ext N
  rw [map_zero, evalPI_apply, Finsupp.sum, map_sum]
  have hw : ∀ w ∈ f.coeff.support,
      (PowerSeries.coeff N) (f.coeff w • FreeMonoid.lift p w) =
        ∑ κ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) N,
          f.coeff w • FreeMonoid.lift (fun i => PowerSeries.coeff (κ i) (p i)) w := by
    intro w hwm
    obtain ⟨hnd, hall⟩ := hf w hwm
    have huniv : (FreeMonoid.toList w).toFinset = (Finset.univ : Finset (Fin d)) :=
      Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (hall i)
    rw [map_zsmul, FreeMonoid.lift_apply, coeff_listProd_powerSeries p _ hnd N, huniv,
      Finset.smul_sum]
    simp only [FreeMonoid.lift_apply]
  rw [Finset.sum_congr rfl hw, Finset.sum_comm]
  refine Finset.sum_eq_zero fun κ _ => ?_
  have := hid fun i => PowerSeries.coeff (κ i) (p i)
  rwa [evalPI_apply, Finsupp.sum] at this

/-- **`P51` passes to formal power series.**  Multilinearize (`exists_multilinear`), then transfer
(`evalPI_powerSeries_eq_zero`); a multilinear polynomial is automatically monic, since all of its
words have the same length. -/
theorem P51_powerSeries {R : Type u} [Ring R] (h : P51 R) :
    P51 (PowerSeries R) := by
  obtain ⟨d, f, hml, hu, hid⟩ := exists_multilinear h
  refine ⟨d, f, ⟨stdWord d, hu, fun v hv => ?_⟩,
    fun p => evalPI_powerSeries_eq_zero f hml hid p⟩
  rw [hml.length_eq hv, length_stdWord]

/-- **`P51` passes to polynomials.**  `R[X]` is a subring of `R⟦X⟧`, and a subring of a ring
satisfying an identity satisfies the same identity. -/
theorem P51_polynomial {R : Type u} [Ring R] (h : P51 R) :
    P51 (Polynomial R) := by
  obtain ⟨d, f, hc, hid⟩ := P51_powerSeries h
  refine ⟨d, f, hc, fun r => ?_⟩
  apply Polynomial.coe_injective (R := R)
  have key : (Polynomial.coeToPowerSeries.ringHom (R := R)) (evalPI r f)
      = evalPI (fun i => (Polynomial.coeToPowerSeries.ringHom (R := R)) (r i)) f :=
    evalPI_map _ r f
  rw [hid] at key
  simpa using key

end P51

end DartLean
