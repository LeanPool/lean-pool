/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113SpinSupport
public import LeanPool.FiniteStrictKMSLocality.C113OddExterior
public import Mathlib.Data.Fin.Tuple.Sort

/-! Increasing Majorana tuples for local and forbidden spin labels. -/

@[expose] public section

open Set Matrix

namespace C113

/-- The Majorana indices of a tuple, written as ordinary zero-based natural numbers. -/
def tupleSites {d n : ℕ} (f : Fin d → Fin n) : Finset ℕ :=
  Finset.univ.image (Fin.val ∘ f)

@[simp] theorem mem_tupleSites {d n r : ℕ} {f : Fin d → Fin n} :
    r ∈ tupleSites f ↔ ∃ i, (f i).val = r := by
  simp [tupleSites, Function.comp_def]

theorem tupleSites_card {d n : ℕ} (f : Fin d → Fin n) (hf : Function.Injective f) :
    (tupleSites f).card = d := by
  rw [tupleSites, Finset.card_image_of_injective _ (Fin.val_injective.comp hf),
    Finset.card_univ, Fintype.card_fin]

/-- The cardinality-indexed subset traversed by an injective tuple. -/
def subsetOfTuple {d : ℕ} {ι : Type*} (f : Fin d → ι) (hf : Function.Injective f) :
    powersetCard ι d := powersetCard.ofFinEmb d ι ⟨f, hf⟩

theorem subsetOrder_eq_sort {d : ℕ} {ι : Type*} [LinearOrder ι]
    (f : Fin d → ι) (hf : Function.Injective f) :
    ⇑(subsetOrder (subsetOfTuple f hf)) = f ∘ Tuple.sort f := by
  let e : Fin d ↪o ι := OrderEmbedding.ofStrictMono (f ∘ Tuple.sort f)
    ((Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective))
  have he : powersetCard.ofFinEmbEquiv e = subsetOfTuple f hf := by
    ext i
    change i ∈ powersetCard.ofFinEmbEquiv e ↔ i ∈ subsetOfTuple f hf
    rw [powersetCard.mem_ofFinEmbEquiv_iff_mem_range, subsetOfTuple,
      powersetCard.mem_ofFinEmb_iff_mem_range]
    change i ∈ Set.range (f ∘ Tuple.sort f) ↔ i ∈ Set.range f
    rw [(Tuple.sort f).surjective.range_comp]
  rw [← he]
  exact congrArg DFunLike.coe (powersetCard.ofFinEmbEquiv.symm_apply_apply e)

theorem subsetOfTuple_sites {d n : ℕ} (f : Fin d → Fin n) (hf : Function.Injective f) :
    ((subsetOfTuple f hf).val.image Fin.val) = tupleSites f := by
  ext r
  simp only [Finset.mem_image, mem_tupleSites]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := (powersetCard.mem_ofFinEmb_iff_mem_range d (Fin n) _ i).mp hi
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨f j, (powersetCard.mem_ofFinEmb_iff_mem_range d (Fin n) _ _).mpr ⟨j, rfl⟩, rfl⟩

theorem subsetOrder_eq_of_strictMono {d : ℕ} {ι : Type*} [LinearOrder ι]
    (f : Fin d → ι) (hf : StrictMono f) :
    ⇑(subsetOrder (subsetOfTuple f hf.injective)) = f := by
  exact congrArg DFunLike.coe (powersetCard.ofFinEmbEquiv.symm_apply_apply
    (OrderEmbedding.ofStrictMono f hf))

theorem tupleSites_comp_perm {d n : ℕ} (f : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    tupleSites (f ∘ σ) = tupleSites f := by
  ext r
  simp only [mem_tupleSites, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩

/-- A physical spin interval of length k contributes exactly 2k Majorana coordinates. -/
def intervalMajorana {n a k : ℕ} (h : a + k ≤ n) (i : Fin (2 * k)) : Fin (2 * n) :=
  ⟨2 * a + i.val, by have := i.isLt; omega⟩

theorem intervalMajorana_strictMono {n a k : ℕ} (h : a + k ≤ n) :
    StrictMono (intervalMajorana h) := by
  intro a b hab
  change 2 * _ + a.val < 2 * _ + b.val
  omega

/-- The right-hand tail rows for the left-boundary odd-sector argument. -/
def leftBoundaryTail {n k : ℕ} (h : 2 * k ≤ n) : Fin (2 * k) → Fin (2 * n) :=
  intervalMajorana (a := k) (by omega)

theorem odd_left_tail_tuple_forbidden {n k p : ℕ} (h : 2 * k ≤ n) (hk : 0 < k)
    (hp : Odd p) (u : Fin p ↪o Fin (2 * k)) :
    ¬ JWFitsWidth (tupleSites (leftBoundaryTail h ∘ u)) k := by
  have hinj : Function.Injective (leftBoundaryTail h) :=
    (intervalMajorana_strictMono (n := n) (a := k) (k := k) (by omega)).injective
  apply jw_odd_left_boundary_forbidden hk
  · rwa [tupleSites_card _ (hinj.comp u.injective)]
  · intro r hr
    obtain ⟨i, rfl⟩ := mem_tupleSites.mp hr
    exact Nat.le_add_right _ _

/-- All but the final prefix index are unchanged, while the final row moves to the
right neighbor. -/
def interiorPrefixRow {n a k : ℕ} (h : a + k < n) (i : Fin (2 * a)) : Fin (2 * n) :=
  ⟨if i.val + 1 < 2 * a then i.val else 2 * (a + k), by
    have := i.isLt
    split <;> omega⟩

theorem interiorPrefixRow_strictMono {n a k : ℕ} (h : a + k < n) :
    StrictMono (interiorPrefixRow h) := by
  intro u v huv
  change (if u.val + 1 < 2 * a then u.val else 2 * (a + k)) <
    (if v.val + 1 < 2 * a then v.val else 2 * (a + k))
  have := u.isLt
  have := v.isLt
  split <;> split <;> omega

/-- The prefix-first enumeration used by the Schur complement for an odd output. -/
def oddInteriorRows {n a k p : ℕ} (h : a + k < n) (u : Fin p → Fin (2 * k)) :
    Fin (2 * a) ⊕ Fin p → Fin (2 * n) :=
  Sum.elim (interiorPrefixRow h) (intervalMajorana h.le ∘ u)

theorem oddInteriorRows_injective {n a k p : ℕ} (h : a + k < n)
    {u : Fin p → Fin (2 * k)} (hu : Function.Injective u) :
    Function.Injective (oddInteriorRows h u) := by
  intro i j hij
  cases i with
  | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl ((interiorPrefixRow_strictMono h).injective hij)
      | inr j =>
          exfalso
          have hv : (if i.val + 1 < 2 * a then i.val else 2 * (a + k)) =
              2 * a + (u j).val := congrArg Fin.val hij
          have := i.isLt
          have := (u j).isLt
          split at hv <;> omega
  | inr i =>
      cases j with
      | inl j =>
          exfalso
          have hv : 2 * a + (u i).val =
              (if j.val + 1 < 2 * a then j.val else 2 * (a + k)) := congrArg Fin.val hij
          have := j.isLt
          have := (u i).isLt
          split at hv <;> omega
      | inr j =>
          exact congrArg Sum.inr (hu ((intervalMajorana_strictMono h.le).injective hij))

theorem oddInteriorRows_sites {n a k p : ℕ} (h : a + k < n) (ha : 0 < a)
    (u : Fin p → Fin (2 * k)) :
    tupleSites (oddInteriorRows h u ∘ finSumFinEquiv.symm) =
      jwPrefixSwap a k (tupleSites (intervalMajorana h.le ∘ u)) := by
  ext r
  simp only [mem_tupleSites, Function.comp_apply, jwPrefixSwap,
    Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi⟩
    generalize he : finSumFinEquiv.symm i = j at hi
    rcases j with j | j
    · change (if j.val + 1 < 2 * a then j.val else 2 * (a + k)) = r at hi
      have := j.isLt
      split at hi <;> omega
    · exact Or.inl (Or.inr ⟨j, hi⟩)
  · rintro ((hr | ⟨j, hj⟩) | hr)
    · let i : Fin (2 * a) := ⟨r, by omega⟩
      refine ⟨finSumFinEquiv (Sum.inl i), ?_⟩
      rw [Equiv.symm_apply_apply]
      change (if r + 1 < 2 * a then r else 2 * (a + k)) = r
      simp [show r + 1 < 2 * a by omega]
    · refine ⟨finSumFinEquiv (Sum.inr j), ?_⟩
      rw [Equiv.symm_apply_apply]
      exact hj
    · let i : Fin (2 * a) := ⟨2 * a - 1, by omega⟩
      refine ⟨finSumFinEquiv (Sum.inl i), ?_⟩
      rw [Equiv.symm_apply_apply]
      change (if 2 * a - 1 + 1 < 2 * a then 2 * a - 1 else 2 * (a + k)) = r
      simp [show ¬ 2 * a - 1 + 1 < 2 * a by omega, hr]

/-- The exact Schur row family selects forbidden physical spin words. -/
theorem odd_interior_tuple_forbidden {n a k p : ℕ} (h : a + k < n) (ha : 0 < a)
    (u : Fin p → Fin (2 * k)) :
    ¬ JWFitsWidth (tupleSites (oddInteriorRows h u ∘ finSumFinEquiv.symm)) k := by
  rw [oddInteriorRows_sites h ha]
  apply jw_prefixSwap_forbidden ha
  intro r hr
  obtain ⟨i, rfl⟩ := mem_tupleSites.mp hr
  change 2 * a ≤ 2 * a + (u i).val ∧ 2 * a + (u i).val < 2 * (a + k)
  have := (u i).isLt
  omega

/-- The actual left prefix of an input odd localized Majorana word. -/
def oddInputPrefix {n a : ℕ} (h : a ≤ n) (i : Fin (2 * a)) : Fin (2 * n) :=
  i.castLE (by omega)

/-- An odd local input contains the full prefix, followed by its occupied interval coordinates. -/
def oddInteriorCols {n a k p : ℕ} (h : a + k ≤ n) (u : Fin p → Fin (2 * k)) :
    Fin (2 * a) ⊕ Fin p → Fin (2 * n) :=
  Sum.elim (oddInputPrefix (show a ≤ n by omega)) (intervalMajorana h ∘ u)

theorem oddInteriorCols_strictMono {n a k p : ℕ} (h : a + k ≤ n)
    (u : Fin p → Fin (2 * k)) (hu : StrictMono u) :
    StrictMono (oddInteriorCols h u ∘ finSumFinEquiv.symm) := by
  intro i j hij
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · exact hij
  · change i.val < 2 * a + (u j).val
    have := i.isLt
    omega
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
      Fin.val_castAdd, Fin.val_natAdd] at hij
    have := j.isLt
    omega
  · apply intervalMajorana_strictMono h
    apply hu
    change 2 * a + i.val < 2 * a + j.val at hij
    change i.val < j.val
    omega

theorem oddInteriorCols_sites {n a k p : ℕ} (h : a + k ≤ n)
    (u : Fin p → Fin (2 * k)) :
    tupleSites (oddInteriorCols h u ∘ finSumFinEquiv.symm) =
      Finset.range (2 * a) ∪ tupleSites (intervalMajorana h ∘ u) := by
  ext r
  simp only [mem_tupleSites, Function.comp_apply, Finset.mem_union, Finset.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    generalize he : finSumFinEquiv.symm i = j at hi
    rcases j with j | j
    · change j.val = r at hi
      exact Or.inl (hi ▸ j.isLt)
    · exact Or.inr ⟨j, hi⟩
  · rintro (hr | ⟨j, hj⟩)
    · exact ⟨finSumFinEquiv (Sum.inl ⟨r, hr⟩), by rw [Equiv.symm_apply_apply]; rfl⟩
    · refine ⟨finSumFinEquiv (Sum.inr j), ?_⟩
      rw [Equiv.symm_apply_apply]
      exact hj

end C113
