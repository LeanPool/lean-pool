/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113EvenForbiddenMinors

/-! The even-grade coefficients of thermal conjugation. -/

@[expose] public section

open Matrix Set
open scoped BigOperators Matrix

namespace C113

/-- Every k-site input interval extends to a 2k-site window when the chain is long enough. -/
theorem exists_even_window {n a k : ℕ} (hX : a + k ≤ n) (hn : 2 * k ≤ n) :
    ∃ b, b ≤ a ∧ a + k ≤ b + 2 * k ∧ b + 2 * k ≤ n := by
  refine ⟨min a (n - 2 * k), Nat.min_le_left _ _, ?_, ?_⟩
  · have ha : a + k ≤ a + 2 * k := by omega
    rw [Nat.min_def]
    split <;> omega
  · have hb := Nat.min_le_right a (n - 2 * k)
    omega

/-- The integer labels of an increasing tuple agree with the integer labels of its finite set. -/
theorem majoranaTupleSet_minorColumns {N d : ℕ} (H : powersetCard (Fin N) d) :
    majoranaTupleSet (minorColumns H) = H.val.image Fin.val := by
  ext x
  rw [mem_majoranaTupleSet, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨minorColumns H i, powersetCard.mem_coe_iff.mpr
      ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem H _).mp ⟨i, rfl⟩), hi⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hi⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem H j).mpr
      (powersetCard.mem_coe_iff.mp hj)
    exact ⟨i, congrArg Fin.val hi⟩

private noncomputable def intervalSubsets {N a k d : ℕ} (hX : 2 * a + 2 * k ≤ N) :
    powersetCard (Fin (2 * k)) d ↪ powersetCard (Fin N) d where
  toFun L := powersetCard.ofFinEmbEquiv ((minorColumns L).trans (majoranaBlock a (2 * k) hX))
  inj' := by
    intro L H h
    apply powersetCard.ofFinEmbEquiv.symm.injective
    have hc := powersetCard.ofFinEmbEquiv.injective h
    apply RelEmbedding.ext
    intro i
    exact (majoranaBlock a (2 * k) hX).injective
      (congrArg (fun f : Fin d ↪o Fin N => f i) hc)

private theorem intervalSubsets_columns {N a k d : ℕ} (hX : 2 * a + 2 * k ≤ N)
    (L : powersetCard (Fin (2 * k)) d) :
    (minorColumns (intervalSubsets hX L) : Fin d → Fin N) =
      majoranaBlock a (2 * k) hX ∘ minorColumns L := by
  have hc := powersetCard.ofFinEmbEquiv.symm_apply_apply
    ((minorColumns L).trans (majoranaBlock a (2 * k) hX))
  exact congrArg (fun f : Fin d ↪o Fin N => (f : Fin d → Fin N)) hc

private theorem even_local_tuple_in_range {N a k d : ℕ} (hX : 2 * a + 2 * k ≤ N)
    (he : Even d) (H : powersetCard (Fin N) d)
    (hloc : JWSupportedOn (majoranaTupleSet (minorColumns H)) a (a + k)) :
    H ∈ Set.range (intervalSubsets hX) := by
  let T : Fin d ↪o Fin N := minorColumns H
  let Q := majoranaTupleSet T
  have hcard : Q.card = d :=
    (Finset.card_image_of_injective _ (Fin.val_injective.comp T.injective)).trans (by simp)
  have hnotOdd : ¬ Odd Q.card := Nat.not_odd_iff_even.mpr (hcard ▸ he)
  obtain ⟨hhi, hlo⟩ := (jw_supportedOn_iff Q).mp hloc
  have hbounds (i : Fin d) : 2 * a ≤ (T i).val ∧ (T i).val < 2 * (a + k) := by
    have hi : (T i).val ∈ Q := (mem_majoranaTupleSet T _).mpr ⟨i, rfl⟩
    refine ⟨?_, hhi _ hi⟩
    by_contra! hbad
    exact hnotOdd ((hlo _ hbad).mp hi)
  let U : Fin d ↪o Fin (2 * k) := .ofStrictMono
    (fun i => ⟨(T i).val - 2 * a, by have hi := hbounds i; omega⟩) (by
      intro i j hij
      have ht : (T i).val < (T j).val := T.strictMono hij
      have hi := (hbounds i).1
      change (T i).val - 2 * a < (T j).val - 2 * a
      omega)
  let L := powersetCard.ofFinEmbEquiv U
  refine ⟨L, ?_⟩
  apply powersetCard.ofFinEmbEquiv.symm.injective
  apply RelEmbedding.ext
  intro i
  have hL : minorColumns L = U := powersetCard.ofFinEmbEquiv.symm_apply_apply U
  have hfun := congrFun (intervalSubsets_columns hX L) i
  change minorColumns (intervalSubsets hX L) i = T i
  rw [hfun, Function.comp_apply, hL]
  apply Fin.ext
  rw [majoranaBlock_val]
  change 2 * a + ((T i).val - 2 * a) = (T i).val
  have := (hbounds i).1
  omega

/-- In every positive even degree, a global coefficient vector supported on the input spin
interval is detected by the global forbidden output coefficients of the minor transform. -/
theorem even_global_coefficients_detect {F : Type*} [Field F] {n a k p : ℕ}
    (hX : a + k ≤ n) (hn : 2 * k ≤ n) (he : Even (p + 1))
    (E : Matrix (Fin (2 * n)) (Fin (2 * n)) F)
    (hrows : ∀ {I J : Fin (2 * k) → Fin (2 * n)},
      StrictMono I → StrictMono J → (E.submatrix I J).det ≠ 0)
    (x : powersetCard (Fin (2 * n)) (p + 1) → F)
    (hinput : ∀ H, ¬ JWSupportedOn (majoranaTupleSet (minorColumns H)) a (a + k) → x H = 0)
    (houtput : ∀ Q : powersetCard (Fin (2 * n)) (p + 1),
      ¬ JWFitsWidth (majoranaTupleSet (minorColumns Q)) k →
      ∑ H, x H * (E.submatrix (minorColumns Q) (minorColumns H)).det = 0) :
    x = 0 := by
  obtain ⟨b, _hb₁, _hb₂, hb₃⟩ := exists_even_window hX hn
  have hc : 2 * a + 2 * k ≤ 2 * n := by omega
  have hw : 2 * b + 4 * k ≤ 2 * n := by omega
  let f : powersetCard (Fin (2 * k)) (p + 1) ↪ powersetCard (Fin (2 * n)) (p + 1) :=
    intervalSubsets hc
  let xLoc : powersetCard (Fin (2 * k)) (p + 1) → F := x ∘ f
  have hmiss (H : powersetCard (Fin (2 * n)) (p + 1)) (h : H ∉ Set.range f) : x H = 0 :=
    hinput H (fun hloc => h (even_local_tuple_in_range hc he H hloc))
  have hxLoc : xLoc = 0 := by
    apply even_forbidden_minors_detect hc hw he E hrows xLoc
    intro R hR hforbid
    let R' := OrderEmbedding.ofStrictMono R hR
    let Q := powersetCard.ofFinEmbEquiv R'
    have hQ : (minorColumns Q : Fin (p + 1) → Fin (2 * n)) = R := congrArg
      (fun u : Fin (p + 1) ↪o Fin (2 * n) => (u : Fin (p + 1) → Fin (2 * n)))
      (powersetCard.ofFinEmbEquiv.symm_apply_apply R')
    have hout := houtput Q (by rw [hQ]; exact hforbid)
    rw [hQ] at hout
    let term (H : powersetCard (Fin (2 * n)) (p + 1)) := x H * (E.submatrix R (minorColumns H)).det
    have hcompress : (∑ H ∈ Finset.univ.map f, term H) = ∑ H, term H := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro H _ hH
      have h := hmiss H (fun ⟨L, hL⟩ => hH (Finset.mem_map.mpr ⟨L, Finset.mem_univ _, hL⟩))
      simp [term, h]
    calc
      _ = ∑ L, term (f L) := by
        apply Finset.sum_congr rfl
        intro L _
        simp only [xLoc, Function.comp_apply, term]
        rw [intervalSubsets_columns hc L]
      _ = _ := by rw [← Finset.sum_map, hcompress]; exact hout
  funext H
  by_cases hH : H ∈ Set.range f
  · obtain ⟨L, rfl⟩ := hH
    exact congrFun hxLoc L
  · exact hmiss H hH

end C113
