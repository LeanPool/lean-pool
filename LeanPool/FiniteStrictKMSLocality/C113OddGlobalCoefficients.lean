/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113OddForbiddenMinors

/-! The odd-grade coefficients of thermal conjugation. -/

@[expose] public section

open Matrix Set
open scoped BigOperators Matrix

namespace C113

private theorem subsetOrder_sites {d n : ℕ} (S : powersetCard (Fin n) d) :
    tupleSites (subsetOrder S) = S.val.image Fin.val := by
  have h : subsetOfTuple (subsetOrder S) (subsetOrder S).injective = S := by
    change powersetCard.ofFinEmbEquiv (subsetOrder S) = S
    exact powersetCard.ofFinEmbEquiv.apply_symm_apply S
  rw [← subsetOfTuple_sites (subsetOrder S) (subsetOrder S).injective, h]

private theorem tupleSites_interval_order {n a k d : ℕ}
    (hX : a + k ≤ n) (L : powersetCard (Fin (2 * k)) d) :
    tupleSites (intervalMajorana hX ∘ subsetOrder L) =
      L.val.image (fun i => 2 * a + i.val) := by
  ext r
  rw [mem_tupleSites, Finset.mem_image]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨subsetOrder L j, powersetCard.mem_coe_iff.mpr
      ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem L _).mp ⟨j, rfl⟩), hj⟩
  · rintro ⟨i, hi, h⟩
    obtain ⟨j, rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem L i).mpr
      (powersetCard.mem_coe_iff.mp hi)
    exact ⟨j, h⟩

private theorem local_odd_part {n a k d : ℕ} (hX : a + k ≤ n) (hd : Odd d)
    (S : powersetCard (Fin (2 * n)) d)
    (hs : JWSupportedOn (tupleSites (subsetOrder S)) a (a + k)) :
    2 * a ≤ d ∧ ∃ L : powersetCard (Fin (2 * k)) (d - 2 * a),
      tupleSites (subsetOrder S) = Finset.range (2 * a) ∪
        tupleSites (intervalMajorana hX ∘ subsetOrder L) := by
  classical
  let Q := tupleSites (subsetOrder S)
  have hd' : Q.card = d := tupleSites_card _ (subsetOrder S).injective
  have hodd : Odd Q.card := hd' ▸ hd
  obtain ⟨hupper, hprefix⟩ := (jw_supportedOn_iff Q).mp hs
  let shift : Fin (2 * k) ↪ ℕ :=
    ⟨fun i => 2 * a + i.val, fun i j h => Fin.ext (Nat.add_left_cancel h)⟩
  let T := Finset.univ.filter fun i : Fin (2 * k) => shift i ∈ Q
  have hQ : Q = Finset.range (2 * a) ∪ T.map shift := by
    ext r
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_map]
    constructor
    · intro hr
      by_cases hlow : r < 2 * a
      · exact Or.inl hlow
      · have hhi := hupper r hr
        let i : Fin (2 * k) := ⟨r - 2 * a, by omega⟩
        have hir : shift i = r := by change 2 * a + (r - 2 * a) = r; omega
        exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir.symm ▸ hr⟩, hir⟩
    · rintro (hr | ⟨i, hi, rfl⟩)
      · exact (hprefix r hr).mpr hodd
      · exact (Finset.mem_filter.mp hi).2
  have hdisj : Disjoint (Finset.range (2 * a)) (T.map shift) := by
    apply Finset.disjoint_left.mpr
    intro r hr ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ht
    have hbad : 2 * a + i.val < 2 * a := Finset.mem_range.mp hr
    omega
  have hcount : 2 * a + T.card = d := by
    rw [hQ, Finset.card_union_of_disjoint hdisj, Finset.card_range, Finset.card_map] at hd'
    exact hd'
  let L : powersetCard (Fin (2 * k)) (d - 2 * a) := ⟨T, by change T.card = d - 2 * a; omega⟩
  refine ⟨by omega, L, ?_⟩
  change Q = _
  rw [hQ, tupleSites_interval_order, Finset.map_eq_image]
  rfl

private noncomputable def monotoneSubsetEmbedding {n d : ℕ} {ι : Type*}
    (c : ι → Fin d → Fin n) (hc : ∀ j, StrictMono (c j))
    (hinj : Function.Injective c) : ι ↪ powersetCard (Fin n) d where
  toFun j := subsetOfTuple (c j) (hc j).injective
  inj' := by
    intro j₁ j₂ h
    apply hinj
    have h' := congrArg (fun S : powersetCard (Fin n) d => (subsetOrder S : Fin d → Fin n)) h
    simpa only [subsetOrder_eq_of_strictMono _ (hc j₁), subsetOrder_eq_of_strictMono _ (hc j₂)]
      using h'

private theorem monotoneSubsetEmbedding_columns {n d : ℕ} {ι : Type*}
    (c : ι → Fin d → Fin n) (hc : ∀ j, StrictMono (c j)) (hinj : Function.Injective c) (j : ι) :
    ⇑(subsetOrder (monotoneSubsetEmbedding c hc hinj j)) = c j :=
  subsetOrder_eq_of_strictMono _ (hc j)

private theorem monotoneSubsetEmbedding_range {n d : ℕ} {ι : Type*}
    (c : ι → Fin d → Fin n) (hc : ∀ j, StrictMono (c j)) (hinj : Function.Injective c)
    (S : powersetCard (Fin n) d) (j : ι) (h : tupleSites (c j) = tupleSites (subsetOrder S)) :
    S ∈ Set.range (monotoneSubsetEmbedding c hc hinj) := by
  refine ⟨j, ?_⟩
  apply Subtype.ext
  apply Finset.image_injective Fin.val_injective
  rw [← subsetOrder_sites, ← subsetOrder_sites, monotoneSubsetEmbedding_columns, h]

variable {F : Type*} [Field F]

private theorem compressed_forbidden_minors {n k d : ℕ} {ι : Type*} [Fintype ι]
    (R : Matrix (Fin (2 * n)) (Fin (2 * n)) F) (x : powersetCard (Fin (2 * n)) d → F)
    (f : ι ↪ powersetCard (Fin (2 * n)) d)
    (hmiss : ∀ H, H ∉ Set.range f → x H = 0)
    (houtput : ∀ Q : powersetCard (Fin (2 * n)) d,
      ¬ JWFitsWidth (tupleSites (subsetOrder Q)) k →
      ∑ H, x H * (R.submatrix (subsetOrder Q) (subsetOrder H)).det = 0)
    (r : Fin d → Fin (2 * n)) (hr : StrictMono r) (hforbid : ¬ JWFitsWidth (tupleSites r) k) :
    ∑ L, (R.submatrix r (subsetOrder (f L))).det * x (f L) = 0 := by
  let Q := subsetOfTuple r hr.injective
  have hQ : ⇑(subsetOrder Q) = r := subsetOrder_eq_of_strictMono r hr
  have hout := houtput Q (by rw [hQ]; exact hforbid)
  rw [hQ] at hout
  let term (H : powersetCard (Fin (2 * n)) d) := x H * (R.submatrix r (subsetOrder H)).det
  have hcompress : (∑ H ∈ Finset.univ.map f, term H) = ∑ H, term H := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro H _ hH
    have h := hmiss H (fun ⟨L, hL⟩ => hH (Finset.mem_map.mpr ⟨L, Finset.mem_univ _, hL⟩))
    simp [term, h]
  calc
    _ = ∑ L, term (f L) := by simp only [term, mul_comm]
    _ = _ := by rw [← Finset.sum_map, hcompress]; exact hout

private theorem zero_of_local_restriction {n d : ℕ} {ι : Type*}
    (x : powersetCard (Fin (2 * n)) d → F)
    (f : ι ↪ powersetCard (Fin (2 * n)) d)
    (hmiss : ∀ H, H ∉ Set.range f → x H = 0)
    (hlocal : x ∘ f = 0) : x = 0 := by
  funext H
  by_cases hH : H ∈ Set.range f
  · obtain ⟨L, rfl⟩ := hH
    exact congrFun hlocal L
  · exact hmiss H hH

/-- At the left boundary the degree and the number of occupied interval indices coincide. -/
theorem odd_left_global_coefficients_detect {n k d : ℕ} (hn : 2 * k ≤ n) (hk : 0 < k)
    (hd : Odd d) (R : Matrix (Fin (2 * n)) (Fin (2 * n)) F)
    (hminor : ∀ {r c : Fin (2 * k) → Fin (2 * n)}, StrictMono r → StrictMono c →
      (R.submatrix r c).det ≠ 0)
    (x : powersetCard (Fin (2 * n)) d → F)
    (hinput : ∀ H, ¬ JWSupportedOn (tupleSites (subsetOrder H)) 0 k → x H = 0)
    (houtput : ∀ Q : powersetCard (Fin (2 * n)) d,
      ¬ JWFitsWidth (tupleSites (subsetOrder Q)) k →
      ∑ H, x H * (R.submatrix (subsetOrder Q) (subsetOrder H)).det = 0) : x = 0 := by
  have hX : 0 + k ≤ n := by omega
  let middle := intervalMajorana hX
  have hmid : StrictMono middle := intervalMajorana_strictMono hX
  let c (j : powersetCard (Fin (2 * k)) d) := middle ∘ subsetOrder j
  have hc (j : powersetCard (Fin (2 * k)) d) : StrictMono (c j) :=
    hmid.comp (subsetOrder j).strictMono
  have hinj : Function.Injective c := by
    intro j₁ j₂ h
    apply powersetCard.ofFinEmbEquiv.symm.injective
    apply RelEmbedding.ext
    intro i
    exact hmid.injective (congrFun h i)
  let f := monotoneSubsetEmbedding c hc hinj
  have hmiss (H) (h : H ∉ Set.range f) : x H = 0 := by
    apply hinput
    intro hloc
    have hloc' : JWSupportedOn (tupleSites (subsetOrder H)) 0 (0 + k) := by
      simpa only [Nat.zero_add] using hloc
    obtain ⟨_, L, hL⟩ := local_odd_part hX hd H hloc'
    let L' : powersetCard (Fin (2 * k)) d := ⟨L.val, by
      simpa only [mul_zero, Nat.sub_zero] using L.prop⟩
    apply h (monotoneSubsetEmbedding_range c hc hinj H L' ?_)
    change tupleSites (intervalMajorana hX ∘ subsetOrder L') = _
    rw [hL]
    simp only [tupleSites_interval_order, mul_zero, Finset.range_zero, Finset.empty_union]
    rfl
  refine zero_of_local_restriction x f hmiss ?_
  apply odd_left_forbidden_minors_detect hn hk hd R @hminor (x ∘ f)
  intro r hr hforbid
  have hout := compressed_forbidden_minors R x f hmiss houtput r hr hforbid
  simpa only [f, c, middle, monotoneSubsetEmbedding_columns, Function.comp_apply] using hout

private theorem odd_preallocated_global_coefficients_detect {n a k p : ℕ}
    (hi : a + k < n) (ha : 0 < a) (hd : Odd (2 * a + p))
    (R : Matrix (Fin (2 * n)) (Fin (2 * n)) F)
    (hminor : ∀ {d} {r c : Fin d → Fin (2 * n)}, Function.Injective r → Function.Injective c →
      (R.submatrix r c).det ≠ 0)
    (x : powersetCard (Fin (2 * n)) (2 * a + p) → F)
    (hinput : ∀ H, ¬ JWSupportedOn (tupleSites (subsetOrder H)) a (a + k) → x H = 0)
    (houtput : ∀ Q : powersetCard (Fin (2 * n)) (2 * a + p),
      ¬ JWFitsWidth (tupleSites (subsetOrder Q)) k →
      ∑ H, x H * (R.submatrix (subsetOrder Q) (subsetOrder H)).det = 0) : x = 0 := by
  let c (j : powersetCard (Fin (2 * k)) p) :=
    oddInteriorCols hi.le (subsetOrder j) ∘ finSumFinEquiv.symm
  have hc (j : powersetCard (Fin (2 * k)) p) : StrictMono (c j) :=
    oddInteriorCols_strictMono hi.le (subsetOrder j) (subsetOrder j).strictMono
  have hinj : Function.Injective c := by
    intro j₁ j₂ h
    apply powersetCard.ofFinEmbEquiv.symm.injective
    apply RelEmbedding.ext
    intro i
    have h' := congrFun h (finSumFinEquiv (Sum.inr i))
    simp only [c, Function.comp_apply, Equiv.symm_apply_apply] at h'
    exact (intervalMajorana_strictMono hi.le).injective h'
  let f := monotoneSubsetEmbedding c hc hinj
  have hmiss (H) (h : H ∉ Set.range f) : x H = 0 := by
    apply hinput
    intro hloc
    obtain ⟨_, L, hL⟩ := local_odd_part hi.le hd H hloc
    let L' : powersetCard (Fin (2 * k)) p := ⟨L.val, by
      simpa only [Nat.add_sub_cancel_left] using L.prop⟩
    apply h (monotoneSubsetEmbedding_range c hc hinj H L' ?_)
    change tupleSites (oddInteriorCols hi.le (subsetOrder L') ∘ finSumFinEquiv.symm) = _
    rw [oddInteriorCols_sites, hL]
    simp only [tupleSites_interval_order]
    rfl
  refine zero_of_local_restriction x f hmiss ?_
  apply odd_interior_forbidden_minors_detect hi ha R @hminor (x ∘ f)
  intro r hr hforbid
  have hout := compressed_forbidden_minors R x f hmiss houtput r hr hforbid
  simpa only [f, c, monotoneSubsetEmbedding_columns, Function.comp_apply] using hout

/-- The forbidden output coefficients detect every localized odd-degree input,
at the left boundary or when the input interval has a right neighbor. -/
theorem odd_global_coefficients_detect {n a k d : ℕ} (hX : a + k ≤ n)
    (hn : 2 * k ≤ n) (hk : 0 < k) (hside : a = 0 ∨ a + k < n) (hd : Odd d)
    (R : Matrix (Fin (2 * n)) (Fin (2 * n)) F)
    (hminor : ∀ {p} {r c : Fin p → Fin (2 * n)}, Function.Injective r → Function.Injective c →
      (R.submatrix r c).det ≠ 0)
    (x : powersetCard (Fin (2 * n)) d → F)
    (hinput : ∀ H, ¬ JWSupportedOn (tupleSites (subsetOrder H)) a (a + k) → x H = 0)
    (houtput : ∀ Q : powersetCard (Fin (2 * n)) d,
      ¬ JWFitsWidth (tupleSites (subsetOrder Q)) k →
      ∑ H, x H * (R.submatrix (subsetOrder Q) (subsetOrder H)).det = 0) : x = 0 := by
  by_cases hzero : a = 0
  · subst a
    refine odd_left_global_coefficients_detect hn hk hd R
      (fun hr hc => hminor hr.injective hc.injective) x ?_ houtput
    simpa only [Nat.zero_add] using hinput
  · have hi := hside.resolve_left hzero
    have ha : 0 < a := Nat.pos_of_ne_zero hzero
    by_cases hsmall : d < 2 * a
    · funext H
      apply hinput
      intro hloc
      exact (Nat.not_le_of_gt hsmall) (local_odd_part hX hd H hloc).1
    · have hd_eq : d = 2 * a + (d - 2 * a) := by omega
      generalize d - 2 * a = p at hd_eq
      subst d
      exact odd_preallocated_global_coefficients_detect hi ha hd R @hminor x hinput houtput

end C113
