/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.FlenstedJensen.FlenstedJensenInvariance
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Theta.JointHarmonicUnique

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! One general lemma (a derivation applied to a product of determinants), then joint harmonics for
`FockDualPair`.

Part of: Theta correspondence of discrete series for real unitary dual pairs; joint harmonics (known
result; see Lib.DiscreteSeries.Theta.LocalThetaCorrespondence).

This file: Products of minors are joint harmonics; existence for matched parameters. -/

@[expose] public section

namespace GRH

open Matrix MvPolynomial Finset Units Function Fischer
variable {L} [Fintype L] {I : L → Type} [∀ t, Fintype (I t)] {R C} [Fintype R] [Fintype C] {ε ε' ι}
  [Fintype ι] (T : @FockDualPair R C ε ε' ι) (l ν : HCParam ε) {l' ν'} (ρ κ : ∀ t, I t → _)

omit [Fintype R] in
/-- A derivation of a polynomial ring sends a finite product to the sum of the products in which
one factor is replaced by its derivative. -/
private lemma derivation_apply_prod {α : Type*} [DecidableEq α]
    (D : Derivation ℂ (MvPolynomial R ℂ) (MvPolynomial R ℂ)) (s : Finset α)
    (f : α → MvPolynomial R ℂ) :
    D (s.prod f) = ∑ i ∈ s, s.prod (update f i (D (f i))) := by
  induction s using cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h_tail : ∀ i ∈ s, (cons a s ha).prod (update f i (D (f i))) =
        f a * s.prod (update f i (D (f i))) := fun i hi ↦ by
      rw [prod_cons, update_of_ne (show a ≠ i from fun e ↦ ha (e ▸ hi))]
    calc D ((cons a s ha).prod f) = D (f a) * s.prod f + f a * D (s.prod f) := by
          simp [prod_cons, D.leibniz, mul_comm, add_comm, -cons_eq_insert]
      _ = D (f a) * s.prod f + ∑ i ∈ s, f a * s.prod (update f i (D (f i))) := by rw [ih, mul_sum]
      _ = ∑ i ∈ cons a s ha, (cons a s ha).prod (update f i (D (f i))) := by
          rw [sum_cons, prod_cons, update_self, prod_update_of_notMem ha, sum_congr rfl h_tail]

omit [Fintype R] in
/-- If a derivation `D` acts on the columns of each matrix `M t` of polynomials through the matrix
`N t` (column `i` goes to `∑ j, N t i j •` column `j`), then it multiplies `∏ t, det (M t)` by
the sum of the traces of the `N t`. -/
lemma derivation_prod_det (D : Derivation ℂ (MvPolynomial R ℂ) (MvPolynomial R ℂ))
    (N M : (t : L) → Matrix (I t) (I t) (MvPolynomial R ℂ))
    (h_col : ∀ (t : L) (i k : I t), D (M t k i) = ∑ j : I t, N t i j • M t k j) :
    D (∏ t : L, det (M t)) = (∑ t : L, ∑ i : I t, N t i i) * ∏ t : L, det (M t) := by
  -- Each determinant is an eigenvector of `D` with eigenvalue the trace of `N t`; by the Leibniz
  -- rule the eigenvalues add up on the product.
  have h_det {t : L} : D (M t).det = ∑ i : I t, N t i i • (M t).det := by
    -- Expanding the determinant, `D` acts on one column at a time; replacing column `i` by a
    -- combination of the columns scales the determinant by `N t i i`.
    calc D (M t).det = ∑ i, ((M t).updateCol i fun k : I t ↦ ∑ j : I t, N t i j • M t k j).det := by
          simp +contextual [det_apply', updateCol, update_apply, mul_sum, derivation_apply_prod,
            h_col, sum_comm (α := I t)]
      _ = ∑ i : I t, N t i i • (M t).det := by simp only [det_updateCol_sum]
  induction (univ : Finset L) using cons_induction with
  | empty => simp
  | cons t s ht ih =>
    simp only [prod_cons, D.leibniz, ih, h_det, sum_cons, _root_.smul_eq_mul, ← sum_mul]
    ring

/-- Finitely many layers of paired rows ρ_t (distinct) and columns κ_t, with one column sign on
layers sharing a row, rows closed under moving outwards in l, and total weight ν. -/
structure IsLayering where
  injective t : Injective (ρ t)
  sign_eq t u i j k m : ρ t i = ρ u j → ε' (κ t k) = ε' (κ u m)
  closed t i r : ε r = ε (ρ t i) → 0 < T.varSign (ρ t i, κ t i) * (l r - l (ρ t i)) → ∃ j, ρ t j = r
  weight_eq r : ν r = T.vacuumWeight (ε r) + ∑ t, ∑ i with ρ t i = r, (T.varSign (r, κ t i)).val

attribute [local grind] pairSign IsLayering IsMatch HasGap
attribute [local grind .] int_unit_val_eq_one_or_neg_one
attribute [local grind =] sum_eq_zero val_mul Units.val_neg
variable {T l ν ρ κ} (H : IsLayering T l ν ρ κ) (hm : IsMatch T l l')
include H

omit [Fintype R] [Fintype ι] in
/-- Let `(ρ, κ)` be layers and let `P` be the product of their minors, with the matrices transposed.
If `a = b`, or `a` has the sign of `b` and lies further out than `b` in the direction `s`, then the
polarisation `∑ X (a, c) * ∂P/∂X (b, c)`, over the columns `c` where the variable `(b, c)` has sign
`s`, is `P` times the number of `(t, i)` with `ρ t i = a = b` and `T.varSign (b, κ t i) = s`. -/
private lemma IsLayering.polarisation_prod_det {P : MvPolynomial ι ℂ}
    (hP : P = ∏ t : L, det (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j)))ᵀ)
    (a b : R) (s : ℤˣ) (hε : ε a = ε b) (hab : a = b ∨ s * l b < s * l a) :
    T.polarisation P a b s =
      (∑ t : L, ∑ i : I t,
        if ρ t i = b ∧ ρ t i = a ∧ T.varSign (b, κ t i) = s then 1 else 0) * P := by
  classical
  -- The polarisation is a derivation, so `derivation_prod_det` applies.
  let D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) :=
    .mk' (∑ c with T.varSign (b, c) = s,
        (X (T.varEquiv (a, c)) : MvPolynomial ι ℂ) • (pderiv (T.varEquiv (b, c))).toLinearMap)
      (by simp [mul_sum, ← sum_add_distrib, mul_add, mul_left_comm])
  -- In each layer `D` sends row `b` to row `a` or to zero, and kills the other rows.
  have hD (t : L) (i k : I t) : D (X (T.varEquiv (ρ t i, κ t k))) =
      ∑ j : I t, (if ρ t i = b ∧ ρ t j = a ∧ T.varSign (b, κ t i) = s
        then (1 : MvPolynomial ι ℂ) else 0) • X (T.varEquiv (ρ t j, κ t k)) := by
    have h_col_sign : ε' (κ t k) = ε' (κ t i) := H.sign_eq t t i i k i rfl
    obtain ⟨j, rfl⟩ | ha := em (∃ j : I t, ρ t j = a)
    · simp [D, (H.injective t).eq_iff, pairSign, h_col_sign, Pi.single_apply, ite_and]
    · -- row `a` is missing, so by `H.closed` row `b` is missing too or has the wrong sign
      have h_wrong_sign : ρ t i = b → T.σ * ε b * ε' (κ t i) ≠ s := fun hb hs ↦ hab.elim
        (fun h_eq ↦ ha ⟨i, hb.trans h_eq.symm⟩) fun h_out ↦
          ha (H.closed t i a (by rw [hb, hε]) (by
            change 0 < ((T.σ * ε (ρ t i) * ε' (κ t i) : ℤˣ) : ℤ) * (l a - l (ρ t i))
            rw [hb, hs, mul_sub, sub_pos]
            exact h_out))
      simp +contextual [D, pairSign, Pi.single_apply, ite_and, not_exists.1 ha, h_col_sign,
        h_wrong_sign]
  simpa [D, hP, FockDualPair.polarisation, -sum_boole] using
    derivation_prod_det D _ (fun t : L ↦ (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j)))ᵀ) hD

omit [Fintype ι] in
lemma IsLayering.isKHighest_and_isHarmonic {P} (hP : P = ∏ t, det (of fun i j ↦
  X (T.varEquiv (ρ t i, κ t j)))ᵀ) : l.IsKHighest T.oscRows ν P ∧ T.swap.IsHarmonic P := by
  classical
  -- By `oscRows_E_eq_polarisation_sub` the compact matrix unit `E a b` is the polarisation for
  -- `a, b, 1` minus the one for `b, a, -1`, plus the weight of the vacuum if `a = b`. Both
  -- polarisations act on `P` by scalars (`IsLayering.polarisation_prod_det`).
  refine ⟨⟨fun a ↦ ?_, fun a b hε hl ↦ ?_⟩, fun a b c hε ↦ ?_⟩
  · -- weight: the two counts differ by the sum of signs in `H.weight_eq`
    have h_sign (t : L) (i : I t) :
        ((if ρ t i = a then if T.varSign (a, κ t i) = 1 then 1 else 0 else 0) -
            if ρ t i = a then if T.varSign (a, κ t i) = -1 then 1 else 0 else 0 :
            MvPolynomial ι ℂ) =
          MvPolynomial.C (if ρ t i = a then ((T.varSign (a, κ t i)).val : ℂ) else 0) := by
      split_ifs <;> simp_all [Int.units_ne_iff_eq_neg]
    -- so the difference of the two counts is the sum of the signs
    rw [oscRows_E_eq_polarisation_sub rfl, H.polarisation_prod_det hP a a 1 rfl (.inl rfl),
      H.polarisation_prod_det hP a a (-1) rfl (.inl rfl), ← sub_mul]
    simp [← sum_sub_distrib, sum_filter, h_sign, ite_and, -sum_boole, -pairSign,
      H.weight_eq, ← C_mul', ← add_mul, add_comm]
  · -- raising operators: `a ≠ b`, so both counts vanish
    have hne : a ≠ b := fun h ↦ hl.ne (by rw [h])
    simp +contextual [oscRows_E_eq_polarisation_sub hε, hne, hne.symm, ite_and,
      H.polarisation_prod_det hP a b 1 hε (.inr (by simpa using hl)),
      H.polarisation_prod_det hP b a (-1) hε.symm (.inr (by simpa using hl))]
  · have h_absent (x : R × C) (hx : ∀ (t : L) (i j : I t), (ρ t i, κ t j) ≠ x) :
        pderiv (T.varEquiv x) P = 0 := by
      simp [hP, hx, derivation_prod_det _ 0]
    change pderiv (T.varEquiv (c, a)) (pderiv (T.varEquiv (c, b)) P) = 0
    -- by `H.sign_eq` one of the variables `(c, a)`, `(c, b)` does not occur
    by_cases h_occurs : ∃ (t : L) (i j : I t), (ρ t i, κ t j) = (c, b)
    · obtain ⟨t, i, j, h_eq⟩ := h_occurs
      rw [_root_.GRH.pderiv_comm,
        h_absent (c, a) fun u k m h_eq' ↦ hε (by grind [H.sign_eq u t k i m j]), map_zero]
    · rw [h_absent (c, b) fun t i j h_eq ↦ h_occurs ⟨t, i, j, h_eq⟩, map_zero]

omit [Fintype ι] in
/-- If (ρ, κ) are layers as in `IsLayering` for the rows and (κ, ρ) for the columns, the product of
the minors on (ρ_t, κ_t) is nonzero, highest of weight ν for rows and ν' for columns, and
satisfies `IsHarmonic` both ways. -/
lemma IsLayering.joint_highest_prod_det {ν'} (H' : IsLayering T.swap l' ν' κ ρ) {P} (hP : P =
  ∏ t, det (of fun i j ↦ X (T.varEquiv (ρ t i, κ t j)))) : T.IsJointHighest l l' P ν ν' :=
  ⟨by simpa [*, prod_eq_zero_iff, det_apply] using (fun t ↦ (rename_injective _
  (T.varEquiv.injective.comp ((H.injective t).prodMap (H'.injective t)))).ne
  (det_mvPolynomialX_ne_zero _ ℂ)),
  and_assoc.1 ⟨H'.isKHighest_and_isHarmonic hP,
    H.isKHighest_and_isHarmonic (by simpa only [det_transpose] using hP)⟩⟩

omit H
include hm

omit [Fintype ι] in
private lemma IsMatch.exists_matched_column {r : R} (hr : T.relWeight l r ≠ 0) :
    ∃ c, T.IsMatchedPair l l' r c ∧ T.varSign (r, c) = (T.relWeight l r).sign := by
  have lower := hm.sign_mul_lowestKType_sub_nonneg r 1
  have upper := hm.sign_mul_lowestKType_sub_nonneg r (-1)
  simp only [val_one, one_mul, Units.val_neg, neg_mul] at lower upper
  grind

omit [Fintype ι] in
private lemma IsMatch.matched_column_eq {r : R} {c d : C}
    (hc : T.IsMatchedPair l l' r c) (hd : T.IsMatchedPair l l' r d) : c = d := by
  apply hm.gap'.injective
  change T.centredParam l r = -(l' c - 2 * T.γ' + Fintype.card R) ∧ _ at hc
  change T.centredParam l r = -(l' d - 2 * T.γ' + Fintype.card R) ∧ _ at hd
  linarith [hc.1, hd.1]

omit [Fintype ι] in
private lemma IsMatch.exists_isMatchedPair_of_outer {r r' : R} {c : C}
    (h_pair : T.IsMatchedPair l l' r c) (h_ne : T.relWeight l r ≠ 0) (h_row : ε r' = ε r)
    (h_out : 0 < T.varSign (r, c) * (l r' - l r)) :
    ∃ c' : C, T.IsMatchedPair l l' r' c' ∧ ε' c' = ε' c ∧
      (T.relWeight l r).natAbs ≤ (T.relWeight l r').natAbs := by
  -- The highest weight of the lowest `K`-type is dominant for the order of `l`.
  have h_dom : ∀ a b : R, ε a = ε b → l b < l a → l.lowestKType b ≤ l.lowestKType a := by
    simpa [IsKDominant] using hm.gap.isKDominant_lowestKType
  obtain ⟨c₀, h_pair₀, h_sign⟩ := hm.exists_matched_column h_ne
  obtain rfl : c₀ = c := hm.matched_column_eq h_pair₀ h_pair
  -- By `h_dom` the weight moves in the direction of its sign.
  have h_mono : T.varSign (r, c₀) * T.relWeight l r ≤ T.varSign (r, c₀) * T.relWeight l r' := by
    grind [h_dom r r', h_dom r' r]
  have h_same_sign : (T.relWeight l r').sign = (T.relWeight l r).sign := by grind
  obtain ⟨c', h_pair', h_sign'⟩ :=
    hm.exists_matched_column (r := r') (by grind)
  have h_var : T.varSign (r', c') = T.varSign (r, c₀) :=
    Units.ext (h_sign'.trans (h_same_sign.trans h_sign.symm))
  exact ⟨c', h_pair', by simpa [pairSign, h_row] using h_var, by grind⟩

omit hm

namespace FockDualPair

variable (T) (s : Equiv.Perm (ℤˣ × ℤˣ)) (w : ι → ℕ) (t : Fin (univ.sup w) × ℤˣ × ℤˣ)

/-- The layer `t` for the heights `w` of the variables. Here `t` is a level below the largest height
together with a pair of signs. The layer consists of the variables of height above that level whose
signs `(ε r, ε' c)`, for row `r` and column `c`, are sent to that pair by `s`. -/
private abbrev Layer : Type :=
  {x : ι // t.1 < w x ∧ s ((T.varEquiv.symm x).map ε ε') = t.2}

/-- The row of a variable of the layer `t`. -/
private def layerRow (x : T.Layer s w t) : R := (T.varEquiv.symm x).1

/-- The column of a variable of the layer `t`. -/
private def layerCol (x : T.Layer s w t) : C := (T.varEquiv.symm x).2

variable {T s w t}

omit [Fintype R] [Fintype C] in
private lemma varEquiv_layerRow_layerCol (x : T.Layer s w t) :
    T.varEquiv (T.layerRow s w t x, T.layerCol s w t x) = x :=
  T.varEquiv.apply_symm_apply x

omit [Fintype R] [Fintype C] in
private lemma sign_layerCol_eq (x y : T.Layer s w t) :
    ε' (T.layerCol s w t x) = ε' (T.layerCol s w t y) :=
  congrArg Prod.snd (s.injective (x.property.right.trans y.property.right.symm))

end FockDualPair

include hm

/-- For matching parameters λ, λ', rows and columns of the matched pairs (r, c) form layers
(`IsLayering`) of total weight Λ, one layer for each m < |Λ_r − v_r| (v the vacuum weight) and
each pair of signs, relabelled by the permutation s. -/
lemma IsMatch.isLayering (s : Equiv.Perm _) {w} (hw : w = (fun (r, c) ↦ ite (T.IsMatchedPair l l' r
  c) (T.relWeight l r).natAbs 0) ∘ T.varEquiv.symm) : IsLayering T l l.lowestKType (fun (t :
  Fin (univ.sup w) × _) (x : {x // t.1 < w x ∧ s ((T.varEquiv.symm x).map ε ε') = t.2}) ↦
  (T.varEquiv.symm x).1) fun _ x ↦ (T.varEquiv.symm x).2 := by
  change IsLayering T l l.lowestKType (T.layerRow s w) (T.layerCol s w)
  have heights (r : R) (c : C) : w (T.varEquiv (r, c)) =
      if T.IsMatchedPair l l' r c then (T.relWeight l r).natAbs else 0 := by
    rw [hw]
    simp
  -- The variable `(r, c)` lies in a layer of level `m` exactly when the pair is matched and
  -- `m < |T.relWeight l r|`.
  have h_level (r : R) (c : C) (m : ℕ) :
      m < w (T.varEquiv (r, c)) ↔ T.IsMatchedPair l l' r c ∧ m < (T.relWeight l r).natAbs := by
    rw [heights]
    by_cases paired : T.IsMatchedPair l l' r c
    · rw [ite_eq_left paired]
      exact ⟨fun h ↦ ⟨paired, h⟩, And.right⟩
    · rw [ite_eq_right paired]
      exact ⟨fun h ↦ (Nat.not_lt_zero _ h).elim, fun h ↦ (paired h.1).elim⟩
  have h_mem {t : Fin (univ.sup w) × ℤˣ × ℤˣ} (x : T.Layer s w t) {r : R}
      (h_row : T.layerRow s w t x = r) :
      T.IsMatchedPair l l' r (T.layerCol s w t x) ∧ t.1 < (T.relWeight l r).natAbs := by
    rw [← h_level, ← h_row, FockDualPair.varEquiv_layerRow_layerCol]
    exact x.property.left
  -- Variables of layers with the same row have the same column, so they are equal.
  have h_col {t u : Fin (univ.sup w) × ℤˣ × ℤˣ} {x : T.Layer s w t} {y : T.Layer s w u}
      (h_row : T.layerRow s w t x = T.layerRow s w u y) :
      T.layerCol s w t x = T.layerCol s w u y :=
    hm.matched_column_eq (h_mem x h_row).left (h_mem y rfl).left
  have h_var {t u : Fin (univ.sup w) × ℤˣ × ℤˣ} {x : T.Layer s w t} {y : T.Layer s w u}
      (h_row : T.layerRow s w t x = T.layerRow s w u y) : (x : ι) = y := by
    grind [FockDualPair.varEquiv_layerRow_layerCol]
  refine ⟨fun t x y h_row ↦ Subtype.ext (h_var h_row), fun t u x y x' y' h_row ↦ by
    rw [FockDualPair.sign_layerCol_eq x' x, h_col h_row, FockDualPair.sign_layerCol_eq y y'],
    ?_, fun r ↦ ?_⟩
  · -- A row further out is matched with a column of the same sign and reaches the same level.
    intro t x r' h_row h_out
    obtain ⟨h_pair, h_lt⟩ := h_mem x rfl
    obtain ⟨c', h_pair', h_sign, h_le⟩ :=
      hm.exists_isMatchedPair_of_outer h_pair (by lia) h_row h_out
    exact ⟨⟨T.varEquiv (r', c'), (h_level r' c' t.1).2 ⟨h_pair', h_lt.trans_le h_le⟩, by
      simpa [h_row, h_sign, FockDualPair.layerRow, FockDualPair.layerCol, Prod.map] using
        x.property.right⟩,
      by simp [FockDualPair.layerRow]⟩
  · -- The indices with row `r` correspond, by their level, to the numbers below
    -- `|T.relWeight l r|`, and each adds the sign of `T.relWeight l r`.
    trans T.vacuumWeight (ε r) + ∑ _m ∈ range (T.relWeight l r).natAbs, (T.relWeight l r).sign
    · rw [sum_const, card_range, nsmul_eq_mul, mul_comm, Int.sign_mul_natAbs, add_sub_cancel]
    rw [add_right_inj, sum_sigma', eq_comm]
    refine sum_of_injOn (fun ⟨t, _⟩ ↦ (t.1 : ℕ)) ?_ ?_ ?_ ?_
    · -- the level determines the index
      rintro ⟨t, x⟩ hx ⟨u, y⟩ hy h_eq
      simp only [Finset.mem_coe, mem_sigma, mem_filter, mem_univ, true_and] at hx hy
      have h_xy : (x : ι) = y := h_var (hx.trans hy.symm)
      obtain rfl : t = u :=
        Prod.ext (Fin.ext h_eq) (by rw [← x.property.right, ← y.property.right, h_xy])
      rw [Subtype.ext h_xy]
    · -- the level lies below `|T.relWeight l r|`
      exact fun ⟨t, x⟩ hx ↦ by simpa using (h_mem x (r := r) (by simpa using hx)).right
    · -- every level below `|T.relWeight l r|` occurs, at the column matched with `r`
      intro m h_range h_missing
      obtain ⟨c, h_pair, -⟩ :=
        hm.exists_matched_column (r := r) (by grind)
      have h_height : m < w (T.varEquiv (r, c)) := (h_level r c m).2 ⟨h_pair, mem_range.1 h_range⟩
      let x : T.Layer s w (⟨m, h_height.trans_le (le_sup (mem_univ _))⟩, s (ε r, ε' c)) :=
        ⟨T.varEquiv (r, c), h_height, by simp⟩
      have h_row : T.layerRow s w _ x = r := by simp [x, FockDualPair.layerRow]
      exact absurd ⟨⟨_, x⟩, by simpa using h_row, rfl⟩ h_missing
    · -- the sign of the variable is that of the weight
      rintro ⟨t, x⟩ hx
      obtain ⟨h_pair, h_lt⟩ := h_mem x (r := r) (by simpa using hx)
      obtain ⟨c, h_pair', h_sign⟩ := hm.exists_matched_column (r := r) (by lia)
      rwa [hm.matched_column_eq h_pair' h_pair] at h_sign

omit [Fintype ι] in
/-- If the parameters l, l' match for T (`IsMatch`), then there is a joint harmonic polynomial Φ in
the sense of `IsJointHarmonic`: nonzero and highest for both lowest K-types Λ and Λ'.

Known result: Theta correspondence of discrete series for real unitary dual pairs; joint
harmonics. -/
lemma IsMatch.exists_isJointHarmonic [Finite ι] : ∃ Φ, IsJointHarmonic T l l' Φ := by
  let := Fintype.ofFinite ι
  exact ⟨_, hm, (hm.isLayering 1 rfl).joint_highest_prod_det
    (hm.swap.isLayering (.prodComm ..) (by grind [lowestKType_sub_vacuumWeight_eq_neg])) rfl⟩

end GRH
