/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.PieriWidthDrop
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The compressed Jucys–Murphy identity, matching positivity, and the rectangle transfer

This file proves three pieces of the bounded-box programme in `paper/paper.tex`:

* the compressed Jucys–Murphy (matching-average) identity in `paper/paper.tex`
  (lines 29–73), `e_p ∏_{j=t}^{t+p-1} (z + J_j) e_p = z^{\overline p} e_p F_z e_p` with
  `F_z = ∑_k C(t,k) p^{\underline k} / z^{\overline k} · E_k`, as pure finite permutation algebra
  in `ℂ[S_{t+p}]`;
* column positivity of every matching permutation, hence of every matching average `E_k`, on
  product tensors `u ⊗ w` across the cut, through `tensorAction`;
* the rectangle transfer in `paper/paper.tex`: a tail polynomial
  `(-1)^d y^{\underline d} ∏_j (y + c_j)` with `c_j ≥ j + 1` is `F_{d,m}` plus a nonnegative
  combination of the rectangle polynomials `F_{d', d+m-d'}`, so rectangle tests transfer to it.

It does **not** prove the Pieri-cone immanant lemma (which needs the eigenvalues of `E_k` on the
Pieri summands, i.e. the branching rule), the two-row dominance theorem of James and Liebeck,
the rational identity in `paper/paper.tex`, or the construction of the `C_* = 20` functional.
Its final numerical estimate is in `Lieb.BoundedBox.PieriWidthDrop`.

## Main definitions

* `Lieb.IsRightPerm`, `Lieb.symIdemRight`: the right block subgroup `S_p ⊆ S_{t+p}` (fixing
  `Fin t` pointwise) and its symmetrizer `e_p = (p!)⁻¹ ∑_{σ ∈ S_p} σ`.
* `Lieb.jmProd`: `∏_{j=t}^{t+p-1} (z + J_j)`, as an ordered (list) product, since `ℂ[S_{t+p}]` is
  not commutative.
* `Lieb.matchPerm`, `Lieb.matchingSum`, `Lieb.matchingAvg`: the matching permutation that swaps
  the sorted positions `K ⊆ Fin t` with the right positions `t + h i`, the sum over all
  `k`-matchings, and the average `E_k` over the `C(t,k) p^{\underline k}` of them.
* `Lieb.MovesLeftInto`, `Lieb.compressedClass`: permutations moving exactly `K`
  into the right block,
  and their common compression `e_p π e_p`.
* `Lieb.choiceCount`: `m^{\underline k} (z + k)^{\overline{m-k}}`.
* `Lieb.InRectCone`: nonnegative combinations of the rectangle polynomials `Lieb.rectF`.

## Main results

* `Lieb.symIdemRight_mul_self`, `Lieb.card_filter_isRightPerm`: `e_p` is idempotent; `#S_p = p!`.
* `Lieb.symIdemRight_mul_single_mul_eq`: permutations moving the same left positions into the
  right block have the same compression (they lie in one double coset `S_p π S_p`).
* `Lieb.jmProd_eq_sum`, `Lieb.movesLeftInto_jmPerm`: the expansion of `∏ (z + J_j)` over choices,
  and the left positions each choice moves.
* `Lieb.choiceSum_eq`: the choices using exactly a `k`-set of left positions have total weight
  `p^{\underline k} (z + k)^{\overline{p-k}}`.
* `Lieb.matchPerm_injective`: distinct `(K, h)` give distinct matchings.
* `Lieb.symIdemRight_mul_jmProd_mul_symIdemRight`: the compressed identity in polynomial form,
  for every `z ∈ ℂ`.
* `Lieb.compressed_jucysMurphy`: the compressed identity in the rational form in
  `paper/paper.tex`, for `z`
  off the poles `0, -1, …, -(p-1)`.
* `Lieb.sum_star_mul_comp_matchPerm_nonneg`,
  `Lieb.star_dotProduct_tensorAction_matchingAvg_mulVec_nonneg`: `⟨u ⊗ w, π (u ⊗ w)⟩ ≥ 0` for
  every matching `π`, and `⟨u ⊗ w, E_k (u ⊗ w)⟩ ≥ 0`.
* `Lieb.InRectCone.succ_degree`, `Lieb.InRectCone.map_nonneg`, `Lieb.rectTransfer`,
  `Lieb.rectTransfer_map_ge`: the degree raising and the rectangle transfer in `paper/paper.tex`.
-/

public section

namespace Lieb

open Equiv MonoidAlgebra

section CompressedJucysMurphy

variable {t p : ℕ}

/-! ### The right symmetrizer -/

/-- A permutation of `Fin (t + p)` lies in the right block subgroup `S_p` if it fixes every
position of the left block `Fin t`. -/
@[expose] def IsRightPerm (σ : Perm (Fin (t + p))) : Prop :=
  ∀ i : Fin t, σ (Fin.castAdd p i) = Fin.castAdd p i

instance (σ : Perm (Fin (t + p))) : Decidable (IsRightPerm σ) :=
  inferInstanceAs (Decidable (∀ i : Fin t, σ (Fin.castAdd p i) = Fin.castAdd p i))

theorem IsRightPerm.mul {σ τ : Perm (Fin (t + p))} (hσ : IsRightPerm σ) (hτ : IsRightPerm τ) :
    IsRightPerm (σ * τ) := fun i => by rw [Perm.mul_apply, hτ i, hσ i]

theorem IsRightPerm.inv {σ : Perm (Fin (t + p))} (hσ : IsRightPerm σ) : IsRightPerm σ⁻¹ :=
  fun i => by rw [Perm.inv_eq_iff_eq, hσ i]

/-- The symmetrizer `e_p = (p!)⁻¹ ∑_{σ ∈ S_p} σ` of the right block `{t, …, t + p - 1}` in
`ℂ[S_{t+p}]`. -/
@[expose] noncomputable def symIdemRight (t p : ℕ) : MonoidAlgebra ℂ (Perm (Fin (t + p))) :=
  ((p.factorial : ℂ))⁻¹ •
    ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (t + p)) => IsRightPerm σ), single σ 1

theorem symIdemRight_mul_single {σ : Perm (Fin (t + p))} (hσ : IsRightPerm σ) :
    symIdemRight t p * single σ 1 = symIdemRight t p := by
  rw [symIdemRight, smul_mul_assoc, Finset.sum_mul]
  congr 1
  simp_rw [single_mul_single, mul_one]
  refine Finset.sum_nbij' (fun g => g * σ) (fun g => g * σ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.mul hσ
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.mul hσ.inv
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    rfl

theorem single_mul_symIdemRight {σ : Perm (Fin (t + p))} (hσ : IsRightPerm σ) :
    single σ 1 * symIdemRight t p = symIdemRight t p := by
  rw [symIdemRight, mul_smul_comm, Finset.mul_sum]
  congr 1
  simp_rw [single_mul_single, mul_one]
  refine Finset.sum_nbij' (fun g => σ * g) (fun g => σ⁻¹ * g) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hσ.mul hg
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hσ.inv.mul hg
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    rfl

/-- The right block subgroup has `p!` elements. -/
theorem card_filter_isRightPerm :
    (Finset.univ.filter fun σ : Perm (Fin (t + p)) => IsRightPerm σ).card = p.factorial := by
  have hiff : ∀ σ : Perm (Fin (t + p)), IsRightPerm σ ↔ ∀ a, ¬(t ≤ a.val) → σ a = a := by
    intro σ
    constructor
    · intro h a ha
      have := h ⟨a.val, by omega⟩
      rwa [show Fin.castAdd p ⟨a.val, by omega⟩ = a from Fin.ext rfl] at this
    · intro h l
      exact h _ (by simp)
  have hcard : Fintype.card {a : Fin (t + p) // t ≤ a.val} = p := by
    refine (Fintype.card_congr (α := {a : Fin (t + p) // t ≤ a.val}) (β := Fin p)
      { toFun := fun a => ⟨a.val.val - t, by have := a.val.isLt; omega⟩
        invFun := fun r => ⟨Fin.natAdd t r, Nat.le_add_right t r⟩
        left_inv := fun a => by
          ext
          simp only [Fin.val_natAdd]
          have := a.property
          omega
        right_inv := fun r => by
          ext
          simp }).trans (Fintype.card_fin p)
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquivRight hiff),
    ← Fintype.card_congr (Perm.subtypeEquivSubtypePerm _), Fintype.card_perm, hcard]

/-- `e_p` is an idempotent. -/
theorem symIdemRight_mul_self : symIdemRight t p * symIdemRight t p = symIdemRight t p := by
  nth_rewrite 2 [symIdemRight]
  rw [mul_smul_comm, Finset.mul_sum,
    Finset.sum_congr rfl fun σ hσ => symIdemRight_mul_single (Finset.mem_filter.1 hσ).2,
    Finset.sum_const, card_filter_isRightPerm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos p).ne'), one_smul]

/-! ### Double cosets of the right block subgroup -/

/-- `π` moves exactly the left positions in `K`, and moves them into the right block. -/
@[expose] def MovesLeftInto (K : Finset (Fin t)) (π : Perm (Fin (t + p))) : Prop :=
  ∀ l : Fin t, (l ∉ K → π (Fin.castAdd p l) = Fin.castAdd p l) ∧
    (l ∈ K → t ≤ (π (Fin.castAdd p l)).val)

/-- Two permutations that move the same left positions into the right block lie in the same
double coset `S_p π S_p`, so they have the same compression by `e_p`. -/
theorem symIdemRight_mul_single_mul_eq {K : Finset (Fin t)} {π π' : Perm (Fin (t + p))}
    (hπ : MovesLeftInto K π) (hπ' : MovesLeftInto K π') :
    symIdemRight t p * single π 1 * symIdemRight t p =
      symIdemRight t p * single π' 1 * symIdemRight t p := by
  let f : Fin t ⊕ K → Fin (t + p) := Sum.elim (Fin.castAdd p) (fun l => π (Fin.castAdd p l))
  let g : Fin t ⊕ K → Fin (t + p) := Sum.elim (Fin.castAdd p) (fun l => π' (Fin.castAdd p l))
  have hinj : ∀ ρ : Perm (Fin (t + p)), MovesLeftInto K ρ →
      Function.Injective (Sum.elim (Fin.castAdd p) (fun l : K => ρ (Fin.castAdd p l))) := by
    intro ρ hρ x y hxy
    rcases x with x | x <;> rcases y with y | y <;> simp only [Sum.elim_inl, Sum.elim_inr] at hxy
    · exact congrArg Sum.inl (Fin.castAdd_injective _ _ hxy)
    · have := (hρ y).2 y.property
      rw [← hxy, Fin.val_castAdd] at this
      exact absurd this (not_le.2 (Fin.is_lt _))
    · have := (hρ x).2 x.property
      rw [hxy, Fin.val_castAdd] at this
      exact absurd this (not_le.2 (Fin.is_lt _))
    · exact congrArg Sum.inr (Subtype.ext (Fin.castAdd_injective _ _ (ρ.injective hxy)))
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair f g (hinj π hπ) (hinj π' hπ')
  have hσL : IsRightPerm σ := fun i => hσ (Sum.inl i)
  have hσπ : ∀ l : Fin t, σ (π (Fin.castAdd p l)) = π' (Fin.castAdd p l) := by
    intro l
    by_cases hl : l ∈ K
    · exact hσ (Sum.inr ⟨l, hl⟩)
    · rw [(hπ l).1 hl, (hπ' l).1 hl, hσL l]
  set τ := π'⁻¹ * σ * π with hτ
  have hτR : IsRightPerm τ := fun l => by
    rw [hτ, Perm.mul_apply, Perm.mul_apply, hσπ]
    simp
  have hστ : σ * π = π' * τ := by rw [hτ, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  calc symIdemRight t p * single π 1 * symIdemRight t p
      = symIdemRight t p * single σ 1 * single π 1 * symIdemRight t p := by
        rw [symIdemRight_mul_single hσL]
    _ = symIdemRight t p * single π' 1 * (single τ 1 * symIdemRight t p) := by
        rw [mul_assoc (symIdemRight t p) (single σ 1), single_mul_single, mul_one, hστ,
          ← mul_one (1 : ℂ), ← single_mul_single, mul_one]
        simp only [mul_assoc]
    _ = symIdemRight t p * single π' 1 * symIdemRight t p := by
        rw [single_mul_symIdemRight hτR]

/-- A permutation that moves the positions `K` of the left block into the right block forces
`#K ≤ p`. -/
theorem card_le_of_movesLeftInto {K : Finset (Fin t)} {π : Perm (Fin (t + p))}
    (h : MovesLeftInto K π) : K.card ≤ p := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro l hl
    have h1 := (h l).2 hl
    have h2 := (π (Fin.castAdd 0 l)).isLt
    omega
  have hlt : ∀ l : Fin t, (π (Fin.castAdd p l)).val - t < p := fun l => by
    have := (π (Fin.castAdd p l)).isLt
    omega
  have := Finset.card_le_card_of_injOn (s := K) (t := (Finset.univ : Finset (Fin p)))
    (fun l : Fin t => (⟨(π (Fin.castAdd p l)).val - t, hlt l⟩ : Fin p))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using this
  · intro a ha b hb hab
    simp only [Fin.mk.injEq] at hab
    have ha' := (h a).2 ha
    have hb' := (h b).2 hb
    have hπ : π (Fin.castAdd p a) = π (Fin.castAdd p b) := Fin.ext (by omega)
    exact Fin.castAdd_injective _ _ (π.injective hπ)

/-! ### Expanding the product of shifted Jucys–Murphy elements -/

/-- Expanding a product of sums in a (noncommutative) semiring as a sum over choice functions. -/
theorem list_prod_ofFn_sum {A : Type*} [Semiring A] {α : Type*} [Fintype α] :
    ∀ {m : ℕ} (f : Fin m → α → A),
      (List.ofFn fun i => ∑ x, f i x).prod = ∑ c : Fin m → α, (List.ofFn fun i => f i (c i)).prod
  | 0, f => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_ofFn_sum (fun i => f i.succ), Finset.sum_mul_sum,
      ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
    simp [List.ofFn_succ]

/-- A product of scaled group elements in a monoid algebra. -/
theorem list_prod_ofFn_smul_single {G : Type*} [Monoid G] :
    ∀ {m : ℕ} (r : Fin m → ℂ) (g : Fin m → G),
      (List.ofFn fun i => r i • (single (g i) 1 : MonoidAlgebra ℂ G)).prod =
        (∏ i, r i) • single (List.ofFn g).prod 1
  | 0, r, g => by simp [MonoidAlgebra.one_def]
  | m + 1, r, g => by
    rw [List.ofFn_succ, List.prod_cons,
      list_prod_ofFn_smul_single (fun i => r i.succ) (fun i => g i.succ), smul_mul_smul_comm,
      single_mul_single, mul_one, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]

/-- The permutation chosen from one Jucys–Murphy factor `z + ∑_{a < j} (a j)`: the identity for the
term `z` (encoded by `none`) and `(a j)` for the term `(a j)` (encoded by `some a`). -/
@[expose] def jmSwap {n : ℕ} (j : Fin n) (x : Option (Fin n)) : Perm (Fin n) :=
  x.elim 1 fun a => swap a j

/-- The weight of a choice from the factor `z + J_j`: `z` for `none`, and `1` or `0` for `some a`
according as `a < j` or not. -/
@[expose] def jmWeight {n : ℕ} (z : ℂ) (j : ℕ) (x : Option (Fin n)) : ℂ :=
  x.elim z fun a => if a.val < j then 1 else 0

theorem smul_one_add_jucysMurphy {n : ℕ} (z : ℂ) (j : Fin n) :
    z • 1 + jucysMurphy n j = ∑ x : Option (Fin n), jmWeight z j x • single (jmSwap j x) 1 := by
  rw [Fintype.sum_option, jucysMurphy]
  simp only [jmWeight, jmSwap, Option.elim_none, Option.elim_some, ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_filter, MonoidAlgebra.one_def]
  rfl

/-- The permutation `(c_0, pos_0) (c_1, pos_1) ⋯` of a choice of one term from each factor. -/
@[expose] def jmPerm {n m : ℕ} (pos : Fin m → Fin n) (c : Fin m → Option (Fin n)) : Perm (Fin n) :=
  (List.ofFn fun i => jmSwap (pos i) (c i)).prod

/-- The product `∏_{j=t}^{t+p-1} (z + J_j)` of shifted Jucys–Murphy elements of `ℂ[S_{t+p}]`, in
increasing order of `j` (the factors commute, but `ℂ[S_{t+p}]` is not commutative). -/
@[expose] noncomputable def jmProd (t p : ℕ) (z : ℂ) : MonoidAlgebra ℂ (Perm (Fin (t + p))) :=
  (List.ofFn fun j : Fin p => z • 1 + jucysMurphy (t + p) (Fin.natAdd t j)).prod

theorem jmProd_eq_sum (z : ℂ) :
    jmProd t p z = ∑ c : Fin p → Option (Fin (t + p)),
      (∏ i : Fin p, jmWeight z (t + i) (c i)) • single (jmPerm (Fin.natAdd t) c) 1 := by
  rw [jmProd]
  simp_rw [smul_one_add_jucysMurphy]
  rw [list_prod_ofFn_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [list_prod_ofFn_smul_single]
  simp [jmPerm, Fin.val_natAdd]

/-- The positions of the left block that a choice uses. -/
@[expose] def leftUsed {m : ℕ} (c : Fin m → Option (Fin (t + p))) : Finset (Fin t) :=
  Finset.univ.filter fun l => ∃ i, c i = some (Fin.castAdd p l)

/-- A left position not chosen is fixed; a chosen one is sent to some `pos j`. -/
theorem jmPerm_spec : ∀ {m : ℕ} (pos : Fin m → Fin (t + p)) (c : Fin m → Option (Fin (t + p))),
    StrictMono pos → (∀ i, t ≤ (pos i).val) → (∀ i a, c i = some a → a < pos i) →
    ∀ l : Fin t, ((∀ i, c i ≠ some (Fin.castAdd p l)) →
        jmPerm pos c (Fin.castAdd p l) = Fin.castAdd p l) ∧
      ((∃ i, c i = some (Fin.castAdd p l)) → ∃ j, jmPerm pos c (Fin.castAdd p l) = pos j)
  | 0, pos, c, _, _, _, l => by simp [jmPerm]
  | m + 1, pos, c, hmono, hpos, hc, l => by
    have ih := jmPerm_spec (fun i => pos i.succ) (fun i => c i.succ)
      (hmono.comp (Fin.strictMono_succ)) (fun i => hpos _) (fun i a h => hc _ a h) l
    have hπ : jmPerm pos c =
        jmSwap (pos 0) (c 0) * jmPerm (fun i => pos i.succ) (fun i => c i.succ) := by
      simp [jmPerm, List.ofFn_succ]
    have hL : ∀ i, Fin.castAdd p l ≠ pos i := fun i h => by
      have h1 := hpos i
      have h2 := congrArg Fin.val h
      rw [Fin.val_castAdd] at h2
      omega
    rw [hπ, Perm.mul_apply]
    constructor
    · intro hnone
      rw [ih.1 (fun i => hnone i.succ)]
      cases h0 : c 0 with
      | none => simp [jmSwap]
      | some a =>
        simp only [jmSwap, Option.elim_some]
        refine swap_apply_of_ne_of_ne ?_ (hL 0)
        intro h
        exact hnone 0 (h0.trans (by rw [h]))
    · rintro ⟨i, hi⟩
      by_cases htail : ∃ i, c (Fin.succ i) = some (Fin.castAdd p l)
      · obtain ⟨j, hj⟩ := ih.2 htail
        refine ⟨j.succ, ?_⟩
        rw [hj]
        cases h0 : c 0 with
        | none => simp [jmSwap]
        | some a =>
          simp only [jmSwap, Option.elim_some]
          have h1 : a < pos 0 := hc 0 a h0
          have h2 : pos 0 < pos j.succ := hmono (Fin.succ_pos j)
          exact swap_apply_of_ne_of_ne (ne_of_gt (h1.trans h2)) (ne_of_gt h2)
      · simp only [not_exists] at htail
        rw [ih.1 htail]
        refine ⟨0, ?_⟩
        have h0 : c 0 = some (Fin.castAdd p l) := by
          cases i using Fin.cases with
          | zero => exact hi
          | succ i => exact absurd hi (htail i)
        rw [h0]
        simp [jmSwap]

theorem movesLeftInto_jmPerm {z : ℂ} {c : Fin p → Option (Fin (t + p))}
    (hc : (∏ i : Fin p, jmWeight z (t + i) (c i)) ≠ 0) :
    MovesLeftInto (leftUsed c) (jmPerm (Fin.natAdd t) c) := by
  have hc' : ∀ i a, c i = some a → a < Fin.natAdd t i := by
    intro i a h
    have := Finset.prod_ne_zero_iff.1 hc i (Finset.mem_univ _)
    rw [h] at this
    simp only [jmWeight, Option.elim_some] at this
    rw [Fin.lt_def, Fin.val_natAdd]
    by_contra h'
    exact this (ite_eq_right_iff.2 fun h'' => absurd h'' h')
  intro l
  have := jmPerm_spec (Fin.natAdd t) c (Fin.strictMono_natAdd t) (fun i => by simp) hc' l
  refine ⟨fun hl => this.1 ?_, fun hl => ?_⟩
  · intro i hi
    exact hl (by simp only [leftUsed, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hi⟩)
  · obtain ⟨j, hj⟩ := this.2 (by simpa [leftUsed] using hl)
    rw [hj]
    simp

/-! ### Matching permutations -/

/-- A product of disjoint transpositions `(g_i, t + h_i)` across the cut. -/
theorem swapProd_spec : ∀ {k : ℕ} (g : Fin k → Fin t) (h : Fin k → Fin p),
    Function.Injective g → Function.Injective h →
    (∀ l, (∀ i, g i ≠ l) →
      (List.ofFn fun i => swap (Fin.castAdd p (g i)) (Fin.natAdd t (h i))).prod (Fin.castAdd p l) =
        Fin.castAdd p l) ∧
    (∀ i, (List.ofFn fun i => swap (Fin.castAdd p (g i)) (Fin.natAdd t (h i))).prod
      (Fin.castAdd p (g i)) = Fin.natAdd t (h i))
  | 0, g, h, _, _ => by simp
  | k + 1, g, h, hg, hh => by
    have ih := swapProd_spec (fun i => g i.succ) (fun i => h i.succ)
      (hg.comp (Fin.succ_injective _)) (hh.comp (Fin.succ_injective _))
    have hne : ∀ (a : Fin t) (b : Fin p), Fin.castAdd p a ≠ Fin.natAdd t b := fun a b hab => by
      have := congrArg Fin.val hab
      rw [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp only [List.ofFn_succ, List.prod_cons, Perm.mul_apply]
    constructor
    · intro l hl
      rw [ih.1 l (fun i => hl i.succ)]
      refine swap_apply_of_ne_of_ne ?_ (hne _ _)
      intro h'
      exact hl 0 (Fin.castAdd_injective _ _ h').symm
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [ih.1 (g 0) (fun i h' => Fin.succ_ne_zero i (hg h')), swap_apply_left]
      | succ i =>
        rw [ih.2 i]
        refine swap_apply_of_ne_of_ne (hne _ _).symm ?_
        intro h'
        exact Fin.succ_ne_zero i (hh (Fin.natAdd_injective _ _ h'))

/-- The matching permutation swapping the `i`-th smallest element of `K ⊆ Fin t` with the right
position `t + h i`, for an injection `h : Fin #K ↪ Fin p`. Every permutation of `Fin (t + p)` that
is a product of `#K` disjoint transpositions across the cut, with left ends `K`, is `matchPerm K h`
for exactly one `h`. -/
@[expose] def matchPerm (K : Finset (Fin t)) (h : Fin K.card ↪ Fin p) : Perm (Fin (t + p)) :=
  (List.ofFn fun i => swap (Fin.castAdd p (K.orderEmbOfFin rfl i)) (Fin.natAdd t (h i))).prod

theorem movesLeftInto_matchPerm (K : Finset (Fin t)) (h : Fin K.card ↪ Fin p) :
    MovesLeftInto K (matchPerm K h) := by
  have hs := swapProd_spec (t := t) (p := p) (K.orderEmbOfFin rfl) h
    (K.orderEmbOfFin rfl).injective h.injective
  intro l
  refine ⟨fun hl => hs.1 l fun i hi => hl (hi ▸ K.orderEmbOfFin_mem rfl i), fun hl => ?_⟩
  have : l ∈ Set.range (K.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hl
  obtain ⟨i, rfl⟩ := this
  rw [matchPerm, hs.2 i, Fin.val_natAdd]
  omega

/-- Distinct pairs `(K, h)` give distinct matching permutations, so `matchingAvg` below is the
uniform average over `C(t,k) p^{\underline k}` distinct permutations. -/
theorem matchPerm_injective :
    Function.Injective fun x : (Σ K : Finset (Fin t), Fin K.card ↪ Fin p) =>
      matchPerm x.1 x.2 := by
  rintro ⟨K, h⟩ ⟨K', h'⟩ heq
  simp only at heq
  have hmem : ∀ (K : Finset (Fin t)) (h : Fin K.card ↪ Fin p) (l : Fin t),
      l ∈ K ↔ matchPerm K h (Fin.castAdd p l) ≠ Fin.castAdd p l := by
    intro K h l
    constructor
    · intro hl he
      have := (movesLeftInto_matchPerm K h l).2 hl
      rw [he, Fin.val_castAdd] at this
      exact absurd this (not_le.2 l.isLt)
    · intro hne
      by_contra hl
      exact hne ((movesLeftInto_matchPerm K h l).1 hl)
  have hK : K = K' := by
    ext l
    rw [hmem K h, hmem K' h', heq]
  subst hK
  have hh : h = h' := by
    ext i
    have h1 := (swapProd_spec (t := t) (p := p) (K.orderEmbOfFin rfl) h
      (K.orderEmbOfFin rfl).injective h.injective).2 i
    have h2 := (swapProd_spec (t := t) (p := p) (K.orderEmbOfFin rfl) h'
      (K.orderEmbOfFin rfl).injective h'.injective).2 i
    change matchPerm K h _ = _ at h1
    change matchPerm K h' _ = _ at h2
    rw [heq, h2] at h1
    exact congrArg Fin.val (Fin.natAdd_injective _ _ h1.symm)
  subst hh
  rfl

/-- The common compression `e_p π e_p` of all permutations `π` moving exactly the positions `K` of
the left block into the right block (`0` if `#K > p`, when there are none). -/
@[expose] noncomputable def compressedClass (t p : ℕ) (K : Finset (Fin t)) :
    MonoidAlgebra ℂ (Perm (Fin (t + p))) :=
  if hK : K.card ≤ p then
    symIdemRight t p * single (matchPerm K (Fin.castLEEmb hK)) 1 * symIdemRight t p
  else 0

theorem compress_eq_compressedClass {K : Finset (Fin t)} {π : Perm (Fin (t + p))}
    (h : MovesLeftInto K π) :
    symIdemRight t p * single π 1 * symIdemRight t p = compressedClass t p K := by
  rw [compressedClass]
  split_ifs with hK
  · exact symIdemRight_mul_single_mul_eq h (movesLeftInto_matchPerm _ _)
  · exact absurd (card_le_of_movesLeftInto h) hK

/-! ### Counting the choices with a given set of left positions -/

/-- `choiceCount z m k = m^{\underline k} (z + k)^{\overline{m - k}}`, the weighted number of
choices from `m` Jucys–Murphy factors that use exactly a given `k`-set of left positions. -/
@[expose] noncomputable def choiceCount (z : ℂ) (m k : ℕ) : ℂ :=
  (m.descFactorial k : ℂ) * ∏ i ∈ Finset.Ico k m, (z + i)

theorem choiceCount_succ (z : ℂ) (m k : ℕ) :
    choiceCount z (m + 1) k = (z + m + k) * choiceCount z m k + k * choiceCount z m (k - 1) := by
  rcases k with _ | j
  · simp only [choiceCount, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero,
      zero_mul]
    rw [Finset.prod_Ico_succ_top (Nat.zero_le m), mul_comm]
  · simp only [choiceCount, Nat.add_sub_cancel]
    rcases lt_trichotomy j m with hj | rfl | hj
    · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Finset.prod_Ico_succ_top hj,
        Finset.prod_eq_prod_Ico_succ_bot hj]
      push_cast [Nat.cast_sub hj.le]
      ring
    · rw [Nat.descFactorial_self, Nat.descFactorial_of_lt (Nat.lt_succ_self j),
        Nat.descFactorial_self, Finset.Ico_self, Finset.Ico_self, Finset.prod_empty,
        Nat.factorial_succ]
      push_cast
      ring
    · rw [Nat.descFactorial_of_lt (by omega : m + 1 < j + 1), Nat.descFactorial_of_lt hj,
        Nat.descFactorial_of_lt (by omega : m < j + 1)]
      simp

/-- The weighted number of choices from the first `m` factors `z + J_t, …, z + J_{t+m-1}` that use
exactly the left positions `K`. -/
@[expose] noncomputable def choiceSum (t p : ℕ) (z : ℂ) (m : ℕ) (K : Finset (Fin t)) : ℂ :=
  ∑ c : Fin m → Option (Fin (t + p)),
    (∏ i : Fin m, jmWeight z (t + i) (c i)) * if leftUsed c = K then 1 else 0

theorem sum_snoc {α M : Type*} [Fintype α] [AddCommMonoid M] {m : ℕ}
    (F : (Fin (m + 1) → α) → M) :
    ∑ c, F c = ∑ c : Fin m → α, ∑ x : α, F (Fin.snoc c x) := by
  rw [← (Fin.snocEquiv fun _ => α).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem mem_leftUsed_snoc {m : ℕ} (c : Fin m → Option (Fin (t + p))) (x : Option (Fin (t + p)))
    (l : Fin t) :
    l ∈ leftUsed (Fin.snoc c x : Fin (m + 1) → Option (Fin (t + p))) ↔
      l ∈ leftUsed c ∨ x = some (Fin.castAdd p l) := by
  simp [leftUsed, Fin.exists_fin_succ']

theorem ite_insert_eq (S K : Finset (Fin t)) (l : Fin t) :
    (if insert l S = K then (1 : ℂ) else 0) =
      if l ∈ K then (if S = K then 1 else 0) + (if S = K.erase l then 1 else 0) else 0 := by
  by_cases hl : l ∈ K
  · rw [ite_eq_left hl]
    by_cases hS : S = K
    · subst hS
      rw [ite_eq_left (Finset.insert_eq_of_mem hl), ite_eq_left rfl,
        ite_eq_right (fun h : S = S.erase l => Finset.notMem_erase l S (by rw [← h]; exact hl)),
        add_zero]
    · by_cases hS' : S = K.erase l
      · subst hS'
        rw [ite_eq_left (Finset.insert_erase hl), ite_eq_right hS, ite_eq_left rfl, zero_add]
      · rw [ite_eq_right hS, ite_eq_right hS', add_zero, ite_eq_right]
        intro h
        by_cases hlS : l ∈ S
        · exact hS ((Finset.insert_eq_of_mem hlS).symm.trans h)
        · exact hS' (by rw [← h, Finset.erase_insert hlS])
  · rw [ite_eq_right hl, ite_eq_right]
    intro h
    exact hl (h ▸ Finset.mem_insert_self l S)

theorem sum_jmWeight_snoc {m : ℕ} (hm : m < p) (z : ℂ) (c : Fin m → Option (Fin (t + p)))
    (K : Finset (Fin t)) :
    ∑ x : Option (Fin (t + p)), jmWeight z (t + m) x *
        (if leftUsed (Fin.snoc c x : Fin (m + 1) → Option (Fin (t + p))) = K then 1 else 0) =
      (z + m) * (if leftUsed c = K then 1 else 0) +
        ∑ l : Fin t, if insert l (leftUsed c) = K then 1 else 0 := by
  have hnone : leftUsed (Fin.snoc c none : Fin (m + 1) → Option (Fin (t + p))) = leftUsed c := by
    ext l
    simp [mem_leftUsed_snoc]
  have hL : ∀ l : Fin t, leftUsed (Fin.snoc c (some (Fin.castAdd p l)) :
      Fin (m + 1) → Option (Fin (t + p))) = insert l (leftUsed c) := by
    intro l
    ext l'
    rw [mem_leftUsed_snoc, Finset.mem_insert, Option.some_inj]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (Fin.castAdd_injective _ _ h.symm)
    · rintro (h | h)
      · exact Or.inr (h ▸ rfl)
      · exact Or.inl h
  have hR : ∀ r : Fin p, leftUsed (Fin.snoc c (some (Fin.natAdd t r)) :
      Fin (m + 1) → Option (Fin (t + p))) = leftUsed c := by
    intro r
    ext l'
    rw [mem_leftUsed_snoc, Option.some_inj]
    have : Fin.natAdd t r ≠ Fin.castAdd p l' := fun h => by
      have := congrArg Fin.val h
      rw [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp [this]
  rw [Fintype.sum_option, Fin.sum_univ_add, hnone]
  simp only [jmWeight, Option.elim_none, Option.elim_some, hL, hR, Fin.val_castAdd, Fin.val_natAdd]
  have h1 : ∀ l : Fin t, (l : ℕ) < t + m := fun l => by omega
  have hcount : (∑ i : Fin p, if (i : ℕ) < m then (1 : ℂ) else 0) = m := by
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hm.le]
  simp only [h1, ite_true, one_mul, add_lt_add_iff_left]
  rw [← Finset.sum_mul, hcount]
  ring

theorem choiceSum_succ {m : ℕ} (hm : m < p) (z : ℂ) (K : Finset (Fin t)) :
    choiceSum t p z (m + 1) K =
      (z + m + K.card) * choiceSum t p z m K + ∑ l ∈ K, choiceSum t p z m (K.erase l) := by
  rw [choiceSum, sum_snoc]
  have hprod : ∀ (c : Fin m → Option (Fin (t + p))) (x : Option (Fin (t + p))),
      (∏ i : Fin (m + 1), jmWeight z (t + i)
        ((Fin.snoc c x : Fin (m + 1) → Option (Fin (t + p))) i)) =
        (∏ i : Fin m, jmWeight z (t + i) (c i)) * jmWeight z (t + m) x := by
    intro c x
    rw [Fin.prod_univ_castSucc]
    simp
  have hR : (z + m + K.card) * choiceSum t p z m K + ∑ l ∈ K, choiceSum t p z m (K.erase l) =
      ∑ c : Fin m → Option (Fin (t + p)), (∏ i : Fin m, jmWeight z (t + i) (c i)) *
        ((z + m + K.card) * (if leftUsed c = K then 1 else 0) +
          ∑ l ∈ K, if leftUsed c = K.erase l then 1 else 0) := by
    simp only [choiceSum, Finset.mul_sum]
    rw [Finset.sum_comm (s := K), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    ring
  simp_rw [hprod, mul_assoc, ← Finset.mul_sum, sum_jmWeight_snoc hm, ite_insert_eq]
  rw [hR]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  ring

theorem choiceSum_eq (z : ℂ) : ∀ m ≤ p, ∀ K : Finset (Fin t),
    choiceSum t p z m K = choiceCount z m K.card
  | 0, _, K => by
    rw [choiceSum, Fintype.sum_unique, Fin.prod_univ_zero, one_mul, choiceCount]
    have : ∀ c : Fin 0 → Option (Fin (t + p)), leftUsed c = ∅ := by
      intro c
      ext l
      simp [leftUsed]
    rw [this]
    rcases K.eq_empty_or_nonempty with rfl | hK
    · simp
    · rw [ite_eq_right (fun h => hK.ne_empty h.symm), Nat.descFactorial_of_lt hK.card_pos]
      simp
  | m + 1, hm, K => by
    rw [choiceSum_succ hm, choiceCount_succ]
    rw [choiceSum_eq z m (Nat.le_of_succ_le hm) K]
    congr 1
    rw [Finset.sum_congr rfl fun l hl => by
      rw [choiceSum_eq z m (Nat.le_of_succ_le hm), Finset.card_erase_of_mem hl],
      Finset.sum_const, nsmul_eq_mul]

/-! ### The compressed identity -/

/-- `e_p ∏_j (z + J_j) e_p` as a combination of the classes `e_p π_K e_p`. -/
theorem symIdemRight_mul_jmProd_mul_symIdemRight_eq_sum (z : ℂ) :
    symIdemRight t p * jmProd t p z * symIdemRight t p =
      ∑ K : Finset (Fin t), choiceCount z p K.card • compressedClass t p K := by
  rw [jmProd_eq_sum, Finset.mul_sum, Finset.sum_mul]
  simp_rw [mul_smul_comm, smul_mul_assoc]
  rw [← Finset.sum_fiberwise_of_maps_to (g := leftUsed) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hterm : ∀ c ∈ Finset.univ.filter (fun c : Fin p → Option (Fin (t + p)) => leftUsed c = K),
      (∏ i : Fin p, jmWeight z (t + i) (c i)) •
          (symIdemRight t p * single (jmPerm (Fin.natAdd t) c) 1 * symIdemRight t p) =
        (∏ i : Fin p, jmWeight z (t + i) (c i)) • compressedClass t p K := by
    intro c hc
    by_cases hW : (∏ i : Fin p, jmWeight z (t + i) (c i)) = 0
    · rw [hW, zero_smul, zero_smul]
    · rw [compress_eq_compressedClass (K := K)
        (by rw [← (Finset.mem_filter.1 hc).2]; exact movesLeftInto_jmPerm hW)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← choiceSum_eq z p le_rfl, choiceSum]
  congr 1
  rw [Finset.sum_filter]
  simp only [mul_ite, mul_one, mul_zero]

/-- The sum `∑_M π_M` over all `k`-matchings across the cut, each written once as
`matchPerm K h`. -/
@[expose] noncomputable def matchingSum (t p k : ℕ) : MonoidAlgebra ℂ (Perm (Fin (t + p))) :=
  ∑ K ∈ Finset.powersetCard k (Finset.univ : Finset (Fin t)),
    ∑ h : Fin K.card ↪ Fin p, single (matchPerm K h) 1

/-- The `k`-matching average `E_k`: the uniform average of the `C(t,k) p^{\underline k}`
permutations that swap `k` positions of the left block `Fin t` with `k` positions of the right
block, by disjoint transpositions. -/
@[expose] noncomputable def matchingAvg (t p k : ℕ) : MonoidAlgebra ℂ (Perm (Fin (t + p))) :=
  ((t.choose k * p.descFactorial k : ℕ) : ℂ)⁻¹ • matchingSum t p k

theorem symIdemRight_mul_matchingSum_mul_symIdemRight (k : ℕ) :
    symIdemRight t p * matchingSum t p k * symIdemRight t p =
      ∑ K ∈ Finset.powersetCard k (Finset.univ : Finset (Fin t)),
        (p.descFactorial k : ℂ) • compressedClass t p K := by
  rw [matchingSum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun K hK => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun h _ => compress_eq_compressedClass (movesLeftInto_matchPerm K h),
    Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, (Finset.mem_powersetCard_univ.1 hK), Nat.cast_smul_eq_nsmul]

/-- **Compressed Jucys–Murphy identity, polynomial form**. In `ℂ[S_{t+p}]`,
with `e_p` the right symmetrizer and `E_k` the `k`-matching average,
`e_p ∏_{j=t}^{t+p-1} (z + J_j) e_p =
 ∑_k (z + k)^{\overline{p-k}} C(t,k) p^{\underline k} e_p E_k e_p`
for every `z ∈ ℂ`. -/
theorem symIdemRight_mul_jmProd_mul_symIdemRight (z : ℂ) :
    symIdemRight t p * jmProd t p z * symIdemRight t p =
      ∑ k ∈ Finset.range (min t p + 1),
        ((∏ i ∈ Finset.Ico k p, (z + i)) * (t.choose k * p.descFactorial k : ℂ)) •
          (symIdemRight t p * matchingAvg t p k * symIdemRight t p) := by
  rw [symIdemRight_mul_jmProd_mul_symIdemRight_eq_sum]
  have hRHS : ∀ k ∈ Finset.range (min t p + 1),
      ((∏ i ∈ Finset.Ico k p, (z + i)) * (t.choose k * p.descFactorial k : ℂ)) •
          (symIdemRight t p * matchingAvg t p k * symIdemRight t p) =
        ∑ K ∈ Finset.powersetCard k (Finset.univ : Finset (Fin t)),
          choiceCount z p K.card • compressedClass t p K := by
    intro k hk
    have hk' : k ≤ t ∧ k ≤ p := by
      have := Finset.mem_range.1 hk
      omega
    have hN : ((t.choose k * p.descFactorial k : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact mul_ne_zero (Nat.choose_pos hk'.1).ne'
        (Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 hk'.2))
    rw [matchingAvg, mul_smul_comm, smul_mul_assoc, smul_smul,
      symIdemRight_mul_matchingSum_mul_symIdemRight, Finset.smul_sum]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [smul_smul, Finset.mem_powersetCard_univ.1 hK, choiceCount]
    congr 1
    push_cast at hN ⊢
    have hC : (t.choose k : ℂ) ≠ 0 := left_ne_zero_of_mul hN
    have hD : (p.descFactorial k : ℂ) ≠ 0 := right_ne_zero_of_mul hN
    field_simp
  rw [Finset.sum_congr rfl hRHS]
  have hsub : Finset.range (min t p + 1) ⊆ Finset.range (t + 1) :=
    Finset.range_subset_range.2 (by omega)
  rw [Finset.sum_subset hsub ?_]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (t + 1))
      (fun K _ => Finset.mem_range.2 (Nat.lt_succ_of_le (card_finset_fin_le K)))]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext K
    simp
  · intro k hk hk'
    have hkp : p < k := by
      have := Finset.mem_range.1 hk
      have := Finset.mem_range.2.mt hk'
      omega
    refine Finset.sum_eq_zero fun K hK => ?_
    rw [Finset.mem_powersetCard_univ.1 hK, choiceCount, Nat.descFactorial_of_lt hkp]
    simp

/-- **Compressed Jucys–Murphy identity**:
`e_p ∏_{j=t}^{t+p-1} (z + J_j) e_p = z^{\overline p} e_p F_z e_p` with
`F_z = ∑_{k ≤ min(t,p)} C(t,k) p^{\underline k} / z^{\overline k} · E_k`, for every `z ∈ ℂ` that is
not one of the poles `0, -1, …, -(p-1)`. -/
theorem compressed_jucysMurphy (z : ℂ) (hz : ∀ i < p, z + i ≠ 0) :
    symIdemRight t p * jmProd t p z * symIdemRight t p =
      (∏ i ∈ Finset.range p, (z + i)) • (symIdemRight t p *
        (∑ k ∈ Finset.range (min t p + 1),
          ((t.choose k * p.descFactorial k : ℂ) / ∏ i ∈ Finset.range k, (z + i)) •
            matchingAvg t p k) * symIdemRight t p) := by
  rw [symIdemRight_mul_jmProd_mul_symIdemRight, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkp : k ≤ p := by
    have := Finset.mem_range.1 hk
    omega
  rw [mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  have hQ : ∏ i ∈ Finset.range k, (z + i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => hz i (by have := Finset.mem_range.1 hi; omega)
  rw [← Finset.prod_range_mul_prod_Ico _ hkp]
  field_simp

end CompressedJucysMurphy

/-! ### Column positivity of the matching averages -/

section MatchingPositivity

open scoped ComplexOrder
open Matrix

variable {t p d : ℕ}

/-- The right ends of the disjoint transpositions `(g_i, t + h_i)`. -/
theorem swapProd_spec_right : ∀ {k : ℕ} (g : Fin k → Fin t) (h : Fin k → Fin p),
    Function.Injective g → Function.Injective h →
    (∀ r, (∀ i, h i ≠ r) →
      (List.ofFn fun i => swap (Fin.castAdd p (g i)) (Fin.natAdd t (h i))).prod (Fin.natAdd t r) =
        Fin.natAdd t r) ∧
    (∀ i, (List.ofFn fun i => swap (Fin.castAdd p (g i)) (Fin.natAdd t (h i))).prod
      (Fin.natAdd t (h i)) = Fin.castAdd p (g i))
  | 0, g, h, _, _ => by simp
  | k + 1, g, h, hg, hh => by
    have ih := swapProd_spec_right (fun i => g i.succ) (fun i => h i.succ)
      (hg.comp (Fin.succ_injective _)) (hh.comp (Fin.succ_injective _))
    have hne : ∀ (a : Fin t) (b : Fin p), Fin.castAdd p a ≠ Fin.natAdd t b := fun a b hab => by
      have := congrArg Fin.val hab
      rw [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp only [List.ofFn_succ, List.prod_cons, Perm.mul_apply]
    constructor
    · intro r hr
      rw [ih.1 r (fun i => hr i.succ)]
      refine swap_apply_of_ne_of_ne (hne _ _).symm ?_
      intro h'
      exact hr 0 (Fin.natAdd_injective _ _ h').symm
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [ih.1 (h 0) (fun i h' => Fin.succ_ne_zero i (hh h')), swap_apply_right]
      | succ i =>
        rw [ih.2 i]
        refine swap_apply_of_ne_of_ne ?_ (hne _ _)
        intro h'
        exact Fin.succ_ne_zero i (hg (Fin.castAdd_injective _ _ h'))

/-- **Column positivity for one matching**. For a product tensor `X = u ⊗ w` across
the cut `Fin (t + p) = Fin t ⊔ Fin p`, and a matching permutation `π = matchPerm K h`, the overlap
`⟨X, π X⟩ = ∑_f \overline{X(f)} X(f ∘ π)` is a nonnegative real number: it is a sum of squared
moduli (`sum_star_mul_partialSwap_eq_sum_norm_sq`). -/
theorem sum_star_mul_comp_matchPerm_nonneg (u : (Fin t → Fin d) → ℂ) (w : (Fin p → Fin d) → ℂ)
    (K : Finset (Fin t)) (h : Fin K.card ↪ Fin p) :
    0 ≤ ∑ f : Fin (t + p) → Fin d,
      star (u (f ∘ Fin.castAdd p) * w (f ∘ Fin.natAdd t)) *
        (u (f ∘ matchPerm K h ∘ Fin.castAdd p) * w (f ∘ matchPerm K h ∘ Fin.natAdd t)) := by
  classical
  set g := K.orderEmbOfFin rfl
  have hsL := swapProd_spec (t := t) (p := p) g h g.injective h.injective
  have hsR := swapProd_spec_right (t := t) (p := p) g h g.injective h.injective
  have hgK : ∀ i, g i ∈ K := fun i => K.orderEmbOfFin_mem rfl i
  have hrange : ∀ l ∈ K, ∃ i, g i = l := fun l hl => by
    have : l ∈ Set.range g := by
      rw [Finset.range_orderEmbOfFin]
      exact hl
    exact this
  -- position equivalences
  let PL : Fin K.card ⊕ {l : Fin t // l ∉ K} → Fin t := Sum.elim g Subtype.val
  let PR : Fin K.card ⊕ {r : Fin p // r ∉ Set.range h} → Fin p := Sum.elim h Subtype.val
  have hPL : Function.Bijective PL := by
    constructor
    · rintro (i | ⟨l, hl⟩) (j | ⟨l', hl'⟩) hij <;> simp only [PL, Sum.elim_inl, Sum.elim_inr] at hij
      · exact congrArg Sum.inl (g.injective hij)
      · exact absurd (hij ▸ hgK i) hl'
      · exact absurd (hij ▸ hgK j) hl
      · exact congrArg Sum.inr (Subtype.ext hij)
    · intro l
      by_cases hl : l ∈ K
      · obtain ⟨i, rfl⟩ := hrange l hl
        exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨l, hl⟩, rfl⟩
  have hPR : Function.Bijective PR := by
    constructor
    · rintro (i | ⟨r, hr⟩) (j | ⟨r', hr'⟩) hij <;> simp only [PR, Sum.elim_inl, Sum.elim_inr] at hij
      · exact congrArg Sum.inl (h.injective hij)
      · exact absurd ⟨i, hij⟩ hr'
      · exact absurd ⟨j, hij.symm⟩ hr
      · exact congrArg Sum.inr (Subtype.ext hij)
    · intro r
      by_cases hr : r ∈ Set.range h
      · obtain ⟨i, rfl⟩ := hr
        exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨r, hr⟩, rfl⟩
  let eL := Equiv.ofBijective PL hPL
  let eR := Equiv.ofBijective PR hPR
  let P := (Equiv.sumCongr eL eR).trans finSumFinEquiv
  have hPsymmL : ∀ a, P.symm (Fin.castAdd p a) = Sum.inl (eL.symm a) := fun a => by
    simp [P]
  have hPsymmR : ∀ b, P.symm (Fin.natAdd t b) = Sum.inr (eR.symm b) := fun b => by
    simp [P]
  have heLg : ∀ i, eL.symm (g i) = Sum.inl i := fun i => by
    rw [Equiv.symm_apply_eq]
    rfl
  have heRh : ∀ i, eR.symm (h i) = Sum.inl i := fun i => by
    rw [Equiv.symm_apply_eq]
    rfl
  have heL : ∀ (l : Fin t) (hl : l ∉ K), eL.symm l = Sum.inr ⟨l, hl⟩ := fun l hl => by
    rw [Equiv.symm_apply_eq]
    rfl
  have heR : ∀ (r : Fin p) (hr : r ∉ Set.range h), eR.symm r = Sum.inr ⟨r, hr⟩ := fun r hr => by
    rw [Equiv.symm_apply_eq]
    rfl
  -- the reindexing of tensor positions
  let Φ : ((Fin K.card → Fin d) × ({l : Fin t // l ∉ K} → Fin d)) ×
      ((Fin K.card → Fin d) × ({r : Fin p // r ∉ Set.range h} → Fin d)) → (Fin (t + p) → Fin d) :=
    fun z q => Sum.elim (Sum.elim z.1.1 z.1.2) (Sum.elim z.2.1 z.2.2) (P.symm q)
  let E : ((Fin K.card → Fin d) × ({l : Fin t // l ∉ K} → Fin d)) ×
      ((Fin K.card → Fin d) × ({r : Fin p // r ∉ Set.range h} → Fin d)) ≃ (Fin (t + p) → Fin d) :=
    { toFun := Φ
      invFun := fun f => ((fun i => f (P (Sum.inl (Sum.inl i))),
          fun l => f (P (Sum.inl (Sum.inr l)))),
        (fun i => f (P (Sum.inr (Sum.inl i))), fun r => f (P (Sum.inr (Sum.inr r)))))
      left_inv := fun z => by simp [Φ]
      right_inv := fun f => by
        funext q
        obtain ⟨s, rfl⟩ := P.surjective q
        rcases s with (s | s) | (s | s) <;> simp [Φ] }
  rw [← E.sum_comp]
  -- the four parts of the overlap
  have hU : ∀ z, (E z) ∘ Fin.castAdd p = fun a => Sum.elim z.1.1 z.1.2 (eL.symm a) := by
    intro z
    funext a
    simp only [E, Φ, Equiv.coe_fn_mk, Function.comp_apply, hPsymmL, Sum.elim_inl]
  have hW : ∀ z, (E z) ∘ Fin.natAdd t = fun b => Sum.elim z.2.1 z.2.2 (eR.symm b) := by
    intro z
    funext b
    simp only [E, Φ, Equiv.coe_fn_mk, Function.comp_apply, hPsymmR, Sum.elim_inr]
  have hU' : ∀ z, (E z) ∘ matchPerm K h ∘ Fin.castAdd p =
      fun a => Sum.elim z.2.1 z.1.2 (eL.symm a) := by
    intro z
    funext a
    obtain ⟨s, rfl⟩ := eL.surjective a
    rw [Equiv.symm_apply_apply]
    rcases s with i | ⟨l, hl⟩
    · have : matchPerm K h (Fin.castAdd p (g i)) = Fin.natAdd t (h i) := hsL.2 i
      simp only [E, Φ, Equiv.coe_fn_mk, Function.comp_apply, eL, Equiv.ofBijective_apply, PL,
        Sum.elim_inl]
      rw [this, hPsymmR, heRh]
      rfl
    · have : matchPerm K h (Fin.castAdd p l) = Fin.castAdd p l :=
        hsL.1 l fun i hi => hl (hi ▸ hgK i)
      simp only [E, Φ, Equiv.coe_fn_mk, Function.comp_apply, eL, Equiv.ofBijective_apply, PL,
        Sum.elim_inr]
      rw [this, hPsymmL, heL l hl]
      rfl
  have hW' : ∀ z, (E z) ∘ matchPerm K h ∘ Fin.natAdd t =
      fun b => Sum.elim z.1.1 z.2.2 (eR.symm b) := by
    intro z
    funext b
    obtain ⟨s, rfl⟩ := eR.surjective b
    rw [Equiv.symm_apply_apply]
    rcases s with i | ⟨r, hr⟩
    · have : matchPerm K h (Fin.natAdd t (h i)) = Fin.castAdd p (g i) := hsR.2 i
      simp only [E, Φ, Equiv.coe_fn_mk, Function.comp_apply, eR, Equiv.ofBijective_apply, PR,
        Sum.elim_inl]
      rw [this, hPsymmL, heLg]
      rfl
    · have : matchPerm K h (Fin.natAdd t r) = Fin.natAdd t r :=
        hsR.1 r fun i hi => hr ⟨i, hi⟩
      simp only [E, Φ, Equiv.coe_fn_mk, Function.comp_apply, eR, Equiv.ofBijective_apply, PR,
        Sum.elim_inr]
      rw [this, hPsymmR, heR r hr]
      rfl
  simp only [hU, hW, hU', hW']
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact sum_star_mul_partialSwap_nonneg
    (fun o x => u fun a => Sum.elim x o (eL.symm a))
    (fun y o' => w fun b => Sum.elim y o' (eR.symm b))

/-- The permutation matrices act on tensors by `(π X)(f) = X(f ∘ π)`. -/
theorem permTensorMat_mulVec_apply (σ : Perm (Fin (t + p))) (X : (Fin (t + p) → Fin d) → ℂ)
    (f : Fin (t + p) → Fin d) : (permTensorMat σ *ᵥ X) f = X (f ∘ σ) := by
  simp [Matrix.mulVec, dotProduct, permTensorMat_apply]

/-- **Column positivity of the matching averages**. For every product tensor
`X = u ⊗ w` across the cut `Fin (t + p) = Fin t ⊔ Fin p` (for instance the image of a product
tensor `v_1 ⊗ ⋯ ⊗ v_{t+p}` under a projector `Q_β ⊗ e_p` acting blockwise), the `k`-matching
average has a nonnegative expectation: `0 ≤ ⟨X, E_k X⟩`. -/
theorem star_dotProduct_tensorAction_matchingAvg_mulVec_nonneg (u : (Fin t → Fin d) → ℂ)
    (w : (Fin p → Fin d) → ℂ) (k : ℕ) :
    0 ≤ star (fun f : Fin (t + p) → Fin d => u (f ∘ Fin.castAdd p) * w (f ∘ Fin.natAdd t)) ⬝ᵥ
      (tensorAction (matchingAvg t p k) *ᵥ
        fun f : Fin (t + p) → Fin d => u (f ∘ Fin.castAdd p) * w (f ∘ Fin.natAdd t)) := by
  rw [matchingAvg, map_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, matchingSum, map_sum]
  simp_rw [map_sum, Matrix.sum_mulVec, dotProduct_sum, tensorAction_single, one_smul]
  refine mul_nonneg ?_ (Finset.sum_nonneg fun K _ => Finset.sum_nonneg fun h _ => ?_)
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (by positivity)
  · simp only [dotProduct, Pi.star_apply, permTensorMat_mulVec_apply]
    exact sum_star_mul_comp_matchPerm_nonneg u w K h

end MatchingPositivity

/-! ### The rectangle transfer in `paper/paper.tex` -/

section RectangleTransfer

/-- `InRectCone d D f`: `f` is a nonnegative combination of the rectangle-test polynomials
`F_{d', D - d'}` of total degree `D` with `d ≤ d' ≤ D`. -/
inductive InRectCone (d D : ℕ) : (ℝ → ℝ) → Prop
  | zero : InRectCone d D 0
  | gen {d' : ℕ} (h₁ : d ≤ d') (h₂ : d' ≤ D) : InRectCone d D (rectF d' (D - d'))
  | add {f g : ℝ → ℝ} : InRectCone d D f → InRectCone d D g → InRectCone d D (f + g)
  | smul {f : ℝ → ℝ} {c : ℝ} : 0 ≤ c → InRectCone d D f → InRectCone d D (c • f)

theorem InRectCone.of_eq {d D : ℕ} {f g : ℝ → ℝ} (hf : InRectCone d D f) (h : f = g) :
    InRectCone d D g := h ▸ hf

/-- Raising the degree with `(d + l + 1) F_{d,l} = F_{d+1,l} + F_{d,l+1}`. -/
theorem InRectCone.succ_degree {d D : ℕ} {f : ℝ → ℝ} (hf : InRectCone d D f) :
    InRectCone d (D + 1) f := by
  induction hf with
  | zero => exact .zero
  | @gen d' h₁ h₂ =>
    have hraise : rectF d' (D - d') = ((D : ℝ) + 1)⁻¹ •
        (rectF (d' + 1) (D + 1 - (d' + 1)) + rectF d' (D + 1 - d')) := by
      funext y
      have := rectF_degree_raise d' (D - d') y
      rw [show D + 1 - (d' + 1) = D - d' by omega, show D + 1 - d' = D - d' + 1 by omega]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [← this]
      have h5 : ((d' : ℝ) + ((D - d' : ℕ) : ℝ) + 1) = D + 1 := by
        push_cast [Nat.cast_sub h₂]
        ring
      rw [h5]
      field_simp
    rw [hraise]
    exact .smul (by positivity) (.add (.gen (by omega) (by omega)) (.gen h₁ (by omega)))
  | add _ _ ihf ihg => exact .add ihf ihg
  | smul hc _ ih => exact .smul hc ih

theorem InRectCone.mono_degree {d D D' : ℕ} (hD : D ≤ D') {f : ℝ → ℝ} (hf : InRectCone d D f) :
    InRectCone d D' f := by
  induction D', hD using Nat.le_induction with
  | base => exact hf
  | succ D' _ ih => exact ih.succ_degree

/-- A nonnegative combination of rectangle polynomials is nonnegative under every linear functional
that is nonnegative on the rectangle polynomials. -/
theorem InRectCone.map_nonneg {d D : ℕ} {f : ℝ → ℝ} (hf : InRectCone d D f)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (hL : ∀ d', d ≤ d' → d' ≤ D → 0 ≤ L (rectF d' (D - d'))) :
    0 ≤ L f := by
  induction hf with
  | zero => simp
  | gen h₁ h₂ => exact hL _ h₁ h₂
  | add _ _ ihf ihg => rw [map_add]; exact add_nonneg ihf ihg
  | smul hc _ ih => rw [map_smul, smul_eq_mul]; exact mul_nonneg hc ih

/-- The expansion in `paper/paper.tex`: if `e_j ≥ l + j + 1` for all `j < m`, then
`F_{d,l} ∏_{j<m} (y + e_j) - F_{d,l+m}` is a nonnegative combination of the `F_{d', d+l+m-d'}`,
`d' ≥ d`. -/
theorem rectF_mul_prod_sub_mem (d : ℕ) : ∀ (m l : ℕ) (e : ℕ → ℝ),
    (∀ j < m, (l : ℝ) + j + 1 ≤ e j) →
    InRectCone d (d + l + m)
      (fun y => rectF d l y * ∏ j ∈ Finset.range m, (y + e j) - rectF d (l + m) y)
  | 0, l, e, _ => InRectCone.zero.of_eq (by funext y; simp)
  | m + 1, l, e, he => by
    have he' : ∀ j < m, ((l + 1 : ℕ) : ℝ) + j + 1 ≤ e (j + 1) := fun j hj => by
      have := he (j + 1) (by omega)
      push_cast at this ⊢
      linarith
    have he'' : ∀ j < m, (l : ℝ) + j + 1 ≤ e (j + 1) := fun j hj => by
      have := he (j + 1) (by omega)
      push_cast at this
      linarith
    have ih1 := rectF_mul_prod_sub_mem d m (l + 1) (fun j => e (j + 1)) he'
    have ih2 := rectF_mul_prod_sub_mem d m l (fun j => e (j + 1)) he''
    have h0 : 0 ≤ e 0 - l - 1 := by
      have := he 0 (by omega)
      push_cast at this
      linarith
    have key : (fun y => rectF d l y * ∏ j ∈ Finset.range (m + 1), (y + e j) -
          rectF d (l + (m + 1)) y) =
        (fun y => rectF d (l + 1) y * ∏ j ∈ Finset.range m, (y + e (j + 1)) -
          rectF d (l + 1 + m) y) +
        (e 0 - l - 1) • ((fun y => rectF d l y * ∏ j ∈ Finset.range m, (y + e (j + 1)) -
          rectF d (l + m) y) + rectF d (d + l + m - d)) := by
      funext y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.prod_range_succ', show l + (m + 1) = l + 1 + m by omega,
        show d + l + m - d = l + m by omega]
      have := mul_risingProd_eq y (e 0) l
      simp only [rectF] at this ⊢
      linear_combination
        ((-1) ^ d * (∏ i ∈ Finset.range d, (y - i)) * ∏ j ∈ Finset.range m, (y + e (j + 1))) * this
    rw [key, show d + l + (m + 1) = d + (l + 1) + m by omega]
    refine .add ih1 (.smul h0 (.add ?_ ?_))
    · exact ih2.mono_degree (by omega)
    · exact (InRectCone.gen le_rfl (by omega)).mono_degree (by omega)

/-- **Rectangle transfer**. Let `c_0, …, c_{m-1}` be reals with
`c_j ≥ j + 1`. Then `Q(y) = (-1)^d y^{\underline d} ∏_{j<m} (y + c_j)` equals `F_{d,m}` plus a
nonnegative combination of the rectangle polynomials `F_{d', d+m-d'}` with `d' ≥ d`. -/
theorem rectTransfer (d m : ℕ) (c : ℕ → ℝ) (hc : ∀ j < m, (j : ℝ) + 1 ≤ c j) :
    InRectCone d (d + m) (fun y => (-1) ^ d * (∏ i ∈ Finset.range d, (y - i)) *
      ∏ j ∈ Finset.range m, (y + c j) - rectF d m y) := by
  have := rectF_mul_prod_sub_mem d m 0 c (fun j hj => by simpa using hc j hj)
  simp only [zero_add, add_zero] at this
  refine this.of_eq (funext fun y => ?_)
  simp [rectF]

/-- **Positivity from the rectangle tests**. If a linear functional `L` is nonnegative on
every rectangle polynomial `F_{d', d+m-d'}`, `d ≤ d' ≤ d + m`, then
`L[Q] ≥ L[F_{d,m}]` for the tail polynomial `Q` of `rectTransfer`; in particular `L[Q] > 0` as soon
as `L[F_{d,m}] > 0`. -/
theorem rectTransfer_map_ge (d m : ℕ) (c : ℕ → ℝ) (hc : ∀ j < m, (j : ℝ) + 1 ≤ c j)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ d', d ≤ d' → d' ≤ d + m → 0 ≤ L (rectF d' (d + m - d'))) :
    L (rectF d m) ≤ L (fun y => (-1) ^ d * (∏ i ∈ Finset.range d, (y - i)) *
      ∏ j ∈ Finset.range m, (y + c j)) := by
  have h := (rectTransfer d m c hc).map_nonneg L hL
  have hsub : (fun y : ℝ => (-1) ^ d * (∏ i ∈ Finset.range d, (y - i)) *
      ∏ j ∈ Finset.range m, (y + c j) - rectF d m y) =
      (fun y : ℝ => (-1) ^ d * (∏ i ∈ Finset.range d, (y - i)) *
        ∏ j ∈ Finset.range m, (y + c j)) - rectF d m := rfl
  rw [hsub, map_sub] at h
  linarith

end RectangleTransfer

end Lieb
