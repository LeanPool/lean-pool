/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.DerangementAndSpike
public import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.PieriWidthDrop
import Mathlib.Algebra.BigOperators.Field

/-!
# Weak peeling and height descent for normalized immanants

For a partition `p = (β, q)` whose smallest part `q` is below its height `h`, this file builds a
fixed convex combination of partitions of height `< h` that dominates `I_p(A)` for every positive
semidefinite `A` (`weak_peeling_immanant_le`).
As corollaries, a maximizer of `ν ↦ Re I_ν(A)` of least height has every row at least as long as its
height (`height_descent_of_minHeight_maximizer`), and such a maximizer of height at most `√n` exists
(`exists_boundedHeight_maximizer`).

The proof follows `paper/paper.tex`.

* `Coxeter`, `Seminormal` (first part): the seminormal representation of `S_n` on standard
  tableaux in the sign convention in `paper/paper.tex`, built from the Coxeter presentation.
* `GZ`, `Seminormal.repA_E`, `Seminormal.sum_coeff_mul_spechtChar`: the Gelfand–Tsetlin
  projections act diagonally, and traces give the irreducible characters.
* `Cone`: the cone inequality `∑_ν f^ν τ_ν(z) I_ν(A) ≥ 0` and positivity of the refined columns
  `q W q`.
* `Seminormal.stage`, `Seminormal.blockSwap_fibInd`, `Seminormal.col_trace`: the path
  recursion in `paper/paper.tex` evaluating the column traces through the kernel `Kh`.
* `Seminormal.Kh_pos`, `Seminormal.Kh_sign`, `Seminormal.Kh_append`: positivity of the kernel at
  old-row outputs in column-major order, its sign below the old set, and the stage expansion.
* `Seminormal.PeelData.Y`, `Seminormal.Kν_source`, `Seminormal.Kν_other`: the stage certificate and
  its sign pattern.
-/

@[expose] public section

section

open Equiv

namespace Lieb
namespace Coxeter

variable {G : Type*} [Group G]

/-- Coxeter relations of type `A_n` for a family `k : Fin n → G`. -/
def IsCoxA {n : ℕ} (k : Fin n → G) : Prop :=
  (∀ i : Fin n, k i * k i = 1) ∧
  (∀ i j : Fin n, i.val + 2 ≤ j.val → k i * k j = k j * k i) ∧
  (∀ i j : Fin n, j.val = i.val + 1 → k i * k j * k i = k j * k i * k j)

theorem IsCoxA.sq {n : ℕ} {k : Fin n → G} (h : IsCoxA k) (i : Fin n) : k i * k i = 1 := h.1 i

theorem IsCoxA.comm {n : ℕ} {k : Fin n → G} (h : IsCoxA k) (i j : Fin n) (hij : i.val + 2 ≤ j.val) :
    k i * k j = k j * k i := h.2.1 i j hij

theorem IsCoxA.braid {n : ℕ} {k : Fin n → G} (h : IsCoxA k) (i j : Fin n)
    (hij : j.val = i.val + 1) : k i * k j * k i = k j * k i * k j := h.2.2 i j hij

theorem IsCoxA.comm' {n : ℕ} {k : Fin n → G} (h : IsCoxA k) (i j : Fin n)
    (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) : k i * k j = k j * k i := by
  rcases hij with hij | hij
  · exact h.comm i j hij
  · exact (h.comm j i hij).symm

theorem IsCoxA.castSucc {n : ℕ} {k : Fin (n + 1) → G} (h : IsCoxA k) :
    IsCoxA (fun i : Fin n => k i.castSucc) :=
  ⟨fun i => h.sq i.castSucc, fun i j hij => h.comm i.castSucc j.castSucc hij,
    fun i j hij => h.braid i.castSucc j.castSucc hij⟩

theorem IsCoxA.inv_eq {n : ℕ} {k : Fin n → G} (h : IsCoxA k) (i : Fin n) : (k i)⁻¹ = k i :=
  inv_eq_of_mul_eq_one_right (h.sq i)

/-- `desc k s = k_n k_{n-1} ⋯ k_{n-s+1}`. -/
def desc {n : ℕ} (k : Fin (n + 1) → G) : ℕ → G
  | 0 => 1
  | s + 1 => desc k s * k ⟨n - s, by omega⟩

theorem desc_mul_comm {n : ℕ} {k : Fin (n + 1) → G} (h : IsCoxA k) :
    ∀ (s : ℕ) (i : Fin (n + 1)), i.val + 2 + s ≤ n + 1 → desc k s * k i = k i * desc k s
  | 0, i, _ => by simp [desc]
  | s + 1, i, hi => by
    rw [desc, mul_assoc, h.comm' _ _ (by simp only; omega), ← mul_assoc,
      desc_mul_comm h s i (by omega), mul_assoc]

theorem desc_mul_braid {n : ℕ} {k : Fin (n + 1) → G} (h : IsCoxA k) :
    ∀ (s : ℕ) (i : Fin (n + 1)) (_ : n + 2 ≤ i.val + s), s ≤ n + 1 →
      desc k s * k i = k ⟨i.val - 1, by omega⟩ * desc k s
  | 0, i, hi, _ => by omega
  | 1, i, hi, _ => by
    exfalso
    have := i.isLt
    omega
  | s + 2, i, hi, hs => by
    by_cases hcase : n - (s + 1) + 2 ≤ i.val
    · rw [desc, mul_assoc, h.comm' _ _ (by simp only; omega), ← mul_assoc,
        desc_mul_braid h (s + 1) i (by omega) (by omega), mul_assoc]
    · have hi' : i.val = n - s := by omega
      obtain ⟨iv, hiv⟩ := i
      simp only at hi'
      subst hi'
      set A : Fin (n + 1) := ⟨n - s, hiv⟩
      set B : Fin (n + 1) := ⟨n - (s + 1), by omega⟩
      have e1 : desc k (s + 2) = desc k s * k A * k B := by simp [desc, A, B]
      have hb : k B * k A * k B = k A * k B * k A := h.braid B A (by simp [A, B]; omega)
      have hcomm : desc k s * k B = k B * desc k s := desc_mul_comm h s B (by simp [B]; omega)
      change desc k (s + 2) * k A = k B * desc k (s + 2)
      rw [e1]
      calc desc k s * k A * k B * k A
          = desc k s * (k A * k B * k A) := by group
        _ = desc k s * (k B * k A * k B) := by rw [hb]
        _ = (desc k s * k B) * k A * k B := by group
        _ = k B * desc k s * k A * k B := by rw [hcomm]
        _ = k B * (desc k s * k A * k B) := by group

theorem step_mem {n : ℕ} {k : Fin (n + 1) → G} (h : IsCoxA k)
    (H' : Set G) (hH' : ∀ a ∈ H', ∀ (j : Fin (n + 1)), j.val < n → a * k j ∈ H')
    (a : G) (ha : a ∈ H') (s : ℕ) (hs : s ≤ n + 1) (i : Fin (n + 1)) :
    ∃ a' ∈ H', ∃ s' ≤ n + 1, a * desc k s * k i = a' * desc k s' := by
  by_cases c1 : i.val + 2 + s ≤ n + 1
  · refine ⟨a * k i, hH' a ha i (by omega), s, hs, ?_⟩
    rw [mul_assoc, mul_assoc, desc_mul_comm h s i c1]
  by_cases c2 : i.val + 1 + s = n + 1
  · refine ⟨a, ha, s + 1, by omega, ?_⟩
    rw [desc, mul_assoc]
    congr 3
    exact Fin.ext (show i.val = n - s by omega)
  by_cases c3 : i.val + s = n + 1
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine ⟨a, ha, s', by omega, ?_⟩
    rw [desc, mul_assoc, mul_assoc]
    have : (⟨n - s', by omega⟩ : Fin (n + 1)) = i := Fin.ext (show n - s' = i.val by omega)
    rw [this, h.sq, mul_one]
  · have hbr := desc_mul_braid h s i (by omega) hs
    refine ⟨a * k ⟨i.val - 1, by omega⟩, hH' a ha _ (by simp only; omega), s, hs, ?_⟩
    rw [mul_assoc, mul_assoc, hbr]

/-- The subgroup generated by a family satisfying the Coxeter relations of type `A_n` has at most
`(n+1)!` elements. -/
theorem closure_finite_card {n : ℕ} (k : Fin n → G) (h : IsCoxA k) :
    (Subgroup.closure (Set.range k) : Set G).Finite ∧
      (Subgroup.closure (Set.range k) : Set G).ncard ≤ (n + 1).factorial := by
  induction n with
  | zero =>
    have : Subgroup.closure (Set.range k) = ⊥ := by
      rw [Set.range_eq_empty, Subgroup.closure_empty]
    rw [this]
    simp
  | succ n ih =>
    set k' : Fin n → G := fun i => k i.castSucc
    obtain ⟨hfin, hcard⟩ := ih k' h.castSucc
    set H' : Set G := (Subgroup.closure (Set.range k') : Set G)
    have hH' : ∀ a ∈ H', ∀ (j : Fin (n + 1)), j.val < n → a * k j ∈ H' := fun a ha j hj =>
      Subgroup.mul_mem _ ha (Subgroup.subset_closure ⟨⟨j.val, hj⟩, rfl⟩)
    set S : Set G := (fun p : G × ℕ => p.1 * desc k p.2) '' (H' ×ˢ Set.Iic (n + 1))
    have hS : (Subgroup.closure (Set.range k) : Set G) ⊆ S := by
      intro x hx
      induction hx using Subgroup.closure_induction_right with
      | one => exact ⟨(1, 0), ⟨Subgroup.one_mem _, by simp⟩, by simp [desc]⟩
      | mul_right x _ y hy ihx =>
        obtain ⟨i, rfl⟩ := hy
        obtain ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩ := ihx
        obtain ⟨a', ha', s', hs', he⟩ := step_mem h H' hH' a ha s hs i
        exact ⟨(a', s'), ⟨ha', hs'⟩, he.symm⟩
      | mul_inv_cancel x _ y hy ihx =>
        obtain ⟨i, rfl⟩ := hy
        rw [h.inv_eq]
        obtain ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩ := ihx
        obtain ⟨a', ha', s', hs', he⟩ := step_mem h H' hH' a ha s hs i
        exact ⟨(a', s'), ⟨ha', hs'⟩, he.symm⟩
    have hfinS : S.Finite := (hfin.prod (Set.finite_Iic _)).image _
    refine ⟨hfinS.subset hS, ?_⟩
    calc (Subgroup.closure (Set.range k) : Set G).ncard ≤ S.ncard := Set.ncard_le_ncard hS hfinS
      _ ≤ (H' ×ˢ Set.Iic (n + 1)).ncard := Set.ncard_image_le (hfin.prod (Set.finite_Iic _))
      _ = H'.ncard * (n + 2) := by
          rw [Set.ncard_prod]
          congr 1
          rw [← Finset.coe_Iic, Set.ncard_coe_finset]
          simp
      _ ≤ (n + 1).factorial * (n + 2) := Nat.mul_le_mul_right _ hcard
      _ = (n + 2).factorial := by rw [Nat.factorial_succ (n + 1)]; ring

theorem isCoxA_swap (n : ℕ) : IsCoxA (fun i : Fin n => swap i.castSucc i.succ) := by
  refine ⟨fun i => swap_mul_self _ _, fun i j hij => ?_, fun i j hij => ?_⟩
  · have h1 : j.castSucc ≠ i.castSucc := fun h => by simp [Fin.ext_iff] at h; omega
    have h2 : j.castSucc ≠ i.succ := fun h => by simp [Fin.ext_iff] at h; omega
    have h3 : j.succ ≠ i.castSucc := fun h => by simp [Fin.ext_iff] at h; omega
    have h4 : j.succ ≠ i.succ := fun h => by simp [Fin.ext_iff] at h; omega
    rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h3 h4]
  · have hb : j.castSucc = i.succ := Fin.ext (by simp; omega)
    simp only
    rw [hb]
    have hab : i.castSucc ≠ i.succ := fun h => by simp [Fin.ext_iff] at h
    have hac : i.castSucc ≠ j.succ := fun h => by simp [Fin.ext_iff] at h; omega
    have hbc : i.succ ≠ j.succ := fun h => by simp [Fin.ext_iff] at h; omega
    have e1 : swap i.castSucc i.succ * swap i.succ j.succ =
        swap i.castSucc j.succ * swap i.castSucc i.succ := by
      rw [mul_swap_eq_swap_mul, swap_apply_right, swap_apply_of_ne_of_ne hac.symm hbc.symm]
    have e2 : swap i.succ j.succ * swap i.castSucc i.succ =
        swap i.castSucc j.succ * swap i.succ j.succ := by
      rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne hab hac, swap_apply_left]
    rw [e1, e2, mul_assoc, swap_mul_self, mul_assoc, swap_mul_self]

/-- **Lifting along the Coxeter presentation of `S_{n+1}`.** A family of elements of a group
satisfying the Coxeter relations of type `A_n` is the image of the adjacent transpositions under a
group homomorphism from `S_{n+1}`. -/
theorem exists_hom {n : ℕ} (k : Fin n → G) (h : IsCoxA k) :
    ∃ φ : Perm (Fin (n + 1)) →* G, ∀ i : Fin n, φ (swap i.castSucc i.succ) = k i := by
  classical
  let t : Fin n → G × Perm (Fin (n + 1)) := fun i => (k i, swap i.castSucc i.succ)
  have hs := isCoxA_swap n
  have ht : IsCoxA t :=
    ⟨fun i => Prod.ext (h.sq i) (hs.sq i),
      fun i j hij => Prod.ext (h.comm i j hij) (hs.comm i j hij),
      fun i j hij => Prod.ext (h.braid i j hij) (hs.braid i j hij)⟩
  obtain ⟨hfin, hcard⟩ := closure_finite_card t ht
  set K := Subgroup.closure (Set.range t)
  have : Finite K := hfin.to_subtype
  let f : K →* Perm (Fin (n + 1)) := (MonoidHom.snd _ _).comp K.subtype
  have hsurj : Function.Surjective f := by
    intro σ
    have htop : Subgroup.map (MonoidHom.snd _ _) K = ⊤ := by
      rw [MonoidHom.map_closure]
      apply Subgroup.closure_eq_top_of_mclosure_eq_top
      have : (MonoidHom.snd G (Perm (Fin (n + 1)))) '' Set.range t =
          Set.range fun i : Fin n => swap i.castSucc i.succ := by
        rw [← Set.range_comp]
        rfl
      rw [this]
      exact Perm.mclosure_swap_castSucc_succ n
    have hσ : σ ∈ Subgroup.map (MonoidHom.snd _ _) K := htop ▸ Subgroup.mem_top σ
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hσ
    exact ⟨⟨x, hx⟩, rfl⟩
  have hbij : Function.Bijective f := by
    refine hsurj.bijective_of_nat_card_le ?_
    have h1 : Nat.card K = (K : Set (G × Perm (Fin (n + 1)))).ncard := Nat.card_coe_set_eq _
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    exact hcard
  let e := MulEquiv.ofBijective f hbij
  refine ⟨(MonoidHom.fst _ _).comp (K.subtype.comp e.symm.toMonoidHom), fun i => ?_⟩
  have hmem : t i ∈ K := Subgroup.subset_closure ⟨i, rfl⟩
  have he : e.symm (swap i.castSucc i.succ) = ⟨t i, hmem⟩ := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  change ((e.symm (swap i.castSucc i.succ) : K) : G × Perm (Fin (n + 1))).1 = k i
  rw [he]

end Coxeter
end Lieb

end

section

open Equiv

namespace Lieb
namespace Seminormal

variable {n : ℕ} {μ : YoungDiagram}

/-- A filling of the cells of `μ` by `0, …, n-1`. -/
abbrev Fil (n : ℕ) (μ : YoungDiagram) := Fin n ≃ μ.cells

/-- The cell holding the entry `i`. -/
def cellOf (e : Fil n μ) (i : Fin n) : ℕ × ℕ := (e i).val

theorem cellOf_mem (e : Fil n μ) (i : Fin n) : cellOf e i ∈ μ :=
  (YoungDiagram.mem_cells _).1 (e i).property

/-- The content `col - row` of a cell. -/
def cont (x : ℕ × ℕ) : ℚ := (x.2 : ℚ) - x.1

/-- A filling is standard if entries increase along rows and down columns. -/
def IsStd (e : Fil n μ) : Prop := ∀ i j : Fin n, cellOf e i ≤ cellOf e j → i ≤ j

instance (e : Fil n μ) : Decidable (IsStd e) := by unfold IsStd; infer_instance

theorem cellOf_injective (e : Fil n μ) : Function.Injective (cellOf e) := fun _ _ h =>
  e.injective (Subtype.ext h)

/-- Every cell of `μ` holds some entry. -/
theorem exists_cellOf (e : Fil n μ) {x : ℕ × ℕ} (hx : x ∈ μ) : ∃ i, cellOf e i = x :=
  ⟨e.symm ⟨x, (YoungDiagram.mem_cells _).2 hx⟩, by simp [cellOf]⟩

/-- In a standard filling, a cell lying (weakly) between the cells of `i` and `j` holds an entry
between `i` and `j`. -/
theorem IsStd.between {e : Fil n μ} (he : IsStd e) {i j : Fin n} {x : ℕ × ℕ}
    (h1 : cellOf e i ≤ x) (h2 : x ≤ cellOf e j) :
    ∃ l, cellOf e l = x ∧ i ≤ l ∧ l ≤ j := by
  obtain ⟨l, hl⟩ := exists_cellOf e (μ.isLowerSet h2 (cellOf_mem e j))
  exact ⟨l, hl, he _ _ (hl ▸ h1), he _ _ (hl ▸ h2)⟩

/-- The adjacent transposition of entries `k` and `k+1` applied to a filling. -/
def sw (k : ℕ) (hk : k + 1 < n) (e : Fil n μ) : Fil n μ :=
  (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩).trans e

theorem sw_sw (k : ℕ) (hk : k + 1 < n) (e : Fil n μ) : sw k hk (sw k hk e) = e :=
  Equiv.ext fun i => by simp [sw]

theorem cellOf_sw (k : ℕ) (hk : k + 1 < n) (e : Fil n μ) (i : Fin n) :
    cellOf (sw k hk e) i = cellOf e (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i) := rfl

/-- The content difference `c(k+1) - c(k)` of a filling. -/
def D (k : ℕ) (hk : k + 1 < n) (e : Fil n μ) : ℚ :=
  cont (cellOf e ⟨k + 1, hk⟩) - cont (cellOf e ⟨k, by omega⟩)

theorem swap_adj_le {k : ℕ} (hk : k + 1 < n) {i j : Fin n}
    (h : Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i ≤
      Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ j) :
    i ≤ j ∨ (i.val = k + 1 ∧ j.val = k) := by
  simp only [swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.le_def, Fin.ext_iff] at * <;> omega

/-- Swapping `k` and `k+1` in a standard filling gives a standard filling exactly when the two
cells are incomparable. -/
theorem isStd_sw_iff {e : Fil n μ} (he : IsStd e) (k : ℕ) (hk : k + 1 < n) :
    IsStd (sw k hk e) ↔ ¬ cellOf e ⟨k, by omega⟩ ≤ cellOf e ⟨k + 1, hk⟩ := by
  constructor
  · intro hs hle
    have := hs ⟨k + 1, hk⟩ ⟨k, by omega⟩ (by
      rw [cellOf_sw, cellOf_sw, swap_apply_right, swap_apply_left]; exact hle)
    simp [Fin.le_def] at this
  · intro hn i j hij
    rw [cellOf_sw, cellOf_sw] at hij
    rcases swap_adj_le hk (he _ _ hij) with h | ⟨hi, hj⟩
    · exact h
    · exfalso
      have ei : i = ⟨k + 1, hk⟩ := Fin.ext hi
      have ej : j = ⟨k, by omega⟩ := Fin.ext hj
      rw [ei, ej, swap_apply_right, swap_apply_left] at hij
      exact hn hij

/-- Two consecutive entries of a standard filling in comparable cells are adjacent: the second cell
is immediately right of or below the first. -/
theorem IsStd.adj_of_le {e : Fil n μ} (he : IsStd e) {k : ℕ} (hk : k + 1 < n)
    (h : cellOf e ⟨k, by omega⟩ ≤ cellOf e ⟨k + 1, hk⟩) :
    cellOf e ⟨k + 1, hk⟩ = ((cellOf e ⟨k, by omega⟩).1, (cellOf e ⟨k, by omega⟩).2 + 1) ∨
      cellOf e ⟨k + 1, hk⟩ = ((cellOf e ⟨k, by omega⟩).1 + 1, (cellOf e ⟨k, by omega⟩).2) := by
  set x := cellOf e ⟨k, by omega⟩ with hx
  set y := cellOf e ⟨k + 1, hk⟩ with hy
  have hne : x ≠ y := fun h' => by
    have := cellOf_injective e h'
    simp [Fin.ext_iff] at this
  obtain ⟨h1, h2⟩ := h
  by_cases hs : x.2 < y.2
  · left
    obtain ⟨l, hl, hl1, hl2⟩ := he.between (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩)
      (x := (x.1, x.2 + 1)) ⟨le_refl _, Nat.le_succ _⟩ ⟨h1, by simpa using hs⟩
    have hlk : l ≠ ⟨k, by omega⟩ := fun h' => by
      rw [h'] at hl
      rw [← hx] at hl
      have := congrArg Prod.snd hl
      simp at this
    have : l = ⟨k + 1, hk⟩ := by
      simp only [Fin.le_def, ne_eq, Fin.ext_iff] at hl1 hl2 hlk ⊢
      omega
    rw [this] at hl
    exact hl
  · right
    have hs' : x.2 = y.2 := le_antisymm h2 (not_lt.1 hs)
    have hr : x.1 < y.1 := by
      rcases lt_or_eq_of_le h1 with h' | h'
      · exact h'
      · exact absurd (Prod.ext h' hs') hne
    obtain ⟨l, hl, hl1, hl2⟩ := he.between (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩)
      (x := (x.1 + 1, x.2)) ⟨Nat.le_succ _, le_refl _⟩ ⟨by simpa using hr, h2⟩
    have hlk : l ≠ ⟨k, by omega⟩ := fun h' => by
      rw [h'] at hl
      rw [← hx] at hl
      have := congrArg Prod.fst hl
      simp at this
    have : l = ⟨k + 1, hk⟩ := by
      simp only [Fin.le_def, ne_eq, Fin.ext_iff] at hl1 hl2 hlk ⊢
      omega
    rw [this] at hl
    exact hl

/-- For comparable consecutive cells of a standard filling the content difference is `±1`. -/
theorem IsStd.D_of_le {e : Fil n μ} (he : IsStd e) {k : ℕ} (hk : k + 1 < n)
    (h : cellOf e ⟨k, by omega⟩ ≤ cellOf e ⟨k + 1, hk⟩) :
    D k hk e = 1 ∨ D k hk e = -1 := by
  rcases he.adj_of_le hk h with h' | h' <;> [left; right] <;>
    · simp only [D, cont, h']
      push_cast
      ring

/-- Cells holding entries at distance at most two in a standard filling have distinct contents. -/
theorem IsStd.cont_ne {e : Fil n μ} (he : IsStd e) {i j : Fin n} (hij : i < j)
    (h2 : j.val ≤ i.val + 2) : cont (cellOf e i) ≠ cont (cellOf e j) := by
  intro hc
  set x := cellOf e i with hx
  set y := cellOf e j with hy
  simp only [cont] at hc
  -- same diagonal
  by_cases hle : x ≤ y
  · obtain ⟨h1, h2'⟩ := hle
    have hne : x ≠ y := fun h' => by
      have := cellOf_injective e h'
      exact absurd this (ne_of_lt hij)
    have hr : x.1 < y.1 := by
      rcases lt_or_eq_of_le h1 with h' | h'
      · exact h'
      · exfalso
        apply hne
        refine Prod.ext h' ?_
        have : (x.2 : ℚ) = y.2 := by rw [h'] at hc; linarith
        exact_mod_cast this
    have hc' : (y.2 : ℚ) - x.2 = y.1 - x.1 := by linarith
    have hs : x.2 < y.2 := by
      have : (x.2 : ℚ) < y.2 := by
        have : (x.1 : ℚ) < y.1 := by exact_mod_cast hr
        linarith
      exact_mod_cast this
    obtain ⟨l1, hl1, hl1a, hl1b⟩ := he.between (i := i) (j := j) (x := (x.1, x.2 + 1))
      ⟨le_refl _, Nat.le_succ _⟩ ⟨h1, by simpa using hs⟩
    obtain ⟨l2, hl2, hl2a, hl2b⟩ := he.between (i := i) (j := j) (x := (x.1 + 1, x.2))
      ⟨Nat.le_succ _, le_refl _⟩ ⟨by simpa using hr, h2'⟩
    have n1i : l1 ≠ i := fun h' => by
      rw [h', ← hx] at hl1; have := congrArg Prod.snd hl1; simp at this
    have n2i : l2 ≠ i := fun h' => by
      rw [h', ← hx] at hl2; have := congrArg Prod.fst hl2; simp at this
    have n1j : l1 ≠ j := fun h' => by
      rw [h', ← hy] at hl1
      have := congrArg Prod.fst hl1
      simp at this
      omega
    have n2j : l2 ≠ j := fun h' => by
      rw [h', ← hy] at hl2
      have := congrArg Prod.snd hl2
      simp at this
      omega
    have n12 : l1 ≠ l2 := fun h' => by
      rw [h'] at hl1
      rw [hl1] at hl2
      have := congrArg Prod.fst hl2
      simp at this
    simp only [Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff]
      at hl1a hl1b hl2a hl2b n1i n2i n1j n2j n12 hij
    omega
  · -- then y < x on the diagonal: y ≤ x, contradicting i < j
    have hyx : y ≤ x := by
      constructor
      · by_contra hlt
        replace hlt := not_le.1 hlt
        apply hle
        refine ⟨hlt.le, ?_⟩
        have : (x.1 : ℚ) < y.1 := by exact_mod_cast hlt
        have : (x.2 : ℚ) ≤ y.2 := by linarith
        exact_mod_cast this
      · by_contra hlt
        replace hlt := not_le.1 hlt
        apply hle
        have : (x.2 : ℚ) < y.2 := by exact_mod_cast hlt
        have h1 : (x.1 : ℚ) ≤ y.1 := by linarith
        exact ⟨by exact_mod_cast h1, hlt.le⟩
    have := he _ _ hyx
    exact absurd this (not_le.2 hij)

theorem IsStd.D_ne_zero {e : Fil n μ} (he : IsStd e) (k : ℕ) (hk : k + 1 < n) : D k hk e ≠ 0 := by
  have := he.cont_ne (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) (by simp [Fin.lt_def]) (by simp)
  simp only [D]
  intro h
  exact this (by linarith)

/-! ### The seminormal operators (sign convention) -/

/-- The seminormal action of the adjacent transposition `(k, k+1)` on functions of fillings:
`(U_k G)(e) = d⁻¹ G(e) - (1 + d⁻¹) G(s_k e)` on standard fillings, `0` elsewhere. -/
def U (k : ℕ) (hk : k + 1 < n) (G : Fil n μ → ℚ) (e : Fil n μ) : ℚ :=
  if IsStd e then (D k hk e)⁻¹ * G e - (1 + (D k hk e)⁻¹) * G (sw k hk e) else 0

/-- A function of fillings is supported on standard fillings. -/
def Supp (G : Fil n μ → ℚ) : Prop := ∀ e, ¬ IsStd e → G e = 0

theorem supp_U (k : ℕ) (hk : k + 1 < n) (G : Fil n μ → ℚ) : Supp (U k hk G) := fun e he => by
  simp [U, he]

theorem D_sw (k : ℕ) (hk : k + 1 < n) (e : Fil n μ) : D k hk (sw k hk e) = - D k hk e := by
  simp only [D, cellOf_sw, swap_apply_left, swap_apply_right]
  ring

theorem IsStd.D_sq_of_not {e : Fil n μ} (he : IsStd e) {k : ℕ} (hk : k + 1 < n)
    (h : ¬ IsStd (sw k hk e)) : (D k hk e)⁻¹ = D k hk e := by
  rw [isStd_sw_iff he, not_not] at h
  rcases he.D_of_le hk h with h' | h' <;> simp [h']

theorem U_U (k : ℕ) (hk : k + 1 < n) {G : Fil n μ → ℚ} (hG : Supp G) :
    U k hk (U k hk G) = G := by
  funext e
  by_cases he : IsStd e
  · have hd := he.D_ne_zero k hk
    by_cases hs : IsStd (sw k hk e)
    · simp only [U, he, hs, ite_true, sw_sw, D_sw]
      rw [inv_neg]
      field_simp
      ring
    · have hsq := he.D_sq_of_not hk hs
      simp only [U, he, hs, ite_true, ite_false, hG _ hs, sw_sw]
      rw [hsq]
      have h1 : D k hk e * D k hk e = 1 := by
        calc D k hk e * D k hk e = D k hk e * (D k hk e)⁻¹ := by rw [hsq]
          _ = 1 := mul_inv_cancel₀ hd
      linear_combination (G e) * h1
  · simp [U, he, hG e he]

theorem not_isStd_of {f : Fil n μ} {i j : Fin n} (hij : i < j) (h : cellOf f j ≤ cellOf f i) :
    ¬ IsStd f := fun hf => absurd (hf _ _ h) (not_le.2 hij)

theorem swap_mul_swap_comm_of_ne {α : Type*} [DecidableEq α] {a b c d : α} (hca : c ≠ a)
    (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : swap a b * swap c d = swap c d * swap a b := by
  rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne hca hcb, swap_apply_of_ne_of_ne hda hdb]

theorem sw_comm {k l : ℕ} (hk : k + 1 < n) (hl : l + 1 < n) (hkl : k + 2 ≤ l) (e : Fil n μ) :
    sw k hk (sw l hl e) = sw l hl (sw k hk e) := by
  refine Equiv.ext fun i => ?_
  simp only [sw, Equiv.trans_apply]
  congr 1
  have := swap_mul_swap_comm_of_ne (a := (⟨l, by omega⟩ : Fin n)) (b := ⟨l + 1, hl⟩)
    (c := ⟨k, by omega⟩) (d := ⟨k + 1, hk⟩) (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega)
  exact congrFun (congrArg DFunLike.coe this) i

theorem cellOf_sw_of_ne {k : ℕ} (hk : k + 1 < n) (e : Fil n μ) {i : Fin n} (h1 : i.val ≠ k)
    (h2 : i.val ≠ k + 1) : cellOf (sw k hk e) i = cellOf e i := by
  rw [cellOf_sw, swap_apply_of_ne_of_ne (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))]

theorem D_sw_far {k l : ℕ} (hk : k + 1 < n) (hl : l + 1 < n) (hkl : k + 2 ≤ l ∨ l + 2 ≤ k)
    (e : Fil n μ) : D k hk (sw l hl e) = D k hk e := by
  simp only [D]
  rw [cellOf_sw_of_ne hl e (by simp; omega) (by simp; omega),
    cellOf_sw_of_ne hl e (by simp; omega) (by simp; omega)]

theorem isStd_sw_sw_far {e : Fil n μ} (he : IsStd e) {k l : ℕ} (hk : k + 1 < n) (hl : l + 1 < n)
    (hkl : k + 2 ≤ l ∨ l + 2 ≤ k) :
    IsStd (sw k hk (sw l hl e)) ↔ IsStd (sw k hk e) ∧ IsStd (sw l hl e) := by
  by_cases h2 : IsStd (sw l hl e)
  · rw [isStd_sw_iff h2, isStd_sw_iff he,
      cellOf_sw_of_ne hl e (by simp; omega) (by simp; omega),
      cellOf_sw_of_ne hl e (by simp; omega) (by simp; omega)]
    simp [h2]
  · simp only [h2, and_false, iff_false]
    rw [isStd_sw_iff he, not_not] at h2
    refine not_isStd_of (i := ⟨l, by omega⟩) (j := ⟨l + 1, hl⟩) (by simp [Fin.lt_def]) ?_
    rw [cellOf_sw_of_ne hk _ (by simp; omega) (by simp; omega),
      cellOf_sw_of_ne hk _ (by simp; omega) (by simp; omega), cellOf_sw, cellOf_sw,
      swap_apply_left, swap_apply_right]
    exact h2

theorem U_comm {k l : ℕ} (hk : k + 1 < n) (hl : l + 1 < n) (hkl : k + 2 ≤ l)
    {G : Fil n μ → ℚ} (hG : Supp G) :
    U k hk (U l hl G) = U l hl (U k hk G) := by
  funext e
  by_cases he : IsStd e
  · have hkl' : k + 2 ≤ l ∨ l + 2 ≤ k := Or.inl hkl
    have hlk' : l + 2 ≤ k ∨ k + 2 ≤ l := Or.inr hkl
    have h12 := isStd_sw_sw_far he hk hl hkl'
    have h21 := isStd_sw_sw_far he hl hk hlk'
    rw [sw_comm hk hl hkl] at h12
    by_cases s1 : IsStd (sw k hk e) <;> by_cases s2 : IsStd (sw l hl e)
    · simp only [U, he, s1, s2, ite_true, D_sw_far hk hl hkl', D_sw_far hl hk hlk',
        sw_comm hk hl hkl]
      ring
    · have g2 : G (sw l hl e) = 0 := hG _ s2
      have g12 : G (sw l hl (sw k hk e)) = 0 := hG _ (by rw [h21]; tauto)
      simp only [U, he, s1, s2, ite_true, ite_false, D_sw_far hk hl hkl', D_sw_far hl hk hlk', g2,
        g12]
      ring
    · have g1 : G (sw k hk e) = 0 := hG _ s1
      have g12 : G (sw k hk (sw l hl e)) = 0 := hG _ (by rw [sw_comm hk hl hkl, h21]; tauto)
      simp only [U, he, s1, s2, ite_true, ite_false, D_sw_far hk hl hkl', D_sw_far hl hk hlk', g1,
        g12]
      ring
    · have g1 : G (sw k hk e) = 0 := hG _ s1
      have g2 : G (sw l hl e) = 0 := hG _ s2
      simp only [U, he, s1, s2, ite_true, ite_false, g1, g2]
      ring
  · simp [U, he]

/-- In a standard filling, if the cell of `i` is weakly above-left of the cell of `j > i`, then
either the cell of `j` is adjacent to it, or some entry strictly between them occupies a cell
between them. -/
theorem IsStd.adj_or_between {e : Fil n μ} (he : IsStd e) {i j : Fin n} (hij : i < j)
    (h : cellOf e i ≤ cellOf e j) :
    cellOf e j = ((cellOf e i).1, (cellOf e i).2 + 1) ∨
      cellOf e j = ((cellOf e i).1 + 1, (cellOf e i).2) ∨
      ∃ l, i < l ∧ l < j ∧ cellOf e i ≤ cellOf e l ∧ cellOf e l ≤ cellOf e j := by
  set x := cellOf e i with hx
  set y := cellOf e j with hy
  have hne : x ≠ y := fun h' => absurd (cellOf_injective e h') (ne_of_lt hij)
  obtain ⟨h1, h2⟩ := h
  by_cases hs : x.2 < y.2
  · obtain ⟨l, hl, hl1, hl2⟩ := he.between (i := i) (j := j) (x := (x.1, x.2 + 1))
      ⟨le_refl _, Nat.le_succ _⟩ ⟨h1, by simpa using hs⟩
    have hli : l ≠ i := fun h' => by
      rw [h', ← hx] at hl; have := congrArg Prod.snd hl; simp at this
    by_cases hlj : l = j
    · left; rw [hlj] at hl; exact hl
    · right; right
      refine ⟨l, lt_of_le_of_ne hl1 (Ne.symm hli), lt_of_le_of_ne hl2 hlj, ?_, ?_⟩
      · rw [hl]; exact ⟨le_refl _, Nat.le_succ _⟩
      · rw [hl]; exact ⟨h1, by simpa using hs⟩
  · have hs' : x.2 = y.2 := le_antisymm h2 (not_lt.1 hs)
    have hr : x.1 < y.1 := by
      rcases lt_or_eq_of_le h1 with h' | h'
      · exact h'
      · exact absurd (Prod.ext h' hs') hne
    obtain ⟨l, hl, hl1, hl2⟩ := he.between (i := i) (j := j) (x := (x.1 + 1, x.2))
      ⟨Nat.le_succ _, le_refl _⟩ ⟨by simpa using hr, h2⟩
    have hli : l ≠ i := fun h' => by
      rw [h', ← hx] at hl; have := congrArg Prod.fst hl; simp at this
    by_cases hlj : l = j
    · right; left; rw [hlj] at hl; exact hl
    · right; right
      refine ⟨l, lt_of_le_of_ne hl1 (Ne.symm hli), lt_of_le_of_ne hl2 hlj, ?_, ?_⟩
      · rw [hl]; exact ⟨Nat.le_succ _, le_refl _⟩
      · rw [hl]; exact ⟨by simpa using hr, h2⟩

theorem isCoxA_swap_aux (k : ℕ) (hk : k + 1 < n) (hk1 : k + 1 + 1 < n) :
    swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ * swap (⟨k + 1, hk⟩ : Fin n) ⟨k + 1 + 1, hk1⟩ *
        swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ =
      swap (⟨k + 1, hk⟩ : Fin n) ⟨k + 1 + 1, hk1⟩ * swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ *
        swap (⟨k + 1, hk⟩ : Fin n) ⟨k + 1 + 1, hk1⟩ := by
  set a : Fin n := ⟨k, by omega⟩
  set b : Fin n := ⟨k + 1, hk⟩
  set c : Fin n := ⟨k + 1 + 1, hk1⟩
  have hab : a ≠ b := fun h => by
    have := congrArg Fin.val h; simp only [a, b] at this; omega
  have hac : a ≠ c := fun h => by
    have := congrArg Fin.val h; simp only [a, c] at this; omega
  have hbc : b ≠ c := fun h => by
    have := congrArg Fin.val h; simp only [b, c] at this; omega
  have e1 : swap a b * swap b c = swap a c * swap a b := by
    rw [mul_swap_eq_swap_mul, swap_apply_right, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have e2 : swap b c * swap a b = swap a c * swap b c := by
    rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne hab hac, swap_apply_left]
  rw [e1, e2, mul_assoc, swap_mul_self, mul_assoc, swap_mul_self]

section Braid

variable {k : ℕ} (hk : k + 1 < n) (hk1 : k + 1 + 1 < n)

theorem cellOf_sw0_0 (e : Fil n μ) : cellOf (sw k hk e) ⟨k, by omega⟩ = cellOf e ⟨k + 1, hk⟩ := by
  rw [cellOf_sw, swap_apply_left]

theorem cellOf_sw0_1 (e : Fil n μ) : cellOf (sw k hk e) ⟨k + 1, hk⟩ = cellOf e ⟨k, by omega⟩ := by
  rw [cellOf_sw, swap_apply_right]

theorem cellOf_sw0_2 (e : Fil n μ) :
    cellOf (sw k hk e) ⟨k + 1 + 1, hk1⟩ = cellOf e ⟨k + 1 + 1, hk1⟩ :=
  cellOf_sw_of_ne hk e (by simp only [ne_eq]; omega)
    (by simp only [ne_eq]; omega)

theorem cellOf_sw1_0 (e : Fil n μ) :
    cellOf (sw (k + 1) hk1 e) ⟨k, by omega⟩ = cellOf e ⟨k, by omega⟩ :=
  cellOf_sw_of_ne hk1 e (by simp only [ne_eq]; omega)
    (by simp only [ne_eq]; omega)

theorem cellOf_sw1_1 (e : Fil n μ) :
    cellOf (sw (k + 1) hk1 e) ⟨k + 1, hk⟩ = cellOf e ⟨k + 1 + 1, hk1⟩ := by
  rw [cellOf_sw, swap_apply_left]

theorem cellOf_sw1_2 (e : Fil n μ) :
    cellOf (sw (k + 1) hk1 e) ⟨k + 1 + 1, hk1⟩ = cellOf e ⟨k + 1, hk⟩ := by
  rw [cellOf_sw, swap_apply_right]

theorem sw_braid (e : Fil n μ) :
    sw (k + 1) hk1 (sw k hk (sw (k + 1) hk1 e)) = sw k hk (sw (k + 1) hk1 (sw k hk e)) := by
  refine Equiv.ext fun i => ?_
  simp only [sw, Equiv.trans_apply]
  congr 1
  have h := (isCoxA_swap_aux (n := n) k hk hk1)
  exact congrFun (congrArg DFunLike.coe h.symm) i

theorem cont_adj_right (x : ℕ × ℕ) : cont (x.1, x.2 + 1) = cont x + 1 := by
  simp only [cont]; push_cast; ring

theorem cont_adj_down (x : ℕ × ℕ) : cont (x.1 + 1, x.2) = cont x - 1 := by
  simp only [cont]; push_cast; ring

variable {hk hk1} in
/-- Content constraints for three consecutive entries `k, k+1, k+2` of a standard filling,
according to which of the three cells are comparable. -/
theorem IsStd.braid_constraints {e : Fil n μ} (he : IsStd e) :
    let X := cellOf e ⟨k, by omega⟩
    let Y := cellOf e ⟨k + 1, hk⟩
    let Z := cellOf e ⟨k + 1 + 1, hk1⟩
    (X ≤ Y → ¬ Y ≤ Z → ¬ X ≤ Z → cont Y - cont X = 1 ∨ cont Y - cont X = -1) ∧
    (¬ X ≤ Y → Y ≤ Z → ¬ X ≤ Z → cont Z - cont Y = 1 ∨ cont Z - cont Y = -1) ∧
    (¬ X ≤ Y → ¬ Y ≤ Z → X ≤ Z → cont Z - cont X = 1 ∨ cont Z - cont X = -1) ∧
    (X ≤ Y → ¬ Y ≤ Z → X ≤ Z → (cont Y - cont X = 1 ∧ cont Z - cont X = -1) ∨
      (cont Y - cont X = -1 ∧ cont Z - cont X = 1)) ∧
    (¬ X ≤ Y → Y ≤ Z → X ≤ Z → (cont Z - cont Y = 1 ∧ cont Z - cont X = -1) ∨
      (cont Z - cont Y = -1 ∧ cont Z - cont X = 1)) ∧
    (X ≤ Y → Y ≤ Z → (cont Y - cont X = 1 ∧ cont Z - cont Y = 1) ∨
      (cont Y - cont X = -1 ∧ cont Z - cont Y = -1)) := by
  intro X Y Z
  have i01 : (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ := by simp [Fin.lt_def]
  have i12 : (⟨k + 1, hk⟩ : Fin n) < ⟨k + 1 + 1, hk1⟩ := by simp [Fin.lt_def]
  have i02 : (⟨k, by omega⟩ : Fin n) < ⟨k + 1 + 1, hk1⟩ := by simp [Fin.lt_def]
  have hXY : X ≠ Y := fun h => absurd (cellOf_injective e h) (ne_of_lt i01)
  have hYZ : Y ≠ Z := fun h => absurd (cellOf_injective e h) (ne_of_lt i12)
  have hXZ : X ≠ Z := fun h => absurd (cellOf_injective e h) (ne_of_lt i02)
  -- adjacency of `X` and `Z` when no middle cell lies between them
  have adjXZ : X ≤ Z → ¬ (X ≤ Y ∧ Y ≤ Z) → Z = (X.1, X.2 + 1) ∨ Z = (X.1 + 1, X.2) := by
    intro hR hn
    rcases he.adj_or_between i02 hR with h | h | ⟨l, hl1, hl2, hl3, hl4⟩
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have : l = ⟨k + 1, hk⟩ := by
        simp only [Fin.lt_def, Fin.ext_iff] at hl1 hl2 ⊢; omega
      rw [this] at hl3 hl4
      exact hn ⟨hl3, hl4⟩
  have adjXY : X ≤ Y → Y = (X.1, X.2 + 1) ∨ Y = (X.1 + 1, X.2) := fun h => he.adj_of_le hk h
  have adjYZ : Y ≤ Z → Z = (Y.1, Y.2 + 1) ∨ Z = (Y.1 + 1, Y.2) := fun h => he.adj_of_le hk1 h
  refine ⟨fun hP _ _ => ?_, fun _ hQ _ => ?_, fun hP hQ hR => ?_, fun hP hQ hR => ?_,
    fun hP hQ hR => ?_, fun hP hQ => ?_⟩
  · rcases adjXY hP with h | h <;> rw [h] <;> simp [cont_adj_right, cont_adj_down]
  · rcases adjYZ hQ with h | h <;> rw [h] <;> simp [cont_adj_right, cont_adj_down]
  · rcases adjXZ hR (fun h => hP h.1) with h | h <;> rw [h] <;>
      simp [cont_adj_right, cont_adj_down]
  · rcases adjXY hP with h1 | h1 <;> rcases adjXZ hR (fun h => hQ h.2) with h2 | h2
    · exact absurd (h1.trans h2.symm) hYZ
    · left; rw [h1, h2]; simp only [cont_adj_right, cont_adj_down]; constructor <;> ring
    · right; rw [h1, h2]; simp only [cont_adj_right, cont_adj_down]; constructor <;> ring
    · exact absurd (h1.trans h2.symm) hYZ
  · rcases adjYZ hQ with h1 | h1 <;> rcases adjXZ hR (fun h => hP h.1) with h2 | h2
    · exfalso; apply hXY
      have := h1.symm.trans h2
      simp only [Prod.mk.injEq, add_left_inj] at this
      exact Prod.ext this.1.symm this.2.symm
    · left
      constructor
      · rw [h1]; simp only [cont_adj_right]; ring
      · rw [h2]; simp only [cont_adj_down]; ring
    · right
      constructor
      · rw [h1]; simp only [cont_adj_down]; ring
      · rw [h2]; simp only [cont_adj_right]; ring
    · exfalso; apply hXY
      have := h1.symm.trans h2
      simp only [Prod.mk.injEq, add_left_inj] at this
      exact Prod.ext this.1.symm this.2.symm
  · rcases adjXY hP with h1 | h1 <;> rcases adjYZ hQ with h2 | h2
    · left; constructor
      · rw [h1]; simp only [cont_adj_right]; ring
      · rw [h2]; simp only [cont_adj_right]; ring
    · exfalso
      -- `Z = X + (1,1)`; the cell `X + (1,0)` lies strictly between `X` and `Z`
      obtain ⟨l, hl, hl1, hl2⟩ := he.between (i := ⟨k, by omega⟩) (j := ⟨k + 1 + 1, hk1⟩)
        (x := (X.1 + 1, X.2)) ⟨Nat.le_succ _, le_refl _⟩
        (by change _ ≤ Z; rw [h2, h1]; exact ⟨le_refl _, Nat.le_succ _⟩)
      have hl0 : l ≠ ⟨k, by omega⟩ := fun h => by
        rw [h] at hl; have := congrArg Prod.fst hl; simp [X] at this
      have hl2' : l ≠ ⟨k + 1 + 1, hk1⟩ := fun h => by
        rw [h] at hl; change Z = _ at hl; rw [h2, h1] at hl
        have := congrArg Prod.snd hl; simp at this
      have : l = ⟨k + 1, hk⟩ := by
        simp only [Fin.le_def, ne_eq, Fin.ext_iff] at hl1 hl2 hl0 hl2' ⊢; omega
      rw [this] at hl; change Y = _ at hl; rw [h1] at hl
      have := congrArg Prod.fst hl; simp at this
    · exfalso
      obtain ⟨l, hl, hl1, hl2⟩ := he.between (i := ⟨k, by omega⟩) (j := ⟨k + 1 + 1, hk1⟩)
        (x := (X.1, X.2 + 1)) ⟨le_refl _, Nat.le_succ _⟩
        (by change _ ≤ Z; rw [h2, h1]; exact ⟨Nat.le_succ _, le_refl _⟩)
      have hl0 : l ≠ ⟨k, by omega⟩ := fun h => by
        rw [h] at hl; have := congrArg Prod.snd hl; simp [X] at this
      have hl2' : l ≠ ⟨k + 1 + 1, hk1⟩ := fun h => by
        rw [h] at hl; change Z = _ at hl; rw [h2, h1] at hl
        have := congrArg Prod.fst hl; simp at this
      have : l = ⟨k + 1, hk⟩ := by
        simp only [Fin.le_def, ne_eq, Fin.ext_iff] at hl1 hl2 hl0 hl2' ⊢; omega
      rw [this] at hl; change Y = _ at hl; rw [h1] at hl
      have := congrArg Prod.snd hl; simp at this
    · right; constructor
      · rw [h1]; simp only [cont_adj_down]; ring
      · rw [h2]; simp only [cont_adj_down]; ring

end Braid

end Seminormal
end Lieb

end

section

open Equiv

namespace Lieb
namespace Seminormal

variable {n : ℕ} {μ : YoungDiagram}

section Braid

variable {k : ℕ} (hk : k + 1 < n) (hk1 : k + 1 + 1 < n)

theorem U_braid {G : Fil n μ → ℚ} (hG : Supp G) :
    U k hk (U (k + 1) hk1 (U k hk G)) = U (k + 1) hk1 (U k hk (U (k + 1) hk1 G)) := by
  funext e
  by_cases he : IsStd e
  swap
  · simp [U, he]
  have i01 : (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ := by simp [Fin.lt_def]
  have i12 : (⟨k + 1, hk⟩ : Fin n) < ⟨k + 1 + 1, hk1⟩ := by simp [Fin.lt_def]
  have i02 : (⟨k, by omega⟩ : Fin n) < ⟨k + 1 + 1, hk1⟩ := by simp [Fin.lt_def]
  obtain ⟨cP, cQ, cR, cPR, cQR, cPQ⟩ := he.braid_constraints (hk := hk) (hk1 := hk1)
  set X := cellOf e ⟨k, by omega⟩ with hX
  set Y := cellOf e ⟨k + 1, hk⟩ with hY
  set Z := cellOf e ⟨k + 1 + 1, hk1⟩ with hZ
  have s0 : IsStd (sw k hk e) ↔ ¬ X ≤ Y := isStd_sw_iff he k hk
  have s1 : IsStd (sw (k + 1) hk1 e) ↔ ¬ Y ≤ Z := isStd_sw_iff he (k + 1) hk1
  have s10 : IsStd (sw (k + 1) hk1 (sw k hk e)) ↔ ¬ X ≤ Y ∧ ¬ X ≤ Z := by
    by_cases h : IsStd (sw k hk e)
    · rw [isStd_sw_iff h (k + 1) hk1, (cellOf_sw0_1 hk hk1), (cellOf_sw0_2 hk hk1)]
      have := s0.1 h
      exact ⟨fun h' => ⟨this, h'⟩, fun h' => h'.2⟩
    · have hP : X ≤ Y := not_not.1 (mt s0.2 h)
      refine ⟨fun hs => absurd hs (not_isStd_of i02 ?_), fun h' => absurd hP h'.1⟩
      rw [(cellOf_sw1_2 hk hk1), (cellOf_sw0_1 hk hk1), (cellOf_sw1_0 hk1), (cellOf_sw0_0 hk hk1)]
      exact hP
  have s01 : IsStd (sw k hk (sw (k + 1) hk1 e)) ↔ ¬ Y ≤ Z ∧ ¬ X ≤ Z := by
    by_cases h : IsStd (sw (k + 1) hk1 e)
    · rw [isStd_sw_iff h k hk, (cellOf_sw1_0 hk1), (cellOf_sw1_1 hk hk1)]
      have := s1.1 h
      exact ⟨fun h' => ⟨this, h'⟩, fun h' => h'.2⟩
    · have hQ : Y ≤ Z := not_not.1 (mt s1.2 h)
      refine ⟨fun hs => absurd hs (not_isStd_of i02 ?_), fun h' => absurd hQ h'.1⟩
      rw [(cellOf_sw0_2 hk hk1), (cellOf_sw1_2 hk hk1), (cellOf_sw0_0 hk hk1),
        (cellOf_sw1_1 hk hk1)]
      exact hQ
  have s010 : IsStd (sw k hk (sw (k + 1) hk1 (sw k hk e))) ↔ ¬ X ≤ Y ∧ ¬ Y ≤ Z ∧ ¬ X ≤ Z := by
    by_cases h : IsStd (sw (k + 1) hk1 (sw k hk e))
    · rw [isStd_sw_iff h k hk, (cellOf_sw1_0 hk1), (cellOf_sw0_0 hk hk1), (cellOf_sw1_1 hk hk1),
      (cellOf_sw0_2 hk hk1)]
      have := s10.1 h
      exact ⟨fun h' => ⟨this.1, h', this.2⟩, fun h' => h'.2.1⟩
    · rw [s10] at h
      refine ⟨fun hs => ?_, fun h' => absurd ⟨h'.1, h'.2.2⟩ h⟩
      by_cases hP : X ≤ Y
      · refine absurd hs (not_isStd_of i12 ?_)
        rw [(cellOf_sw0_2 hk hk1), (cellOf_sw1_2 hk hk1), (cellOf_sw0_1 hk hk1),
          (cellOf_sw0_1 hk hk1), (cellOf_sw1_0 hk1), (cellOf_sw0_0 hk hk1)]
        exact hP
      · have hR : X ≤ Z := by by_contra hR; exact h ⟨hP, hR⟩
        refine absurd hs (not_isStd_of i02 ?_)
        rw [(cellOf_sw0_2 hk hk1), (cellOf_sw1_2 hk hk1), (cellOf_sw0_1 hk hk1),
          (cellOf_sw0_0 hk hk1), (cellOf_sw1_1 hk hk1), (cellOf_sw0_2 hk hk1)]
        exact hR
  have hxy := he.cont_ne i01 (by simp)
  have hyz := he.cont_ne i12 (by simp)
  have hxz := he.cont_ne i02 (by simp)
  simp only [U, he, ite_true, sw_sw, (sw_braid hk hk1)]
  simp only [D, (cellOf_sw0_0 hk hk1), (cellOf_sw0_1 hk hk1), (cellOf_sw0_2 hk hk1),
    (cellOf_sw1_0 hk1), (cellOf_sw1_1 hk hk1), (cellOf_sw1_2 hk hk1)]
  have gz : ∀ f, ¬ IsStd f → G f = 0 := hG
  by_cases hP : X ≤ Y <;> by_cases hQ : Y ≤ Z <;> by_cases hR : X ≤ Z
  · -- case 111
    have z_a : G (sw k hk e) = 0 := gz _ (by rw [s0]; exact not_not.2 hP)
    have z_b : G (sw (k + 1) hk1 e) = 0 := gz _ (by rw [s1]; exact not_not.2 hQ)
    have z_ab : G (sw (k + 1) hk1 (sw k hk e)) = 0 := gz _ (by rw [s10]; exact fun h => h.1 hP)
    have z_ba : G (sw k hk (sw (k + 1) hk1 e)) = 0 := gz _ (by rw [s01]; exact fun h => h.1 hQ)
    have z_w : G (sw k hk (sw (k + 1) hk1 (sw k hk e))) = 0 :=
      gz _ (by rw [s010]; exact fun h => h.1 hP)
    simp only [s0, s1, s10, s01, hP, hQ, hR, not_true_eq_false,
      and_false, ite_false, z_a, z_b, z_ab, z_ba, z_w,
      mul_zero, sub_zero]
    generalize cont X = x at *
    generalize cont Y = y at *
    generalize cont Z = z at *
    rcases cPQ hP hQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : y = x + 1 := by linarith
      obtain rfl : z = x + 1 + 1 := by linarith
      ring
    · obtain rfl : y = x + -1 := by linarith
      obtain rfl : z = x + -1 + -1 := by linarith
      ring
  · -- case 110
    exact absurd (le_trans hP hQ) hR
  · -- case 101
    have z_a : G (sw k hk e) = 0 := gz _ (by rw [s0]; exact not_not.2 hP)
    have z_ab : G (sw (k + 1) hk1 (sw k hk e)) = 0 := gz _ (by rw [s10]; exact fun h => h.1 hP)
    have z_ba : G (sw k hk (sw (k + 1) hk1 e)) = 0 := gz _ (by rw [s01]; exact fun h => h.2 hR)
    have z_w : G (sw k hk (sw (k + 1) hk1 (sw k hk e))) = 0 :=
      gz _ (by rw [s010]; exact fun h => h.1 hP)
    simp only [s0, s1, s10, s01, hP, hQ, hR, not_true_eq_false, not_false_eq_true,
      and_false, ite_false, ite_true, z_a, z_ab, z_ba, z_w,
      mul_zero, sub_zero]
    generalize cont X = x at *
    generalize cont Y = y at *
    generalize cont Z = z at *
    rcases cPR hP hQ hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : y = x + 1 := by linarith
      obtain rfl : z = x + -1 := by linarith
      ring
    · obtain rfl : y = x + -1 := by linarith
      obtain rfl : z = x + 1 := by linarith
      ring
  · -- case 100
    have z_a : G (sw k hk e) = 0 := gz _ (by rw [s0]; exact not_not.2 hP)
    have z_ab : G (sw (k + 1) hk1 (sw k hk e)) = 0 := gz _ (by rw [s10]; exact fun h => h.1 hP)
    have z_w : G (sw k hk (sw (k + 1) hk1 (sw k hk e))) = 0 :=
      gz _ (by rw [s010]; exact fun h => h.1 hP)
    simp only [s0, s1, s10, s01, hP, hQ, hR, not_true_eq_false, not_false_eq_true,
      and_true, ite_false, ite_true, z_a, z_ab, z_w,
      mul_zero, sub_zero]
    generalize cont X = x at *
    generalize cont Y = y at *
    generalize cont Z = z at *
    have hz1 : z - x ≠ 0 := sub_ne_zero.2 hxz.symm
    have hz2 : z - y ≠ 0 := sub_ne_zero.2 hyz.symm
    rcases cP hP hQ hR with h1 | h1
    · obtain rfl : y = x + 1 := by linarith
      field_simp
      ring
    · obtain rfl : y = x + -1 := by linarith
      field_simp
      ring
  · -- case 011
    have z_b : G (sw (k + 1) hk1 e) = 0 := gz _ (by rw [s1]; exact not_not.2 hQ)
    have z_ab : G (sw (k + 1) hk1 (sw k hk e)) = 0 := gz _ (by rw [s10]; exact fun h => h.2 hR)
    have z_ba : G (sw k hk (sw (k + 1) hk1 e)) = 0 := gz _ (by rw [s01]; exact fun h => h.1 hQ)
    have z_w : G (sw k hk (sw (k + 1) hk1 (sw k hk e))) = 0 :=
      gz _ (by rw [s010]; exact fun h => h.2.1 hQ)
    simp only [s0, s1, s10, s01, hP, hQ, hR, not_true_eq_false, not_false_eq_true,
      and_false, ite_false, ite_true, z_b, z_ab, z_ba, z_w,
      mul_zero, sub_zero]
    generalize cont X = x at *
    generalize cont Y = y at *
    generalize cont Z = z at *
    rcases cQR hP hQ hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : y = z - 1 := by linarith
      obtain rfl : x = z - -1 := by linarith
      ring
    · obtain rfl : y = z - -1 := by linarith
      obtain rfl : x = z - 1 := by linarith
      ring
  · -- case 010
    have z_b : G (sw (k + 1) hk1 e) = 0 := gz _ (by rw [s1]; exact not_not.2 hQ)
    have z_ba : G (sw k hk (sw (k + 1) hk1 e)) = 0 := gz _ (by rw [s01]; exact fun h => h.1 hQ)
    have z_w : G (sw k hk (sw (k + 1) hk1 (sw k hk e))) = 0 :=
      gz _ (by rw [s010]; exact fun h => h.2.1 hQ)
    simp only [s0, s1, s10, s01, hP, hQ, hR, not_true_eq_false, not_false_eq_true,
      and_true, ite_false, ite_true, z_b, z_ba, z_w,
      mul_zero, sub_zero]
    generalize cont X = x at *
    generalize cont Y = y at *
    generalize cont Z = z at *
    have hz1 : z - x ≠ 0 := sub_ne_zero.2 hxz.symm
    have hz2 : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
    rcases cQ hP hQ hR with h1 | h1
    · obtain rfl : z = y + 1 := by linarith
      field_simp
      ring
    · obtain rfl : z = y + -1 := by linarith
      field_simp
      ring
  · -- case 001
    have z_ab : G (sw (k + 1) hk1 (sw k hk e)) = 0 := gz _ (by rw [s10]; exact fun h => h.2 hR)
    have z_ba : G (sw k hk (sw (k + 1) hk1 e)) = 0 := gz _ (by rw [s01]; exact fun h => h.2 hR)
    have z_w : G (sw k hk (sw (k + 1) hk1 (sw k hk e))) = 0 :=
      gz _ (by rw [s010]; exact fun h => h.2.2 hR)
    simp only [s0, s1, s10, s01, hP, hQ, hR, not_true_eq_false, not_false_eq_true,
      and_false, ite_false, ite_true, z_ab, z_ba, z_w,
      mul_zero, sub_zero]
    generalize cont X = x at *
    generalize cont Y = y at *
    generalize cont Z = z at *
    have hz1 : z - y ≠ 0 := sub_ne_zero.2 hyz.symm
    have hz2 : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
    rcases cR hP hQ hR with h1 | h1
    · obtain rfl : z = x + 1 := by linarith
      field_simp
      ring
    · obtain rfl : z = x + -1 := by linarith
      field_simp
      ring
  · -- case 000
    simp only [s0, s1, s10, s01, hP, hQ, hR, not_false_eq_true,
      and_true, ite_true,
      ]
    generalize cont X = x at *
    generalize cont Y = y at *
    generalize cont Z = z at *
    have h1 : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
    have h2 : z - y ≠ 0 := sub_ne_zero.2 hyz.symm
    have h3 : z - x ≠ 0 := sub_ne_zero.2 hxz.symm
    have h4 : x - y ≠ 0 := sub_ne_zero.2 hxy
    have h5 : y - z ≠ 0 := sub_ne_zero.2 hyz
    have h6 : x - z ≠ 0 := sub_ne_zero.2 hxz
    field_simp
    ring

end Braid

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

variable {n : ℕ} {μ : YoungDiagram}

/-- Standard Young tableaux of shape `μ` with entries `0, …, n-1`. -/
abbrev SYT (n : ℕ) (μ : YoungDiagram) := {e : Fil n μ // IsStd e}

/-- Extension by zero of a function on standard tableaux to all fillings. -/
def ext (f : SYT n μ → ℚ) (e : Fil n μ) : ℚ := if h : IsStd e then f ⟨e, h⟩ else 0

theorem supp_ext (f : SYT n μ → ℚ) : Supp (ext f) := fun e he => by simp [ext, he]

theorem ext_restrict {H : Fil n μ → ℚ} (hH : Supp H) : ext (fun c : SYT n μ => H c.val) = H := by
  funext e
  by_cases he : IsStd e
  · simp [ext, he]
  · simp [ext, he, hH e he]

/-- The seminormal matrix of the adjacent transposition `(k, k+1)`. -/
def M (k : ℕ) (hk : k + 1 < n) : Matrix (SYT n μ) (SYT n μ) ℚ := fun c c' =>
  (if c' = c then (D k hk c.val)⁻¹ else 0) -
    (if c'.val = sw k hk c.val then 1 + (D k hk c.val)⁻¹ else 0)

theorem M_mulVec (k : ℕ) (hk : k + 1 < n) (f : SYT n μ → ℚ) (c : SYT n μ) :
    (M k hk *ᵥ f) c = U k hk (ext f) c.val := by
  simp only [Matrix.mulVec, dotProduct, M, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, U, c.property]
  congr 1
  · simp [ext, c.property]
  · by_cases hs : IsStd (sw k hk c.val)
    · rw [Finset.sum_eq_single (⟨sw k hk c.val, hs⟩ : SYT n μ)]
      · simp [ext, hs]
      · intro b _ hb
        exact ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hb
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [ext, hs]
      · intro b _
        exact ite_eq_right_iff.2 fun h => absurd (h ▸ b.property) hs

theorem matrix_eq_of_mulVec {A B : Matrix (SYT n μ) (SYT n μ) ℚ}
    (h : ∀ f, A *ᵥ f = B *ᵥ f) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext h)

theorem M_mulVec_eq (k : ℕ) (hk : k + 1 < n) (f : SYT n μ → ℚ) :
    M k hk *ᵥ f = fun c => U k hk (ext f) c.val := funext (M_mulVec k hk f)

theorem M_mul_M (k : ℕ) (hk : k + 1 < n) : M (μ := μ) k hk * M k hk = 1 := by
  refine matrix_eq_of_mulVec fun f => ?_
  rw [← Matrix.mulVec_mulVec, M_mulVec_eq, M_mulVec_eq, ext_restrict (supp_U _ _ _),
    U_U _ _ (supp_ext f), Matrix.one_mulVec]
  funext c
  simp [ext, c.property]

theorem M_comm {k l : ℕ} (hk : k + 1 < n) (hl : l + 1 < n) (hkl : k + 2 ≤ l) :
    M (μ := μ) k hk * M l hl = M l hl * M k hk := by
  refine matrix_eq_of_mulVec fun f => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, M_mulVec_eq, M_mulVec_eq, M_mulVec_eq,
    M_mulVec_eq, ext_restrict (supp_U _ _ _), ext_restrict (supp_U _ _ _),
    U_comm hk hl hkl (supp_ext f)]

theorem M_braid {k : ℕ} (hk : k + 1 < n) (hk1 : k + 1 + 1 < n) :
    M (μ := μ) k hk * M (k + 1) hk1 * M k hk = M (k + 1) hk1 * M k hk * M (k + 1) hk1 := by
  refine matrix_eq_of_mulVec fun f => ?_
  simp only [← Matrix.mulVec_mulVec, M_mulVec_eq, ext_restrict (supp_U _ _ _),
    U_braid hk hk1 (supp_ext f)]

/-- The seminormal matrices as units. -/
def Mu (k : ℕ) (hk : k + 1 < n) : (Matrix (SYT n μ) (SYT n μ) ℚ)ˣ :=
  ⟨M k hk, M k hk, M_mul_M k hk, M_mul_M k hk⟩

end Seminormal

namespace Coxeter

/-- Lifting along the Coxeter presentation, with generators indexed by `ℕ`. -/
theorem exists_hom_nat {G : Type*} [Group G] (n : ℕ) (k : ℕ → G)
    (h1 : ∀ i, i + 1 < n → k i * k i = 1)
    (h2 : ∀ i j, j + 1 < n → i + 2 ≤ j → k i * k j = k j * k i)
    (h3 : ∀ i, i + 1 + 1 < n → k i * k (i + 1) * k i = k (i + 1) * k i * k (i + 1)) :
    ∃ φ : Perm (Fin n) →* G, ∀ i (hi : i + 1 < n),
      φ (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) = k i := by
  cases n with
  | zero => exact ⟨1, fun i hi => absurd hi (by omega)⟩
  | succ m =>
    obtain ⟨φ, hφ⟩ := exists_hom (fun i : Fin m => k i.val)
      ⟨fun i => h1 i (by omega), fun i j hij => h2 i j (by omega) hij,
        fun i j hij => by
          simp only
          rw [hij]
          exact h3 i (by omega)⟩
    exact ⟨φ, fun i hi => hφ ⟨i, by omega⟩⟩

end Coxeter

namespace Seminormal

variable {n : ℕ} {μ : YoungDiagram}

theorem exists_rep (n : ℕ) (μ : YoungDiagram) :
    ∃ φ : Perm (Fin n) →* (Matrix (SYT n μ) (SYT n μ) ℚ)ˣ, ∀ i (hi : i + 1 < n),
      φ (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) = Mu i hi := by
  classical
  let k : ℕ → (Matrix (SYT n μ) (SYT n μ) ℚ)ˣ := fun i => if h : i + 1 < n then Mu i h else 1
  obtain ⟨φ, hφ⟩ := Coxeter.exists_hom_nat n k
    (fun i hi => by simp only [k, hi, dite_eq_left]; exact Units.ext (M_mul_M i hi))
    (fun i j hj hij => by
      have hi : i + 1 < n := by omega
      simp only [k, hi, hj, dite_eq_left]; exact Units.ext (M_comm hi hj hij))
    (fun i hi => by
      have hi' : i + 1 < n := by omega
      simp only [k, hi, hi', dite_eq_left]; exact Units.ext (M_braid hi' hi))
  exact ⟨φ, fun i hi => by rw [hφ i hi]; simp [k, hi]⟩

/-- The seminormal representation `ρ_μ : S_n → GL(ℚ^{SYT(μ)})`. -/
noncomputable def rep (n : ℕ) (μ : YoungDiagram) : Perm (Fin n) →* Matrix (SYT n μ) (SYT n μ) ℚ :=
  (Units.coeHom _).comp (Classical.choose (exists_rep n μ))

theorem rep_swap (i : ℕ) (hi : i + 1 < n) :
    rep n μ (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) = M i hi := by
  change ((Classical.choose (exists_rep n μ) (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) :
    (Matrix (SYT n μ) (SYT n μ) ℚ)ˣ) : Matrix (SYT n μ) (SYT n μ) ℚ) = M i hi
  rw [Classical.choose_spec (exists_rep n μ) i hi]
  rfl

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

variable {n : ℕ} {μ : YoungDiagram}

/-- The complexified seminormal representation. -/
noncomputable def repC (n : ℕ) (μ : YoungDiagram) :
    Perm (Fin n) →* Matrix (SYT n μ) (SYT n μ) ℂ :=
  (RingHom.mapMatrix (algebraMap ℚ ℂ)).toMonoidHom.comp (rep n μ)

/-- The seminormal representation extended to the group algebra. -/
noncomputable def repA (n : ℕ) (μ : YoungDiagram) :
    MonoidAlgebra ℂ (Perm (Fin n)) →ₐ[ℂ] Matrix (SYT n μ) (SYT n μ) ℂ :=
  MonoidAlgebra.lift ℂ _ (Perm (Fin n)) (repC n μ)

theorem repA_single (σ : Perm (Fin n)) (r : ℂ) :
    repA n μ (MonoidAlgebra.single σ r) = r • (rep n μ σ).map (algebraMap ℚ ℂ) := by
  simp [repA, repC, MonoidAlgebra.lift_single]

theorem IsStd.cellOf_zero {e : Fil n μ} (he : IsStd e) (h0 : 0 < n) :
    cellOf e ⟨0, h0⟩ = (0, 0) := by
  have hmem : ((0 : ℕ), (0 : ℕ)) ∈ μ :=
    μ.isLowerSet (Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (cellOf_mem e ⟨0, h0⟩)
  obtain ⟨l, hl⟩ := exists_cellOf e hmem
  have : l ≤ ⟨0, h0⟩ := he _ _ (by rw [hl]; exact Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩)
  have hl0 : l = ⟨0, h0⟩ := le_antisymm this (by simp [Fin.le_def])
  rw [← hl0, hl]

/-- The content matrix: diagonal with the content of the cell of `j`. -/
def contDiag (j : ℕ) (hj : j < n) : Matrix (SYT n μ) (SYT n μ) ℚ :=
  Matrix.diagonal fun c => cont (cellOf c.val ⟨j, hj⟩)

theorem ext_contDiag_mulVec (j : ℕ) (hj : j < n) (f : SYT n μ → ℚ) :
    ext (contDiag j hj *ᵥ f) = fun e => cont (cellOf e ⟨j, hj⟩) * ext f e := by
  funext e
  by_cases he : IsStd e
  · simp [ext, he, contDiag, Matrix.mulVec_diagonal]
  · simp [ext, he]

/-- The Jucys–Murphy recursion `J_{j+1} = s_j J_j s_j + s_j` in the seminormal representation. -/
theorem M_contDiag_M (j : ℕ) (hj : j + 1 < n) :
    M (μ := μ) j hj * contDiag j (by omega) * M j hj + M j hj = contDiag (j + 1) hj := by
  refine matrix_eq_of_mulVec fun f => ?_
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, M_mulVec_eq,
    M_mulVec_eq, ext_contDiag_mulVec, ext_restrict (supp_U _ _ _)]
  funext c
  simp only [Pi.add_apply, contDiag, Matrix.mulVec_diagonal]
  have he := c.property
  have hd := he.D_ne_zero j hj
  set F := ext f
  have hF : Supp F := supp_ext f
  have hFc : F c.val = f c := by simp [F, ext, he]
  simp only [U, he, ite_true, sw_sw, D_sw]
  have ca : cont (cellOf (sw j hj c.val) ⟨j, by omega⟩) = cont (cellOf c.val ⟨j + 1, hj⟩) := by
    rw [cellOf_sw, swap_apply_left]
  rw [ca]
  have hD : D j hj c.val =
      cont (cellOf c.val ⟨j + 1, hj⟩) - cont (cellOf c.val ⟨j, by omega⟩) := rfl
  by_cases hs : IsStd (sw j hj c.val)
  · simp only [hs, ite_true, inv_neg]
    rw [hFc]
    rw [hD] at hd ⊢
    generalize cont (cellOf c.val ⟨j + 1, hj⟩) = b at *
    generalize cont (cellOf c.val ⟨j, by omega⟩) = a at *
    have hd' : a - b ≠ 0 := fun h => hd (by linarith)
    field_simp
    ring
  · have hsq := he.D_sq_of_not hj hs
    simp only [hs, ite_false, hF _ hs, mul_zero, sub_zero]
    rw [hFc, hsq]
    have h1 : D j hj c.val * D j hj c.val = 1 := by
      calc D j hj c.val * D j hj c.val = D j hj c.val * (D j hj c.val)⁻¹ := by rw [hsq]
        _ = 1 := mul_inv_cancel₀ hd
    rw [hD] at h1 ⊢
    generalize cont (cellOf c.val ⟨j + 1, hj⟩) = b at *
    generalize cont (cellOf c.val ⟨j, by omega⟩) = a at *
    linear_combination (a * f c) * h1

theorem jucysMurphy_succ (j : ℕ) (hj : j + 1 < n) :
    jucysMurphy n ⟨j + 1, hj⟩ =
      MonoidAlgebra.single (swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) 1 * jucysMurphy n ⟨j, by omega⟩ *
        MonoidAlgebra.single (swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) 1 +
      MonoidAlgebra.single (swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) 1 := by
  set s := swap (⟨j, by omega⟩ : Fin n) ⟨j + 1, hj⟩
  have hfilt : Finset.univ.filter (· < (⟨j + 1, hj⟩ : Fin n)) =
      insert ⟨j, by omega⟩ (Finset.univ.filter (· < (⟨j, by omega⟩ : Fin n))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  rw [jucysMurphy, jucysMurphy, hfilt, Finset.sum_insert (by simp), Finset.mul_sum,
    Finset.sum_mul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul]
  congr 1
  have h1 : s i = i := swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff]; omega)
  have h2 : s ⟨j, by omega⟩ = ⟨j + 1, hj⟩ := swap_apply_left _ _
  rw [show s * swap i ⟨j, by omega⟩ * s = s * swap i ⟨j, by omega⟩ * s⁻¹ by rw [swap_inv],
    ← swap_apply_apply, h1, h2]

/-- Jucys–Murphy elements act diagonally by contents in the seminormal representation. -/
theorem repA_jucysMurphy (j : ℕ) (hj : j < n) :
    repA n μ (jucysMurphy n ⟨j, hj⟩) = (contDiag j hj).map (algebraMap ℚ ℂ) := by
  induction j with
  | zero =>
    have : jucysMurphy n ⟨0, hj⟩ = 0 := by
      rw [jucysMurphy]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp [Fin.lt_def] at hi
    rw [this, map_zero]
    ext c c'
    simp only [contDiag, Matrix.map_apply, Matrix.zero_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      rw [c.property.cellOf_zero]
      simp [cont]
    · simp
  | succ j ih =>
    rw [jucysMurphy_succ j hj, map_add, map_mul, map_mul, ih (by omega), repA_single,
      rep_swap j hj, one_smul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← map_mul, ← map_mul, ← map_add, M_contDiag_M]
    rfl

end Seminormal
end Lieb

end

section

open Equiv

namespace Lieb
namespace GZ

variable {n : ℕ}

theorem coeff_mul_one {G : Type*} [Group G] [Fintype G] (x y : MonoidAlgebra ℂ G) :
    (x * y).coeff 1 = ∑ g, x.coeff g * y.coeff g⁻¹ := by
  classical
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  · simp
  · simp

theorem blockLeftAlg_comp_apply {k : ℕ} (hk : k + 1 ≤ n) (x : MonoidAlgebra ℂ (Perm (Fin k))) :
    blockLeftAlg hk (blockLeftAlg (Nat.le_succ k) x) = blockLeftAlg (by omega : k ≤ n) x := by
  induction x using MonoidAlgebra.induction_on with
  | of σ =>
    simp only [MonoidAlgebra.of_apply, blockLeftAlg_single, blockPerm_one_right,
      embedPerm_embedPerm]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, map_smul, hx]

/-- The embedded central idempotent `e^{(k)}_λ ∈ ℂ[S_n]`. -/
noncomputable def E {k : ℕ} (hk : k ≤ n) (l : Nat.Partition k) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  blockLeftAlg hk (centralIdempotent l)

theorem E_comm {k : ℕ} (hk : k + 1 ≤ n) (m : Nat.Partition (k + 1)) (r : Nat.Partition k) :
    E hk m * E (by omega : k ≤ n) r = E (by omega : k ≤ n) r * E hk m := by
  rw [E, E, ← blockLeftAlg_comp_apply hk, ← map_mul, ← map_mul, centralIdempotent_mul_comm]

theorem E_mul_self {k : ℕ} (hk : k ≤ n) (l : Nat.Partition k) : E hk l * E hk l = E hk l := by
  rw [E, ← map_mul, centralIdempotent_mul_self]

theorem sum_E {k : ℕ} (hk : k ≤ n) : ∑ l : Nat.Partition k, E hk l = 1 := by
  simp only [E, ← map_sum, sum_centralIdempotent, map_one]

/-- A self-adjoint idempotent with zero identity coefficient vanishes. -/
theorem eq_zero_of_idem_of_coeff_one {G : Type*} [Group G] [Finite G] (y : MonoidAlgebra ℂ G)
    (hidem : y * y = y) (hstar : ∀ g, y.coeff g⁻¹ = star (y.coeff g)) (h1 : y.coeff 1 = 0) :
    y = 0 := by
  let _ := Fintype.ofFinite G
  have hsum : ∑ g, y.coeff g * star (y.coeff g) = 0 := by
    have := coeff_mul_one y y
    rw [hidem, h1] at this
    simp_rw [hstar] at this
    exact this.symm
  have hterm : ∀ g, y.coeff g = 0 := by
    intro g
    have hnn : ∀ h, 0 ≤ (Complex.normSq (y.coeff h) : ℝ) := fun h => Complex.normSq_nonneg _
    have hre : ∑ h, Complex.normSq (y.coeff h) = 0 := by
      simp_rw [Complex.star_def, Complex.mul_conj] at hsum
      exact_mod_cast hsum
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun h _ => hnn h)).1 hre g (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.1 this
  ext g
  simp [hterm g]

theorem coeff_mul_fintype {G : Type*} [Group G] [Fintype G] (x y : MonoidAlgebra ℂ G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff h * y.coeff (h⁻¹ * g) := by
  classical
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  simp

theorem coeff_mul_fintype' {G : Type*} [Group G] [Fintype G] (x y : MonoidAlgebra ℂ G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff (g * h⁻¹) * y.coeff h := by
  classical
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  simp

/-- Self-adjointness of the coefficients: `x(g⁻¹) = conj x(g)`. -/
def IsSA {G : Type*} [Group G] (x : MonoidAlgebra ℂ G) : Prop := ∀ g, x.coeff g⁻¹ = star (x.coeff g)

theorem IsSA.mul {G : Type*} [Group G] [Finite G] {x y : MonoidAlgebra ℂ G} (hx : IsSA x)
    (hy : IsSA y) (hxy : x * y = y * x) : IsSA (x * y) := by
  let _ := Fintype.ofFinite G
  intro g
  conv_lhs => rw [hxy, coeff_mul_fintype']
  rw [coeff_mul_fintype, star_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun h => ?_
  rw [Equiv.inv_apply, star_mul', ← hx h⁻¹, inv_inv, ← hy (h * g), mul_inv_rev,
    mul_comm]

theorem isSA_centralIdempotent {k : ℕ} (l : Nat.Partition k) : IsSA (centralIdempotent l) := by
  intro g
  rw [coeff_centralIdempotent, coeff_centralIdempotent, spechtChar_inv, star_mul', star_div₀,
    star_spechtChar, star_spechtChar, star_natCast]

theorem coeff_sum_single {G ι : Type*} [DecidableEq G] [Fintype ι] (c : ι → ℂ) (φ : ι → G) (g : G) :
    (∑ i, c i • MonoidAlgebra.single (φ i) (1 : ℂ)).coeff g =
      ∑ i, if φ i = g then c i else 0 := by
  simp only [MonoidAlgebra.coeff_sum, _root_.sum_apply, MonoidAlgebra.coeff_smul,
    MonoidAlgebra.coeff_single, _root_.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : g = φ i
  · subst g
    simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem isSA_blockLeftAlg_centralIdempotent {k m : ℕ} (hk : k ≤ m) (l : Nat.Partition k) :
    IsSA (blockLeftAlg hk (centralIdempotent l)) := by
  intro g
  rw [blockLeftAlg_centralIdempotent, coeff_sum_single, coeff_sum_single, star_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, blockPerm_one_right, embedPerm_inv, inv_eq_iff_eq_inv]
  split_ifs
  · rw [spechtChar_inv, star_mul', star_div₀, star_spechtChar, star_spechtChar, star_natCast]
  · simp

/-- **Algebraic branching vanishing**: `e_μ e_ρ = 0` in `ℂ[S_{k+1}]` unless `ρ ⋖ μ`. -/
theorem centralIdempotent_mul_eq_zero_of_not_cover {k : ℕ} (m : Nat.Partition (k + 1))
    (r : Nat.Partition k)
    (h : YoungDiagram.ofPartition r ∉ removableSubdiagrams (YoungDiagram.ofPartition m)) :
    centralIdempotent m * blockLeftAlg (Nat.le_succ k) (centralIdempotent r) = 0 := by
  classical
  set b := blockLeftAlg (Nat.le_succ k) (centralIdempotent r)
  have hcomm : centralIdempotent m * b = b * centralIdempotent m :=
    (centralIdempotent_mul_comm m b).symm
  have hbb : b * b = b := by rw [← map_mul, centralIdempotent_mul_self]
  refine eq_zero_of_idem_of_coeff_one _ ?_ ((isSA_centralIdempotent m).mul
    (isSA_blockLeftAlg_centralIdempotent _ r) hcomm) ?_
  · calc centralIdempotent m * b * (centralIdempotent m * b)
        = centralIdempotent m * (b * centralIdempotent m) * b := by noncomm_ring
      _ = centralIdempotent m * (centralIdempotent m * b) * b := by rw [hcomm]
      _ = centralIdempotent m * b := by
          rw [← mul_assoc, centralIdempotent_mul_self, mul_assoc, hbb]
  · have hres : (resMult m r : ℂ) = 0 := by
      rw [res_one_mult_eq, ite_eq_right_iff.2 (fun h' => absurd h' h), Nat.cast_zero]
    rw [resMult_eq] at hres
    have hsum : ∑ σ : Perm (Fin k), spechtChar m (embedPerm (Nat.le_succ k) σ) *
        spechtChar r σ = 0 := by
      have hk : ((k.factorial : ℂ))⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))
      simpa [spechtChar_inv, hk] using hres
    rw [hcomm, coeff_mul_fintype]
    simp only [b, blockLeftAlg_centralIdempotent, coeff_sum_single, blockPerm_one_right,
      mul_one]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, coeff_centralIdempotent,
      spechtChar_inv]
    calc ∑ σ : Perm (Fin k), spechtChar r 1 / (k.factorial : ℂ) * spechtChar r σ *
          (spechtChar m 1 / ((k + 1).factorial : ℂ) * spechtChar m (embedPerm (Nat.le_succ k) σ))
        = (spechtChar r 1 / (k.factorial : ℂ) * (spechtChar m 1 / ((k + 1).factorial : ℂ))) *
          ∑ σ : Perm (Fin k), spechtChar m (embedPerm (Nat.le_succ k) σ) * spechtChar r σ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          ring
      _ = 0 := by rw [hsum, mul_zero]

end GZ
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

open GZ

variable {n : ℕ} {μ : YoungDiagram}

/-- The first `k` entries of `c` fill exactly the cells of `l`. -/
def Sh (c : SYT n μ) (k : ℕ) (l : Nat.Partition k) : Prop :=
  ∀ i : Fin n, i.val < k ↔ cellOf c.val i ∈ (YoungDiagram.ofPartition l).cells

instance (c : SYT n μ) (k : ℕ) (l : Nat.Partition k) : Decidable (Sh c k l) := by
  unfold Sh; infer_instance

/-- The diagonal projection onto standard tableaux whose first `k` entries have shape `l`. -/
noncomputable def Pr (k : ℕ) (l : Nat.Partition k) : Matrix (SYT n μ) (SYT n μ) ℂ :=
  Matrix.diagonal fun c => if Sh c k l then 1 else 0

/-- The prefix of a standard tableau as a Young diagram. -/
def prefixDiagram (c : SYT n μ) (k : ℕ) : YoungDiagram where
  cells := (Finset.univ.filter fun i : Fin n => i.val < k).image (cellOf c.val)
  isLowerSet := by
    intro x y hxy hy
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨j, hj⟩ := exists_cellOf c.val (μ.isLowerSet hxy (cellOf_mem c.val i))
    refine ⟨j, lt_of_le_of_lt (c.property _ _ (hj ▸ hxy)) hi, hj⟩

theorem mem_prefixDiagram (c : SYT n μ) (k : ℕ) (i : Fin n) :
    cellOf c.val i ∈ (prefixDiagram c k).cells ↔ i.val < k := by
  simp only [prefixDiagram, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hji⟩
    rw [← cellOf_injective c.val hji]
    exact hj
  · intro h
    exact ⟨i, h, rfl⟩

theorem card_prefixDiagram (c : SYT n μ) {k : ℕ} (hk : k ≤ n) : (prefixDiagram c k).card = k := by
  simp only [YoungDiagram.card, prefixDiagram]
  rw [Finset.card_image_of_injective _ (cellOf_injective c.val)]
  have : (Finset.univ.filter fun i : Fin n => i.val < k) =
      (Finset.range k).attachFin (fun m hm => by simp at hm; omega) := by
    ext i
    simp
  rw [this, Finset.card_attachFin, Finset.card_range]

theorem exists_sh (c : SYT n μ) {k : ℕ} (hk : k ≤ n) : ∃ l : Nat.Partition k, Sh c k l := by
  refine ⟨(prefixDiagram c k).toPartition (card_prefixDiagram c hk), fun i => ?_⟩
  rw [YoungDiagram.ofPartition_toPartition, mem_prefixDiagram]

theorem sh_cells {c : SYT n μ} {k : ℕ} (hk : k ≤ n) {l : Nat.Partition k} (h : Sh c k l) :
    (YoungDiagram.ofPartition l).cells = (prefixDiagram c k).cells := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    simp only [prefixDiagram, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact (h i).1 hi
  · have h1 := YoungDiagram.card_ofPartition l
    have h2 := card_prefixDiagram c hk
    simp only [YoungDiagram.card] at h1 h2
    omega

theorem sh_unique {c : SYT n μ} {k : ℕ} (hk : k ≤ n) {l l' : Nat.Partition k} (h : Sh c k l)
    (h' : Sh c k l') : l = l' := by
  apply ofPartition_injective
  exact YoungDiagram.ext (by rw [sh_cells hk h, sh_cells hk h'])

theorem sh_iff {c : SYT n μ} {k : ℕ} (hk : k ≤ n) {l l' : Nat.Partition k} (h : Sh c k l) :
    Sh c k l' ↔ l' = l := ⟨fun h' => sh_unique hk h' h, fun e => e ▸ h⟩

theorem sum_Pr {k : ℕ} (hk : k ≤ n) : ∑ l : Nat.Partition k, Pr (n := n) (μ := μ) k l = 1 := by
  classical
  ext c c'
  rw [Matrix.sum_apply]
  simp only [Pr, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hc
  · subst hc
    obtain ⟨l, hl⟩ := exists_sh c hk
    simp [sh_iff hk hl]
  · simp

theorem Pr_mul_Pr_self (k : ℕ) (l : Nat.Partition k)
  : Pr (n := n) (μ := μ) k l * Pr k l = Pr k l := by
  simp only [Pr, Matrix.diagonal_mul_diagonal]
  congr 1
  funext c
  split_ifs <;> simp

theorem Pr_mul_Pr_of_ne {k : ℕ} (hk : k ≤ n) {l l' : Nat.Partition k} (h : l ≠ l') :
    Pr (n := n) (μ := μ) k l * Pr k l' = 0 := by
  simp only [Pr, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_zero]
  congr 1
  funext c
  split_ifs with h1 h2
  · exact absurd (sh_unique hk h1 h2) h
  all_goals simp

theorem mem_prefixDiagram_iff (c : SYT n μ) (k : ℕ) (x : ℕ × ℕ) :
    x ∈ (prefixDiagram c k).cells ↔ ∃ i : Fin n, i.val < k ∧ cellOf c.val i = x := by
  simp [prefixDiagram]

theorem sh_succ {c : SYT n μ} {k : ℕ} (hk : k < n) {r : Nat.Partition k} {l : Nat.Partition (k + 1)}
    (hr : Sh c k r) (hl : Sh c (k + 1) l) :
    (YoungDiagram.ofPartition l).cells =
      insert (cellOf c.val ⟨k, hk⟩) (YoungDiagram.ofPartition r).cells ∧
    cellOf c.val ⟨k, hk⟩ ∉ (YoungDiagram.ofPartition r).cells := by
  refine ⟨?_, fun h => by have := (hr ⟨k, hk⟩).2 h; simp at this⟩
  rw [sh_cells hk hl, sh_cells hk.le hr]
  ext x
  simp only [mem_prefixDiagram_iff, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact Or.inr ⟨i, h, rfl⟩
    · left; congr 1; exact Fin.ext h
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
    · exact ⟨i, by omega, rfl⟩

theorem cover_insert {k : ℕ} {r : Nat.Partition k} {m : Nat.Partition (k + 1)}
    (h : YoungDiagram.ofPartition r ∈ removableSubdiagrams (YoungDiagram.ofPartition m)) :
    ∃ x ∉ (YoungDiagram.ofPartition r).cells,
      (YoungDiagram.ofPartition m).cells = insert x (YoungDiagram.ofPartition r).cells := by
  classical
  obtain ⟨hle, hcard⟩ := mem_removableSubdiagrams.1 h
  have hsub : (YoungDiagram.ofPartition r).cells ⊆ (YoungDiagram.ofPartition m).cells :=
    fun x hx => (YoungDiagram.mem_cells _).2 (hle ((YoungDiagram.mem_cells _).1 hx))
  have hc : ((YoungDiagram.ofPartition m).cells \ (YoungDiagram.ofPartition r).cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    simp only [YoungDiagram.card] at hcard
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc
  have hxm : x ∈ (YoungDiagram.ofPartition m).cells \ (YoungDiagram.ofPartition r).cells :=
    hx ▸ Finset.mem_singleton_self x
  refine ⟨x, (Finset.mem_sdiff.1 hxm).2, ?_⟩
  ext y
  simp only [Finset.mem_insert]
  constructor
  · intro hy
    by_cases hyr : y ∈ (YoungDiagram.ofPartition r).cells
    · exact Or.inr hyr
    · left
      have : y ∈ (YoungDiagram.ofPartition m).cells \ (YoungDiagram.ofPartition r).cells :=
        Finset.mem_sdiff.2 ⟨hy, hyr⟩
      rw [hx] at this
      exact Finset.mem_singleton.1 this
  · rintro (rfl | hy)
    · exact (Finset.mem_sdiff.1 hxm).1
    · exact hsub hy

/-- Two distinct cells addable to the same diagram have distinct contents. -/
theorem cont_ne_of_addable {r a b : YoungDiagram} {x y : ℕ × ℕ}
    (hx : x ∉ r.cells) (hy : y ∉ r.cells) (ha : a.cells = insert x r.cells)
    (hb : b.cells = insert y r.cells) (hxy : x ≠ y) : cont x ≠ cont y := by
  have key : ∀ {a b : YoungDiagram} {x y : ℕ × ℕ}, x ∉ r.cells → b.cells = insert y r.cells →
      x.1 < y.1 → cont x = cont y → False := by
    intro a b x y hx hb hlt hc
    simp only [cont] at hc
    have hle2 : x.2 ≤ y.2 := by
      have : (x.2 : ℚ) ≤ y.2 := by
        have : (x.1 : ℚ) < y.1 := by exact_mod_cast hlt
        linarith
      exact_mod_cast this
    have hz : (y.1 - 1, y.2) ∈ b.cells :=
      (YoungDiagram.mem_cells _).2 (b.isLowerSet (Prod.mk_le_mk.2 ⟨Nat.sub_le _ _, le_refl _⟩)
        ((YoungDiagram.mem_cells _).1 (hb ▸ Finset.mem_insert_self _ _)))
    rw [hb, Finset.mem_insert] at hz
    rcases hz with hz | hz
    · have := congrArg Prod.fst hz; simp at this; omega
    · exact hx ((YoungDiagram.mem_cells _).2 (r.isLowerSet
        (Prod.mk_le_mk.2 ⟨by omega, hle2⟩) ((YoungDiagram.mem_cells _).1 hz)))
  intro hc
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exact key (a := a) hx hb h hc
  · apply hxy
    refine Prod.ext h ?_
    simp only [cont] at hc
    have : (x.2 : ℚ) = y.2 := by rw [h] at hc; linarith
    exact_mod_cast this
  · exact key (a := b) hy ha h hc.symm

theorem Pr_mul_Pr_comm (k k' : ℕ) (l : Nat.Partition k) (l' : Nat.Partition k') :
    Pr (n := n) (μ := μ) k l * Pr k' l' = Pr k' l' * Pr k l := by
  simp only [Pr, Matrix.diagonal_mul_diagonal, mul_comm]

theorem jm_E_mul_E {k : ℕ} (hk : k < n) (m : Nat.Partition (k + 1)) (r : Nat.Partition k) :
    jucysMurphy n ⟨k, hk⟩ * (E (Nat.succ_le_of_lt hk) m * E hk.le r) =
      ((contentSum m : ℂ) - contentSum r) • (E (Nat.succ_le_of_lt hk) m * E hk.le r) := by
  apply jucysMurphy_mul_eq_smul hk r m
  · change E hk.le r * (E _ m * E hk.le r) = _
    rw [← mul_assoc, ← E_comm, mul_assoc, E_mul_self]
  · change E _ m * (E _ m * E hk.le r) = _
    rw [← mul_assoc, E_mul_self]

theorem repA_E_comm {k : ℕ} (hk : k + 1 ≤ n) (m : Nat.Partition (k + 1)) (r : Nat.Partition k) :
    repA n μ (E hk m) * repA n μ (E (by omega : k ≤ n) r) =
      repA n μ (E (by omega : k ≤ n) r) * repA n μ (E hk m) := by
  rw [← map_mul, ← map_mul, E_comm]

theorem E_mul_E_eq_zero {k : ℕ} (hk : k + 1 ≤ n) (m : Nat.Partition (k + 1)) (r : Nat.Partition k)
    (h : YoungDiagram.ofPartition r ∉ removableSubdiagrams (YoungDiagram.ofPartition m)) :
    E hk m * E (by omega : k ≤ n) r = 0 := by
  rw [E, E, ← blockLeftAlg_comp_apply hk, ← map_mul,
     centralIdempotent_mul_eq_zero_of_not_cover m r h,
    map_zero]

theorem cont_cast (x : ℕ × ℕ) : ((cont x : ℚ) : ℂ) = (((x.2 : ℤ) - x.1 : ℤ) : ℂ) := by
  simp [cont]

/-- **Identification of the Gelfand–Tsetlin projections.** The seminormal representation sends the
embedded central idempotent `e^{(k)}_l` to the diagonal projection onto the standard tableaux whose
first `k` entries fill the shape `l`. -/
theorem repA_E : ∀ (k : ℕ) (hk : k ≤ n) (l : Nat.Partition k), repA n μ (E hk l) = Pr k l
  | 0, hk, l => by
    have h1 := sum_E (n := n) hk
    have h2 := sum_Pr (n := n) (μ := μ) hk
    rw [Fintype.sum_unique] at h1 h2
    have : l = default := Subsingleton.elim _ _
    subst this
    rw [h1, map_one, h2]
  | k + 1, hk, m => by
    have ih := repA_E k (by omega)
    have hkn : k < n := by omega
    have hkey : ∀ m' l : Nat.Partition (k + 1), l ≠ m' → Pr (n := n) (μ := μ) (k + 1) l *
        repA n μ (E hk m') = 0 := by
      intro m' l hlm
      rw [← one_mul (repA n μ (E hk m')), ← sum_Pr (μ := μ) (by omega : k ≤ n), Finset.sum_mul,
        Finset.mul_sum]
      simp only [← mul_assoc]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hcov : YoungDiagram.ofPartition r ∈
          removableSubdiagrams (YoungDiagram.ofPartition m')
      · by_cases hex : ∃ c : SYT n μ, Sh c k r ∧ Sh c (k + 1) l
        · obtain ⟨c0, hc0r, hc0l⟩ := hex
          obtain ⟨hl0, hx0⟩ := sh_succ hkn hc0r hc0l
          obtain ⟨x', hx', hm'⟩ := cover_insert hcov
          have hxx : cellOf c0.val ⟨k, hkn⟩ ≠ x' := by
            intro h
            apply hlm
            apply ofPartition_injective
            exact YoungDiagram.ext (by rw [hl0, hm', h])
          have hcne := cont_ne_of_addable hx0 hx' hl0 hm' hxx
          have csl := contentSum_sub_contentSum_of_cells_eq_insert r l hx0 hl0
          have csm := contentSum_sub_contentSum_of_cells_eq_insert r m' hx' hm'
          -- the content matrix on the joint block
          have hJ : Pr (n := n) (μ := μ) (k + 1) l * Pr k r * repA n μ (jucysMurphy n ⟨k, hkn⟩) =
              (((contentSum l : ℂ) - contentSum r)) • (Pr (k + 1) l * Pr k r) := by
            rw [repA_jucysMurphy]
            simp only [Pr, contDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_map
              (map_zero _), ← Matrix.diagonal_smul]
            congr 1
            funext c
            by_cases h1 : Sh c (k + 1) l <;> by_cases h2 : Sh c k r <;> simp only [h1, h2,
              ite_true, ite_false, one_mul, zero_mul, mul_zero, smul_eq_mul, Pi.smul_apply,
              mul_one]
            obtain ⟨hl1, hx1⟩ := sh_succ hkn h2 h1
            have := contentSum_sub_contentSum_of_cells_eq_insert r l hx1 hl1
            rw [show algebraMap ℚ ℂ (cont (cellOf c.val ⟨k, hkn⟩)) =
              ((cont (cellOf c.val ⟨k, hkn⟩) : ℚ) : ℂ) from rfl, cont_cast, ← this]
            push_cast
            ring
          have hJE := congrArg (repA n μ) (jm_E_mul_E hkn m' r)
          rw [map_mul, map_mul, map_smul, map_mul, ih r] at hJE
          have hEr := repA_E_comm (μ := μ) hk m' r
          rw [ih r] at hEr
          set Em := repA n μ (E hk m')
          set X := Pr (n := n) (μ := μ) (k + 1) l * Pr k r * Em
          have e1 : (((contentSum l : ℂ) - contentSum r)) • X =
              (((contentSum m' : ℂ) - contentSum r)) • X := by
            calc (((contentSum l : ℂ) - contentSum r)) • X
                = Pr (k + 1) l * Pr k r * repA n μ (jucysMurphy n ⟨k, hkn⟩) * (Em * Pr k r) := by
                  rw [hJ, smul_mul_assoc, hEr, ← mul_assoc, mul_assoc (Pr (k + 1) l),
                    Pr_mul_Pr_self]
              _ = Pr (k + 1) l * Pr k r * (repA n μ (jucysMurphy n ⟨k, hkn⟩) * (Em * Pr k r)) := by
                  rw [mul_assoc]
              _ = (((contentSum m' : ℂ) - contentSum r)) • X := by
                  rw [hJE, mul_smul_comm, hEr, ← mul_assoc, mul_assoc (Pr (k + 1) l),
                    Pr_mul_Pr_self]
          have hne : ((contentSum l : ℂ) - contentSum r) - ((contentSum m' :
            ℂ) - contentSum r) ≠ 0 := by
            have h1 : ((contentSum l : ℂ) - contentSum r) =
                (((cellOf c0.val ⟨k, hkn⟩).2 : ℤ) - (cellOf c0.val ⟨k, hkn⟩).1 : ℤ) := by
              rw [← csl]; push_cast; ring
            have h2 : ((contentSum m' : ℂ) - contentSum r) = ((x'.2 : ℤ) - x'.1 : ℤ) := by
              rw [← csm]; push_cast; ring
            rw [h1, h2, ← cont_cast, ← cont_cast, sub_ne_zero]
            exact_mod_cast hcne
          have : (((contentSum l : ℂ) - contentSum r) - ((contentSum m' :
            ℂ) - contentSum r)) • X = 0 := by
            rw [sub_smul, e1, sub_self]
          exact (smul_eq_zero.1 this).resolve_left hne
        · push Not at hex
          have : Pr (n := n) (μ := μ) (k + 1) l * Pr k r = 0 := by
            simp only [Pr, Matrix.diagonal_mul_diagonal]
            rw [← Matrix.diagonal_zero]
            congr 1
            funext c
            by_cases h1 : Sh c (k + 1) l
            · simp [h1, show ¬Sh c k r from fun h2 => hex c h2 h1]
            · simp [h1]
          rw [this, zero_mul]
      · rw [← ih r, mul_assoc, ← map_mul, ← E_comm, E_mul_E_eq_zero hk m' r hcov, map_zero,
          mul_zero]
    have hE : repA n μ (E hk m) = Pr (k + 1) m * repA n μ (E hk m) := by
      conv_lhs => rw [← one_mul (repA n μ (E hk m)), ← sum_Pr (μ := μ) hk, Finset.sum_mul]
      rw [Finset.sum_eq_single m (fun l _ hl => hkey m l hl) (by simp)]
    have hP : Pr (n := n) (μ := μ) (k + 1) m = Pr (k + 1) m * repA n μ (E hk m) := by
      conv_lhs => rw [← mul_one (Pr (n := n) (μ := μ) (k + 1) m), ← map_one (repA n μ),
        ← sum_E hk, map_sum, Finset.mul_sum]
      rw [Finset.sum_eq_single m (fun m' _ hm' => hkey m' m (Ne.symm hm')) (by simp)]
    rw [hE, ← hP]

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

open GZ

variable {n : ℕ}

theorem E_refl (l : Nat.Partition n) : E (le_refl n) l = centralIdempotent l := by
  rw [E]
  induction (centralIdempotent l) using MonoidAlgebra.induction_on with
  | of σ => simp [MonoidAlgebra.of_apply, blockLeftAlg_single, blockPerm_one_right, embedPerm_refl]
  | add x y hx hy => rw [map_add, hx, hy]
  | smul r x hx => rw [map_smul, hx]

theorem sh_full (ν : Nat.Partition n) (c : SYT n (YoungDiagram.ofPartition ν)) : Sh c n ν := by
  intro i
  simp only [i.isLt, true_iff]
  exact (c.val i).property

theorem Pr_full (ν l : Nat.Partition n) :
    Pr (n := n) (μ := YoungDiagram.ofPartition ν) n l = if l = ν then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [Pr, sh_full, ite_true, Matrix.diagonal_one]
  · simp only [Pr]
    rw [← Matrix.diagonal_zero]
    congr 1
    funext c
    exact ite_eq_right_iff.2 fun h' => absurd (sh_unique le_rfl h' (sh_full ν c)) h

theorem repA_centralIdempotent (ν l : Nat.Partition n) :
    repA n (YoungDiagram.ofPartition ν) (centralIdempotent l) = if l = ν then 1 else 0 := by
  rw [← E_refl, repA_E, Pr_full]

theorem trace_repC_conj (μ : YoungDiagram) (σ τ : Perm (Fin n)) :
    Matrix.trace (repC n μ (τ * σ * τ⁻¹)) = Matrix.trace (repC n μ σ) := by
  rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- **Character of the seminormal representation**: `Tr ρ_ν(σ) = (|SYT(ν)| / f^ν) χ^ν(σ)`. -/
theorem trace_repC (ν : Nat.Partition n) (σ : Perm (Fin n)) :
    Matrix.trace (repC n (YoungDiagram.ofPartition ν) σ) =
      (Fintype.card (SYT n (YoungDiagram.ofPartition ν)) / spechtChar ν 1) * spechtChar ν σ := by
  rw [classFun_eq_sum_spechtChar (fun σ => Matrix.trace (repC n (YoungDiagram.ofPartition ν) σ))
    (fun σ τ => trace_repC_conj _ σ τ) σ]
  have hcoef : ∀ p : Nat.Partition n, (n.factorial : ℂ)⁻¹ *
      ∑ τ : Perm (Fin n), Matrix.trace (repC n (YoungDiagram.ofPartition ν) τ) * spechtChar p τ⁻¹ =
      if p = ν then (Fintype.card (SYT n (YoungDiagram.ofPartition ν)) : ℂ) / spechtChar ν 1
      else 0 := by
    intro p
    have h := congrArg Matrix.trace (repA_centralIdempotent ν p)
    rw [centralIdempotent, map_smul, map_sum, Matrix.trace_smul, Matrix.trace_sum] at h
    simp only [map_smul, Matrix.trace_smul, repA, MonoidAlgebra.lift_single, one_smul] at h
    have hf := spechtChar_one_ne_zero' p
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    simp only [spechtChar_inv]
    split_ifs with hp
    · subst hp
      simp only [ite_true, Matrix.trace_one] at h
      rw [eq_div_iff hf, ← h]
      simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => ?_
      ring
    · simp only [hp, ite_false, Matrix.trace_zero, smul_eq_mul] at h
      have h' : ∑ τ : Perm (Fin n), spechtChar p τ *
          Matrix.trace (repC n (YoungDiagram.ofPartition ν) τ) = 0 := by
        have hc : spechtChar p 1 / (n.factorial : ℂ) ≠ 0 := div_ne_zero hf hn
        exact (mul_eq_zero.1 h).resolve_left hc
      rw [← mul_zero ((n.factorial : ℂ)⁻¹), ← h']
      congr 1
      refine Finset.sum_congr rfl fun τ _ => ?_
      ring
  simp only [hcoef, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem isStd_tabCell (ν : Nat.Partition n) : IsStd (tabCell ν) := by
  intro i j hij
  simp only [cellOf, tabCell_coe] at hij
  set e := ((YoungDiagram.ofPartition ν).cells.map ⟨toLex, toLex.injective⟩).orderIsoOfFin
    ((Finset.card_map _).trans (YoungDiagram.card_ofPartition ν))
  have h1 : (e i).val ≤ (e j).val := by
    have := Prod.Lex.toLex_mono hij
    simpa using this
  exact e.le_iff_le.1 h1

theorem card_SYT_pos (ν : Nat.Partition n) :
    0 < Fintype.card (SYT n (YoungDiagram.ofPartition ν)) :=
  Fintype.card_pos_iff.2 ⟨⟨tabCell ν, isStd_tabCell ν⟩⟩

/-- The character of `ν` on a group algebra element through the seminormal trace. -/
theorem sum_coeff_mul_spechtChar (ν : Nat.Partition n) (x : MonoidAlgebra ℂ (Perm (Fin n))) :
    ∑ g, x.coeff g * spechtChar ν g =
      (spechtChar ν 1 / Fintype.card (SYT n (YoungDiagram.ofPartition ν))) *
        Matrix.trace (repA n (YoungDiagram.ofPartition ν) x) := by
  have hc : (Fintype.card (SYT n (YoungDiagram.ofPartition ν)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_SYT_pos ν).ne'
  have hf := spechtChar_one_ne_zero' ν
  induction x using MonoidAlgebra.induction_on with
  | of σ =>
    rw [MonoidAlgebra.of_apply, repA_single, one_smul]
    have : Matrix.trace (((rep n (YoungDiagram.ofPartition ν)) σ).map (algebraMap ℚ ℂ)) =
        Matrix.trace (repC n (YoungDiagram.ofPartition ν) σ) := rfl
    rw [this, trace_repC]
    classical
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
  | add x y hx hy =>
    simp only [MonoidAlgebra.coeff_add, _root_.add_apply, add_mul, Finset.sum_add_distrib, hx, hy,
      map_add, Matrix.trace_add, mul_add]
  | smul r x hx =>
    simp only [MonoidAlgebra.coeff_smul, _root_.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, hx, map_smul, Matrix.trace_smul]
    ring

end Seminormal
end Lieb

end

section

open Equiv

namespace Lieb
namespace Cone

variable {n : ℕ}

/-- The number of `π` with `π g π⁻¹ = σ`. -/
def conjCount (g σ : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun π : Perm (Fin n) => π * g * π⁻¹ = σ).card

theorem conjCount_conj (g σ τ : Perm (Fin n)) : conjCount g (τ * σ * τ⁻¹) = conjCount g σ := by
  unfold conjCount
  refine Finset.card_bij (fun π _ => τ⁻¹ * π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    calc τ⁻¹ * π * g * (τ⁻¹ * π)⁻¹ = τ⁻¹ * (π * g * π⁻¹) * τ := by group
      _ = σ := by rw [hπ]; group
  · intro π₁ _ π₂ _ h
    simpa using h
  · intro π hπ
    refine ⟨τ * π, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [show τ * π * g * (τ * π)⁻¹ = τ * (π * g * π⁻¹) * τ⁻¹ by group, hπ]

theorem sum_conjCount_mul (g : Perm (Fin n)) (F : Perm (Fin n) → ℂ) :
    ∑ σ, (conjCount g σ : ℂ) * F σ = ∑ π : Perm (Fin n), F (π * g * π⁻¹) := by
  calc ∑ σ, (conjCount g σ : ℂ) * F σ
      = ∑ σ : Perm (Fin n), ∑ π : Perm (Fin n), if π * g * π⁻¹ = σ then F σ else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [conjCount, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun π _ => ?_
        split_ifs <;> simp
    _ = ∑ π : Perm (Fin n), ∑ σ : Perm (Fin n), if π * g * π⁻¹ = σ then F σ else 0 :=
        Finset.sum_comm
    _ = ∑ π : Perm (Fin n), F (π * g * π⁻¹) := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Column orthogonality**: `∑_ν χ^ν(g) χ^ν(σ) = #{π : π g π⁻¹ = σ}`. -/
theorem sum_spechtChar_mul_spechtChar (g σ : Perm (Fin n)) :
    ∑ ν : Nat.Partition n, spechtChar ν g * spechtChar ν σ = (conjCount g σ : ℂ) := by
  rw [classFun_eq_sum_spechtChar (fun σ => (conjCount g σ : ℂ))
    (fun σ τ => by simp only [conjCount_conj]) σ]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  rw [sum_conjCount_mul g (fun τ => spechtChar ν τ⁻¹)]
  simp only [mul_inv_rev, inv_inv]
  have hc : ∀ π : Perm (Fin n), spechtChar ν (π * g⁻¹ * π⁻¹) = spechtChar ν g := by
    intro π
    rw [spechtChar_conj, spechtChar_inv]
  simp only [← mul_assoc, hc, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp

/-- The functional `Φ_A(z) = ∑_g z(g) ∏_i A_{i, g i}`. -/
noncomputable def Phi (A : Matrix (Fin n) (Fin n) ℂ) (z : MonoidAlgebra ℂ (Perm (Fin n))) : ℂ :=
  ∑ g, z.coeff g * ∏ i, A i (g i)

/-- **Averaging**: `∑_π Φ_{A^π}(z) = ∑_ν χ^ν(1) τ_ν(z) I_ν(A)`. -/
theorem sum_Phi_conj (A : Matrix (Fin n) (Fin n) ℂ) (z : MonoidAlgebra ℂ (Perm (Fin n))) :
    ∑ π : Perm (Fin n), Phi (A.submatrix π π) z =
      ∑ ν : Nat.Partition n, spechtChar ν 1 * (∑ g, z.coeff g * spechtChar ν g) *
        normImmanant ν A := by
  have hP : ∀ π g : Perm (Fin n), ∏ i, (A.submatrix π π) i (g i) = ∏ j, A j ((π * g * π⁻¹) j) := by
    intro π g
    simp only [Matrix.submatrix_apply]
    exact Fintype.prod_equiv π _ _ fun i => by simp
  have hf : ∀ ν : Nat.Partition n, spechtChar ν 1 ≠ 0 := spechtChar_one_ne_zero'
  have hR : ∀ ν : Nat.Partition n, spechtChar ν 1 * (∑ g, z.coeff g * spechtChar ν g) *
      normImmanant ν A = ∑ g, ∑ σ : Perm (Fin n),
        z.coeff g * (spechtChar ν g * spechtChar ν σ) * ∏ j, A j (σ j) := by
    intro ν
    have key : ∀ a b c : ℂ, c ≠ 0 → c * a * (c⁻¹ * b) = a * b := by
      intro a b c hc; field_simp
    rw [normImmanant, key _ _ _ (hf ν), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  simp only [hR, Phi, hP]
  rw [Finset.sum_comm (s := Finset.univ (α := Nat.Partition n))]
  rw [Finset.sum_comm (s := Finset.univ (α := Perm (Fin n)))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm, ← Finset.mul_sum, ← sum_conjCount_mul g (fun σ => ∏ j, A j (σ j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← sum_spechtChar_mul_spechtChar, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

end Cone
end Lieb

end

section

open Equiv

namespace Lieb
namespace Cone

open GZ Seminormal

variable {n : ℕ}

theorem blockLeftAlg_trans {k m : ℕ} (h1 : k ≤ m) (h2 : m ≤ n)
  (x : MonoidAlgebra ℂ (Perm (Fin k))) :
    blockLeftAlg h2 (blockLeftAlg h1 x) = blockLeftAlg (h1.trans h2) x := by
  induction x using MonoidAlgebra.induction_on with
  | of σ =>
    simp only [MonoidAlgebra.of_apply, blockLeftAlg_single, blockPerm_one_right,
      embedPerm_embedPerm]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, map_smul, hx]

/-- The block swap exchanging the slots `[a, a+t)` and `[a+t, a+2t)`. -/
def blockSwapFun (a t : ℕ) (x : Fin n) : Fin n :=
  if h1 : a ≤ x.val ∧ x.val < a + t ∧ x.val + t < n then ⟨x.val + t, h1.2.2⟩
  else if h2 : a + t ≤ x.val ∧ x.val < a + t + t then ⟨x.val - t, by omega⟩ else x

theorem blockSwapFun_invol (a t : ℕ) (x : Fin n) :
    blockSwapFun a t (blockSwapFun a t x) = x := by
  by_cases h1 : a ≤ x.val ∧ x.val < a + t ∧ x.val + t < n
  · have e1 : blockSwapFun a t x = ⟨x.val + t, h1.2.2⟩ := by
      simp only [blockSwapFun, h1, and_self, dite_true]
    rw [e1]
    have hn1 : ¬ (a ≤ x.val + t ∧ x.val + t < a + t ∧ x.val + t + t < n) := by omega
    have hn2 : a + t ≤ x.val + t ∧ x.val + t < a + t + t := by omega
    simp only [blockSwapFun, hn1, hn2, dite_false, dite_true, and_self]
    ext; simp
  · by_cases h2 : a + t ≤ x.val ∧ x.val < a + t + t
    · have e1 : blockSwapFun a t x = ⟨x.val - t, by omega⟩ := by
        simp only [blockSwapFun, h1, h2, dite_false, and_self, dite_true]
      rw [e1]
      have hn1 : a ≤ x.val - t ∧ x.val - t < a + t ∧ x.val - t + t < n := by omega
      simp only [blockSwapFun, hn1, and_self, dite_true]
      ext; simp; omega
    · have e1 : blockSwapFun a t x = x := by simp only [blockSwapFun, h1, h2, dite_false]
      rw [e1, e1]

/-- The block swap `W` as a permutation. -/
def blockSwap (a t : ℕ) : Perm (Fin n) where
  toFun := blockSwapFun a t
  invFun := blockSwapFun a t
  left_inv := blockSwapFun_invol a t
  right_inv := blockSwapFun_invol a t

theorem blockSwap_mul_self (a t : ℕ) : (blockSwap a t : Perm (Fin n)) * blockSwap a t = 1 :=
  Equiv.ext fun x => blockSwapFun_invol a t x

/-- The predicate of the last block `[a+t, a+2t)`. -/
def InN (a t : ℕ) (x : Fin n) : Prop := a + t ≤ x.val ∧ x.val < a + t + t

instance (a t : ℕ) : DecidablePred (InN (n := n) a t) := fun x => by unfold InN; infer_instance

/-- The identification of `Fin t` with the last block. -/
def shiftEquiv (a t : ℕ) (hn : a + t + t ≤ n) : Fin t ≃ {x : Fin n // InN a t x} where
  toFun i := ⟨⟨a + t + i.val, by omega⟩, by simp only [InN]; omega⟩
  invFun x := ⟨x.val.val - a - t, by have := x.property; simp [InN] at this; omega⟩
  left_inv i := Fin.ext (show a + t + i.val - a - t = i.val by omega)
  right_inv x := Subtype.ext (Fin.ext (show a + t + (x.val.val - a - t) = x.val.val by
    have := x.property; simp only [InN] at this; omega))

/-- `S_t` acting on the last block. -/
def shiftHom (a t : ℕ) (hn : a + t + t ≤ n) : Perm (Fin t) →* Perm (Fin n) :=
  Perm.extendDomainHom (shiftEquiv a t hn)

/-- The sign idempotent `ε_N` of the last block. -/
noncomputable def signN (a t : ℕ) (hn : a + t + t ≤ n) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  ∑ h : Perm (Fin t), (((Perm.sign h : ℤ) : ℂ) / (t.factorial : ℂ)) •
    MonoidAlgebra.single (shiftHom a t hn h) (1 : ℂ)

/-- The sign idempotent of `ℂ[S_t]`. -/
noncomputable def signIdem (t : ℕ) : MonoidAlgebra ℂ (Perm (Fin t)) :=
  ∑ h : Perm (Fin t), (((Perm.sign h : ℤ) : ℂ) / (t.factorial : ℂ)) •
    MonoidAlgebra.single h (1 : ℂ)

/-- The algebra map `ℂ[S_t] → ℂ[S_n]` through the last block. -/
noncomputable def shiftAlg (a t : ℕ) (hn : a + t + t ≤ n) :
    MonoidAlgebra ℂ (Perm (Fin t)) →ₐ[ℂ] MonoidAlgebra ℂ (Perm (Fin n)) :=
  MonoidAlgebra.lift ℂ _ (Perm (Fin t)) ((MonoidAlgebra.of ℂ (Perm (Fin n))).comp (shiftHom a t hn))

theorem shiftAlg_signIdem (a t : ℕ) (hn : a + t + t ≤ n) :
    shiftAlg a t hn (signIdem t) = signN a t hn := by
  simp [shiftAlg, signIdem, signN, map_sum, MonoidAlgebra.lift_single]

/-- The refined column `e_γ e_β ε_N W` with old block `[a, a+t)` and new block `[a+t, a+2t)`. -/
noncomputable def col (a t : ℕ) (hn : a + t + t ≤ n) (γ : Nat.Partition a)
    (β : Nat.Partition (a + t)) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  E (by omega : a ≤ n) γ * E (by omega : a + t ≤ n) β * signN a t hn *
    MonoidAlgebra.single (blockSwap a t) 1

end Cone
end Lieb

end

section

open Equiv
open scoped ComplexOrder

namespace Lieb
namespace Cone

open GZ Seminormal

variable {n d : ℕ}

/-- The action of `ℂ[S_n]` on functions of colourings: `(L z F)(f) = ∑_g z(g) F(f ∘ g)`. -/
noncomputable def L (z : MonoidAlgebra ℂ (Perm (Fin n))) (F : (Fin n → Fin d) → ℂ)
    (f : Fin n → Fin d) : ℂ :=
  ∑ g, z.coeff g * F (f ∘ g)

/-- The Hermitian form `⟨F, G⟩ = ∑_f conj F(f) G(f)`. -/
def inner (F G : (Fin n → Fin d) → ℂ) : ℂ := ∑ f, star (F f) * G f

theorem L_mul (z₁ z₂ : MonoidAlgebra ℂ (Perm (Fin n))) (F : (Fin n → Fin d) → ℂ) :
    L (z₁ * z₂) F = L z₁ (L z₂ F) := by
  funext f
  simp only [L, coeff_mul_fintype, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun k => ?_
  have hc : (f ∘ ⇑g) ∘ ⇑(g⁻¹ * k) = f ∘ ⇑k := by
    funext i; simp []
  simp only [Equiv.coe_mulLeft, hc]
  ring

theorem L_single (σ : Perm (Fin n)) (F : (Fin n → Fin d) → ℂ) (f : Fin n → Fin d) :
    L (MonoidAlgebra.single σ 1) F f = F (f ∘ σ) := by
  classical
  simp only [L, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Precomposition with a permutation as an equivalence of colourings. -/
def precomp (g : Perm (Fin n)) : (Fin n → Fin d) ≃ (Fin n → Fin d) where
  toFun f := f ∘ g
  invFun f := f ∘ g.symm
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

theorem inner_L (z : MonoidAlgebra ℂ (Perm (Fin n))) (hz : IsSA z) (F G : (Fin n → Fin d) → ℂ) :
    inner F (L z G) = inner (L z F) G := by
  calc inner F (L z G) = ∑ g : Perm (Fin n), ∑ f, z.coeff g * (star (F f) * G (f ∘ g)) := by
        simp only [inner, L, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => ?_
        ring
    _ = ∑ g : Perm (Fin n), ∑ f, z.coeff g * (star (F (f ∘ ⇑g⁻¹)) * G f) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        refine Fintype.sum_equiv (precomp g) _ _ fun f => ?_
        have hc : (f ∘ ⇑g) ∘ ⇑g⁻¹ = f := by funext i; simp
        simp only [precomp, Equiv.coe_fn_mk, hc]
    _ = ∑ g : Perm (Fin n), ∑ f, star (z.coeff g) * (star (F (f ∘ g)) * G f) := by
        refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g => ?_
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [Equiv.inv_apply, hz g, star_star]
    _ = inner (L z F) G := by
        simp only [inner, L, star_sum, star_mul', Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
        ring

/-- The product colouring function `Ψ(f) = ∏_i v_i(f i)`. -/
def Psi (v : Fin n → Fin d → ℂ) (f : Fin n → Fin d) : ℂ := ∏ i, v i (f i)

theorem prod_gram_eq (v : Fin n → Fin d → ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) (g : Perm (Fin n)) :
    ∏ i, A i (g i) = ∑ f, star (Psi v f) * Psi v (f ∘ g) := by
  simp only [hA]
  have h := star_tensorVec_dotProduct_permTensorMat_mulVec v g
  rw [← h]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, permTensorMat_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, tensorVec, Psi]

theorem Phi_eq_inner (v : Fin n → Fin d → ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) (z : MonoidAlgebra ℂ (Perm (Fin n))) :
    Phi A z = inner (Psi v) (L z (Psi v)) := by
  simp only [Phi, inner, L, prod_gram_eq v hA, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => ?_
  ring

theorem lift_of_eq_sum {H : Type*} [Group H] [Fintype H] (φ : H →* Perm (Fin n))
    (x : MonoidAlgebra ℂ H) :
    MonoidAlgebra.lift ℂ _ H ((MonoidAlgebra.of ℂ (Perm (Fin n))).comp φ) x =
      ∑ σ, x.coeff σ • MonoidAlgebra.single (φ σ) (1 : ℂ) := by
  rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

theorem L_lift {H : Type*} [Group H] [Fintype H] (φ : H →* Perm (Fin n)) (x : MonoidAlgebra ℂ H)
    (F : (Fin n → Fin d) → ℂ) (f : Fin n → Fin d) :
    L (MonoidAlgebra.lift ℂ _ H ((MonoidAlgebra.of ℂ (Perm (Fin n))).comp φ) x) F f =
      ∑ σ, x.coeff σ * F (f ∘ φ σ) := by
  classical
  rw [lift_of_eq_sum]
  simp only [L, coeff_sum_single, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem isSA_lift {H : Type*} [Group H] [Finite H] (φ : H →* Perm (Fin n))
    (x : MonoidAlgebra ℂ H) (hx : IsSA x) :
    IsSA (MonoidAlgebra.lift ℂ _ H ((MonoidAlgebra.of ℂ (Perm (Fin n))).comp φ) x) := by
  classical
  let _ := Fintype.ofFinite H
  intro g
  rw [lift_of_eq_sum, coeff_sum_single, coeff_sum_single, star_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, map_inv, inv_eq_iff_eq_inv]
  split_ifs
  · rw [hx, star_star]
  · simp

theorem blockLeftAlg_eq_lift {m : ℕ} (hm : m ≤ n) (x : MonoidAlgebra ℂ (Perm (Fin m))) :
    blockLeftAlg hm x = MonoidAlgebra.lift ℂ _ (Perm (Fin m))
      ((MonoidAlgebra.of ℂ (Perm (Fin n))).comp (embedHom hm)) x := by
  induction x using MonoidAlgebra.induction_on with
  | of σ =>
    rw [MonoidAlgebra.of_apply, blockLeftAlg_single, blockPerm_one_right, MonoidAlgebra.lift_single]
    simp [embedHom_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

section Factor

variable {a t : ℕ}

theorem append_comp_embedPerm {α : Type*} (σ : Perm (Fin (a + t))) (fU : Fin (a + t) → α)
    (fN : Fin t → α) :
    Fin.append fU fN ∘ embedPerm (Nat.le_add_right (a + t) t) σ = Fin.append (fU ∘ σ) fN := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · have e : Fin.castAdd t i = Fin.castLE (Nat.le_add_right (a + t) t) i := Fin.ext rfl
    have e2 : ∀ k : Fin (a + t), Fin.castLE (Nat.le_add_right (a + t) t) k = Fin.castAdd t k :=
      fun k => Fin.ext rfl
    simp only [Function.comp_apply, Fin.append_left]
    rw [e, embedPerm_apply_castLE, e2, Fin.append_left]
  · simp only [Function.comp_apply]
    rw [embedPerm_apply_of_le _ _ (by simp), Fin.append_right, Fin.append_right]

theorem append_comp_shiftHom {α : Type*} (h : Perm (Fin t)) (fU : Fin (a + t) → α)
    (fN : Fin t → α) :
    Fin.append fU fN ∘ shiftHom a t (le_refl (a + t + t)) h = Fin.append fU (fN ∘ h) := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · simp only [Function.comp_apply, shiftHom, Perm.extendDomainHom_apply]
    rw [Perm.extendDomain_apply_not_subtype _ _ (by simp [InN]), Fin.append_left,
      Fin.append_left]
  · simp only [Function.comp_apply, shiftHom, Perm.extendDomainHom_apply]
    have e : Fin.natAdd (a + t) j = ((shiftEquiv a t (le_refl _)) j : Fin (a + t + t)) :=
      Fin.ext (by simp [shiftEquiv])
    rw [e, Perm.extendDomain_apply_image, ← e]
    have e2 : ((shiftEquiv a t (le_refl _)) (h j) : Fin (a + t + t)) = Fin.natAdd (a + t) (h j) :=
      Fin.ext (by simp [shiftEquiv])
    rw [e2, Fin.append_right, Fin.append_right]
    rfl

theorem append_comp_blockSwap {α : Type*} (fP : Fin a → α) (fO fN : Fin t → α) :
    Fin.append (Fin.append fP fO) fN ∘ (blockSwap a t : Perm (Fin (a + t + t))) =
      Fin.append (Fin.append fP fN) fO := by
  have hW : ∀ x : Fin (a + t + t), (blockSwap a t : Perm (Fin (a + t + t))) x =
      blockSwapFun a t x := fun _ => rfl
  funext x
  simp only [Function.comp_apply, hW]
  refine Fin.addCases (fun y => ?_) (fun j => ?_) x
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) y
    · have hv : (Fin.castAdd t (Fin.castAdd t i) : Fin (a + t + t)).val = i.val := rfl
      have hi := i.isLt
      have c1 : ¬ (a ≤ (Fin.castAdd t (Fin.castAdd t i) : Fin (a + t + t)).val ∧
          (Fin.castAdd t (Fin.castAdd t i) : Fin (a + t + t)).val < a + t ∧
          (Fin.castAdd t (Fin.castAdd t i) : Fin (a + t + t)).val + t < a + t + t) := by
        rw [hv]; omega
      have c2 : ¬ (a + t ≤ (Fin.castAdd t (Fin.castAdd t i) : Fin (a + t + t)).val ∧
          (Fin.castAdd t (Fin.castAdd t i) : Fin (a + t + t)).val < a + t + t) := by
        rw [hv]; omega
      simp only [blockSwapFun, c1, c2, dite_false, Fin.append_left]
    · have hv : (Fin.castAdd t (Fin.natAdd a j) : Fin (a + t + t)).val = a + j.val := rfl
      have hj := j.isLt
      have c1 : a ≤ (Fin.castAdd t (Fin.natAdd a j) : Fin (a + t + t)).val ∧
          (Fin.castAdd t (Fin.natAdd a j) : Fin (a + t + t)).val < a + t ∧
          (Fin.castAdd t (Fin.natAdd a j) : Fin (a + t + t)).val + t < a + t + t := by
        rw [hv]; omega
      have hw : blockSwapFun a t (Fin.castAdd t (Fin.natAdd a j)) = Fin.natAdd (a + t) j := by
        simp only [blockSwapFun, c1, and_self, dite_true]
        exact Fin.ext (show a + j.val + t = a + t + j.val by omega)
      simp only [hw, Fin.append_left, Fin.append_right]
  · have hv : (Fin.natAdd (a + t) j : Fin (a + t + t)).val = a + t + j.val := rfl
    have hj := j.isLt
    have c1 : ¬ (a ≤ (Fin.natAdd (a + t) j : Fin (a + t + t)).val ∧
        (Fin.natAdd (a + t) j : Fin (a + t + t)).val < a + t ∧
        (Fin.natAdd (a + t) j : Fin (a + t + t)).val + t < a + t + t) := by
      rw [hv]; omega
    have c2 : a + t ≤ (Fin.natAdd (a + t) j : Fin (a + t + t)).val ∧
        (Fin.natAdd (a + t) j : Fin (a + t + t)).val < a + t + t := by
      rw [hv]; omega
    have hw : blockSwapFun a t (Fin.natAdd (a + t) j) = Fin.castAdd t (Fin.natAdd a j) := by
      simp only [blockSwapFun, c1, c2, dite_false]
      exact Fin.ext (show a + t + j.val - t = a + j.val by omega)
    simp only [hw, Fin.append_left, Fin.append_right]

end Factor

theorem embedPerm_shiftHom_comm {a t : ℕ} (σ : Perm (Fin (a + t))) (h : Perm (Fin t)) :
    embedPerm (Nat.le_add_right (a + t) t) σ * shiftHom a t (le_refl (a + t + t)) h =
      shiftHom a t (le_refl (a + t + t)) h * embedPerm (Nat.le_add_right (a + t) t) σ := by
  ext x
  have key : ∀ f : Fin (a + t + t) → Fin (a + t + t),
      Fin.append (fun i => f (Fin.castAdd t i)) (fun j => f (Fin.natAdd (a + t) j)) = f := by
    intro f; funext y; refine Fin.addCases (fun i => ?_) (fun j => ?_) y <;> simp
  have h1 := append_comp_embedPerm σ (Fin.castAdd t : Fin (a + t) → Fin (a + t + t))
    (Fin.natAdd (a + t))
  have h2 := append_comp_shiftHom (a := a) h (Fin.castAdd t : Fin (a + t) → Fin (a + t + t))
    (Fin.natAdd (a + t))
  have hid : Fin.append (Fin.castAdd t : Fin (a + t) → Fin (a + t + t)) (Fin.natAdd (a + t)) =
      id := by
    funext y; refine Fin.addCases (fun i => ?_) (fun j => ?_) y <;> simp
  rw [hid] at h1 h2
  have h3 := append_comp_shiftHom (a := a) h ((Fin.castAdd t : Fin (a + t) → Fin (a + t + t)) ∘ σ)
    (Fin.natAdd (a + t))
  have h4 := append_comp_embedPerm σ (Fin.castAdd t : Fin (a + t) → Fin (a + t + t))
    ((Fin.natAdd (a + t)) ∘ h)
  rw [← h1] at h3
  rw [← h2] at h4
  have := h3.trans h4.symm
  exact congrArg Fin.val (by simpa using congrFun this x)

/-- **Partial-swap positivity of a refined column**: for a Gram matrix `A` and
self-adjoint `x₁ ∈ ℂ[S_{a+t}]`, `x₂ ∈ ℂ[S_t]`, with `q = x₁ ⊗ x₂`,
`Φ_A(q W q) ≥ 0` for the block swap `W`. -/
theorem Phi_nonneg {a t : ℕ} (v : Fin (a + t + t) → Fin d → ℂ)
    {A : Matrix (Fin (a + t + t)) (Fin (a + t + t)) ℂ}
    (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r))
    (x₁ : MonoidAlgebra ℂ (Perm (Fin (a + t)))) (h₁ : IsSA x₁)
    (x₂ : MonoidAlgebra ℂ (Perm (Fin t))) (h₂ : IsSA x₂) :
    0 ≤ Phi A (blockLeftAlg (Nat.le_add_right (a + t) t) x₁ * shiftAlg a t le_rfl x₂ *
      MonoidAlgebra.single (blockSwap a t) 1 *
      (blockLeftAlg (Nat.le_add_right (a + t) t) x₁ * shiftAlg a t le_rfl x₂)) := by
  set q₁ := blockLeftAlg (Nat.le_add_right (a + t) t) x₁
  set q₂ := shiftAlg a t le_rfl x₂
  have hq₁ : IsSA q₁ := by
    simp only [q₁]
    rw [show blockLeftAlg (Nat.le_add_right (a + t) t) x₁ = _ from blockLeftAlg_eq_lift _ x₁]
    exact isSA_lift _ x₁ h₁
  have hq₂ : IsSA q₂ := isSA_lift _ x₂ h₂
  have hL1 : ∀ (F : (Fin (a + t + t) → Fin d) → ℂ) f, L q₁ F f =
      ∑ σ, x₁.coeff σ * F (f ∘ embedPerm (Nat.le_add_right (a + t) t) σ) := by
    intro F f
    simp only [q₁]
    rw [blockLeftAlg_eq_lift, L_lift]
    rfl
  have hL2 : ∀ (F : (Fin (a + t + t) → Fin d) → ℂ) f, L q₂ F f =
      ∑ h, x₂.coeff h * F (f ∘ shiftHom a t le_rfl h) := fun F f => L_lift _ _ _ _
  have hcomm : ∀ F : (Fin (a + t + t) → Fin d) → ℂ, L q₂ (L q₁ F) = L q₁ (L q₂ F) := by
    intro F
    funext f
    simp only [hL1, hL2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun h _ => ?_
    rw [Function.comp_assoc, Function.comp_assoc, ← Perm.coe_mul, ← Perm.coe_mul,
      embedPerm_shiftHom_comm]
    ring
  rw [Phi_eq_inner v hA, L_mul, L_mul, L_mul, L_mul, inner_L _ hq₁, inner_L _ hq₂, hcomm]
  set G := L q₁ (L q₂ (Psi v))
  -- factorization
  set ΨU : (Fin (a + t) → Fin d) → ℂ := fun fU => ∏ i, v (Fin.castAdd t i) (fU i)
  set ΨN : (Fin t → Fin d) → ℂ := fun fN => ∏ j, v (Fin.natAdd (a + t) j) (fN j)
  set u : (Fin (a + t) → Fin d) → ℂ := fun fU => ∑ σ, x₁.coeff σ * ΨU (fU ∘ σ)
  set w : (Fin t → Fin d) → ℂ := fun fN => ∑ h, x₂.coeff h * ΨN (fN ∘ h)
  have hPsi : ∀ fU fN, Psi v (Fin.append fU fN) = ΨU fU * ΨN fN := by
    intro fU fN
    simp only [Psi, Fin.prod_univ_add, Fin.append_left, Fin.append_right, ΨU, ΨN]
  have hG : ∀ fU fN, G (Fin.append fU fN) = u fU * w fN := by
    intro fU fN
    simp only [G, hL1, hL2, append_comp_embedPerm, append_comp_shiftHom, hPsi, u, w,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  -- the overlap as a partial swap
  have hsum : inner G (L (MonoidAlgebra.single (blockSwap a t) 1) G) =
      ∑ fP : Fin a → Fin d, ∑ fO : Fin t → Fin d, ∑ fN : Fin t → Fin d, ∑ _l : Unit,
        star (u (Fin.append fP fO) * w fN) * (u (Fin.append fP fN) * w fO) := by
    simp only [inner, L_single, Fintype.sum_unique]
    rw [← (Fin.appendEquiv (a + t) t).sum_comp, Fintype.sum_prod_type]
    rw [← (Fin.appendEquiv a t).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun fP _ => Finset.sum_congr rfl fun fO _ =>
      Finset.sum_congr rfl fun fN _ => ?_
    change star (G (Fin.append (Fin.append fP fO) fN)) *
      G (Fin.append (Fin.append fP fO) fN ∘ ⇑(blockSwap a t)) = _
    rw [append_comp_blockSwap, hG, hG]
  rw [hsum]
  exact sum_star_mul_partialSwap_nonneg
    (fun fP fO => u (Fin.append fP fO)) (fun fO (_ : Unit) => w fO)

end Cone
end Lieb

end

section

open Equiv
open scoped ComplexOrder

namespace Lieb
namespace Cone

open GZ Seminormal

variable {n : ℕ}

/-- The character pairing `τ_ν(z) = ∑_g z(g) χ^ν(g)`. -/
noncomputable def tau (ν : Nat.Partition n) (z : MonoidAlgebra ℂ (Perm (Fin n))) : ℂ :=
  ∑ g, z.coeff g * spechtChar ν g

/-- **The cone inequality.** If `Φ_A(z) ≥ 0` for every Gram matrix `A`, then
`∑_ν f^ν τ_ν(z) I_ν(A) ≥ 0` for every positive semidefinite `A`. -/
theorem sum_tau_normImmanant_nonneg (z : MonoidAlgebra ℂ (Perm (Fin n)))
    (hz : ∀ (d : ℕ) (v : Fin n → Fin d → ℂ) (A : Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) → 0 ≤ Phi A z)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition n, spechtChar ν 1 * tau ν z * normImmanant ν A := by
  obtain ⟨v, hv⟩ := exists_gram_of_posSemidef hA
  simp only [tau]
  rw [← sum_Phi_conj]
  refine Finset.sum_nonneg fun π _ => hz _ (fun i r => v (π i) r) _ fun i j => ?_
  simp [hv]

theorem isSA_signIdem (t : ℕ) : IsSA (signIdem t) := by
  classical
  intro g
  simp only [signIdem, coeff_sum_single]
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun h => ?_
  simp only [Equiv.inv_apply, inv_eq_iff_eq_inv]
  split_ifs
  · simp [Perm.sign_inv, star_div₀]
  · simp

/-- Positivity of a refined column `q W q` with `q = e_γ e_β ε_N`. -/
theorem Phi_col_nonneg {a t : ℕ} (hn : a + t + t = n) (x₁ : MonoidAlgebra ℂ (Perm (Fin (a + t))))
    (h₁ : IsSA x₁) (d : ℕ) (v : Fin n → Fin d → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) :
    0 ≤ Phi A (blockLeftAlg (by omega : a + t ≤ n) x₁ * signN a t hn.le *
      MonoidAlgebra.single (blockSwap a t) 1 *
      (blockLeftAlg (by omega : a + t ≤ n) x₁ * signN a t hn.le)) := by
  subst hn
  rw [← shiftAlg_signIdem]
  exact Phi_nonneg v hA x₁ h₁ (signIdem t) (isSA_signIdem t)

end Cone
end Lieb

end

section

open Equiv

namespace Lieb
namespace Seminormal

variable {n : ℕ} {μ : YoungDiagram}

/-- Incomparable consecutive cells have content difference different from `-1`. -/
theorem IsStd.D_ne_neg_one {e : Fil n μ} (he : IsStd e) {k : ℕ} (hk : k + 1 < n)
    (h : ¬ cellOf e ⟨k, by omega⟩ ≤ cellOf e ⟨k + 1, hk⟩) : D k hk e ≠ -1 := by
  intro hD
  set x := cellOf e ⟨k, by omega⟩ with hx
  set y := cellOf e ⟨k + 1, hk⟩ with hy
  have hyx : ¬ y ≤ x := fun h' => by
    have := he _ _ h'; simp [Fin.le_def] at this
  simp only [D, cont] at hD
  rw [← hx, ← hy] at hD
  by_cases h1 : x.1 ≤ y.1 <;> by_cases h2 : x.2 ≤ y.2
  · exact h ⟨h1, h2⟩
  · have : (y.2 : ℚ) - y.1 ≤ (x.2 : ℚ) - x.1 - 2 := by
      have a1 : (x.1 : ℚ) + 1 ≤ y.1 := by
        have : x.1 < y.1 := lt_of_le_of_ne h1 (fun e' => by
          apply hyx; exact ⟨e'.symm.le, (not_le.1 h2).le⟩)
        exact_mod_cast this
      have a2 : (y.2 : ℚ) + 1 ≤ x.2 := by exact_mod_cast (not_le.1 h2)
      linarith
    linarith
  · have : (x.2 : ℚ) - x.1 + 2 ≤ (y.2 : ℚ) - y.1 := by
      have a1 : (y.1 : ℚ) + 1 ≤ x.1 := by exact_mod_cast (not_le.1 h1)
      have a2 : (x.2 : ℚ) + 1 ≤ y.2 := by
        have : x.2 < y.2 := lt_of_le_of_ne h2 (fun e' => by
          apply hyx; exact ⟨(not_le.1 h1).le, e'.symm.le⟩)
        exact_mod_cast this
      linarith
    linarith
  · exact hyx ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩

/-- Sign-symmetry on the block of positions `[p, p+L)`. -/
def SignSym (p L : ℕ) (G : Fil n μ → ℚ) : Prop :=
  ∀ k (hk : k + 1 < n), p ≤ k → k + 1 < p + L → U k hk G = fun e => - G e

theorem SignSym.sw_eq {p L : ℕ} {G : Fil n μ → ℚ} (hs : SignSym p L G)
    {e : Fil n μ} (he : IsStd e) {k : ℕ} (hk : k + 1 < n) (h1 : p ≤ k) (h2 : k + 1 < p + L)
    (hsw : IsStd (sw k hk e)) : G (sw k hk e) = G e := by
  have h := congrFun (hs k hk h1 h2) e
  simp only [U, he, ite_true] at h
  have hD := he.D_ne_neg_one hk ((isStd_sw_iff he k hk).1 hsw)
  have hd := he.D_ne_zero k hk
  have h1D : 1 + (D k hk e)⁻¹ ≠ 0 := by
    intro h0
    apply hD
    have : (D k hk e)⁻¹ = -1 := by linarith
    rw [← inv_inv (D k hk e), this, inv_neg, inv_one]
  have : (1 + (D k hk e)⁻¹) * (G e - G (sw k hk e)) = 0 := by linear_combination h
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h1D)).symm

theorem SignSym.eq_zero_of_row {p L : ℕ} {G : Fil n μ → ℚ} (hG : Supp G) (hs : SignSym p L G)
    {e : Fil n μ} (he : IsStd e) {k : ℕ} (hk : k + 1 < n) (h1 : p ≤ k) (h2 : k + 1 < p + L)
    (hrow : cellOf e ⟨k + 1, hk⟩ = ((cellOf e ⟨k, by omega⟩).1, (cellOf e ⟨k, by omega⟩).2 + 1)) :
    G e = 0 := by
  have h := congrFun (hs k hk h1 h2) e
  have hns : ¬ IsStd (sw k hk e) := by
    rw [isStd_sw_iff he, not_not, hrow]
    exact ⟨le_refl _, Nat.le_succ _⟩
  have hD : D k hk e = 1 := by
    simp only [D, hrow, cont]; push_cast; ring
  simp only [U, he, ite_true, hG _ hns, mul_zero, sub_zero, hD, inv_one, one_mul] at h
  linarith

/-- Agreement of two fillings outside the block `[p, p+L)`. -/
def AgreeOut (p L : ℕ) (e e' : Fil n μ) : Prop :=
  ∀ i : Fin n, (i.val < p ∨ p + L ≤ i.val) → e i = e' i

theorem AgreeOut.symm {p L : ℕ} {e e' : Fil n μ} (h : AgreeOut p L e e') : AgreeOut p L e' e :=
  fun i hi => (h i hi).symm

theorem AgreeOut.trans {p L : ℕ} {e e' e'' : Fil n μ} (h : AgreeOut p L e e')
    (h' : AgreeOut p L e' e'') : AgreeOut p L e e'' := fun i hi => (h i hi).trans (h' i hi)

theorem agreeOut_sw {p L : ℕ} (e : Fil n μ) {k : ℕ} (hk : k + 1 < n) (h1 : p ≤ k)
    (h2 : k + 1 < p + L) : AgreeOut p L (sw k hk e) e := by
  intro i hi
  simp only [sw, Equiv.trans_apply]
  rw [swap_apply_of_ne_of_ne (fun h => by rw [h] at hi; simp at hi; omega)
    (fun h => by rw [h] at hi; simp at hi; omega)]

/-- A cell of the block of `e'` lies in the block of `e` when they agree outside the block. -/
theorem AgreeOut.mem_block {p L : ℕ} {e e' : Fil n μ} (h : AgreeOut p L e e') {i : Fin n}
    (hi : p ≤ i.val ∧ i.val < p + L) : ∃ j : Fin n, p ≤ j.val ∧ j.val < p + L ∧ e j = e' i := by
  refine ⟨e.symm (e' i), ?_⟩
  by_contra hc
  push Not at hc
  have hj : (e.symm (e' i)).val < p ∨ p + L ≤ (e.symm (e' i)).val := by
    by_cases hp : p ≤ (e.symm (e' i)).val
    · exact Or.inr (by
        have hn := hc hp
        by_contra h'
        push Not at h'
        exact absurd (hn h') (by simp))
    · exact Or.inl (by omega)
  have heq := h _ hj
  rw [Equiv.apply_symm_apply] at heq
  have hii := e'.injective heq
  rw [← hii] at hj
  rcases hj with hj | hj <;> omega

theorem SignSym.mono {p L : ℕ} {G : Fil n μ → ℚ} (hs : SignSym p (L + 1) G) :
    SignSym (p + 1) L G := fun k hk h1 h2 => hs k hk (by omega) (by omega)

theorem SignSym.move {p L : ℕ} {G : Fil n μ → ℚ} (hs : SignSym p (L + 1) G) {e' : Fil n μ}
    (he' : IsStd e') (hp : p < n) :
    ∀ (d : ℕ) (e : Fil n μ), IsStd e → AgreeOut p (L + 1) e e' → (hd : p + d < n) →
      p + d < p + L + 1 → e ⟨p + d, hd⟩ = e' ⟨p, hp⟩ →
      ∃ e₁ : Fil n μ, IsStd e₁ ∧ AgreeOut p (L + 1) e₁ e' ∧ e₁ ⟨p, hp⟩ = e' ⟨p, hp⟩ ∧ G e₁ = G e
  | 0, e, he, hag, _, _, hx => ⟨e, he, hag, hx, rfl⟩
  | d + 1, e, he, hag, hd, hdL, hx => by
    have hk : p + d + 1 < n := hd
    have hx2 : e ⟨p + d + 1, hk⟩ = e' ⟨p, hp⟩ := hx
    -- the cell before `x` is incomparable to it
    have hinc : ¬ cellOf e ⟨p + d, by omega⟩ ≤ cellOf e ⟨p + d + 1, hk⟩ := by
      intro hle
      obtain ⟨j, hj1, hj2, hj⟩ := hag.symm.mem_block (i := ⟨p + d, by omega⟩)
        ⟨by simp, by simp; omega⟩
      have hx' : cellOf e ⟨p + d + 1, hk⟩ = cellOf e' ⟨p, hp⟩ := by
        simp only [cellOf]; rw [hx2]
      have hj' : cellOf e ⟨p + d, by omega⟩ = cellOf e' j := by simp only [cellOf]; rw [hj]
      rw [hj', hx'] at hle
      have hjle := Fin.le_def.1 (he' _ _ hle)
      have hjp : j = ⟨p, hp⟩ := Fin.ext (show j.val = p by simp only at hjle; omega)
      rw [hjp] at hj
      have := e.injective (hx2.trans hj)
      simp [Fin.ext_iff] at this
    have hs1 : IsStd (sw (p + d) hk e) := (isStd_sw_iff he _ hk).2 hinc
    have hG := hs.sw_eq he hk (by omega) (by omega) hs1
    obtain ⟨e₁, h1, h2, h3, h4⟩ := SignSym.move hs he' hp d (sw (p + d) hk e) hs1
      ((agreeOut_sw e hk (by omega) (by omega)).trans hag) (by omega) (by omega)
      (by simp only [sw, Equiv.trans_apply]; rw [swap_apply_left]; exact hx)
    exact ⟨e₁, h1, h2, h3, h4.trans hG⟩

/-- **Constancy**: a sign-symmetric function is constant on standard fillings that agree outside
the block. -/
theorem SignSym.const : ∀ (L p : ℕ) {G : Fil n μ → ℚ}, SignSym p L G →
    ∀ {e e' : Fil n μ}, IsStd e → IsStd e' → AgreeOut p L e e' → G e = G e'
  | 0, p, G, _, e, e', _, _, hag => by
    have : e = e' := Equiv.ext fun i => hag i (by omega)
    rw [this]
  | L + 1, p, G, hs, e, e', he, he', hag => by
    by_cases hp : p < n
    · obtain ⟨j, hj1, hj2, hj⟩ := hag.mem_block (i := ⟨p, hp⟩) ⟨le_refl _, by simp⟩
      obtain ⟨e₁, h1, h2, h3, h4⟩ := hs.move he' hp (j.val - p) e he hag (by omega) (by omega)
        (by rw [← hj]; congr 1; ext; simp; omega)
      rw [← h4]
      refine SignSym.const L (p + 1) hs.mono h1 he' fun i hi => ?_
      by_cases hip : i.val = p
      · have : i = ⟨p, hp⟩ := Fin.ext hip
        rw [this, h3]
      · exact h2 i (by omega)
    · have : e = e' := Equiv.ext fun i => hag i (by omega)
      rw [this]

section LexSort

variable (p L : ℕ) (e : Fil n μ)

/-- The cells occupying the block `[p, p+L)` of `e`, in lexicographic order. -/
def blockCells : Finset (ℕ ×ₗ ℕ) :=
  ((Finset.univ.filter fun i : Fin n => p ≤ i.val ∧ i.val < p + L).image (cellOf e)).map
    ⟨toLex, toLex.injective⟩

theorem mem_blockCells {x : ℕ × ℕ} :
    toLex x ∈ blockCells p L e ↔ ∃ i : Fin n, (p ≤ i.val ∧ i.val < p + L) ∧ cellOf e i = x := by
  simp [blockCells]

theorem card_blockCells (h : p + L ≤ n) : (blockCells p L e).card = L := by
  rw [blockCells, Finset.card_map, Finset.card_image_of_injective _ (cellOf_injective e)]
  have : (Finset.univ.filter fun i : Fin n => p ≤ i.val ∧ i.val < p + L) =
      (Finset.Ico p (p + L)).attachFin (fun m hm => by simp at hm; omega) := by
    ext i; simp
  rw [this, Finset.card_attachFin]
  simp

variable {p L} in
/-- The `r`-th block cell in lexicographic order. -/
noncomputable def lexCell (h : p + L ≤ n) (r : Fin L) : ℕ × ℕ :=
  ofLex ((blockCells p L e).orderIsoOfFin (card_blockCells p L e h) r).val

variable {p L} in
theorem exists_lexCell (h : p + L ≤ n) (r : Fin L) :
    ∃ j : Fin n, (p ≤ j.val ∧ j.val < p + L) ∧ cellOf e j = lexCell e h r := by
  have hm : toLex (lexCell e h r) ∈ blockCells p L e :=
    ((blockCells p L e).orderIsoOfFin (card_blockCells p L e h) r).property
  exact (mem_blockCells p L e).1 hm

variable {p L} in
theorem lexCell_injective (h : p + L ≤ n) : Function.Injective (lexCell e h) := by
  intro r r' hr
  have := ((blockCells p L e).orderIsoOfFin (card_blockCells p L e h)).injective
    (Subtype.ext (ofLex.injective hr))
  exact this

variable {p L} in
theorem lexCell_le_iff (h : p + L ≤ n) {r r' : Fin L} (hle : lexCell e h r ≤ lexCell e h r') :
    r ≤ r' := by
  have h1 := Prod.Lex.toLex_mono hle
  exact ((blockCells p L e).orderIsoOfFin (card_blockCells p L e h)).le_iff_le.1
    (show (_ : (blockCells p L e)) ≤ _ from h1)

variable {p L} in
/-- The rank-based block permutation. -/
noncomputable def sortFun (h : p + L ≤ n) (i : Fin n) : Fin n :=
  if hi : p ≤ i.val ∧ i.val < p + L then
    (exists_lexCell e h ⟨i.val - p, by omega⟩).choose
  else i

variable {p L} in
theorem sortFun_block (h : p + L ≤ n) {i : Fin n} (hi : p ≤ i.val ∧ i.val < p + L) :
    cellOf e (sortFun e h i) = lexCell e h ⟨i.val - p, by omega⟩ := by
  simp only [sortFun, hi, and_self, dite_true]
  exact (exists_lexCell e h _).choose_spec.2

variable {p L} in
theorem sortFun_mem_block (h : p + L ≤ n) {i : Fin n} (hi : p ≤ i.val ∧ i.val < p + L) :
    p ≤ (sortFun e h i).val ∧ (sortFun e h i).val < p + L := by
  simp only [sortFun, hi, and_self, dite_true]
  exact (exists_lexCell e h _).choose_spec.1

variable {p L} in
theorem sortFun_injective (h : p + L ≤ n) : Function.Injective (sortFun e h) := by
  intro i j hij
  by_cases hi : p ≤ i.val ∧ i.val < p + L <;> by_cases hj : p ≤ j.val ∧ j.val < p + L
  · have h1 := sortFun_block e h hi
    have h2 := sortFun_block e h hj
    rw [hij, h2] at h1
    have := lexCell_injective e h h1
    simp [Fin.ext_iff] at this
    exact Fin.ext (by omega)
  · have := sortFun_mem_block e h hi
    rw [hij] at this
    simp only [sortFun, hj, dite_false] at this
  · have := sortFun_mem_block e h hj
    rw [← hij] at this
    simp only [sortFun, hi, dite_false] at this
  · simpa [sortFun, hi, hj] using hij

variable {p L} in
/-- The filling `e` with its block re-sorted lexicographically. -/
noncomputable def sortFil (h : p + L ≤ n) : Fil n μ :=
  Equiv.trans
    (Equiv.ofBijective (sortFun e h) (Finite.injective_iff_bijective.1 (sortFun_injective e h))) e

variable {p L} in
theorem cellOf_sortFil (h : p + L ≤ n) (i : Fin n) :
    cellOf (sortFil e h) i = cellOf e (sortFun e h i) := rfl

variable {p L} in
theorem agreeOut_sortFil (h : p + L ≤ n) : AgreeOut p L (sortFil e h) e := by
  intro i hi
  simp only [sortFil, Equiv.trans_apply, Equiv.ofBijective_apply, sortFun]
  have : ¬ (p ≤ i.val ∧ i.val < p + L) := by omega
  simp only [this, dite_false]

variable {p L} in
theorem isStd_sortFil {e : Fil n μ} (he : IsStd e) (h : p + L ≤ n) : IsStd (sortFil e h) := by
  intro i j hij
  rw [cellOf_sortFil, cellOf_sortFil] at hij
  by_cases hi : p ≤ i.val ∧ i.val < p + L <;> by_cases hj : p ≤ j.val ∧ j.val < p + L
  · rw [sortFun_block e h hi, sortFun_block e h hj] at hij
    have h2 := lexCell_le_iff e h hij
    simp [Fin.le_def] at h2
    rw [Fin.le_def]; omega
  · have := he _ _ hij
    have hm := sortFun_mem_block e h hi
    have hjj : sortFun e h j = j := by simp only [sortFun, hj, dite_false]
    rw [hjj] at this
    rw [Fin.le_def] at this ⊢
    omega
  · have := he _ _ hij
    have hm := sortFun_mem_block e h hj
    have hii : sortFun e h i = i := by simp only [sortFun, hi, dite_false]
    rw [hii] at this
    rw [Fin.le_def] at this ⊢
    omega
  · have := he _ _ hij
    simpa [sortFun, hi, hj] using this

variable {p L} in
theorem exists_rank (h : p + L ≤ n) {i : Fin n} (hi : p ≤ i.val ∧ i.val < p + L) :
    ∃ r : Fin L, lexCell e h r = cellOf e i := by
  have hm : toLex (cellOf e i) ∈ blockCells p L e := (mem_blockCells p L e).2 ⟨i, hi, rfl⟩
  refine ⟨((blockCells p L e).orderIsoOfFin (card_blockCells p L e h)).symm ⟨_, hm⟩, ?_⟩
  simp [lexCell]

variable {p L} in
theorem cellOf_sortFil_rank (h : p + L ≤ n) (r : Fin L) :
    cellOf (sortFil e h) ⟨p + r.val, by omega⟩ = lexCell e h r := by
  rw [cellOf_sortFil, sortFun_block e h ⟨by simp, by simp⟩]
  congr 1
  ext; simp

/-- **Vanishing**: a sign-symmetric function vanishes on a class whose block contains two
horizontally adjacent cells. -/
theorem SignSym.eq_zero_of_adj {p L : ℕ} {G : Fil n μ → ℚ} (hG : Supp G) (hs : SignSym p L G)
    (h : p + L ≤ n) {e : Fil n μ} (he : IsStd e) {i j : Fin n} (hi : p ≤ i.val ∧ i.val < p + L)
    (hj : p ≤ j.val ∧ j.val < p + L)
    (hxy : cellOf e j = ((cellOf e i).1, (cellOf e i).2 + 1)) : G e = 0 := by
  have hs'' := isStd_sortFil he h
  rw [SignSym.const L p hs he hs'' (agreeOut_sortFil e h).symm]
  obtain ⟨rx, hrx⟩ := exists_rank e h hi
  obtain ⟨ry, hry⟩ := exists_rank e h hj
  set x := cellOf e i
  -- `ry = rx + 1`
  have hlt : rx < ry := by
    have hle : lexCell e h rx ≤ lexCell e h ry := by
      rw [hrx, hry, hxy]; exact ⟨le_refl _, Nat.le_succ _⟩
    refine lt_of_le_of_ne (lexCell_le_iff e h hle) (fun he' => ?_)
    rw [he', hry, hxy] at hrx
    have := congrArg Prod.snd hrx
    simp at this
  have hsucc : ry.val = rx.val + 1 := by
    by_contra hne
    have hr : rx.val + 1 < L := by omega
    set z := lexCell e h ⟨rx.val + 1, hr⟩
    have h1 : toLex x < toLex z := by
      rw [← hrx]
      exact ((blockCells p L e).orderIsoOfFin (card_blockCells p L e h)).strictMono
        (show rx < ⟨rx.val + 1, hr⟩ by simp [Fin.lt_def])
    have h2 : toLex z < toLex (x.1, x.2 + 1) := by
      rw [← hxy, ← hry]
      exact ((blockCells p L e).orderIsoOfFin (card_blockCells p L e h)).strictMono
        (show (⟨rx.val + 1, hr⟩ : Fin L) < ry by simp [Fin.lt_def]; omega)
    rw [Prod.Lex.toLex_lt_toLex] at h1 h2
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> omega
  have hk : p + rx.val + 1 < n := by omega
  refine hs.eq_zero_of_row hG hs'' hk (by omega) (by omega) ?_
  have e1 : cellOf (sortFil e h) ⟨p + rx.val, by omega⟩ = x :=
    (cellOf_sortFil_rank e h rx).trans hrx
  have e2 : cellOf (sortFil e h) ⟨p + rx.val + 1, hk⟩ = (x.1, x.2 + 1) := by
    have h3 := cellOf_sortFil_rank e h ry
    rw [hry, hxy] at h3
    rw [← h3]
    congr 2
    omega
  rw [e2, e1]

end LexSort

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

open GZ Cone

variable {n : ℕ} {μ : YoungDiagram}

/-- The segment `[p, p+L)`. -/
def InSeg (p L : ℕ) (x : Fin n) : Prop := p ≤ x.val ∧ x.val < p + L

instance (p L : ℕ) : DecidablePred (InSeg (n := n) p L) := fun x => by unfold InSeg; infer_instance

/-- `Fin L` as the segment `[p, p+L)`. -/
def segEquiv (p L : ℕ) (h : p + L ≤ n) : Fin L ≃ {x : Fin n // InSeg p L x} where
  toFun i := ⟨⟨p + i.val, by omega⟩, by simp only [InSeg]; omega⟩
  invFun x := ⟨x.val.val - p, by have := x.property; simp only [InSeg] at this; omega⟩
  left_inv i := Fin.ext (show p + i.val - p = i.val by omega)
  right_inv x := Subtype.ext (Fin.ext (show p + (x.val.val - p) = x.val.val by
    have := x.property; simp only [InSeg] at this; omega))

/-- `S_L` acting on the segment `[p, p+L)`. -/
def segHom (p L : ℕ) (h : p + L ≤ n) : Perm (Fin L) →* Perm (Fin n) :=
  Perm.extendDomainHom (segEquiv p L h)

theorem segHom_apply_seg (p L : ℕ) (h : p + L ≤ n) (σ : Perm (Fin L)) (i : Fin L) :
    segHom p L h σ ⟨p + i.val, by omega⟩ = ⟨p + (σ i).val, by omega⟩ := by
  have := Perm.extendDomain_apply_image σ (segEquiv p L h) i
  simpa [segHom, segEquiv] using this

theorem segHom_apply_not (p L : ℕ) (h : p + L ≤ n) (σ : Perm (Fin L)) {x : Fin n}
    (hx : ¬ InSeg p L x) : segHom p L h σ x = x :=
  Perm.extendDomain_apply_not_subtype σ (segEquiv p L h) hx

theorem segHom_swap (p L : ℕ) (h : p + L ≤ n) (i : ℕ) (hi : i + 1 < L) :
    segHom p L h (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) =
      swap (⟨p + i, by omega⟩ : Fin n) ⟨p + i + 1, by omega⟩ := by
  ext x
  by_cases hx : InSeg p L x
  · obtain ⟨j, hj⟩ : ∃ j : Fin L, x = ⟨p + j.val, by omega⟩ :=
      ⟨⟨x.val - p, by simp only [InSeg] at hx; omega⟩,
         Fin.ext (by simp only [InSeg] at hx; simp; omega)⟩
    subst hj
    rw [segHom_apply_seg]
    simp only [swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega
  · rw [segHom_apply_not _ _ _ _ hx, swap_apply_of_ne_of_ne]
    · intro h'; rw [h'] at hx; simp only [InSeg] at hx; omega
    · intro h'; rw [h'] at hx; simp only [InSeg] at hx; omega

theorem shiftHom_eq_segHom (a t : ℕ) (hn : a + t + t ≤ n) :
    shiftHom a t hn = segHom (a + t) t hn := by
  ext σ x
  by_cases hx : InSeg (a + t) t x
  · obtain ⟨j, hj⟩ : ∃ j : Fin t, x = ⟨a + t + j.val, by omega⟩ :=
      ⟨⟨x.val - (a + t), by simp only [InSeg] at hx; omega⟩,
        Fin.ext (by simp only [InSeg] at hx; simp; omega)⟩
    subst hj
    rw [segHom_apply_seg]
    have e : (⟨a + t + j.val, by omega⟩ : Fin n) = ((shiftEquiv a t hn) j : Fin n) := rfl
    simp only [shiftHom, Perm.extendDomainHom_apply]
    rw [e, Perm.extendDomain_apply_image]
    rfl
  · simp only [shiftHom, Perm.extendDomainHom_apply]
    rw [Perm.extendDomain_apply_not_subtype _ _ (by simpa [InN, InSeg] using hx),
      segHom_apply_not _ _ _ _ hx]

/-- The sign idempotent of the segment `[p, p+L)` in the seminormal representation over `ℚ`. -/
noncomputable def SQ (p L : ℕ) (h : p + L ≤ n) : Matrix (SYT n μ) (SYT n μ) ℚ :=
  ∑ σ : Perm (Fin L), (((Perm.sign σ : ℤ) : ℚ) / (L.factorial : ℚ)) • rep n μ (segHom p L h σ)

theorem sign_mul_self_rat {L : ℕ} (σ : Perm (Fin L)) :
    ((Perm.sign σ : ℤ) : ℚ) * ((Perm.sign σ : ℤ) : ℚ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem rep_segHom_mul_SQ (p L : ℕ) (h : p + L ≤ n) (τ : Perm (Fin L)) :
    rep n μ (segHom p L h τ) * SQ p L h = ((Perm.sign τ : ℤ) : ℚ) • SQ p L h := by
  simp only [SQ, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, ← map_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  simp only [Equiv.coe_mulLeft, smul_smul, Perm.sign_mul, Units.val_mul, Int.cast_mul]
  congr 1
  have h1 := sign_mul_self_rat τ
  field_simp
  linear_combination (-1 : ℚ) * h1

theorem M_mul_SQ (p L : ℕ) (h : p + L ≤ n) (i : ℕ) (hi : i + 1 < L) :
    M (μ := μ) (p + i) (by omega) * SQ p L h = - SQ p L h := by
  have := rep_segHom_mul_SQ (μ := μ) p L h (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)
  rw [segHom_swap, rep_swap, Perm.sign_swap (by simp)] at this
  rw [this]
  simp

theorem SQ_mul_SQ (p L : ℕ) (h : p + L ≤ n) : SQ (μ := μ) p L h * SQ p L h = SQ p L h := by
  nth_rewrite 1 [SQ]
  simp only [Finset.sum_mul, smul_mul_assoc, rep_segHom_mul_SQ, smul_smul]
  rw [← Finset.sum_smul]
  have : ∑ σ : Perm (Fin L), ((Perm.sign σ : ℤ) : ℚ) / (L.factorial : ℚ) * ((Perm.sign σ : ℤ) : ℚ) =
      1 := by
    have hs := sign_mul_self_rat (L := L)
    simp only [div_mul_eq_mul_div, hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    have : (L.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero L)
    field_simp
  rw [this, one_smul]

end Seminormal
end Lieb

end

section

open Equiv

namespace Lieb
namespace Seminormal

variable {n : ℕ} {μ : YoungDiagram}

theorem blockCells_sw {p L : ℕ} (e : Fil n μ) {k : ℕ} (hk : k + 1 < n) (h1 : p ≤ k)
    (h2 : k + 1 < p + L) : blockCells p L (sw k hk e) = blockCells p L e := by
  ext x
  change toLex (ofLex x) ∈ _ ↔ toLex (ofLex x) ∈ _
  rw [mem_blockCells, mem_blockCells]
  constructor
  · rintro ⟨i, hi, hix⟩
    refine ⟨Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i, ?_, hix⟩
    simp only [swap_apply_def]
    split_ifs with ha hb <;> simp_all [Fin.ext_iff] <;> omega
  · rintro ⟨i, hi, hix⟩
    refine ⟨Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i, ?_, ?_⟩
    · simp only [swap_apply_def]
      split_ifs with ha hb <;> simp_all [Fin.ext_iff] <;> omega
    · rw [cellOf_sw, swap_apply_self, hix]

/-- Re-sorting is unchanged by an adjacent swap inside the block. -/
theorem sortFil_sw {p L : ℕ} (h : p + L ≤ n) (e : Fil n μ) {k : ℕ} (hk : k + 1 < n) (h1 : p ≤ k)
    (h2 : k + 1 < p + L) : sortFil (sw k hk e) h = sortFil e h := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change cellOf (sortFil (sw k hk e) h) i = cellOf (sortFil e h) i
  by_cases hi : p ≤ i.val ∧ i.val < p + L
  · rw [cellOf_sortFil, cellOf_sortFil, sortFun_block _ h hi, sortFun_block _ h hi]
    have key : ∀ (s s' : Finset (ℕ ×ₗ ℕ)) (hs : s.card = L) (hs' : s'.card = L), s = s' →
        ∀ r, (s.orderIsoOfFin hs r).val = (s'.orderIsoOfFin hs' r).val := by
      rintro s s' hs hs' rfl r; rfl
    simp only [lexCell]
    rw [key _ _ _ _ (blockCells_sw e hk h1 h2)]
  · have e1 := agreeOut_sortFil (sw k hk e) h i (by omega)
    have e2 := agreeOut_sortFil e h i (by omega)
    have e3 := agreeOut_sw (p := p) (L := L) e hk h1 h2 i (by omega)
    simp only [cellOf]
    rw [e1, e2, e3]

end Seminormal
end Lieb

namespace Lieb
namespace Seminormal

variable {n : ℕ} {μ : YoungDiagram}

theorem blockCells_sw_out {p L : ℕ} (e : Fil n μ) {k : ℕ} (hk : k + 1 < n)
    (hkb : k + 1 < p ∨ p + L ≤ k) : blockCells p L (sw k hk e) = blockCells p L e := by
  ext x
  change toLex (ofLex x) ∈ _ ↔ toLex (ofLex x) ∈ _
  rw [mem_blockCells, mem_blockCells]
  have hfix : ∀ i : Fin n, (p ≤ i.val ∧ i.val < p + L) →
      cellOf (sw k hk e) i = cellOf e i := fun i hi =>
    cellOf_sw_of_ne hk e (by omega) (by omega)
  constructor
  · rintro ⟨i, hi, hix⟩; exact ⟨i, hi, (hfix i hi).symm.trans hix⟩
  · rintro ⟨i, hi, hix⟩; exact ⟨i, hi, (hfix i hi).trans hix⟩

theorem sortFil_sw_out {p L : ℕ} (h : p + L ≤ n) (e : Fil n μ) {k : ℕ} (hk : k + 1 < n)
    (hkb : k + 1 < p ∨ p + L ≤ k) : sortFil (sw k hk e) h = sw k hk (sortFil e h) := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change cellOf (sortFil (sw k hk e) h) i = cellOf (sw k hk (sortFil e h)) i
  rw [cellOf_sw]
  by_cases hi : p ≤ i.val ∧ i.val < p + L
  · have hsi : Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i = i :=
      swap_apply_of_ne_of_ne (fun h' => by rw [h'] at hi; simp at hi; omega)
        (fun h' => by rw [h'] at hi; simp at hi; omega)
    rw [hsi, cellOf_sortFil, cellOf_sortFil, sortFun_block _ h hi, sortFun_block _ h hi]
    have key : ∀ (s s' : Finset (ℕ ×ₗ ℕ)) (hs : s.card = L) (hs' : s'.card = L), s = s' →
        ∀ r, (s.orderIsoOfFin hs r).val = (s'.orderIsoOfFin hs' r).val := by
      rintro s s' hs hs' rfl r; rfl
    simp only [lexCell]
    rw [key _ _ _ _ (blockCells_sw_out e hk hkb)]
  · have hsi : ¬ (p ≤ (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i).val ∧
        (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i).val < p + L) := by
      simp only [swap_apply_def]
      split_ifs with h1 h2
      · simp; omega
      · simp; omega
      · exact hi
    have e1 := agreeOut_sortFil (sw k hk e) h i (by omega)
    have e2 := agreeOut_sortFil e h (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i)
      (by omega)
    simp only [cellOf]
    rw [e1, e2]
    rfl

/-- The canonical representative of a class: both blocks re-sorted. -/
noncomputable def canon (a t : ℕ) (h : a + t + t ≤ n) (e : Fil n μ) : Fil n μ :=
  sortFil (sortFil e (by omega : a + t ≤ n)) h

theorem canon_sw_old {a t : ℕ} (h : a + t + t ≤ n) (e : Fil n μ) {k : ℕ} (hk : k + 1 < n)
    (h1 : a ≤ k) (h2 : k + 1 < a + t) : canon a t h (sw k hk e) = canon a t h e := by
  simp only [canon, sortFil_sw _ e hk h1 h2]

theorem canon_sw_new {a t : ℕ} (h : a + t + t ≤ n) (e : Fil n μ) {k : ℕ} (hk : k + 1 < n)
    (h1 : a + t ≤ k) (h2 : k + 1 < a + t + t) : canon a t h (sw k hk e) = canon a t h e := by
  simp only [canon]
  rw [sortFil_sw_out _ e hk (Or.inr h1), sortFil_sw h _ hk h1 h2]

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

open GZ Cone

variable {n : ℕ} {μ : YoungDiagram}

/-- The rational shape projection. -/
def PrQ (k : ℕ) (l : Nat.Partition k) : Matrix (SYT n μ) (SYT n μ) ℚ :=
  Matrix.diagonal fun c => if Sh c k l then 1 else 0

theorem PrQ_map (k : ℕ) (l : Nat.Partition k) :
    (PrQ (n := n) (μ := μ) k l).map (algebraMap ℚ ℂ) = Pr k l := by
  ext c c'
  simp only [PrQ, Pr, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- `Sh` at level `k'` is unchanged by an adjacent swap away from the boundary `k'`. -/
theorem sh_sw_iff {c c' : SYT n μ} {k : ℕ} (hk : k + 1 < n) (hcc : c'.val = sw k hk c.val) {k' : ℕ}
    (hkk : k' ≤ k ∨ k + 2 ≤ k') (l : Nat.Partition k') : Sh c' k' l ↔ Sh c k' l := by
  have hsw : ∀ i : Fin n, (i.val < k' ↔
      (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i).val < k') := by
    intro i
    by_cases h1 : i.val = k
    · have : i = ⟨k, by omega⟩ := Fin.ext h1
      rw [this, swap_apply_left]; simp only; omega
    · by_cases h2 : i.val = k + 1
      · have : i = ⟨k + 1, hk⟩ := Fin.ext h2
        rw [this, swap_apply_right]; simp only; omega
      · rw [swap_apply_of_ne_of_ne (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))]
  constructor
  · intro h i
    have := h (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i)
    rw [hcc, cellOf_sw, swap_apply_self] at this
    rw [hsw i]; exact this
  · intro h i
    rw [hcc, cellOf_sw, hsw i]
    exact h _

theorem PrQ_mul_M_comm (k : ℕ) (hk : k + 1 < n) {k' : ℕ} (hkk : k' ≤ k ∨ k + 2 ≤ k')
    (l : Nat.Partition k') : PrQ (μ := μ) k' l * M k hk = M k hk * PrQ k' l := by
  ext c c'
  simp only [PrQ, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h1 : c' = c
  · subst h1; ring
  by_cases h2 : c'.val = sw k hk c.val
  · simp only [sh_sw_iff hk h2 hkk l]; ring
  · simp [M, h1, h2]

/-- Closure induction over `S_L` generated by adjacent transpositions. -/
theorem perm_induction {L : ℕ} (P : Perm (Fin L) → Prop) (h1 : P 1)
    (hmul : ∀ σ τ, P σ → P τ → P (σ * τ))
    (hgen : ∀ (i : ℕ) (hi : i + 1 < L), P (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)) : ∀ σ, P σ := by
  cases L with
  | zero => intro σ; rwa [Subsingleton.elim σ 1]
  | succ L =>
    intro σ
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin L => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hgen i.val (by omega)
    | one => exact h1
    | mul x y _ _ hx hy => exact hmul x y hx hy

theorem rep_segHom_comm {p L : ℕ} (h : p + L ≤ n) (A : Matrix (SYT n μ) (SYT n μ) ℚ)
    (hA : ∀ (i : ℕ) (hi : i + 1 < L), A * M (p + i) (by omega) = M (p + i) (by omega) * A)
    (σ : Perm (Fin L)) : A * rep n μ (segHom p L h σ) = rep n μ (segHom p L h σ) * A := by
  refine perm_induction (fun σ => A * rep n μ (segHom p L h σ) = rep n μ (segHom p L h σ) * A)
    (by simp) (fun σ τ hσ hτ => ?_) (fun i hi => ?_) σ
  · simp only [map_mul]
    rw [← mul_assoc, hσ, mul_assoc, hτ, mul_assoc]
  · rw [segHom_swap, rep_swap]
    exact hA i hi

theorem SQ_comm {p L : ℕ} (h : p + L ≤ n) (A : Matrix (SYT n μ) (SYT n μ) ℚ)
    (hA : ∀ (i : ℕ) (hi : i + 1 < L), A * M (p + i) (by omega) = M (p + i) (by omega) * A) :
    A * SQ p L h = SQ p L h * A := by
  simp only [SQ, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    rep_segHom_comm h A hA]

theorem M_comm_far {k l : ℕ} (hk : k + 1 < n) (hl : l + 1 < n) (hkl : k + 2 ≤ l ∨ l + 2 ≤ k) :
    M (μ := μ) k hk * M l hl = M l hl * M k hk := by
  rcases hkl with h | h
  · exact M_comm hk hl h
  · exact (M_comm hl hk h).symm

theorem blockSwap_old {a t : ℕ} (h : a + t + t ≤ n) (i : ℕ) (hi : i < t) :
    (blockSwap a t : Perm (Fin n)) ⟨a + i, by omega⟩ = ⟨a + t + i, by omega⟩ := by
  have c1 : a ≤ a + i ∧ a + i < a + t ∧ a + i + t < n := by omega
  change blockSwapFun a t _ = _
  simp only [blockSwapFun, c1, and_self, dite_true]
  ext; simp; omega

theorem blockSwap_new {a t : ℕ} (h : a + t + t ≤ n) (i : ℕ) (hi : i < t) :
    (blockSwap a t : Perm (Fin n)) ⟨a + t + i, by omega⟩ = ⟨a + i, by omega⟩ := by
  have c1 : ¬ (a ≤ a + t + i ∧ a + t + i < a + t ∧ a + t + i + t < n) := by omega
  have c2 : a + t ≤ a + t + i ∧ a + t + i < a + t + t := by omega
  change blockSwapFun a t _ = _
  simp only [blockSwapFun, c1, c2, dite_false]
  ext; simp; omega

theorem blockSwap_out {a t : ℕ} (x : Fin n) (hx : x.val < a ∨ a + t + t ≤ x.val) :
    (blockSwap a t : Perm (Fin n)) x = x := by
  have c1 : ¬ (a ≤ x.val ∧ x.val < a + t ∧ x.val + t < n) := by omega
  have c2 : ¬ (a + t ≤ x.val ∧ x.val < a + t + t) := by omega
  change blockSwapFun a t _ = _
  simp only [blockSwapFun, c1, c2, dite_false]

theorem blockSwap_conj_segHom {a t : ℕ} (h : a + t + t ≤ n) (σ : Perm (Fin t)) :
    (blockSwap a t : Perm (Fin n)) * segHom (a + t) t h σ * blockSwap a t =
      segHom a t (by omega) σ := by
  apply Equiv.ext
  intro x
  simp only [Perm.mul_apply]
  by_cases h1 : a ≤ x.val ∧ x.val < a + t
  · obtain ⟨i, hi⟩ : ∃ i : Fin t, x = ⟨a + i.val, by omega⟩ :=
      ⟨⟨x.val - a, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [hi, blockSwap_old h i.val i.isLt, segHom_apply_seg (p := a + t) (L := t) h σ i,
      blockSwap_new h _ (σ i).isLt, segHom_apply_seg (p := a) (L := t)]
  · by_cases h2 : a + t ≤ x.val ∧ x.val < a + t + t
    · obtain ⟨i, hi⟩ : ∃ i : Fin t, x = ⟨a + t + i.val, by omega⟩ :=
        ⟨⟨x.val - (a + t), by omega⟩, Fin.ext (by simp; omega)⟩
      rw [hi, blockSwap_new h i.val i.isLt, segHom_apply_not (p := a + t) (L := t) h σ
        (by simp only [InSeg]; omega), blockSwap_old h i.val i.isLt,
        segHom_apply_not (p := a) (L := t) _ σ (by simp only [InSeg]; omega)]
    · rw [blockSwap_out x (by omega), segHom_apply_not (p := a + t) (L := t) h σ
        (by simp only [InSeg]; omega), blockSwap_out x (by omega),
        segHom_apply_not (p := a) (L := t) _ σ (by simp only [InSeg]; omega)]

theorem rep_blockSwap_mul_self {a t : ℕ} :
    rep n μ (blockSwap a t) * rep n μ (blockSwap a t) = 1 := by
  rw [← map_mul, blockSwap_mul_self, map_one]

theorem SQ_new_mul_W {a t : ℕ} (h : a + t + t ≤ n) :
    SQ (μ := μ) (a + t) t h * rep n μ (blockSwap a t) =
      rep n μ (blockSwap a t) * SQ a t (by omega) := by
  have key : rep n μ (blockSwap a t) * SQ (μ := μ) (a + t) t h * rep n μ (blockSwap a t) =
      SQ a t (by omega) := by
    simp only [SQ, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul,
      blockSwap_conj_segHom]
  calc SQ (μ := μ) (a + t) t h * rep n μ (blockSwap a t)
      = (rep n μ (blockSwap a t) * rep n μ (blockSwap a t)) * SQ (a + t) t h *
          rep n μ (blockSwap a t) := by rw [rep_blockSwap_mul_self, one_mul]
    _ = rep n μ (blockSwap a t) * (rep n μ (blockSwap a t) * SQ (a + t) t h *
          rep n μ (blockSwap a t)) := by simp only [mul_assoc]
    _ = rep n μ (blockSwap a t) * SQ a t (by omega) := by rw [key]

section Reduce

variable {a t : ℕ} (h : a + t + t ≤ n) (d : SYT n μ → ℚ) (β : Nat.Partition (a + t))

/-- Invariance of a diagonal weight under adjacent swaps at positions `≥ a`. -/
def PrefInv (a : ℕ) (d : SYT n μ → ℚ) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < n) (c c' : SYT n μ), a ≤ k → c'.val = sw k hk c.val → d c' = d c

/-- The joint slice projection `P = diag(d) Π^{(a+t)}_β`. -/
def Pj : Matrix (SYT n μ) (SYT n μ) ℚ := Matrix.diagonal d * PrQ (a + t) β

theorem diag_mul_M_comm (k : ℕ) (hk : k + 1 < n)
    (hd : ∀ c c' : SYT n μ, c'.val = sw k hk c.val → d c' = d c) :
    Matrix.diagonal d * M k hk = M k hk * Matrix.diagonal d := by
  ext c c'
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h1 : c' = c
  · subst h1; ring
  by_cases h2 : c'.val = sw k hk c.val
  · rw [hd c c' h2]; ring
  · simp [M, h1, h2]

theorem Pj_comm_M {d : SYT n μ → ℚ} (hd : PrefInv a d) (k : ℕ) (hk : k + 1 < n)
    (hkk : (a ≤ k ∧ k + 1 < a + t) ∨ a + t ≤ k) :
    Pj (μ := μ) d β * M k hk = M k hk * Pj d β := by
  rw [Pj, mul_assoc, PrQ_mul_M_comm (k' := a + t) k hk (by omega), ← mul_assoc,
    diag_mul_M_comm d k hk (fun c c' hcc => hd k hk c c' (by omega) hcc), mul_assoc]

theorem Pj_comm_SO {d : SYT n μ → ℚ} (hd : PrefInv a d) :
    Pj (μ := μ) d β * SQ a t (le_trans (Nat.le_add_right _ _) h) =
      SQ a t (le_trans (Nat.le_add_right _ _) h) * Pj d β :=
  SQ_comm _ _ fun i hi => Pj_comm_M β hd (a + i) (by omega) (Or.inl ⟨by omega, by omega⟩)

theorem Pj_comm_SN {d : SYT n μ → ℚ} (hd : PrefInv a d) :
    Pj (μ := μ) d β * SQ (a + t) t h = SQ (a + t) t h * Pj d β :=
  SQ_comm _ _ fun i hi => Pj_comm_M β hd (a + t + i) (by omega) (Or.inr (by omega))

theorem trace_insert_abs {ι : Type*} [Fintype ι] (P SO SN RW : Matrix ι ι ℚ)
    (hSN : SN * SN = SN) (hW : SN * RW = RW * SO) (hPO : P * SO = SO * P) :
    Matrix.trace (P * SN * RW) = Matrix.trace (P * SO * SN * RW) := by
  calc Matrix.trace (P * SN * RW) = Matrix.trace ((P * SN) * (SN * RW)) := by
        rw [← mul_assoc, mul_assoc P SN SN, hSN]
    _ = Matrix.trace ((SN * RW) * (P * SN)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((SO * (P * SN)) * RW) := by
        rw [hW, mul_assoc, Matrix.trace_mul_comm]
    _ = Matrix.trace (P * SO * SN * RW) := by
        rw [← mul_assoc SO, ← hPO]

/-- Inserting the old sign idempotent does not change the column trace. -/
theorem trace_insert {d : SYT n μ → ℚ} (hd : PrefInv a d) :
    Matrix.trace (Pj (μ := μ) d β * SQ (a + t) t h * rep n μ (blockSwap a t)) =
      Matrix.trace (Pj d β * SQ a t (le_trans (Nat.le_add_right _ _) h) * SQ (a + t) t h
        * rep n μ (blockSwap a t)) :=
  trace_insert_abs _ _ _ _ (SQ_mul_SQ _ _ _) (SQ_new_mul_W h) (Pj_comm_SO h β hd)

/-- The column operator `X = P S_O S_N`. -/
noncomputable def Xop : Matrix (SYT n μ) (SYT n μ) ℚ :=
  Pj d β * SQ a t (le_trans (Nat.le_add_right _ _) h) * SQ (a + t) t h

theorem M_mul_Xop {d : SYT n μ → ℚ} (hd : PrefInv a d) (k : ℕ) (hk : k + 1 < n)
  (hkk : (a ≤ k ∧ k + 1 < a + t) ∨
    (a + t ≤ k ∧ k + 1 < a + t + t)) : M (μ := μ) k hk * Xop h d β = - Xop h d β := by
  rw [Xop, ← mul_assoc, ← mul_assoc, ← Pj_comm_M β hd k hk (by omega), mul_assoc (Pj d β),
    mul_assoc (Pj d β)]
  rcases hkk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨i, rfl⟩ : ∃ i, k = a + i := ⟨k - a, by omega⟩
    rw [M_mul_SQ a t (le_trans (Nat.le_add_right _ _) h) i (by omega)]
    simp only [neg_mul, mul_neg, neg_inj]
    exact (mul_assoc _ _ _).symm
  · obtain ⟨i, rfl⟩ : ∃ i, k = a + t + i := ⟨k - (a + t), by omega⟩
    have hc : M (μ := μ) (a + t + i) hk * SQ a t (le_trans (Nat.le_add_right _ _) h) =
        SQ a t (le_trans (Nat.le_add_right _ _) h) * M (a + t + i) hk :=
      SQ_comm _ _ fun j hj => M_comm_far (k := a + t + i) (l := a + j) hk (by omega)
        (Or.inr (by omega))
    rw [hc, mul_assoc (SQ a t _), M_mul_SQ (a + t) t h i (by omega)]
    simp only [mul_neg, neg_inj]
    exact (mul_assoc _ _ _).symm

end Reduce

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

open GZ Cone

variable {n : ℕ} {μ : YoungDiagram}

section Reduce2

variable {a t : ℕ} (h : a + t + t ≤ n) (d : SYT n μ → ℚ) (β : Nat.Partition (a + t))

/-- A matrix preserves functions supported on the fibre `canon = Φ`. -/
def FibPres (Φ : Fil n μ) (A : Matrix (SYT n μ) (SYT n μ) ℚ) : Prop :=
  ∀ f : SYT n μ → ℚ, (∀ c, f c ≠ 0 → canon a t h c.val = Φ) →
    ∀ c, (A *ᵥ f) c ≠ 0 → canon a t h c.val = Φ

theorem FibPres.mul {Φ : Fil n μ} {A B : Matrix (SYT n μ) (SYT n μ) ℚ} (hA : FibPres h Φ A)
    (hB : FibPres h Φ B) : FibPres h Φ (A * B) := fun f hf c hc => by
  rw [← Matrix.mulVec_mulVec] at hc
  exact hA _ (hB f hf) c hc

theorem FibPres.one (Φ : Fil n μ) : FibPres h Φ (1 : Matrix (SYT n μ) (SYT n μ) ℚ) :=
  fun f hf c hc => hf c (by simpa using hc)

theorem FibPres.sum {Φ : Fil n μ} {ι : Type*} (s : Finset ι) (A : ι → Matrix (SYT n μ) (SYT n μ) ℚ)
    (hA : ∀ i, FibPres h Φ (A i)) : FibPres h Φ (∑ i ∈ s, A i) := by
  classical
  intro f hf c hc
  rw [Matrix.sum_mulVec, Finset.sum_apply] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  exact hA i f hf c hi

theorem FibPres.smul {Φ : Fil n μ} {A : Matrix (SYT n μ) (SYT n μ) ℚ} (r : ℚ) (hA : FibPres h Φ A) :
    FibPres h Φ (r • A) := fun f hf c hc => by
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hc
  exact hA f hf c (right_ne_zero_of_mul hc)

theorem FibPres.diag {Φ : Fil n μ} (d : SYT n μ → ℚ) : FibPres h Φ (Matrix.diagonal d) :=
  fun f hf c hc => by
    rw [Matrix.mulVec_diagonal] at hc
    exact hf c (right_ne_zero_of_mul hc)

theorem FibPres.gen {Φ : Fil n μ} (k : ℕ) (hk : k + 1 < n)
    (hkk : (a ≤ k ∧ k + 1 < a + t) ∨ (a + t ≤ k ∧ k + 1 < a + t + t)) :
    FibPres h Φ (M (μ := μ) k hk) := by
  intro f hf c hc
  rw [M_mulVec] at hc
  have hcs : canon a t h (sw k hk c.val) = canon a t h c.val := by
    rcases hkk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact canon_sw_old (a := a) (t := t) h c.val hk h1 h2
    · exact canon_sw_new (a := a) (t := t) h c.val hk h1 h2
  by_contra hne
  apply hc
  simp only [U, c.property, ite_true]
  have e1 : ext f c.val = 0 := by
    simp only [ext, c.property, dite_true]
    by_contra h'; exact hne (hf c h')
  have e2 : ext f (sw k hk c.val) = 0 := by
    simp only [ext]
    split_ifs with hs
    · by_contra h'; exact hne (hcs.symm.trans (hf ⟨_, hs⟩ h'))
    · rfl
  rw [e1, e2]; ring

theorem FibPres.rep_seg {Φ : Fil n μ} {p L : ℕ} (hpL : p + L ≤ n)
    (hgen : ∀ (i : ℕ) (hi : i + 1 < L), FibPres h Φ (M (μ := μ) (p + i) (by omega)))
    (σ : Perm (Fin L)) : FibPres h Φ (rep n μ (segHom p L hpL σ)) := by
  refine perm_induction (fun σ => FibPres h Φ (rep n μ (segHom p L hpL σ))) ?_ ?_ ?_ σ
  · simpa using FibPres.one h Φ
  · intro σ τ hσ hτ
    simpa using hσ.mul h hτ
  · intro i hi
    rw [segHom_swap, rep_swap]
    exact hgen i hi

theorem FibPres.Xop (Φ : Fil n μ) : FibPres h Φ (Xop (μ := μ) h d β) := by
  have hO : FibPres h Φ (SQ (μ := μ) a t (le_trans (Nat.le_add_right _ _) h)) :=
    FibPres.sum h _ _ fun σ => (FibPres.rep_seg h _ (fun i hi =>
      FibPres.gen h (a + i) (by omega) (Or.inl ⟨by omega, by omega⟩)) σ).smul h _
  have hN : FibPres h Φ (SQ (μ := μ) (a + t) t h) :=
    FibPres.sum h _ _ fun σ => (FibPres.rep_seg h _ (fun i hi =>
      FibPres.gen h (a + t + i) (by omega) (Or.inr ⟨by omega, by omega⟩)) σ).smul h _
  have hP : FibPres h Φ (Pj (μ := μ) d β) := by
    rw [Pj, PrQ, Matrix.diagonal_mul_diagonal]
    exact FibPres.diag h _
  exact (hP.mul h hO).mul h hN

/-- The fibre indicator of the class of `c`. -/
noncomputable def fibInd (c : SYT n μ) : SYT n μ → ℚ :=
  fun c' => if canon a t h c'.val = canon a t h c.val then 1 else 0

theorem signSym_ext_Xop_col {d : SYT n μ → ℚ} (hd : PrefInv a d) (f : SYT n μ → ℚ) :
    SignSym a t (ext (Xop (μ := μ) h d β *ᵥ f)) ∧
      SignSym (a + t) t (ext (Xop (μ := μ) h d β *ᵥ f)) := by
  constructor
  · intro k hk h1 h2
    funext e
    by_cases he : IsStd e
    · have := congrFun (congrArg (· *ᵥ f) (M_mul_Xop h β hd k hk (Or.inl ⟨h1, h2⟩))) ⟨e, he⟩
      simp only [← Matrix.mulVec_mulVec, M_mulVec, Matrix.neg_mulVec, Pi.neg_apply] at this
      simp only [ext, he, dite_true]
      exact this
    · simp [U, ext, he]
  · intro k hk h1 h2
    funext e
    by_cases he : IsStd e
    · have := congrFun (congrArg (· *ᵥ f) (M_mul_Xop h β hd k hk (Or.inr ⟨h1, h2⟩))) ⟨e, he⟩
      simp only [← Matrix.mulVec_mulVec, M_mulVec, Matrix.neg_mulVec, Pi.neg_apply] at this
      simp only [ext, he, dite_true]
      exact this
    · simp [U, ext, he]

/-- Each column of `X` is a multiple of its fibre indicator. -/
theorem Xop_col {d : SYT n μ → ℚ} (hd : PrefInv a d) (c c' : SYT n μ) :
    Xop (μ := μ) h d β c' c = Xop h d β c c * fibInd h c c' := by
  set g := Xop (μ := μ) h d β *ᵥ Pi.single c 1
  have hg : ∀ c'', g c'' = Xop h d β c'' c := fun c'' => by
    simp [g, Matrix.mulVec_single]
  have hsupp : ∀ c'', g c'' ≠ 0 → canon a t h c''.val = canon a t h c.val :=
    FibPres.Xop h d β (canon a t h c.val) (Pi.single c 1) (fun c'' hc'' => by
      by_cases e : c'' = c
      · rw [e]
      · simp [e] at hc'')
  obtain ⟨sO, sN⟩ := signSym_ext_Xop_col h β hd (Pi.single c 1)
  have hconst : ∀ c'' : SYT n μ, canon a t h c''.val = canon a t h c.val → g c'' = g c := by
    intro c'' hcc
    have hO : a + t ≤ n := le_trans (Nat.le_add_right _ _) h
    have k1 : ∀ d : SYT n μ, ext g d.val = ext g (canon a t h d.val) := by
      intro d
      have s1 := isStd_sortFil d.property hO
      have s2 := isStd_sortFil s1 h
      rw [SignSym.const t a sO d.property s1 (agreeOut_sortFil d.val hO).symm]
      exact SignSym.const t (a + t) sN s1 s2 (agreeOut_sortFil _ h).symm
    have e1 := k1 c''
    have e2 := k1 c
    rw [hcc, ← e2] at e1
    simpa [ext, c''.property, c.property] using e1
  rw [← hg, ← hg, fibInd]
  split_ifs with hcc
  · rw [hconst c' hcc, mul_one]
  · rw [mul_zero]
    by_contra hne
    exact hcc (hsupp c' hne)

theorem Xop_diag_ne_zero {c : SYT n μ} (hc : Xop (μ := μ) h d β c c ≠ 0) :
    d c ≠ 0 ∧ Sh c (a + t) β := by
  rw [Xop, mul_assoc, Pj, PrQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul] at hc
  by_contra hn
  apply hc
  by_cases h1 : d c = 0
  · simp [h1]
  · by_cases h2 : Sh c (a + t) β
    · exact absurd ⟨h1, h2⟩ hn
    · simp [h2]

/-- **Trace reduction** (F4): if the swap evaluates to `K` on every fibre indicator of the slice,
the column trace is `K` times the trace of `P S_O S_N`. -/
theorem trace_reduce {d : SYT n μ → ℚ} (hd : PrefInv a d) (K : ℚ)
    (hK : ∀ c : SYT n μ, d c ≠ 0 → Sh c (a + t) β →
      (rep n μ (blockSwap a t) *ᵥ fibInd h c) c = K) :
    Matrix.trace (Pj (μ := μ) d β * SQ (a + t) t h * rep n μ (blockSwap a t)) =
      K * Matrix.trace (Xop (μ := μ) h d β) := by
  rw [trace_insert h β hd]
  change Matrix.trace (Xop h d β * rep n μ (blockSwap a t)) = _
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ∑ c', rep n μ (blockSwap a t) c c' * Xop h d β c' c =
      Xop h d β c c * (rep n μ (blockSwap a t) *ᵥ fibInd h c) c := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Xop_col h β hd c c']
    ring
  rw [e]
  by_cases hc : Xop (μ := μ) h d β c c = 0
  · rw [hc]; ring
  · obtain ⟨h1, h2⟩ := Xop_diag_ne_zero h d β hc
    rw [hK c h1 h2]; ring

end Reduce2

end Seminormal
end Lieb

end

section

open Equiv

namespace Lieb
namespace Seminormal

/-- Weight for freezing the old cell `x` of the active set `A` when `v` enters. -/
noncomputable def Lw (x : ℕ × ℕ) (A : Finset (ℕ × ℕ)) (v : ℕ × ℕ) : ℚ :=
  (-1) ^ (A.card - 1) * (cont v - cont x)⁻¹ * ∏ y ∈ A.erase x, (1 + (cont x - cont y)⁻¹)

/-- Weight for freezing the entering cell `v` itself. -/
noncomputable def Lwv (A : Finset (ℕ × ℕ)) (v : ℕ × ℕ) : ℚ :=
  ∏ y ∈ A, (-(1 + (cont v - cont y)⁻¹))

theorem Lw_step_frozen_old {A' : Finset (ℕ × ℕ)} {x y v : ℕ × ℕ} (hx : x ∈ A') (hy : y ∉ A')
    (hxy : cont x ≠ cont y) (hxv : cont x ≠ cont v) (hyv : cont y ≠ cont v) :
    (cont v - cont y)⁻¹ * Lw x A' y - (1 + (cont v - cont y)⁻¹) * Lw x A' v =
      Lw x (insert y A') v := by
  have hcard : (insert y A').card - 1 = A'.card := by
    rw [Finset.card_insert_of_notMem hy]; omega
  have hA' : 1 ≤ A'.card := Finset.card_pos.2 ⟨x, hx⟩
  have hxy' : x ≠ y := fun h => hxy (by rw [h])
  rw [Lw, Lw, Lw, hcard, Finset.erase_insert_of_ne hxy'.symm,
    Finset.prod_insert (fun h => hy (Finset.mem_of_mem_erase h))]
  obtain ⟨k, hk⟩ : ∃ k, A'.card = k + 1 := ⟨A'.card - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, pow_succ]
  set P := ∏ z ∈ A'.erase x, (1 + (cont x - cont z)⁻¹)
  have h1 : cont v - cont y ≠ 0 := sub_ne_zero.2 (Ne.symm hyv)
  have h2 : cont y - cont x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have h3 : cont v - cont x ≠ 0 := sub_ne_zero.2 (Ne.symm hxv)
  have h4 : cont x - cont y ≠ 0 := sub_ne_zero.2 hxy
  field_simp
  ring

theorem Lw_step_frozen_y {A' : Finset (ℕ × ℕ)} {y v : ℕ × ℕ} (hy : y ∉ A') :
    (cont v - cont y)⁻¹ * Lwv A' y = Lw y (insert y A') v := by
  rw [Lw, Lwv, Finset.card_insert_of_notMem hy, Nat.add_sub_cancel, Finset.erase_insert hy]
  rw [Finset.prod_neg]
  ring

theorem Lw_step_frozen_v {A' : Finset (ℕ × ℕ)} {y v : ℕ × ℕ} (hy : y ∉ A') :
    -(1 + (cont v - cont y)⁻¹) * Lwv A' v = Lwv (insert y A') v := by
  rw [Lwv, Lwv, Finset.prod_insert hy]

/-- The physical stage recursion: active set `A`, unfrozen old cells `Zr`, entering list. -/
noncomputable def Lk : Finset (ℕ × ℕ) → Finset (ℕ × ℕ) → List (ℕ × ℕ) → ℚ
  | _, Zr, [] => if Zr = ∅ then 1 else 0
  | A, Zr, v :: V => ∑ x ∈ Zr, Lw x A v * Lk (insert v (A.erase x)) (Zr.erase x) V

/-- The factor `h(v, z; S)` in `paper/paper.tex`. -/
noncomputable def hk (v z : ℕ × ℕ) (S : Finset (ℕ × ℕ)) : ℚ :=
  (cont v - cont z)⁻¹ * ∏ y ∈ S.erase z, ((1 - (cont v - cont y)⁻¹) * (1 + (cont z - cont y)⁻¹))

/-- The ordered kernel `K(V; S)` in `paper/paper.tex`. -/
noncomputable def Kh : Finset (ℕ × ℕ) → List (ℕ × ℕ) → ℚ
  | S, [] => if S = ∅ then 1 else 0
  | S, v :: V => ∑ z ∈ S, hk v z S * Kh (S.erase z) V

/-- **Vanishing**: an unfrozen old cell with a horizontally adjacent active cell on its right kills
the recursion. -/
theorem Lk_eq_zero_of_adj : ∀ (V : List (ℕ × ℕ)) (A Zr : Finset (ℕ × ℕ)) (p q : ℕ × ℕ),
    p ∈ Zr → q ∈ A → q ∉ Zr → q = (p.1, p.2 + 1) → (∀ v ∈ V, v ∉ Zr) → Lk A Zr V = 0
  | [], A, Zr, p, q, hp, _, _, _, _ => by
    simp [Lk, Finset.ne_empty_of_mem hp]
  | v :: V, A, Zr, p, q, hp, hq, hqZ, hpq, hV => by
    simp only [Lk]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hxp : x = p
    · subst hxp
      have : (1 + (cont x - cont q)⁻¹) = 0 := by
        rw [hpq]; simp only [cont]; push_cast
        have : ((x.2 : ℚ) - x.1) - ((x.2 + 1 : ℚ) - x.1) = -1 := by ring
        rw [this]; norm_num
      have hqx : q ∈ A.erase x := Finset.mem_erase.2 ⟨fun h => hqZ (h ▸ hx), hq⟩
      rw [Lw, Finset.prod_eq_zero hqx this]; ring
    · rw [Lk_eq_zero_of_adj V _ _ p q (Finset.mem_erase.2 ⟨Ne.symm hxp, hp⟩)
        (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hqZ (h ▸ hx), hq⟩))
        (fun h => hqZ (Finset.mem_of_mem_erase h)) hpq
        (fun w hw h => hV w (List.mem_cons_of_mem _ hw) (Finset.mem_of_mem_erase h)), mul_zero]

/-- Cross factor `P(S, E) = ∏_{z ∈ S, e ∈ E} (1 + 1/(z - e))`. -/
noncomputable def crossP (S E : Finset (ℕ × ℕ)) : ℚ :=
  ∏ z ∈ S, ∏ e ∈ E, (1 + (cont z - cont e)⁻¹)

/-- **Rearrangement** of the physical recursion into the `h`-form. -/
theorem Lk_eq : ∀ (V : List (ℕ × ℕ)) (S E : Finset (ℕ × ℕ)), Disjoint S E →
    (∀ v ∈ V, v ∉ S ∧ v ∉ E) → V.Nodup →
    Lk (S ∪ E) S V = (-1) ^ (((S ∪ E).card - 1) * V.length) * crossP S E * Kh S V
  | [], S, E, _, _, _ => by
    simp only [Lk, Kh, List.length_nil, mul_zero, pow_zero, one_mul]
    split_ifs with h
    · subst h; simp [crossP]
    · simp
  | v :: V, S, E, hSE, hV, hnd => by
    simp only [Lk, Kh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxE : x ∉ E := Finset.disjoint_left.1 hSE hx
    have hvS := (hV v List.mem_cons_self).1
    have hvE := (hV v List.mem_cons_self).2
    have e1 : insert v ((S ∪ E).erase x) = S.erase x ∪ insert v E := by
      ext y
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro (rfl | ⟨hyx, hy | hy⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨hyx, hy⟩
        · exact Or.inr (Or.inr hy)
      · rintro (⟨hyx, hy⟩ | rfl | hy)
        · exact Or.inr ⟨hyx, Or.inl hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => hxE (h ▸ hy), Or.inr hy⟩
    have hdisj : Disjoint (S.erase x) (insert v E) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨fun h => hvS (Finset.mem_of_mem_erase h),
        Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hSE⟩
    have hV' : ∀ w ∈ V, w ∉ S.erase x ∧ w ∉ insert v E := by
      intro w hw
      have hwv : w ≠ v := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hw)
      refine ⟨fun h => (hV w (List.mem_cons_of_mem _ hw)).1 (Finset.mem_of_mem_erase h), ?_⟩
      rw [Finset.mem_insert, not_or]
      exact ⟨hwv, (hV w (List.mem_cons_of_mem _ hw)).2⟩
    rw [e1, Lk_eq V _ _ hdisj hV' (List.nodup_cons.1 hnd).2]
    have hcard : (S.erase x ∪ insert v E).card = (S ∪ E).card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hSE,
        Finset.card_erase_of_mem hx, Finset.card_insert_of_notMem hvE]
      have := Finset.card_pos.2 ⟨x, hx⟩
      omega
    rw [hcard]
    -- algebra of the factors
    have hP : Lw x (S ∪ E) v * crossP (S.erase x) (insert v E) =
        (-1) ^ ((S ∪ E).card - 1) * crossP S E * hk v x S := by
      have hUE : (S ∪ E).erase x = S.erase x ∪ E := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxE]
      have hdE : Disjoint (S.erase x) E :=
        Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hSE
      simp only [Lw, crossP, hk]
      rw [hUE, Finset.prod_union hdE]
      simp only [Finset.prod_insert hvE, Finset.prod_mul_distrib]
      rw [← Finset.mul_prod_erase S (fun z => ∏ e ∈ E, (1 + (cont z - cont e)⁻¹)) hx]
      have hflip : ∏ z ∈ S.erase x, (1 + (cont z - cont v)⁻¹) =
          ∏ z ∈ S.erase x, (1 - (cont v - cont z)⁻¹) := by
        refine Finset.prod_congr rfl fun z _ => ?_
        rw [← neg_sub, inv_neg]; ring
      rw [hflip]
      ring
    calc Lw x (S ∪ E) v * ((-1) ^ (((S ∪ E).card - 1) * V.length) *
          crossP (S.erase x) (insert v E) * Kh (S.erase x) V)
        = (Lw x (S ∪ E) v * crossP (S.erase x) (insert v E)) *
          ((-1) ^ (((S ∪ E).card - 1) * V.length) * Kh (S.erase x) V) := by ring
      _ = (-1) ^ (((S ∪ E).card - 1) * (v :: V).length) * crossP S E *
          (hk v x S * Kh (S.erase x) V) := by
        rw [hP, List.length_cons, Nat.mul_succ, pow_add]; ring

end Seminormal
end Lieb

end

section

open Equiv

namespace Lieb
namespace Seminormal

variable {n : ℕ} {μ : YoungDiagram}

/-- The cells at positions `[p, p+L)`. -/
def cellsIn (e : Fil n μ) (p L : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun i : Fin n => p ≤ i.val ∧ i.val < p + L).image (cellOf e)

theorem mem_cellsIn {e : Fil n μ} {p L : ℕ} {x : ℕ × ℕ} :
    x ∈ cellsIn e p L ↔ ∃ i : Fin n, (p ≤ i.val ∧ i.val < p + L) ∧ cellOf e i = x := by
  simp [cellsIn]

theorem cellsIn_succ (e : Fil n μ) (p L : ℕ) (h : p + L < n) :
    cellsIn e p (L + 1) = insert (cellOf e ⟨p + L, h⟩) (cellsIn e p L) := by
  ext x
  simp only [mem_cellsIn, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hiL : i.val = p + L
    · left; congr 1; exact Fin.ext hiL
    · right; exact ⟨i, ⟨hi.1, by omega⟩, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨⟨p + L, h⟩, ⟨by simp, by simp⟩, rfl⟩
    · exact ⟨i, ⟨hi.1, by omega⟩, rfl⟩

theorem cellsIn_zero (e : Fil n μ) (p : ℕ) : cellsIn e p 0 = ∅ := by
  ext x; simp only [mem_cellsIn, Finset.notMem_empty, iff_false]; rintro ⟨i, hi, -⟩; omega

theorem notMem_cellsIn (e : Fil n μ) (p L : ℕ) (i : Fin n) (hi : i.val < p ∨ p + L ≤ i.val) :
    cellOf e i ∉ cellsIn e p L := by
  rw [mem_cellsIn]
  rintro ⟨j, hj, hji⟩
  have := cellOf_injective e hji
  subst this
  omega

theorem cellsIn_congr {e e' : Fil n μ} {p L q M : ℕ} (h : AgreeOut q M e e')
    (hdisj : p + L ≤ q ∨ q + M ≤ p) : cellsIn e p L = cellsIn e' p L := by
  ext x
  simp only [mem_cellsIn]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp only [cellOf]; rw [h i (by omega)]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp only [cellOf]; rw [h i (by omega)]⟩

theorem cellsIn_sw_inside (e : Fil n μ) {p L k : ℕ} (hk : k + 1 < n) (h1 : p ≤ k)
    (h2 : k + 1 < p + L) : cellsIn (sw k hk e) p L = cellsIn e p L := by
  ext x
  simp only [mem_cellsIn]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i, ?_, rfl⟩
    by_cases a1 : i.val = k
    · rw [show i = ⟨k, by omega⟩ from Fin.ext a1, swap_apply_left]; simp; omega
    · by_cases a2 : i.val = k + 1
      · rw [show i = ⟨k + 1, hk⟩ from Fin.ext a2, swap_apply_right]; simp; omega
      · rw [swap_apply_of_ne_of_ne (fun h => a1 (by rw [h])) (fun h => a2 (by rw [h]))]; exact hi
  · rintro ⟨i, hi, rfl⟩
    refine ⟨Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ i, ?_, by
      rw [cellOf_sw, swap_apply_self]⟩
    by_cases a1 : i.val = k
    · rw [show i = ⟨k, by omega⟩ from Fin.ext a1, swap_apply_left]; simp; omega
    · by_cases a2 : i.val = k + 1
      · rw [show i = ⟨k + 1, hk⟩ from Fin.ext a2, swap_apply_right]; simp; omega
      · rw [swap_apply_of_ne_of_ne (fun h => a1 (by rw [h])) (fun h => a2 (by rw [h]))]; exact hi

theorem cellsIn_sw_outside (e : Fil n μ) {p L k : ℕ} (hk : k + 1 < n)
    (h : k + 1 < p ∨ p + L ≤ k) : cellsIn (sw k hk e) p L = cellsIn e p L :=
  cellsIn_congr (q := k) (M := 2) (fun i hi => by
    simp only [sw, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (fun h' => by rw [h'] at hi; simp at hi)
      (fun h' => by rw [h'] at hi; simp at hi)]) (by omega)

/-- The word `U_{p+L-1} ∘ ⋯ ∘ U_p` moving the entry at `p+L` to `p`. -/
noncomputable def Uword (p : ℕ) : (L : ℕ) → p + L < n → (Fil n μ → ℚ) → Fil n μ → ℚ
  | 0, _, H => H
  | L + 1, h, H => U (p + L) (by omega) (Uword p L (by omega) H)

theorem ocm_combine (A' : Finset (ℕ × ℕ)) (y v : ℕ × ℕ) (hy : y ∉ A')
    (hdist : ∀ x ∈ A', cont x ≠ cont y ∧ cont x ≠ cont v) (hyv : cont y ≠ cont v)
    (Ξ : ℕ × ℕ → Finset (ℕ × ℕ) → ℚ) :
    (cont v - cont y)⁻¹ * (∑ x ∈ A', Lw x A' y * Ξ x (insert v (insert y (A'.erase x))) +
        Lwv A' y * Ξ y (insert v A')) -
      (1 + (cont v - cont y)⁻¹) * (∑ x ∈ A', Lw x A' v * Ξ x (insert y (insert v (A'.erase x))) +
        Lwv A' v * Ξ v (insert y A')) =
    ∑ x ∈ insert y A', Lw x (insert y A') v * Ξ x (insert v ((insert y A').erase x)) +
      Lwv (insert y A') v * Ξ v (insert y A') := by
  rw [Finset.sum_insert hy, Finset.erase_insert hy, ← Lw_step_frozen_y hy, ← Lw_step_frozen_v hy]
  have key : ∀ x ∈ A', (cont v - cont y)⁻¹ * (Lw x A' y * Ξ x (insert v (insert y (A'.erase x)))) -
      (1 + (cont v - cont y)⁻¹) * (Lw x A' v * Ξ x (insert y (insert v (A'.erase x)))) =
      Lw x (insert y A') v * Ξ x (insert v ((insert y A').erase x)) := by
    intro x hx
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    rw [← Lw_step_frozen_old hx hy (hdist x hx).1 (hdist x hx).2 hyv,
      Finset.erase_insert_of_ne hxy.symm, Finset.insert_comm y v]
    ring
  rw [← Finset.sum_congr rfl key, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem AgreeOut.mono {p L L' : ℕ} {e e' : Fil n μ} (h : AgreeOut p L e e') (hL : L ≤ L') :
    AgreeOut p L' e e' := fun i hi => h i (by omega)

theorem Uword_supp (p L : ℕ) (h : p + L < n) {H : Fil n μ → ℚ} (hH : Supp H) :
    Supp (Uword p L h H) := by
  cases L with
  | zero => exact hH
  | succ L => exact supp_U _ _ _

/-- **One-carrier move**. -/
theorem ocm : ∀ (L p : ℕ) (hpL : p + L < n) (H : Fil n μ → ℚ)
    (Ξ : ℕ × ℕ → Finset (ℕ × ℕ) → ℚ) (e : Fil n μ), IsStd e → Supp H →
    (∀ e', IsStd e' → AgreeOut p (L + 1) e' e →
      H e' = Ξ (cellOf e' ⟨p, by omega⟩) (cellsIn e' (p + 1) L)) →
    (∀ x S q, q ∈ S → (q.1, q.2 + 1) ∈ S → Ξ x S = 0) →
    (∀ i j : Fin n, p ≤ i.val → i.val < p + L → p ≤ j.val → j.val < p + L →
      cellOf e j ≠ ((cellOf e i).1, (cellOf e i).2 + 1)) →
    (∀ i j : Fin n, p ≤ i.val → i.val ≤ p + L → p ≤ j.val → j.val ≤ p + L → i ≠ j →
      cont (cellOf e i) ≠ cont (cellOf e j)) →
    (∀ i : Fin n, p ≤ i.val → i.val < p + L →
      cellOf e ⟨p + L, hpL⟩ = ((cellOf e i).1, (cellOf e i).2 + 1) →
      ∀ S, Ξ (cellOf e ⟨p + L, hpL⟩) S = 0) →
    Uword p L hpL H e =
      ∑ x ∈ cellsIn e p L, Lw x (cellsIn e p L) (cellOf e ⟨p + L, hpL⟩) *
          Ξ x (insert (cellOf e ⟨p + L, hpL⟩) ((cellsIn e p L).erase x)) +
        Lwv (cellsIn e p L) (cellOf e ⟨p + L, hpL⟩) * Ξ (cellOf e ⟨p + L, hpL⟩) (cellsIn e p L)
  | 0, p, hpL, H, Ξ, e, he, _, hH, _, _, _, _ => by
    simp only [Uword, cellsIn_zero, Finset.sum_empty, Lwv, Finset.prod_empty, one_mul, zero_add]
    rw [hH e he (fun _ _ => rfl), cellsIn_zero]
    rfl
  | L + 1, p, hpL, H, Ξ, e, he, hHs, hH, hΞ, hA, hdist, hv => by
    set y := cellOf e ⟨p + L, by omega⟩ with hy
    set v := cellOf e ⟨p + (L + 1), hpL⟩ with hv'
    set A' := cellsIn e p L with hA'
    have hk : p + L + 1 < n := hpL
    have hcA : cellsIn e p (L + 1) = insert y A' := cellsIn_succ e p L (by omega)
    have hyA' : y ∉ A' := notMem_cellsIn e p L _ (Or.inr (by simp))
    have hvs : cellOf e ⟨p + L + 1, hk⟩ = v := rfl
    -- distinctness facts
    have hdyv : cont y ≠ cont v := hdist _ _ (by simp) (by simp) (by simp) (by simp)
      (by simp [Fin.ext_iff])
    have hdx : ∀ x ∈ A', cont x ≠ cont y ∧ cont x ≠ cont v := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_cellsIn.1 hx
      exact ⟨hdist _ _ hi.1 (by omega) (by simp) (by simp) (by simp [Fin.ext_iff]; omega),
        hdist _ _ hi.1 (by omega) (by simp) (by simp) (by simp [Fin.ext_iff]; omega)⟩
    -- the first branch
    have IH1 := ocm L p (by omega) H (fun x S => Ξ x (insert v S)) e he hHs
      (fun e' he' hag => by
        rw [hH e' he' (hag.mono (by omega)), cellsIn_succ e' (p + 1) L (by omega)]
        congr 2
        have := hag ⟨p + 1 + L, by omega⟩ (by simp; omega)
        change cellOf e' ⟨p + 1 + L, _⟩ = v
        rw [show cellOf e' ⟨p + 1 + L, by omega⟩ = cellOf e ⟨p + 1 + L, by omega⟩ by
          simp only [cellOf]; rw [this]]
        exact congrArg (cellOf e) (Fin.ext (show p + 1 + L = p + (L + 1) by omega)))
      (fun x S q hq hq' => hΞ x _ q (Finset.mem_insert_of_mem hq) (Finset.mem_insert_of_mem hq'))
      (fun i j hi1 hi2 hj1 hj2 => hA i j hi1 (by omega) hj1 (by omega))
      (fun i j hi1 hi2 hj1 hj2 hij => hdist i j hi1 (by omega) hj1 (by omega) hij)
      (fun i hi1 hi2 hyi => absurd hyi (hA i _ hi1 (by omega) (by simp) (by simp)))
    have hsU : Uword p (L + 1) hpL H e = (cont v - cont y)⁻¹ * Uword p L (by omega) H e -
        (1 + (cont v - cont y)⁻¹) * Uword p L (by omega) H (sw (p + L) (by omega) e) := by
      simp only [Uword, U, he, ite_true]
      rfl
    have hsupp := Uword_supp p L (by omega) hHs
    rw [hsU, IH1, hcA]
    have hsel : cellOf (sw (p + L) (by omega) e) ⟨p + L, by omega⟩ = v := by
      rw [cellOf_sw, swap_apply_left]; rfl
    have hser : cellOf (sw (p + L) (by omega) e) ⟨p + L + 1, hk⟩ = y := by
      rw [cellOf_sw, swap_apply_right]
    have hsA : cellsIn (sw (p + L) (by omega) e) p L = A' :=
      cellsIn_sw_outside e (by omega) (Or.inr (le_refl _))
    by_cases hs : IsStd (sw (p + L) (by omega) e)
    · have IH2 := ocm L p (by omega) H (fun x S => Ξ x (insert y S)) _ hs hHs
        (fun e' he' hag => by
          have hag' : AgreeOut p (L + 2) e' e := by
            intro i hi
            rw [hag i (by omega)]
            simp only [sw, Equiv.trans_apply]
            rw [swap_apply_of_ne_of_ne (fun h' => by rw [h'] at hi; simp at hi)
              (fun h' => by rw [h'] at hi; simp at hi; omega)]
          rw [hH e' he' hag', cellsIn_succ e' (p + 1) L (by omega)]
          congr 2
          have := hag ⟨p + 1 + L, by omega⟩ (by simp; omega)
          rw [← hser]
          simp only [cellOf]; rw [this]
          exact congrArg (fun i => ((sw (p + L) hk e) i : ℕ × ℕ))
            (Fin.ext (show p + 1 + L = p + L + 1 by omega)))
        (fun x S q hq hq' => hΞ x _ q (Finset.mem_insert_of_mem hq) (Finset.mem_insert_of_mem hq'))
        (fun i j hi1 hi2 hj1 hj2 => by
          rw [cellOf_sw_of_ne _ _ (by omega) (by omega), cellOf_sw_of_ne _ _ (by omega) (by omega)]
          exact hA i j hi1 (by omega) hj1 (by omega))
        (fun i j hi1 hi2 hj1 hj2 hij => by
          rw [cellOf_sw, cellOf_sw]
          refine hdist _ _ ?_ ?_ ?_ ?_ ((Equiv.swap _ _).injective.ne hij)
          all_goals
            simp only [swap_apply_def]
            split_ifs <;> simp_all [Fin.ext_iff]
          all_goals omega)
        (fun i hi1 hi2 hvi => by
          intro S
          have hvi' : v = ((cellOf e i).1, (cellOf e i).2 + 1) := by
            rw [← hsel, hvi, cellOf_sw_of_ne _ _ (by omega) (by omega)]
          have := hv i hi1 (by omega) hvi' (insert y S)
          rw [hsel]; exact this)
      rw [IH2, hsA, hsel]
      exact ocm_combine A' y v hyA' hdx hdyv Ξ
    · rw [hsupp _ hs, mul_zero, sub_zero]
      have hle : y ≤ v := by
        have := (isStd_sw_iff he (p + L) (by omega)).not.1 hs
        push Not at this
        exact this
      rcases he.adj_of_le (by omega) hle with hadj | hadj
      · -- `v` right of `y`: everything except freezing `y` vanishes
        have hvy : v = (y.1, y.2 + 1) := hadj
        rw [Finset.sum_insert hyA', Finset.erase_insert hyA']
        have z1 : ∀ x ∈ A', Ξ x (insert v (insert y (A'.erase x))) = 0 := fun x _ =>
          hΞ x _ y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            (by rw [← hvy]; exact Finset.mem_insert_self _ _)
        have z2 : ∀ x ∈ A', Ξ x (insert v ((insert y A').erase x)) = 0 := by
          intro x hx
          have hxy : x ≠ y := fun h => hyA' (h ▸ hx)
          rw [Finset.erase_insert_of_ne hxy.symm]
          exact z1 x hx
        rw [Finset.sum_eq_zero fun x hx => by rw [z1 x hx, mul_zero],
          Finset.sum_eq_zero fun x hx => by rw [z2 x hx, mul_zero],
          hv ⟨p + L, by omega⟩ (by simp) (by simp) hvy (insert y A'), ← Lw_step_frozen_y hyA']
        ring
      · -- `v` below `y`: the exchange coefficient vanishes
        have hD : 1 + (cont v - cont y)⁻¹ = 0 := by
          have : cont v - cont y = -1 := by
            rw [show v = (y.1 + 1, y.2) from hadj]; simp only [cont]; push_cast; ring
          rw [this]; norm_num
        rw [← ocm_combine A' y v hyA' hdx hdyv Ξ, hD, zero_mul, sub_zero]

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

open GZ Cone

variable {n : ℕ} {μ : YoungDiagram}

/-- `wordPerm p L = s_{p+L-1} ⋯ s_p`, moving position `p+L` to `p`. -/
def wordPerm (p : ℕ) : (L : ℕ) → p + L < n → Perm (Fin n)
  | 0, _ => 1
  | L + 1, h => swap (⟨p + L, by omega⟩ : Fin n) ⟨p + L + 1, h⟩ * wordPerm p L (by omega)

theorem wordPerm_apply (p : ℕ) : ∀ (L : ℕ) (h : p + L < n) (x : Fin n),
    (wordPerm p L h x).val =
      if x.val = p then p + L else if p < x.val ∧ x.val ≤ p + L then x.val - 1 else x.val
  | 0, h, x => by
    simp only [wordPerm, Perm.one_apply]
    split_ifs <;> omega
  | L + 1, h, x => by
    simp only [wordPerm, Perm.mul_apply]
    have ih := wordPerm_apply p L (by omega) x
    set y := wordPerm p L (by omega) x
    simp only [swap_apply_def]
    split_ifs at ih ⊢ <;> simp only [Fin.ext_iff] at * <;> omega

theorem rep_wordPerm_mulVec (p : ℕ) : ∀ (L : ℕ) (h : p + L < n) (f : SYT n μ → ℚ),
    rep n μ (wordPerm p L h) *ᵥ f = fun c => Uword p L h (ext f) c.val
  | 0, h, f => by
    funext c
    simp [wordPerm, Uword, ext, c.property]
  | L + 1, h, f => by
    rw [wordPerm, map_mul, ← Matrix.mulVec_mulVec, rep_wordPerm_mulVec p L (by omega) f,
      rep_swap, M_mulVec_eq, ext_restrict (Uword_supp p L (by omega) (supp_ext f))]
    rfl

/-- The partial products `Q_j = C_{t-j+1} ⋯ C_t` of the block swap. -/
def Qp (a t : ℕ) (h : a + t + t ≤ n) : (j : ℕ) → j ≤ t → Perm (Fin n)
  | 0, _ => 1
  | j + 1, hj => wordPerm (a + t - j - 1) t (by omega) * Qp a t h j (by omega)

theorem Qp_apply (a t : ℕ) (h : a + t + t ≤ n) : ∀ (j : ℕ) (hj : j ≤ t) (x : Fin n),
    (Qp a t h j hj x).val =
      if a + t - j ≤ x.val ∧ x.val < a + t then x.val + t
      else if a + t ≤ x.val ∧ x.val < a + t + t then x.val - j else x.val
  | 0, hj, x => by
    simp only [Qp, Perm.one_apply]
    split_ifs <;> omega
  | j + 1, hj, x => by
    simp only [Qp, Perm.mul_apply]
    rw [wordPerm_apply]
    have ih := Qp_apply a t h j (by omega) x
    split_ifs at ih ⊢ <;> omega

theorem Qp_top (a t : ℕ) (h : a + t + t ≤ n) : Qp a t h t le_rfl = blockSwap a t := by
  ext x
  rw [Qp_apply]
  change _ = (blockSwapFun a t x).val
  unfold blockSwapFun
  split_ifs <;> simp_all <;> omega

/-- **Transport**: `s_k C = C s_{k+1}` inside the moved block. -/
theorem swap_mul_wordPerm (p L : ℕ) (h : p + L < n) (k : ℕ) (hk1 : p ≤ k) (hk2 : k + 2 ≤ p + L) :
    swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ * wordPerm p L h =
      wordPerm p L h * swap (⟨k + 1, by omega⟩ : Fin n) ⟨k + 2, by omega⟩ := by
  ext x
  simp only [Perm.mul_apply]
  have h1 := wordPerm_apply p L h x
  have h2 := wordPerm_apply p L h (swap (⟨k + 1, by omega⟩ : Fin n) ⟨k + 2, by omega⟩ x)
  set y := wordPerm p L h x
  set z := wordPerm p L h (swap (⟨k + 1, by omega⟩ : Fin n) ⟨k + 2, by omega⟩ x)
  simp only [swap_apply_def] at h2 ⊢
  split_ifs at h1 h2 ⊢ <;> simp only [Fin.ext_iff] at * <;> omega

theorem cellsIn_eq_blockCells {e e' : Fil n μ} {p L : ℕ}
    (h : cellsIn e p L = cellsIn e' p L) : blockCells p L e = blockCells p L e' := by
  ext x
  change toLex (ofLex x) ∈ _ ↔ toLex (ofLex x) ∈ _
  rw [mem_blockCells, mem_blockCells, ← mem_cellsIn, ← mem_cellsIn, h]

theorem cellsIn_sortFil_self {p L : ℕ} (hpL : p + L ≤ n) (e : Fil n μ) :
    cellsIn (sortFil e hpL) p L = cellsIn e p L := by
  ext x
  simp only [mem_cellsIn]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [cellOf_sortFil]
    exact ⟨_, sortFun_mem_block e hpL hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨r, hr⟩ := exists_rank e hpL hi
    refine ⟨⟨p + r.val, by omega⟩, ⟨by simp, by simp⟩, ?_⟩
    rw [cellOf_sortFil_rank, hr]

theorem sortFil_congr {p L : ℕ} (hpL : p + L ≤ n) {e e' : Fil n μ} (hag : AgreeOut p L e e')
    (hc : cellsIn e p L = cellsIn e' p L) : sortFil e hpL = sortFil e' hpL := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change cellOf (sortFil e hpL) i = cellOf (sortFil e' hpL) i
  by_cases hi : p ≤ i.val ∧ i.val < p + L
  · rw [cellOf_sortFil, cellOf_sortFil, sortFun_block _ hpL hi, sortFun_block _ hpL hi]
    have key : ∀ (s s' : Finset (ℕ ×ₗ ℕ)) (hs : s.card = L) (hs' : s'.card = L), s = s' →
        ∀ r, (s.orderIsoOfFin hs r).val = (s'.orderIsoOfFin hs' r).val := by
      rintro s s' hs hs' rfl r; rfl
    simp only [lexCell]
    rw [key _ _ _ _ (cellsIn_eq_blockCells hc)]
  · have e1 := agreeOut_sortFil e hpL i (by omega)
    have e2 := agreeOut_sortFil e' hpL i (by omega)
    simp only [cellOf]
    rw [e1, e2, hag i (by omega)]

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

open GZ Cone

variable {n : ℕ} {μ : YoungDiagram}

theorem AgreeOut.cellsIn_eq {p L : ℕ} {e c : Fil n μ} (h : AgreeOut p L e c) :
    cellsIn e p L = cellsIn c p L := by
  have key : ∀ {e c : Fil n μ}, AgreeOut p L e c → cellsIn e p L ⊆ cellsIn c p L := by
    intro e c h x hx
    obtain ⟨i, hi, rfl⟩ := mem_cellsIn.1 hx
    obtain ⟨j, hj⟩ := exists_cellOf c (cellOf_mem e i)
    refine mem_cellsIn.2 ⟨j, ?_, hj⟩
    by_contra hn
    have hout : j.val < p ∨ p + L ≤ j.val := by omega
    have := h j hout
    have hij : cellOf e j = cellOf e i := by simp only [cellOf] at hj ⊢; rw [this]; exact hj
    have := cellOf_injective e hij
    subst this
    omega
  exact Finset.Subset.antisymm (key h) (key h.symm)

theorem cellsIn_add (e : Fil n μ) (p L L' : ℕ) :
    cellsIn e p (L + L') = cellsIn e p L ∪ cellsIn e (p + L) L' := by
  ext x
  simp only [mem_cellsIn, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val < p + L
    · exact Or.inl ⟨i, ⟨hi.1, h⟩, rfl⟩
    · exact Or.inr ⟨i, ⟨by omega, by omega⟩, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, ⟨hi.1, by omega⟩, rfl⟩
    · exact ⟨i, ⟨by omega, by omega⟩, rfl⟩

theorem disjoint_cellsIn (e : Fil n μ) (p L L' : ℕ) :
    Disjoint (cellsIn e p L) (cellsIn e (p + L) L') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi, rfl⟩ := mem_cellsIn.1 hx
  obtain ⟨j, hj, hji⟩ := mem_cellsIn.1 hx'
  have := cellOf_injective e hji
  subst this
  omega

/-- **Fibre characterization**: within a window, the class is determined by the old-block set. -/
theorem canon_eq_iff {a t : ℕ} (h : a + t + t ≤ n) {e c : Fil n μ}
    (hag : AgreeOut a (t + t) e c) :
    canon a t h e = canon a t h c ↔ cellsIn e a t = cellsIn c a t := by
  have hO : a + t ≤ n := by omega
  have cO : ∀ x : Fil n μ, cellsIn (canon a t h x) a t = cellsIn x a t := by
    intro x
    simp only [canon]
    rw [cellsIn_congr (q := a + t) (M := t) (agreeOut_sortFil _ h) (Or.inl le_rfl),
      cellsIn_sortFil_self hO]
  constructor
  · intro hc
    rw [← cO e, hc, cO c]
  · intro hc
    have hwin := hag.cellsIn_eq
    rw [cellsIn_add, cellsIn_add] at hwin
    have hN : cellsIn e (a + t) t = cellsIn c (a + t) t := by
      have d1 := disjoint_cellsIn e a t t
      have d2 := disjoint_cellsIn c a t t
      rw [hc] at d1 hwin
      ext x
      constructor
      · intro hx
        have : x ∈ cellsIn c a t ∪ cellsIn c (a + t) t := hwin ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.1 this with h1 | h1
        · exact absurd hx (Finset.disjoint_left.1 d1 h1)
        · exact h1
      · intro hx
        have : x ∈ cellsIn c a t ∪ cellsIn e (a + t) t := hwin.symm ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.1 this with h1 | h1
        · exact absurd hx (Finset.disjoint_left.1 d2 h1)
        · exact h1
    simp only [canon]
    have hagO : AgreeOut (a + t) t (sortFil e hO) (sortFil c hO) := by
      intro i hi
      rcases hi with hi | hi
      · by_cases hia : a ≤ i.val
        · apply Subtype.ext
          change cellOf (sortFil e hO) i = cellOf (sortFil c hO) i
          have hi' : a ≤ i.val ∧ i.val < a + t := ⟨hia, hi⟩
          rw [cellOf_sortFil, cellOf_sortFil, sortFun_block _ hO hi', sortFun_block _ hO hi']
          have key : ∀ (s s' : Finset (ℕ ×ₗ ℕ)) (hs : s.card = t) (hs' : s'.card = t), s = s' →
              ∀ r, (s.orderIsoOfFin hs r).val = (s'.orderIsoOfFin hs' r).val := by
            rintro s s' hs hs' rfl r; rfl
          simp only [lexCell]
          rw [key _ _ _ _ (cellsIn_eq_blockCells hc)]
        · rw [agreeOut_sortFil e hO i (by omega), agreeOut_sortFil c hO i (by omega)]
          exact hag i (by omega)
      · rw [agreeOut_sortFil e hO i (by omega), agreeOut_sortFil c hO i (by omega)]
        exact hag i (by omega)
    refine sortFil_congr h hagO ?_
    rw [cellsIn_congr (q := a) (M := t) (agreeOut_sortFil e hO) (Or.inr le_rfl),
      cellsIn_congr (q := a) (M := t) (agreeOut_sortFil c hO) (Or.inr le_rfl), hN]

theorem agreeOut_of_canon {a t : ℕ} (h : a + t + t ≤ n) {e c : Fil n μ}
    (hc : canon a t h e = canon a t h c) : AgreeOut a (t + t) e c := by
  intro i hi
  have hO : a + t ≤ n := by omega
  have k : ∀ x : Fil n μ, (canon a t h x) i = x i := by
    intro x
    simp only [canon]
    rw [agreeOut_sortFil _ h i (by omega), agreeOut_sortFil _ hO i (by omega)]
  rw [← k e, hc, k c]

/-- Vertical-strip hypothesis: no two horizontally adjacent cells. -/
def NoHoriz (S : Finset (ℕ × ℕ)) : Prop := ∀ x ∈ S, (x.1, x.2 + 1) ∉ S

theorem fibInd_signSym {a t : ℕ} (h : a + t + t ≤ n) (c : SYT n μ)
    (hZ : NoHoriz (cellsIn c.val a t)) (hU : NoHoriz (cellsIn c.val (a + t) t)) (k : ℕ)
    (hk : k + 1 < n) (hkk : (a ≤ k ∧ k + 1 < a + t) ∨ (a + t ≤ k ∧ k + 1 < a + t + t)) :
    M (μ := μ) k hk *ᵥ fibInd h c = - fibInd h c := by
  funext c'
  rw [M_mulVec, Pi.neg_apply]
  simp only [U, c'.property, ite_true]
  have hsw : canon a t h (sw k hk c'.val) = canon a t h c'.val := by
    rcases hkk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact canon_sw_old (a := a) (t := t) h c'.val hk h1 h2
    · exact canon_sw_new (a := a) (t := t) h c'.val hk h1 h2
  by_cases hf : canon a t h c'.val = canon a t h c.val
  · have hext : ext (fibInd h c) c'.val = 1 := by simp [ext, c'.property, fibInd, hf]
    rw [hext]
    by_cases hs : IsStd (sw k hk c'.val)
    · have : ext (fibInd h c) (sw k hk c'.val) = 1 := by simp [ext, hs, fibInd, hsw, hf]
      rw [this, show fibInd h c c' = 1 by simp [fibInd, hf]]
      have hd := c'.property.D_ne_zero k hk
      field_simp; ring
    · have h0 : ext (fibInd h c) (sw k hk c'.val) = 0 := by simp [ext, hs]
      rw [h0, show fibInd h c c' = 1 by simp [fibInd, hf]]
      have hle := (isStd_sw_iff c'.property k hk).not.1 hs
      push Not at hle
      have hag := agreeOut_of_canon h hf
      have hsets := (canon_eq_iff h hag).1 hf
      rcases c'.property.adj_of_le hk hle with hadj | hadj
      · exfalso
        rcases hkk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · apply hZ (cellOf c'.val ⟨k, by omega⟩)
          · rw [← hsets]; exact mem_cellsIn.2 ⟨_, ⟨h1, by simp; omega⟩, rfl⟩
          · rw [← hsets, ← hadj]; exact mem_cellsIn.2 ⟨_, ⟨by simp; omega, by simp; omega⟩, rfl⟩
        · have hN : cellsIn c'.val (a + t) t = cellsIn c.val (a + t) t := by
            have hwin := hag.cellsIn_eq
            rw [cellsIn_add, cellsIn_add, hsets] at hwin
            have d1 := disjoint_cellsIn c'.val a t t
            have d2 := disjoint_cellsIn c.val a t t
            rw [hsets] at d1
            ext x
            constructor
            · intro hx
              have : x ∈ cellsIn c.val a t ∪ cellsIn c.val (a + t) t :=
                hwin ▸ Finset.mem_union_right _ hx
              rcases Finset.mem_union.1 this with h3 | h3
              · exact absurd hx (Finset.disjoint_left.1 d1 h3)
              · exact h3
            · intro hx
              have : x ∈ cellsIn c.val a t ∪ cellsIn c'.val (a + t) t :=
                hwin.symm ▸ Finset.mem_union_right _ hx
              rcases Finset.mem_union.1 this with h3 | h3
              · exact absurd hx (Finset.disjoint_left.1 d2 h3)
              · exact h3
          apply hU (cellOf c'.val ⟨k, by omega⟩)
          · rw [← hN]; exact mem_cellsIn.2 ⟨_, ⟨h1, by simp; omega⟩, rfl⟩
          · rw [← hN, ← hadj]; exact mem_cellsIn.2 ⟨_, ⟨by simp; omega, by simp; omega⟩, rfl⟩
      · have hD : D k hk c'.val = -1 := by
          simp only [D, hadj, cont]; push_cast; ring
        rw [hD]; norm_num
  · have h1 : ext (fibInd h c) c'.val = 0 := by simp [ext, c'.property, fibInd, hf]
    have h2 : ext (fibInd h c) (sw k hk c'.val) = 0 := by
      simp only [ext]; split_ifs <;> simp [fibInd, hsw, hf]
    rw [h1, h2, show fibInd h c c' = 0 by simp [fibInd, hf]]; ring

section Stage

variable {a t : ℕ} (h : a + t + t ≤ n) (c : SYT n μ)

/-- The stage functions `G_j = ρ(Q_j) 1_F`. -/
noncomputable def Gs (j : ℕ) (hj : j ≤ t) : SYT n μ → ℚ := rep n μ (Qp a t h j hj) *ᵥ fibInd h c

theorem Gs_signSym (hZ : NoHoriz (cellsIn c.val a t)) (hU : NoHoriz (cellsIn c.val (a + t) t)) :
    ∀ (j : ℕ) (hj : j ≤ t) (k : ℕ) (hk : k + 1 < n), a + t - j ≤ k → k + 1 < a + t - j + t →
      M (μ := μ) k hk *ᵥ Gs h c j hj = - Gs h c j hj
  | 0, hj, k, hk, h1, h2 => by
    simp only [Gs, Qp, map_one, Matrix.one_mulVec]
    exact fibInd_signSym h c hZ hU k hk (Or.inr ⟨by omega, by omega⟩)
  | j + 1, hj, k, hk, h1, h2 => by
    have hp : a + t - j - 1 + t < n := by omega
    have htr := swap_mul_wordPerm (a + t - j - 1) t hp k (by omega) (by omega)
    have hrs : rep n μ (swap (⟨k + 1, by omega⟩ : Fin n) ⟨k + 2, by omega⟩) =
        M (k + 1) (by omega) := rep_swap (k + 1) _
    have := Gs_signSym hZ hU j (by omega) (k + 1) (by omega) (by omega) (by omega)
    simp only [Gs] at this
    simp only [Gs, Qp, map_mul, ← Matrix.mulVec_mulVec]
    rw [← rep_swap k hk, Matrix.mulVec_mulVec, ← map_mul, htr, map_mul, ← Matrix.mulVec_mulVec,
      hrs, this, Matrix.mulVec_neg]

theorem signSym_of_mat {G : SYT n μ → ℚ} {p L : ℕ}
    (hG : ∀ (k : ℕ) (hk : k + 1 < n), p ≤ k → k + 1 < p + L → M (μ := μ) k hk *ᵥ G = -G) :
    SignSym p L (ext G) := by
  intro k hk h1 h2
  funext e
  by_cases he : IsStd e
  · have := congrFun (hG k hk h1 h2) ⟨e, he⟩
    rw [M_mulVec, Pi.neg_apply] at this
    simpa [ext, he] using this
  · simp [U, ext, he]

/-- The remaining entering cells after `j` stages, in order. -/
def Vr : (j : ℕ) → j ≤ t → List (ℕ × ℕ)
  | 0, _ => []
  | j + 1, hj => cellOf c.val ⟨a + t + t - j - 1, by omega⟩ :: Vr j (by omega)

theorem mem_Vr : ∀ {j : ℕ} {hj : j ≤ t} {x : ℕ × ℕ}, x ∈ Vr h c j hj →
    ∃ i : Fin n, a + t + t - j ≤ i.val ∧ i.val < a + t + t ∧ cellOf c.val i = x
  | 0, _, _, hx => by simp [Vr] at hx
  | j + 1, hj, x, hx => by
    simp only [Vr, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, by simp; omega, by simp; omega, rfl⟩
    · obtain ⟨i, h1, h2, h3⟩ := mem_Vr hx
      exact ⟨i, by omega, h2, h3⟩

theorem mem_Vr_U {j : ℕ} {hj : j ≤ t} {x : ℕ × ℕ} (hx : x ∈ Vr h c j hj) :
    x ∈ cellsIn c.val (a + t) t := by
  obtain ⟨i, h1, h2, rfl⟩ := mem_Vr h c hx
  exact mem_cellsIn.2 ⟨i, ⟨by omega, by omega⟩, rfl⟩

theorem Vr_nodup : ∀ (j : ℕ) (hj : j ≤ t), (Vr h c j hj).Nodup
  | 0, _ => List.nodup_nil
  | j + 1, hj => by
    rw [Vr, List.nodup_cons]
    refine ⟨fun hm => ?_, Vr_nodup j _⟩
    obtain ⟨i, h1, h2, h3⟩ := mem_Vr h c hm
    have := cellOf_injective c.val h3
    subst this
    simp at h1
    omega

end Stage

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

open GZ Cone

variable {n : ℕ} {μ : YoungDiagram}

/-- Two entries of equal content: the cell to the right of the first lies strictly between. -/
theorem IsStd.exists_right_between {e : Fil n μ} (he : IsStd e) {i j : Fin n} (hij : i < j)
    (hc : cont (cellOf e i) = cont (cellOf e j)) :
    ∃ l : Fin n, i < l ∧ l < j ∧ cellOf e l = ((cellOf e i).1, (cellOf e i).2 + 1) := by
  set x := cellOf e i with hx
  set y := cellOf e j with hy
  simp only [cont] at hc
  have hne : x ≠ y := fun h' => absurd (cellOf_injective e h') (ne_of_lt hij)
  by_cases hle : x ≤ y
  · obtain ⟨h1, h2'⟩ := hle
    have hr : x.1 < y.1 := by
      rcases lt_or_eq_of_le h1 with h' | h'
      · exact h'
      · exfalso; apply hne; refine Prod.ext h' ?_
        have : (x.2 : ℚ) = y.2 := by rw [h'] at hc; linarith
        exact_mod_cast this
    have hs : x.2 < y.2 := by
      have : (x.2 : ℚ) < y.2 := by
        have : (x.1 : ℚ) < y.1 := by exact_mod_cast hr
        linarith
      exact_mod_cast this
    obtain ⟨l, hl, hl1, hl2⟩ := he.between (i := i) (j := j) (x := (x.1, x.2 + 1))
      ⟨le_refl _, Nat.le_succ _⟩ ⟨h1, by simpa using hs⟩
    have n1 : l ≠ i := fun h' => by
      rw [h', ← hx] at hl; have := congrArg Prod.snd hl; simp at this
    have n2 : l ≠ j := fun h' => by
      rw [h', ← hy] at hl; have := congrArg Prod.fst hl; simp at this; omega
    exact ⟨l, lt_of_le_of_ne hl1 (Ne.symm n1), lt_of_le_of_ne hl2 n2, hl⟩
  · exfalso
    have hyx : y ≤ x := by
      constructor
      · by_contra hlt
        replace hlt := not_le.1 hlt
        apply hle
        refine ⟨hlt.le, ?_⟩
        have : (x.1 : ℚ) < y.1 := by exact_mod_cast hlt
        have : (x.2 : ℚ) ≤ y.2 := by linarith
        exact_mod_cast this
      · by_contra hlt
        replace hlt := not_le.1 hlt
        apply hle
        have : (x.2 : ℚ) < y.2 := by exact_mod_cast hlt
        have h1 : (x.1 : ℚ) ≤ y.1 := by linarith
        exact ⟨by exact_mod_cast h1, hlt.le⟩
    exact absurd (he _ _ hyx) (not_le.2 hij)

theorem dist_of_noPair {e : Fil n μ} (he : IsStd e) {p L : ℕ}
    (hA : ∀ i j : Fin n, p ≤ i.val → i.val < p + L → p ≤ j.val → j.val < p + L →
      cellOf e j ≠ ((cellOf e i).1, (cellOf e i).2 + 1)) :
    ∀ i j : Fin n, p ≤ i.val → i.val ≤ p + L → p ≤ j.val → j.val ≤ p + L → i ≠ j →
      cont (cellOf e i) ≠ cont (cellOf e j) := by
  intro i j hi1 hi2 hj1 hj2 hij hc
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨l, h1, h2, h3⟩ := he.exists_right_between hlt hc
    exact hA i l hi1 (by rw [Fin.lt_def] at h1 h2; omega) (by rw [Fin.lt_def] at h1; omega)
      (by rw [Fin.lt_def] at h2; omega) h3
  · obtain ⟨l, h1, h2, h3⟩ := he.exists_right_between hlt hc.symm
    exact hA j l hj1 (by rw [Fin.lt_def] at h1 h2; omega) (by rw [Fin.lt_def] at h1; omega)
      (by rw [Fin.lt_def] at h2; omega) h3

theorem cellsIn_subset (f : Fil n μ) {q M q' M' : ℕ} (h1 : q' ≤ q) (h2 : q + M ≤ q' + M') :
    cellsIn f q M ⊆ cellsIn f q' M' := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_cellsIn.1 hx
  exact mem_cellsIn.2 ⟨i, ⟨by omega, by omega⟩, rfl⟩

theorem disjoint_cellsIn' (f : Fil n μ) {q M q' M' : ℕ} (hh : q + M ≤ q' ∨ q' + M' ≤ q) :
    Disjoint (cellsIn f q M) (cellsIn f q' M') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi, rfl⟩ := mem_cellsIn.1 hx
  obtain ⟨k, hk, hki⟩ := mem_cellsIn.1 hx'
  have := cellOf_injective f hki
  subst this
  omega

theorem pair_class {Z U : Finset (ℕ × ℕ)} (hZ : NoHoriz Z) (hU : NoHoriz U)
    (hUZ : ∀ x ∈ U, ∀ z ∈ Z, ¬ x ≤ z) {q : ℕ × ℕ} (hq : q ∈ Z ∪ U) (hq' : (q.1, q.2 + 1) ∈ Z ∪ U) :
    q ∈ Z ∧ (q.1, q.2 + 1) ∈ U := by
  rcases Finset.mem_union.1 hq with h1 | h1 <;> rcases Finset.mem_union.1 hq' with h2 | h2
  · exact absurd h2 (hZ q h1)
  · exact ⟨h1, h2⟩
  · exact (hUZ q h1 _ h2 ⟨le_refl _, Nat.le_succ _⟩).elim
  · exact absurd h2 (hU q h1)

section StageClaim

variable {a t : ℕ} (h : a + t + t ≤ n) (c : SYT n μ)

theorem window_mem {L : ℕ} (hL : L ≤ t + t) {e : Fil n μ} (hag : AgreeOut a L e c.val) {i : Fin n}
    (hi1 : a ≤ i.val) (hi2 : i.val < a + t + t) :
    cellOf e i ∈ cellsIn c.val a t ∪ cellsIn c.val (a + t) t := by
  rw [← cellsIn_add, ← (hag.mono hL).cellsIn_eq]
  exact mem_cellsIn.2 ⟨i, ⟨hi1, by omega⟩, rfl⟩

theorem disjoint_ZU : Disjoint (cellsIn c.val a t) (cellsIn c.val (a + t) t) :=
  disjoint_cellsIn _ _ _ _

/-- **Stage formula**: after `j` cells have been moved, the stage function is the physical
recursion. -/
theorem stage (hZ : NoHoriz (cellsIn c.val a t)) (hU : NoHoriz (cellsIn c.val (a + t) t))
    (hUZ : ∀ x ∈ cellsIn c.val (a + t) t, ∀ z ∈ cellsIn c.val a t, ¬ x ≤ z) :
    ∀ (j : ℕ) (hj : j ≤ t) (e : Fil n μ), IsStd e → AgreeOut a (t + t - j) e c.val →
      ext (Gs h c j hj) e =
    if cellsIn e a (t - j) ⊆ cellsIn c.val a t then
          Lk (cellsIn e (a + t - j) t) (cellsIn c.val a t \ cellsIn e a (t - j)) (Vr h c j hj)
        else 0
  | 0, hj, e, he, hag => by
    have hG : Gs h c 0 hj = fibInd h c := by simp [Gs, Qp]
    rw [hG]
    simp only [ext, he, dite_true, fibInd, Nat.sub_zero, Vr, Lk]
    have hiff := canon_eq_iff h hag
    by_cases h1 : cellsIn e a t = cellsIn c.val a t
    · have h1' := hiff.2 h1
      simp [h1, h1']
    · have h1' : ¬ canon a t h e = canon a t h c.val := fun h' => h1 (hiff.1 h')
      simp only [h1', ite_false]
      split_ifs with h2 h3
      · exact absurd (Finset.Subset.antisymm h2 (Finset.sdiff_eq_empty_iff_subset.1 h3)) h1
      · rfl
      · rfl
  | j + 1, hj, e, he, hag => by
    have hpn : a + t - j - 1 + t < n := by omega
    have hjt : j ≤ t := by omega
    have hL : ext (Gs h c (j + 1) hj) e =
        Uword (a + t - j - 1) t hpn (ext (Gs h c j hjt)) e := by
      have : Gs h c (j + 1) hj = rep n μ (wordPerm (a + t - j - 1) t hpn) *ᵥ Gs h c j hjt := by
        simp only [Gs, Qp, map_mul, Matrix.mulVec_mulVec]
      rw [this, rep_wordPerm_mulVec]
      simp [ext, he]
    have hss : SignSym (a + t - (j + 1)) t (ext (Gs h c (j + 1) hj)) :=
      signSym_of_mat (Gs_signSym h c hZ hU (j + 1) hj)
    rw [show a + t - (j + 1) = a + t - j - 1 by omega, show t - (j + 1) = t - j - 1 by omega]
    rw [show a + t - (j + 1) = a + t - j - 1 by omega] at hss
    set p := a + t - j - 1 with hp
    set Z := cellsIn c.val a t with hZdef
    set Uc := cellsIn c.val (a + t) t with hUdef
    set F := cellsIn e a (t - j - 1) with hF
    set A := cellsIn e p t with hA
    set v := cellOf e ⟨p + t, hpn⟩ with hv
    have hvc : v = cellOf c.val ⟨a + t + t - j - 1, by omega⟩ := by
      simp only [hv, cellOf]
      rw [hag ⟨p + t, hpn⟩ (Or.inr (show a + (t + t - (j + 1)) ≤ p + t by omega))]
      congr 2
      exact Fin.ext (show p + t = a + t + t - j - 1 by omega)
    have hwin : cellsIn e a (t + t - (j + 1)) = cellsIn c.val a (t + t - (j + 1)) := hag.cellsIn_eq
    have hFA : F ∪ A = cellsIn e a (t + t - (j + 1)) := by
      have := cellsIn_add e a (t - j - 1) t
      rw [show a + (t - j - 1) = p by omega, show t - j - 1 + t = t + t - (j + 1) by omega] at this
      exact this.symm
    have hWZU : cellsIn c.val a (t + t) = Z ∪ Uc := cellsIn_add c.val a t t
    have hZFA : Z ⊆ F ∪ A := by
      rw [hFA, hwin]; exact cellsIn_subset c.val le_rfl (by omega)
    have hAZU : A ⊆ Z ∪ Uc := by
      intro x hx
      have : x ∈ F ∪ A := Finset.mem_union_right _ hx
      rw [hFA, hwin] at this
      rw [← hWZU]
      exact cellsIn_subset c.val le_rfl (by omega) this
    have hFAd : Disjoint F A := disjoint_cellsIn' e (Or.inl (by omega))
    have hvU : v ∈ Uc := by
      rw [hvc]; exact mem_cellsIn.2 ⟨_, ⟨by simp; omega, by simp; omega⟩, rfl⟩
    have hvF : v ∉ F := notMem_cellsIn e _ _ _ (Or.inr (by simp; omega))
    have hZU : Disjoint Z Uc := disjoint_ZU (a := a) (t := t) c
    have hvZ : v ∉ Z := Finset.disjoint_right.1 hZU hvU
    have hVU : ∀ w ∈ Vr h c j hjt, w ∈ Uc := fun w hw => mem_Vr_U h c hw
    have hVr : Vr h c (j + 1) hj = v :: Vr h c j hjt := by rw [hvc]; rfl
    by_cases hpair : ∃ i k : Fin n, p ≤ i.val ∧ i.val < p + t ∧ p ≤ k.val ∧ k.val < p + t ∧
        cellOf e k = ((cellOf e i).1, (cellOf e i).2 + 1)
    · obtain ⟨i, k, h1, h2, h3, h4, h5⟩ := hpair
      rw [SignSym.eq_zero_of_adj (supp_ext _) hss (by omega) he ⟨h1, h2⟩ ⟨h3, h4⟩ h5]
      split_ifs with hFZ
      · have hqA : cellOf e i ∈ A := mem_cellsIn.2 ⟨i, ⟨h1, h2⟩, rfl⟩
        have hq'A : cellOf e k ∈ A := mem_cellsIn.2 ⟨k, ⟨h3, h4⟩, rfl⟩
        rw [h5] at hq'A
        obtain ⟨k1, k2⟩ := pair_class hZ hU hUZ (hAZU hqA) (hAZU hq'A)
        refine (Lk_eq_zero_of_adj _ A _ (cellOf e i) _
          (Finset.mem_sdiff.2 ⟨k1, Finset.disjoint_right.1 hFAd hqA⟩) hq'A
          (fun hm => Finset.disjoint_left.1 hZU (Finset.mem_sdiff.1 hm).1 k2) rfl
          (fun w hw hm => Finset.disjoint_left.1 hZU (Finset.mem_sdiff.1 hm).1
            (mem_Vr_U h c hw))).symm
      · rfl
    · have hA' : ∀ i k : Fin n, p ≤ i.val → i.val < p + t → p ≤ k.val → k.val < p + t →
          cellOf e k ≠ ((cellOf e i).1, (cellOf e i).2 + 1) :=
        fun i k h1 h2 h3 h4 h5 => hpair ⟨i, k, h1, h2, h3, h4, h5⟩
      obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : ℕ × ℕ → Finset (ℕ × ℕ) → ℚ, ∀ x S, Ξ x S =
          if insert x F ⊆ Z ∧ Disjoint S (insert x F) ∧ S ⊆ Z ∪ Uc then
            Lk S (Z \ insert x F) (Vr h c j hjt) else 0 := ⟨_, fun _ _ => rfl⟩
      have hΞpair : ∀ x S q, q ∈ S → (q.1, q.2 + 1) ∈ S → Ξ x S = 0 := by
        intro x S q h1 h2
        rw [hΞ]
        split_ifs with hc
        · obtain ⟨c1, c2, c3⟩ := hc
          obtain ⟨k1, k2⟩ := pair_class hZ hU hUZ (c3 h1) (c3 h2)
          exact Lk_eq_zero_of_adj _ S _ q _
            (Finset.mem_sdiff.2 ⟨k1, Finset.disjoint_left.1 c2 h1⟩) h2
            (fun hm => Finset.disjoint_left.1 hZU (Finset.mem_sdiff.1 hm).1 k2) rfl
            (fun w hw hm => Finset.disjoint_left.1 hZU (Finset.mem_sdiff.1 hm).1 (hVU w hw))
        · rfl
      have hΞv : ∀ S, Ξ v S = 0 := by
        intro S
        rw [hΞ]
        split_ifs with hc
        · exact absurd (hc.1 (Finset.mem_insert_self _ _)) hvZ
        · rfl
      have hH : ∀ e', IsStd e' → AgreeOut p (t + 1) e' e →
          ext (Gs h c j hjt) e' = Ξ (cellOf e' ⟨p, by omega⟩) (cellsIn e' (p + 1) t) := by
        intro e' he' hag'
        have hagc : AgreeOut a (t + t - j) e' c.val :=
          fun i hi => (hag' i (by omega)).trans (hag i (by omega))
        rw [stage hZ hU hUZ j hjt e' he' hagc]
        have hF' : cellsIn e' a (t - j) = insert (cellOf e' ⟨p, by omega⟩) F := by
          have e1 := cellsIn_succ e' a (t - j - 1) (by omega)
          rw [show t - j - 1 + 1 = t - j by omega] at e1
          rw [e1, cellsIn_congr (q := p) (M := t + 1) hag' (Or.inl (by omega))]
          congr 2
          exact Fin.ext (show a + (t - j - 1) = p by omega)
        have hS' : cellsIn e' (a + t - j) t = cellsIn e' (p + 1) t := by
          rw [show a + t - j = p + 1 by omega]
        have hd : Disjoint (cellsIn e' (p + 1) t) (insert (cellOf e' ⟨p, by omega⟩) F) := by
          rw [← hF']; exact disjoint_cellsIn' e' (Or.inr (by omega))
        have hs : cellsIn e' (p + 1) t ⊆ Z ∪ Uc := by
          rw [← hWZU, ← ((hagc.mono (show t + t - j ≤ t + t by omega))).cellsIn_eq]
          exact cellsIn_subset e' (by omega) (by omega)
        rw [hF', hS', hΞ, ← hZdef]
        simp only [hd, hs, and_true]
      rw [hL, ocm t p hpn (ext (Gs h c j hjt)) Ξ e he (supp_ext _) hH hΞpair hA'
        (dist_of_noPair he hA') (fun _ _ _ _ S => hΞv S), hΞv, mul_zero, add_zero]
      split_ifs with hFZ
      · rw [hVr]
        simp only [Lk]
        have hsd : Z \ F ⊆ A := by
          intro x hx
          rcases Finset.mem_union.1 (hZFA (Finset.mem_sdiff.1 hx).1) with h1 | h1
          · exact absurd h1 (Finset.mem_sdiff.1 hx).2
          · exact h1
        rw [← Finset.sum_subset hsd]
        · refine Finset.sum_congr rfl fun x hx => ?_
          obtain ⟨hxZ, hxF⟩ := Finset.mem_sdiff.1 hx
          have hxv : x ≠ v := fun h' => hvZ (h' ▸ hxZ)
          have c1 : insert x F ⊆ Z := Finset.insert_subset_iff.2 ⟨hxZ, hFZ⟩
          have c2 : Disjoint (insert v (A.erase x)) (insert x F) := by
            rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
            refine ⟨?_, Finset.notMem_erase _ _,
              Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hFAd.symm⟩
            rw [Finset.mem_insert, not_or]; exact ⟨hxv.symm, hvF⟩
          have c3 : insert v (A.erase x) ⊆ Z ∪ Uc :=
            Finset.insert_subset_iff.2 ⟨Finset.mem_union_right _ hvU,
              (Finset.erase_subset _ _).trans hAZU⟩
          change Lw x A v * Ξ x (insert v (A.erase x)) = _
          rw [hΞ, Finset.sdiff_insert]
          simp only [c1, c2, c3, and_self, ite_true]
        · intro x hx hxn
          rw [hΞ]
          split_ifs with hc
          · exact absurd (Finset.mem_sdiff.2 ⟨hc.1 (Finset.mem_insert_self _ _),
              Finset.disjoint_right.1 hFAd hx⟩) hxn
          · rw [mul_zero]
      · refine Finset.sum_eq_zero fun x _ => ?_
        rw [hΞ]
        split_ifs with hc
        · exact absurd ((Finset.subset_insert _ _).trans hc.1) hFZ
        · rw [mul_zero]

theorem Vr_length : ∀ (j : ℕ) (hj : j ≤ t), (Vr h c j hj).length = j
  | 0, _ => rfl
  | j + 1, hj => by rw [Vr, List.length_cons, Vr_length j]

/-- **Column value**: the block swap applied to the fibre indicator, evaluated on the fibre. -/
theorem blockSwap_fibInd (hZ : NoHoriz (cellsIn c.val a t)) (hU : NoHoriz (cellsIn c.val (a + t) t))
    (hUZ : ∀ x ∈ cellsIn c.val (a + t) t, ∀ z ∈ cellsIn c.val a t, ¬ x ≤ z) :
    (rep n μ (blockSwap a t) *ᵥ fibInd h c) c =
      (-1) ^ (((cellsIn c.val a t).card - 1) * t) * Kh (cellsIn c.val a t) (Vr h c t le_rfl) := by
  have hs := stage h c hZ hU hUZ t le_rfl c.val c.property (fun _ _ => rfl)
  simp only [ext, c.property, dite_true, Nat.sub_self, cellsIn_zero, Finset.empty_subset, ite_true,
    Finset.sdiff_empty, Nat.add_sub_cancel] at hs
  rw [Gs, Qp_top] at hs
  rw [hs]
  have hL := Lk_eq (Vr h c t le_rfl) (cellsIn c.val a t) ∅ (Finset.disjoint_empty_right _)
    (fun v hv => ⟨Finset.disjoint_right.1 (disjoint_ZU (a := a) (t := t) c) (mem_Vr_U h c hv),
      Finset.notMem_empty _⟩) (Vr_nodup h c t le_rfl)
  rw [Finset.union_empty] at hL
  rw [hL, Vr_length]
  simp [crossP]

end StageClaim

end Seminormal
end Lieb

end

section

open Equiv

namespace Lieb
namespace Seminormal

/-- Integer content. -/
def contZ (x : ℕ × ℕ) : ℤ := (x.2 : ℤ) - x.1

theorem cont_sub_cont (x y : ℕ × ℕ) : cont x - cont y = ((contZ x - contZ y : ℤ) : ℚ) := by
  simp only [cont, contZ]; push_cast; ring

theorem fac_sub_pos (m : ℤ) (h : m ≠ 1) : 0 < 1 - (m : ℚ)⁻¹ := by
  rcases lt_trichotomy m 0 with h1 | h1 | h1
  · have : (m : ℚ) < 0 := by exact_mod_cast h1
    have : (m : ℚ)⁻¹ < 0 := inv_lt_zero.2 this
    linarith
  · simp [h1]
  · have h2 : (1 : ℚ) < m := by exact_mod_cast (show 1 < m by omega)
    have : (m : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
    linarith

theorem fac_sub_nonneg (m : ℤ) : 0 ≤ 1 - (m : ℚ)⁻¹ := by
  by_cases h : m = 1
  · simp [h]
  · exact (fac_sub_pos m h).le

theorem fac_add_pos (m : ℤ) (h : m ≠ -1) : 0 < 1 + (m : ℚ)⁻¹ := by
  have := fac_sub_pos (-m) (by omega)
  push_cast at this
  rw [inv_neg] at this
  linarith

theorem fac_add_nonneg (m : ℤ) : 0 ≤ 1 + (m : ℚ)⁻¹ := by
  by_cases h : m = -1
  · simp [h]
  · exact (fac_add_pos m h).le

/-- The product part of `hk`. -/
noncomputable def hkP (v z : ℕ × ℕ) (S : Finset (ℕ × ℕ)) : ℚ :=
  ∏ y ∈ S.erase z, ((1 - (cont v - cont y)⁻¹) * (1 + (cont z - cont y)⁻¹))

theorem hk_eq (v z : ℕ × ℕ) (S : Finset (ℕ × ℕ)) : hk v z S = (cont v - cont z)⁻¹ * hkP v z S := rfl

theorem hkP_nonneg (v z : ℕ × ℕ) (S : Finset (ℕ × ℕ)) : 0 ≤ hkP v z S := by
  refine Finset.prod_nonneg fun y _ => mul_nonneg ?_ ?_
  · rw [cont_sub_cont]; exact fac_sub_nonneg _
  · rw [cont_sub_cont]; exact fac_add_nonneg _

theorem hk_pos_of {v z : ℕ × ℕ} {S : Finset (ℕ × ℕ)} (hvz : contZ z < contZ v)
    (hne : hk v z S ≠ 0) : 0 < hk v z S := by
  rw [hk_eq] at hne ⊢
  have h1 : 0 < (cont v - cont z)⁻¹ := by
    rw [cont_sub_cont]; apply inv_pos.2; exact_mod_cast (show 0 < contZ v - contZ z by omega)
  have h2 := hkP_nonneg v z S
  have h3 : hkP v z S ≠ 0 := fun h => hne (by rw [h, mul_zero])
  exact mul_pos h1 (lt_of_le_of_ne h2 (Ne.symm h3))

theorem hk_nonpos_of {v z : ℕ × ℕ} {S : Finset (ℕ × ℕ)} (hvz : contZ v < contZ z) :
    hk v z S ≤ 0 := by
  rw [hk_eq]
  have h1 : (cont v - cont z)⁻¹ < 0 := by
    rw [cont_sub_cont]; apply inv_lt_zero.2; exact_mod_cast (show contZ v - contZ z < 0 by omega)
  exact mul_nonpos_of_nonpos_of_nonneg h1.le (hkP_nonneg v z S)

theorem hk_ne_zero_of {v z : ℕ × ℕ} {S : Finset (ℕ × ℕ)} (hvz : contZ v ≠ contZ z)
    (h1 : ∀ y ∈ S.erase z, contZ v - contZ y ≠ 1) (h2 : ∀ y ∈ S.erase z, contZ z - contZ y ≠ -1) :
    hk v z S ≠ 0 := by
  rw [hk_eq]
  refine mul_ne_zero ?_ ?_
  · rw [cont_sub_cont]; apply inv_ne_zero; exact_mod_cast (show contZ v - contZ z ≠ 0 by omega)
  · refine Finset.prod_ne_zero_iff.2 fun y hy => mul_ne_zero ?_ ?_
    · rw [cont_sub_cont]; exact (fac_sub_pos _ (h1 y hy)).ne'
    · rw [cont_sub_cont]; exact (fac_add_pos _ (h2 y hy)).ne'

theorem hk_eq_zero_of_sub {v z y : ℕ × ℕ} {S : Finset (ℕ × ℕ)} (hy : y ∈ S) (hyz : y ≠ z)
    (h : contZ v - contZ y = 1) : hk v z S = 0 := by
  rw [hk_eq, hkP, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hyz, hy⟩)]
  · ring
  · rw [cont_sub_cont, h]; norm_num

theorem hk_eq_zero_of_add {v z y : ℕ × ℕ} {S : Finset (ℕ × ℕ)} (hy : y ∈ S) (hyz : y ≠ z)
    (h : contZ z - contZ y = -1) : hk v z S = 0 := by
  rw [hk_eq, hkP, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hyz, hy⟩)]
  · ring
  · rw [cont_sub_cont (x := z), h]; norm_num

/-! ### Sign when every entering content lies below the old set -/

theorem Kh_sign : ∀ (V : List (ℕ × ℕ)) (S : Finset (ℕ × ℕ)),
    (∀ v ∈ V, ∀ y ∈ S, contZ v < contZ y) → Set.InjOn contZ S → S.card = V.length →
    0 < (-1) ^ V.length * Kh S V
  | [], S, _, _, hc => by
    have : S = ∅ := Finset.card_eq_zero.1 (by simpa using hc)
    simp [Kh, this]
  | v :: V, S, hb, hinj, hc => by
    have hne : S.Nonempty := Finset.card_pos.1 (by simp [hc])
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S contZ hne
    simp only [Kh, List.length_cons, Finset.mul_sum]
    have key : ∀ z ∈ S, (-1) ^ (V.length + 1) * (hk v z S * Kh (S.erase z) V) =
        (-hk v z S) * ((-1) ^ V.length * Kh (S.erase z) V) := fun z _ => by ring
    rw [Finset.sum_congr rfl key]
    have hIH : ∀ z ∈ S, 0 < (-1) ^ V.length * Kh (S.erase z) V := fun z hz =>
      Kh_sign V _ (fun w hw y hy => hb w (List.mem_cons_of_mem _ hw) y (Finset.mem_of_mem_erase hy))
        (hinj.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
        (by rw [Finset.card_erase_of_mem hz, hc]; simp)
    refine Finset.sum_pos' (fun z hz => mul_nonneg ?_ (hIH z hz).le) ⟨x, hx, mul_pos ?_ (hIH x hx)⟩
    · exact neg_nonneg.2 (hk_nonpos_of (hb v List.mem_cons_self z hz))
    · have hvx := hb v List.mem_cons_self x hx
      refine neg_pos.2 (lt_of_le_of_ne (hk_nonpos_of hvx) ?_)
      refine hk_ne_zero_of (by omega) (fun y hy => ?_) (fun y hy => ?_)
      · have := hb v List.mem_cons_self y (Finset.mem_of_mem_erase hy); omega
      · have h1 := hmax y (Finset.mem_of_mem_erase hy)
        have h2 : contZ y ≠ contZ x := fun h =>
          (Finset.mem_erase.1 hy).1 (hinj (Finset.mem_of_mem_erase hy) hx h)
        omega

/-! ### Expansion weights -/

/-- `Kh Z (V ++ L) = ∑_S Ew Z V S * Kh S L`. -/
noncomputable def Ew : Finset (ℕ × ℕ) → List (ℕ × ℕ) → Finset (ℕ × ℕ) → ℚ
  | Z, [], S => if S = Z then 1 else 0
  | Z, v :: V, S => ∑ z ∈ Z, hk v z Z * Ew (Z.erase z) V S

theorem Ew_eq_zero_of_not_subset : ∀ (V : List (ℕ × ℕ)) (Z S : Finset (ℕ × ℕ)), ¬ S ⊆ Z →
    Ew Z V S = 0
  | [], Z, S, h => by
    simp only [Ew]; split_ifs with h'
    · exact absurd (h' ▸ subset_refl S) h
    · rfl
  | v :: V, Z, S, h => by
    simp only [Ew]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Ew_eq_zero_of_not_subset V _ _ (fun h' => h (h'.trans (Finset.erase_subset _ _))), mul_zero]

theorem Kh_append : ∀ (V L : List (ℕ × ℕ)) (Z : Finset (ℕ × ℕ)),
    Kh Z (V ++ L) = ∑ S ∈ Z.powerset, Ew Z V S * Kh S L
  | [], L, Z => by
    simp only [List.nil_append, Ew, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_powerset_self, ite_true]
  | v :: V, L, Z => by
    simp only [List.cons_append, Kh, Ew, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Kh_append V L, Finset.mul_sum]
    symm
    refine (Finset.sum_subset (Finset.powerset_mono.2 (Finset.erase_subset z Z))
      fun S _ hS => ?_).symm.trans (Finset.sum_congr rfl fun S _ => by ring)
    rw [Ew_eq_zero_of_not_subset V _ _ (fun h => hS (Finset.mem_powerset.2 h))]
    ring

theorem Ew_sign : ∀ (V : List (ℕ × ℕ)) (Z S : Finset (ℕ × ℕ)),
    (∀ v ∈ V, ∀ y ∈ Z, contZ v < contZ y) → 0 ≤ (-1) ^ V.length * Ew Z V S
  | [], Z, S, _ => by simp only [Ew, List.length_nil, pow_zero, one_mul]; split_ifs <;> norm_num
  | v :: V, Z, S, hb => by
    simp only [Ew, List.length_cons, Finset.mul_sum]
    refine Finset.sum_nonneg fun z hz => ?_
    have e : (-1) ^ (V.length + 1) * (hk v z Z * Ew (Z.erase z) V S) =
        (-hk v z Z) * ((-1) ^ V.length * Ew (Z.erase z) V S) := by ring
    rw [e]
    exact mul_nonneg (neg_nonneg.2 (hk_nonpos_of (hb v List.mem_cons_self z hz)))
      (Ew_sign V _ S fun w hw y hy => hb w (List.mem_cons_of_mem _ hw)
        y (Finset.mem_of_mem_erase hy))

/-- Removing an old cell while the one directly above it stays gives weight zero. -/
theorem Ew_eq_zero_of_illegal : ∀ (V : List (ℕ × ℕ)) (Z S : Finset (ℕ × ℕ)) (z z' : ℕ × ℕ),
    z ∈ S → z' ∈ Z → z' ∉ S → contZ z' - contZ z = -1 → S ⊆ Z → Ew Z V S = 0
  | [], Z, S, z, z', _, hz', hz'S, _, _ => by
    simp only [Ew]; split_ifs with h
    · exact absurd (h ▸ hz') hz'S
    · rfl
  | v :: V, Z, S, z, z', hz, hz', hz'S, hc, hSZ => by
    simp only [Ew]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hxz' : x = z'
    · subst hxz'
      rw [hk_eq_zero_of_add (v := v) (hSZ hz) (fun h => hz'S (by rw [← h]; exact hz)) hc, zero_mul]
    by_cases hxS : x ∈ S
    · rw [Ew_eq_zero_of_not_subset V _ _ (fun h => (Finset.notMem_erase x Z) (h hxS)), mul_zero]
    · rw [Ew_eq_zero_of_illegal V _ S z z' hz (Finset.mem_erase.2 ⟨Ne.symm hxz', hz'⟩) hz'S hc
        (fun y hy => Finset.mem_erase.2 ⟨fun h => hxS (by rw [← h]; exact hy), hSZ hy⟩), mul_zero]

end Seminormal
end Lieb

end

section

namespace Lieb
namespace Seminormal

section Positivity

variable (b : ℕ → ℕ) (r0 r : ℕ) (I : Finset ℕ)

/-- The end cell of row `k`. -/
def zc (k : ℕ) : ℕ × ℕ := (k, b k - 1)

/-- The cell just past the end of row `k`. -/
def vc (i : ℕ) : ℕ × ℕ := (i, b i)

/-- Column-major order: column first, then row. -/
def KeyLt (x y : ℕ × ℕ) : Prop := x.2 < y.2 ∨ (x.2 = y.2 ∧ x.1 < y.1)

theorem contZ_zc {k : ℕ} (h : 1 ≤ b k) : contZ (zc b k) = (b k : ℤ) - 1 - k := by
  simp only [contZ, zc]; push_cast [Nat.cast_sub h]; ring

theorem contZ_vc (i : ℕ) : contZ (vc b i) = (b i : ℤ) - i := rfl

theorem zc_inj {k k' : ℕ} (h : zc b k = zc b k') : k = k' := congrArg Prod.fst h

theorem vc_inj {k k' : ℕ} (h : vc b k = vc b k') : k = k' := congrArg Prod.fst h

/-- The positivity invariant along the column-major expansion. -/
structure PosInv (S : Finset (ℕ × ℕ)) (V : List (ℕ × ℕ)) : Prop where
  hS : ∀ x ∈ S, ∃ k, r0 ≤ k ∧ k < r ∧ x = zc b k
  hV : V.Pairwise KeyLt
  hVI : ∀ x ∈ V, ∃ i ∈ I, x = vc b i
  hcard : S.card = V.length
  h4 : ∀ i ∈ I, vc b i ∈ V → r0 ≤ i → zc b i ∉ S → ∀ k, r0 ≤ k → k ≤ i → zc b k ∉ S
  h5 : ∀ k, r0 < k → k < r → b (k - 1) = b k → zc b k ∉ S → zc b (k - 1) ∉ S
  h6 : ∀ i ∈ I, vc b i ∉ V → r0 ≤ i → i < r → zc b i ∉ S

variable {b r0 r I}

theorem down_chain {S : Finset (ℕ × ℕ)}
    (h5 : ∀ k, r0 < k → k < r → b (k - 1) = b k → zc b k ∉ S → zc b (k - 1) ∉ S) :
    ∀ (d m : ℕ), r0 ≤ m → m + d < r → (∀ j, m ≤ j → j ≤ m + d → b j = b m) →
      zc b (m + d) ∉ S → zc b m ∉ S
  | 0, m, _, _, _, h => h
  | d + 1, m, h1, h2, h3, h => by
    apply down_chain h5 d m h1 (by omega) (fun j hj1 hj2 => h3 j hj1 (by omega))
    have e : m + (d + 1) - 1 = m + d := by omega
    have := h5 (m + (d + 1)) (by omega) h2
      (by rw [e, h3 _ (by omega) (by omega), h3 _ (by omega) le_rfl]) h
    rwa [e] at this

variable (hb : ∀ k k', k ≤ k' → k' < r → b k' ≤ b k)
  (hb1 : ∀ k, r0 ≤ k → k < r → 1 ≤ b k)
  (hI : ∀ i ∈ I, i < r)
  (hIp : ∀ i ∈ I, 0 < i → b (i - 1) = b i → i - 1 ∈ I)
include hb hb1 hI hIp

omit hIp in
theorem PosInv.step {S : Finset (ℕ × ℕ)} {V : List (ℕ × ℕ)} {i : ℕ}
    (H : PosInv b r0 r I S (vc b i :: V)) (hiI : i ∈ I) {x : ℕ × ℕ} (hx : x ∈ S)
    (hne : hk (vc b i) x S ≠ 0) :
    0 < hk (vc b i) x S ∧ PosInv b r0 r I (S.erase x) V := by
  have hir := hI i hiI
  have hhead : ∀ w ∈ V, KeyLt (vc b i) w := (List.pairwise_cons.1 H.hV).1
  obtain ⟨k, hk0, hkr, rfl⟩ := H.hS _ hx
  have hbk := hb1 k hk0 hkr
  -- removing `zc b k` forces the cell above to be gone already
  have F1 : r0 < k → b (k - 1) = b k → zc b (k - 1) ∉ S := by
    intro h1 h2 hmem
    have hb' := hb1 (k - 1) (by omega) (by omega)
    refine hne (hk_eq_zero_of_add hmem (fun h => by have := zc_inj b h; omega) ?_)
    rw [contZ_zc b hbk, contZ_zc b hb', h2]
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
    ring
  -- the row of the removed cell
  have F2 : (r0 ≤ i ∧ zc b i ∈ S) → k = i := by
    rintro ⟨h1, h2⟩
    by_contra hki
    refine hne (hk_eq_zero_of_sub h2 (fun h => hki (zc_inj b h).symm) ?_)
    rw [contZ_vc, contZ_zc b (hb1 i h1 hir)]; ring
  have F3 : ¬ (r0 ≤ i ∧ zc b i ∈ S) → i < k := by
    intro hA
    by_contra hki
    have h1 : r0 ≤ i := by omega
    have h2 : zc b i ∉ S := fun h => hA ⟨h1, h⟩
    exact H.h4 i hiI List.mem_cons_self h1 h2 k hk0 (by omega) hx
  have hik : i ≤ k := by
    by_cases hA : r0 ≤ i ∧ zc b i ∈ S
    · exact (F2 hA).ge
    · exact (F3 hA).le
  refine ⟨hk_pos_of ?_ hne, ?_⟩
  · rw [contZ_vc, contZ_zc b hbk]
    have := hb i k hik hkr
    omega
  refine ⟨fun y hy => H.hS y (Finset.mem_of_mem_erase hy), (List.pairwise_cons.1 H.hV).2,
    fun y hy => H.hVI y (List.mem_cons_of_mem _ hy), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hx, H.hcard, List.length_cons, Nat.add_sub_cancel]
  · intro i' hi'I hi'V hr0 hni' k' hk'1 hk'2
    by_cases hS' : zc b i' ∈ S
    · have hik' : i' = k := by
        by_contra hne'
        exact hni' (Finset.mem_erase.2 ⟨fun h => hne' (zc_inj b h), hS'⟩)
      subst hik'
      have hkey := hhead _ hi'V
      have hA : ¬ (r0 ≤ i ∧ zc b i ∈ S) := by
        intro hA
        have := F2 hA
        subst this
        simp only [KeyLt, vc] at hkey
        omega
      have hlt := F3 hA
      have hbeq : b i' = b i := by
        have := hb i i' hlt.le hkr
        simp only [KeyLt, vc] at hkey
        omega
      have hball : ∀ j, i ≤ j → j ≤ i' → b j = b i := fun j h1 h2 => by
        have := hb i j h1 (by omega)
        have := hb j i' h2 hkr
        omega
      intro hmem
      have hmem' := Finset.mem_of_mem_erase hmem
      by_cases hk'i : k' = i'
      · subst hk'i; exact Finset.notMem_erase _ _ hmem
      by_cases hk'le : k' ≤ i
      · exact H.h4 i hiI List.mem_cons_self (by omega) (fun h => hA ⟨by omega, h⟩)
          k' hk'1 hk'le hmem'
      · have hup := F1 (by omega) (by rw [hball _ (by omega) (by omega), hball _ (by omega) le_rfl])
        refine down_chain H.h5 (i' - 1 - k') k' hk'1 (by omega) (fun j h1 h2 => ?_) ?_ hmem'
        · rw [hball j (by omega) (by omega), hball k' (by omega) (by omega)]
        · rwa [show k' + (i' - 1 - k') = i' - 1 by omega]
    · exact fun hmem => H.h4 i' hi'I (List.mem_cons_of_mem _ hi'V) hr0 hS' k' hk'1 hk'2
        (Finset.mem_of_mem_erase hmem)
  · intro k'' h1 h2 h3 hn hmem
    by_cases hS' : zc b k'' ∈ S
    · have : k'' = k := by
        by_contra hne'
        exact hn (Finset.mem_erase.2 ⟨fun h => hne' (zc_inj b h), hS'⟩)
      subst this
      exact F1 h1 h3 (Finset.mem_of_mem_erase hmem)
    · exact H.h5 k'' h1 h2 h3 hS' (Finset.mem_of_mem_erase hmem)
  · intro i'' hi''I hnV hr0 hr hmem
    by_cases hV' : vc b i'' ∈ vc b i :: V
    · have : vc b i'' = vc b i := by
        rcases List.mem_cons.1 hV' with h | h
        · exact h
        · exact absurd h hnV
      have hii := vc_inj b this
      subst hii
      by_cases hA : r0 ≤ i'' ∧ zc b i'' ∈ S
      · have := F2 hA
        subst this
        exact Finset.notMem_erase _ _ hmem
      · exact hA ⟨hr0, Finset.mem_of_mem_erase hmem⟩
    · exact H.h6 i'' hi''I hV' hr0 hr (Finset.mem_of_mem_erase hmem)

theorem PosInv.exists {S : Finset (ℕ × ℕ)} {V : List (ℕ × ℕ)} {i : ℕ}
    (H : PosInv b r0 r I S (vc b i :: V)) (hiI : i ∈ I) :
    ∃ x ∈ S, hk (vc b i) x S ≠ 0 := by
  have hir := hI i hiI
  have hhead : ∀ w ∈ V, KeyLt (vc b i) w := (List.pairwise_cons.1 H.hV).1
  by_cases hA : r0 ≤ i ∧ zc b i ∈ S
  · obtain ⟨h1, h2⟩ := hA
    have hbi := hb1 i h1 hir
    refine ⟨_, h2, hk_ne_zero_of ?_ (fun y hy => ?_) (fun y hy => ?_)⟩
    · rw [contZ_vc, contZ_zc b hbi]; omega
    · obtain ⟨hyne, hyS⟩ := Finset.mem_erase.1 hy
      obtain ⟨m, hm0, hmr, rfl⟩ := H.hS y hyS
      have hbm := hb1 m hm0 hmr
      rw [contZ_vc, contZ_zc b hbm]
      intro hc
      apply hyne
      have hmi : m = i := by
        rcases lt_trichotomy m i with h | h | h
        · have := hb m i h.le hir; omega
        · exact h
        · have := hb i m h.le hmr; omega
      rw [hmi]
    · obtain ⟨hyne, hyS⟩ := Finset.mem_erase.1 hy
      obtain ⟨m, hm0, hmr, rfl⟩ := H.hS y hyS
      have hbm := hb1 m hm0 hmr
      rw [contZ_zc b hbi, contZ_zc b hbm]
      intro hc
      have hmi : m + 1 = i ∧ b m = b i := by
        rcases lt_trichotomy m i with h | h | h
        · have := hb m i h.le hir; omega
        · subst h; exact absurd rfl hyne
        · have := hb i m h.le hmr; omega
      obtain ⟨hm1, hbe⟩ := hmi
      have hI' := hIp i hiI (by omega) (by rw [show i - 1 = m by omega, hbe])
      have hnV : vc b (i - 1) ∉ vc b i :: V := by
        intro hmem
        rcases List.mem_cons.1 hmem with h | h
        · have := vc_inj b h; omega
        · have := hhead _ h
          simp only [KeyLt, vc] at this
          rw [show i - 1 = m by omega] at this
          omega
      exact H.h6 (i - 1) hI' hnV (by omega) (by omega) (by rw [show i - 1 = m by omega]; exact hyS)
  · have hrow : ∀ y ∈ S, ∃ m, r0 ≤ m ∧ m < r ∧ y = zc b m ∧ i < m := by
      intro y hy
      obtain ⟨m, hm0, hmr, rfl⟩ := H.hS y hy
      refine ⟨m, hm0, hmr, rfl, ?_⟩
      by_contra hmi
      have h1 : r0 ≤ i := by omega
      exact H.h4 i hiI List.mem_cons_self h1 (fun h => hA ⟨h1, h⟩) m hm0 (by omega) hy
    have hne : S.Nonempty := Finset.card_pos.1 (by rw [H.hcard]; simp)
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S contZ hne
    have hgap : ∀ y ∈ S, 2 ≤ contZ (vc b i) - contZ y := by
      intro y hy
      obtain ⟨m, hm0, hmr, rfl, hm⟩ := hrow y hy
      rw [contZ_vc, contZ_zc b (hb1 m hm0 hmr)]
      have := hb i m hm.le hmr
      omega
    refine ⟨x, hx, hk_ne_zero_of ?_ (fun y hy => ?_) (fun y hy => ?_)⟩
    · have := hgap x hx; omega
    · have := hgap y (Finset.mem_of_mem_erase hy); omega
    · have := hmax y (Finset.mem_of_mem_erase hy); omega

theorem Kh_pos_of_inv : ∀ (V : List (ℕ × ℕ)) (S : Finset (ℕ × ℕ)), PosInv b r0 r I S V →
    0 < Kh S V
  | [], S, H => by
    have : S = ∅ := Finset.card_eq_zero.1 (by simpa using H.hcard)
    simp [Kh, this]
  | v :: V, S, H => by
    obtain ⟨i, hiI, rfl⟩ := H.hVI v List.mem_cons_self
    simp only [Kh]
    obtain ⟨x, hx, hxne⟩ := H.exists hb hb1 hI hIp hiI
    refine Finset.sum_pos' (fun z hz => ?_) ⟨x, hx, ?_⟩
    · by_cases hz0 : hk (vc b i) z S = 0
      · rw [hz0, zero_mul]
      · obtain ⟨h1, h2⟩ := H.step hb hb1 hI hiI hz hz0
        exact (mul_pos h1 (Kh_pos_of_inv V _ h2)).le
    · obtain ⟨h1, h2⟩ := H.step hb hb1 hI hiI hx hxne
      exact mul_pos h1 (Kh_pos_of_inv V _ h2)

/-- **Positivity at old-row outputs**: the kernel with the column-major order is positive. -/
theorem Kh_pos (V : List (ℕ × ℕ)) (hV : V.Pairwise KeyLt)
    (hVI : ∀ x, x ∈ V ↔ ∃ i ∈ I, x = vc b i) (hcard : r - r0 = V.length) :
    0 < Kh ((Finset.Ico r0 r).image (zc b)) V := by
  refine Kh_pos_of_inv hb hb1 hI hIp V _ ⟨?_, hV, fun x hx => (hVI x).1 hx, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨k, (Finset.mem_Ico.1 hk).1, (Finset.mem_Ico.1 hk).2, rfl⟩
  · rw [Finset.card_image_of_injective _ (fun k k' h => zc_inj b h), Nat.card_Ico, hcard]
  · intro i hiI _ hr0 hn
    exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 ⟨hr0, hI i hiI⟩, rfl⟩) hn
  · intro k h1 h2 _ hn
    exact absurd (Finset.mem_image.2 ⟨k, Finset.mem_Ico.2 ⟨h1.le, h2⟩, rfl⟩) hn
  · intro i hiI hn
    exact absurd ((hVI _).2 ⟨i, hiI, rfl⟩) hn

end Positivity

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

open GZ Cone

variable {n : ℕ} {μ : YoungDiagram}

theorem rep_segHom_mulVec_of_neg {p L : ℕ} (hpL : p + L ≤ n) (f : SYT n μ → ℚ)
    (hf : ∀ (i : ℕ) (hi : i + 1 < L), M (μ := μ) (p + i) (by omega) *ᵥ f = -f)
    (σ : Perm (Fin L)) :
    rep n μ (segHom p L hpL σ) *ᵥ f = ((Perm.sign σ : ℤ) : ℚ) • f := by
  refine perm_induction (fun σ => rep n μ (segHom p L hpL σ) *ᵥ f = ((Perm.sign σ : ℤ) : ℚ) • f)
    (by simp) (fun σ τ hσ hτ => ?_) (fun i hi => ?_) σ
  · rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, hτ, Matrix.mulVec_smul, hσ, smul_smul,
      Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_comm]
  · rw [segHom_swap, rep_swap, hf i hi, Perm.sign_swap (by simp)]
    simp

theorem SQ_mulVec_of_neg {p L : ℕ} (hpL : p + L ≤ n) (f : SYT n μ → ℚ)
    (hf : ∀ (i : ℕ) (hi : i + 1 < L), M (μ := μ) (p + i) (by omega) *ᵥ f = -f) :
    SQ p L hpL *ᵥ f = f := by
  simp only [SQ, Matrix.sum_mulVec, Matrix.smul_mulVec, rep_segHom_mulVec_of_neg hpL f hf,
    smul_smul]
  rw [← Finset.sum_smul]
  have : ∑ σ : Perm (Fin L), ((Perm.sign σ : ℤ) : ℚ) / (L.factorial : ℚ) * ((Perm.sign σ : ℤ) : ℚ) =
      1 := by
    have hs := sign_mul_self_rat (L := L)
    simp only [div_mul_eq_mul_div, hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    have : (L.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero L)
    field_simp
  rw [this, one_smul]

/-- The prefix indicator of a reference tableau. -/
noncomputable def d0 (a : ℕ) (c0 : SYT n μ) : SYT n μ → ℚ := fun c =>
  if ∀ i : Fin n, i.val < a → c.val i = c0.val i then 1 else 0

theorem prefInv_d0 (a : ℕ) (c0 : SYT n μ) : PrefInv a (d0 a c0) := by
  intro k hk c c' hak hcc
  have key : ∀ i : Fin n, i.val < a → c'.val i = c.val i := by
    intro i hi
    rw [hcc]
    simp only [sw, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (fun h => by rw [h] at hi; simp at hi; omega)
      (fun h => by rw [h] at hi; simp at hi; omega)]
  simp only [d0]
  congr 1
  apply propext
  constructor
  · intro h i hi; rw [← key i hi]; exact h i hi
  · intro h i hi; rw [key i hi]; exact h i hi

section Fibre

variable {a t : ℕ} (h : a + t + t ≤ n) (c0 : SYT n μ)

theorem swap_eq_conj (i : ℕ) (hi : i + 1 < t) :
    (swap (⟨a + t + i, by omega⟩ : Fin n) ⟨a + t + i + 1, by omega⟩) =
      blockSwap a t * swap (⟨a + i, by omega⟩ : Fin n) ⟨a + i + 1, by omega⟩ * blockSwap a t := by
  have e := blockSwap_conj_segHom h (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)
  rw [segHom_swap, segHom_swap] at e
  rw [← e]
  simp only [← mul_assoc, blockSwap_mul_self, one_mul]
  rw [mul_assoc, blockSwap_mul_self, mul_one]

theorem gW_neg_new (hZ : NoHoriz (cellsIn c0.val a t)) (hU : NoHoriz (cellsIn c0.val (a + t) t))
    (k : ℕ) (hk : k + 1 < n) (h1 : a + t ≤ k) (h2 : k + 1 < a + t + t) :
    M (μ := μ) k hk *ᵥ (rep n μ (blockSwap a t) *ᵥ fibInd h c0) =
      -(rep n μ (blockSwap a t) *ᵥ fibInd h c0) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = a + t + i := ⟨k - (a + t), by omega⟩
  rw [← rep_swap, swap_eq_conj h i (by omega), Matrix.mulVec_mulVec, ← map_mul, mul_assoc,
    blockSwap_mul_self, mul_one, map_mul, ← Matrix.mulVec_mulVec, rep_swap,
    fibInd_signSym h c0 hZ hU (a + i) (by omega) (Or.inl ⟨by omega, by omega⟩), Matrix.mulVec_neg]

theorem gW_const (hZ : NoHoriz (cellsIn c0.val a t)) (hU : NoHoriz (cellsIn c0.val (a + t) t))
    {c : SYT n μ} (hc : canon a t h c.val = canon a t h c0.val) :
    (rep n μ (blockSwap a t) *ᵥ fibInd h c0) c = (rep n μ (blockSwap a t) *ᵥ fibInd h c0) c0 := by
  set g := rep n μ (blockSwap a t) *ᵥ fibInd h c0 with hg
  have hO : a + t ≤ n := by omega
  have hsO : SignSym a t (ext g) := by
    have := signSym_of_mat (Gs_signSym h c0 hZ hU t le_rfl)
    rw [Nat.add_sub_cancel] at this
    simpa [Gs, Qp_top] using this
  have hsN : SignSym (a + t) t (ext g) :=
    signSym_of_mat fun k hk h1 h2 => gW_neg_new h c0 hZ hU k hk h1 h2
  have key : ∀ e : SYT n μ, g e = ext g (canon a t h e.val) := by
    intro e
    have he1 := isStd_sortFil e.property hO
    have he2 := isStd_sortFil he1 h
    have s1 : ext g e.val = ext g (sortFil e.val hO) :=
      SignSym.const t a hsO e.property he1 (agreeOut_sortFil e.val hO).symm
    have s2 : ext g (sortFil e.val hO) = ext g (canon a t h e.val) :=
      SignSym.const t (a + t) hsN he1 he2 (agreeOut_sortFil _ h).symm
    rw [← s2, ← s1]
    simp [ext, e.property]
  rw [key c, key c0, hc]

theorem cellsIn_sub_of_sh {e e' : Fil n μ} {β : Finset (ℕ × ℕ)}
    (hag : ∀ i : Fin n, i.val < a → e i = e' i)
    (hs : ∀ i : Fin n, i.val < a + t ↔ cellOf e i ∈ β)
    (hs' : ∀ i : Fin n, i.val < a + t ↔ cellOf e' i ∈ β) :
    cellsIn e a t ⊆ cellsIn e' a t := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_cellsIn.1 hx
  obtain ⟨j, hj⟩ := exists_cellOf e' (cellOf_mem e i)
  have hjb : j.val < a + t := (hs' j).2 (hj ▸ (hs i).1 hi.2)
  refine mem_cellsIn.2 ⟨j, ⟨?_, hjb⟩, hj⟩
  by_contra hja
  have : cellOf e j = cellOf e i := by
    simp only [cellOf] at hj ⊢; rw [hag j (by omega)]; exact hj
  have := cellOf_injective e this
  subst this
  omega

theorem slice_canon (hn : a + t + t = n) {β : Nat.Partition (a + t)} (h0 : Sh c0 (a + t) β)
    {c : SYT n μ} (hd : d0 a c0 c ≠ 0) (hs : Sh c (a + t) β) :
    canon a t h c.val = canon a t h c0.val := by
  have hpre : ∀ i : Fin n, i.val < a → c.val i = c0.val i := by
    by_contra hn'
    exact hd (by simp only [d0]; exact ite_eq_right_iff.2 fun hP => absurd hP hn')
  have hag : AgreeOut a (t + t) c.val c0.val := fun i hi => hpre i (by omega)
  refine (canon_eq_iff h hag).2 (Finset.Subset.antisymm ?_ ?_)
  · exact cellsIn_sub_of_sh hpre hs h0
  · exact cellsIn_sub_of_sh (fun i hi => (hpre i hi).symm) h0 hs

theorem canon_slice {β : Nat.Partition (a + t)} (h0 : Sh c0 (a + t) β) {c : SYT n μ}
    (hc : canon a t h c.val = canon a t h c0.val) : d0 a c0 c = 1 ∧ Sh c (a + t) β := by
  have hag := agreeOut_of_canon h hc
  have hpre : ∀ i : Fin n, i.val < a → c.val i = c0.val i := fun i hi => hag i (by omega)
  have hcells := (canon_eq_iff h hag).1 hc
  refine ⟨by simp only [d0]; exact ite_eq_left_iff.2 fun hP => absurd hpre hP,
     fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_cases hia : i.val < a
    · have : cellOf c.val i = cellOf c0.val i := by simp only [cellOf]; rw [hpre i hia]
      rw [this]; exact (h0 i).1 hi
    · have hx : cellOf c.val i ∈ cellsIn c0.val a t := by
        rw [← hcells]; exact mem_cellsIn.2 ⟨i, ⟨by omega, hi⟩, rfl⟩
      obtain ⟨j, hj, hji⟩ := mem_cellsIn.1 hx
      rw [← hji]; exact (h0 j).1 hj.2
  · by_contra hia
    obtain ⟨j, hj⟩ := exists_cellOf c0.val (cellOf_mem c.val i)
    have hjb : j.val < a + t := (h0 j).2 (hj ▸ hi)
    by_cases hja : j.val < a
    · have : cellOf c.val j = cellOf c.val i := by
        simp only [cellOf] at hj ⊢; rw [hpre j hja]; exact hj
      have := cellOf_injective c.val this
      subst this; omega
    · have hx : cellOf c.val i ∈ cellsIn c.val a t := by
        rw [hcells, ← hj]; exact mem_cellsIn.2 ⟨j, ⟨by omega, hjb⟩, rfl⟩
      obtain ⟨i', hi', hii⟩ := mem_cellsIn.1 hx
      have := cellOf_injective c.val hii
      subst this; omega

theorem Pj_mulVec_fib {β : Nat.Partition (a + t)} (h0 : Sh c0 (a + t) β) :
    Pj (d0 a c0) β *ᵥ fibInd h c0 = fibInd h c0 := by
  funext c
  simp only [Pj, PrQ, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
  by_cases hc : canon a t h c.val = canon a t h c0.val
  · obtain ⟨h1, h2⟩ := canon_slice h c0 h0 hc
    simp [h1, h2]
  · simp [fibInd, hc]

theorem Xop_mulVec_fib (hZ : NoHoriz (cellsIn c0.val a t)) (hU : NoHoriz (cellsIn c0.val (a + t) t))
    {β : Nat.Partition (a + t)} (h0 : Sh c0 (a + t) β) :
    Xop h (d0 a c0) β *ᵥ fibInd h c0 = fibInd h c0 := by
  rw [Xop, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    SQ_mulVec_of_neg h _ (fun i hi => fibInd_signSym h c0 hZ hU (a + t + i) (by omega)
      (Or.inr ⟨by omega, by omega⟩)),
    SQ_mulVec_of_neg _ _ (fun i hi => fibInd_signSym h c0 hZ hU (a + i) (by omega)
      (Or.inl ⟨by omega, by omega⟩)),
    Pj_mulVec_fib h c0 h0]

theorem trace_Xop_eq_one (hn : a + t + t = n) (hZ : NoHoriz (cellsIn c0.val a t))
    (hU : NoHoriz (cellsIn c0.val (a + t) t)) {β : Nat.Partition (a + t)} (h0 : Sh c0 (a + t) β) :
    Matrix.trace (Xop h (d0 a c0) β) = 1 := by
  have hd := prefInv_d0 (n := n) (μ := μ) a c0
  have e1 := congrFun (Xop_mulVec_fib h c0 hZ hU h0) c0
  have hf0 : fibInd h c0 c0 = 1 := by simp [fibInd]
  rw [hf0, Matrix.mulVec, dotProduct] at e1
  rw [← e1, Matrix.trace]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.diag]
  rw [Xop_col h β hd c c0]
  by_cases hc : canon a t h c.val = canon a t h c0.val
  · simp [fibInd, hc]
  · have : Xop h (d0 a c0) β c c = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := Xop_diag_ne_zero h (d0 a c0) β hne
      exact hc (slice_canon h c0 hn h0 h1 h2)
    simp [this]

/-- **Column trace**: the rational column trace equals the kernel at the reference tableau. -/
theorem col_trace (hn : a + t + t = n) (hZ : NoHoriz (cellsIn c0.val a t))
    (hU : NoHoriz (cellsIn c0.val (a + t) t))
    (hUZ : ∀ x ∈ cellsIn c0.val (a + t) t, ∀ z ∈ cellsIn c0.val a t, ¬ x ≤ z)
    {β : Nat.Partition (a + t)} (h0 : Sh c0 (a + t) β) :
    Matrix.trace (Pj (d0 a c0) β * SQ (a + t) t h * rep n μ (blockSwap a t)) =
      (-1) ^ (((cellsIn c0.val a t).card - 1) * t) *
        Kh (cellsIn c0.val a t) (Vr h c0 t le_rfl) := by
  rw [trace_reduce h β (prefInv_d0 a c0) ((rep n μ (blockSwap a t) *ᵥ fibInd h c0) c0)
    (fun c h1 h2 => ?_), trace_Xop_eq_one h c0 hn hZ hU h0,
    mul_one, blockSwap_fibInd h c0 hZ hU hUZ]
  have hc := slice_canon h c0 hn h0 h1 h2
  have hf : fibInd h c = fibInd h c0 := by funext c'; simp [fibInd, hc]
  rw [hf, gW_const h c0 hZ hU hc]

end Fibre

section Vanish

variable {a t : ℕ} (h : a + t + t ≤ n) (d : SYT n μ → ℚ) (β : Nat.Partition (a + t))

theorem trace_eq_sum {d : SYT n μ → ℚ} (hd : PrefInv a d) :
    Matrix.trace (Pj (μ := μ) d β * SQ (a + t) t h * rep n μ (blockSwap a t)) =
      ∑ c, Xop h d β c c * (rep n μ (blockSwap a t) *ᵥ fibInd h c) c := by
  rw [trace_insert h β hd]
  change Matrix.trace (Xop h d β * rep n μ (blockSwap a t)) = _
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Xop_col h β hd c c']
  ring

/-- A column whose new strip has two cells in a row has zero trace. -/
theorem col_trace_zero (hn : a + t + t = n) {d : SYT n μ → ℚ} (hd : PrefInv a d)
    (hpair : ∀ c : SYT n μ, d c ≠ 0 → Sh c (a + t) β → ∃ x : ℕ × ℕ, x ∈ μ ∧ (x.1, x.2 + 1) ∈ μ ∧
      x ∉ (YoungDiagram.ofPartition β).cells ∧
        (x.1, x.2 + 1) ∉ (YoungDiagram.ofPartition β).cells) :
    Matrix.trace (Pj (μ := μ) d β * SQ (a + t) t h * rep n μ (blockSwap a t)) = 0 := by
  rw [trace_eq_sum h β hd]
  refine Finset.sum_eq_zero fun c _ => ?_
  suffices hX : Xop h d β c c = 0 by rw [hX, zero_mul]
  by_contra hne
  obtain ⟨h1, h2⟩ := Xop_diag_ne_zero h d β hne
  obtain ⟨x, hx, hx', hxb, hxb'⟩ := hpair c h1 h2
  obtain ⟨i, hi⟩ := exists_cellOf c.val hx
  obtain ⟨j, hj⟩ := exists_cellOf c.val hx'
  have hi1 : a + t ≤ i.val := by
    by_contra hlt; exact hxb (hi ▸ (h2 i).1 (by omega))
  have hj1 : a + t ≤ j.val := by
    by_contra hlt; exact hxb' (hj ▸ (h2 j).1 (by omega))
  have hs := (signSym_ext_Xop_col h β hd (Pi.single c 1)).2
  have hz := SignSym.eq_zero_of_adj (supp_ext _) hs h c.property (i := i) (j := j) ⟨hi1, by omega⟩
    ⟨hj1, by omega⟩ (by rw [hi, hj])
  apply hne
  have : Xop h d β c c = (Xop h d β *ᵥ Pi.single c 1) c := by simp [Matrix.mulVec_single]
  rw [this]
  simpa [ext, c.property] using hz

end Vanish

end Seminormal
end Lieb

end

section

open Equiv Matrix
open scoped ComplexOrder

namespace Lieb
namespace Seminormal

open GZ Cone

theorem E_comm_le {m k k' : ℕ} (hkk : k ≤ k') (hk' : k' ≤ m) (l : Nat.Partition k)
    (l' : Nat.Partition k') :
    E (hkk.trans hk') l * E hk' l' = E hk' l' * E (hkk.trans hk') l := by
  rw [E, E, ← blockLeftAlg_trans hkk hk', ← map_mul, ← map_mul, centralIdempotent_mul_comm]

section Chain

variable {a : ℕ} {γD : YoungDiagram} (R : SYT a γD)

/-- The prefix shapes of a reference tableau. -/
def lch (k : ℕ) (hk : k ≤ a) : Nat.Partition k :=
  (prefixDiagram R k).toPartition (card_prefixDiagram R hk)

theorem mem_lch {k : ℕ} {hk : k ≤ a} {x : ℕ × ℕ} :
    x ∈ (YoungDiagram.ofPartition (lch R k hk)).cells ↔
      ∃ j : Fin a, j.val < k ∧ cellOf R.val j = x := by
  rw [lch, YoungDiagram.ofPartition_toPartition, mem_prefixDiagram_iff]

/-- The Gelfand–Tsetlin chain projector of the reference tableau. -/
noncomputable def chainE {m : ℕ} (hm : a ≤ m) : (k : ℕ) → k ≤ a → MonoidAlgebra ℂ (Perm (Fin m))
  | 0, h0 => E (Nat.zero_le m) (lch R 0 h0)
  | k + 1, hk => chainE hm k (by omega) * E (by omega : k + 1 ≤ m) (lch R (k + 1) hk)

theorem E_comm_chainE {m : ℕ} (hm : a ≤ m) {k' : ℕ} (hk' : k' ≤ m) (l : Nat.Partition k') :
    ∀ (k : ℕ) (hk : k ≤ a), k ≤ k' → E hk' l * chainE R hm k hk = chainE R hm k hk * E hk' l
  | 0, h0, _ => by
    simp only [chainE]; exact (E_comm_le (Nat.zero_le _) hk' _ _).symm
  | k + 1, hk, hle => by
    simp only [chainE]
    rw [← mul_assoc, E_comm_chainE hm hk' l k (by omega) (by omega), mul_assoc, mul_assoc,
      (E_comm_le hle hk' (lch R (k + 1) hk) l).symm]

theorem isSA_chainE {m : ℕ} (hm : a ≤ m) : ∀ (k : ℕ) (hk : k ≤ a), IsSA (chainE R hm k hk)
  | 0, _ => isSA_blockLeftAlg_centralIdempotent _ _
  | k + 1, hk => (isSA_chainE hm k (by omega)).mul (isSA_blockLeftAlg_centralIdempotent _ _)
      (E_comm_chainE R hm (by omega : k + 1 ≤ m) _ k (by omega) (by omega)).symm

theorem bla_chainE {m n : ℕ} (hm : a ≤ m) (hmn : m ≤ n) :
    ∀ (k : ℕ) (hk : k ≤ a), blockLeftAlg hmn (chainE R hm k hk) = chainE R (hm.trans hmn) k hk
  | 0, _ => by simp only [chainE, E, blockLeftAlg_trans]
  | k + 1, hk => by simp only [chainE, map_mul, E, blockLeftAlg_trans, bla_chainE hm hmn k]

variable {n : ℕ} {μ : YoungDiagram}

/-- Agreement of the first `k` entries with the reference tableau. -/
def PA (c : SYT n μ) (k : ℕ) : Prop :=
  ∀ (i : Fin n) (j : Fin a), i.val = j.val → j.val < k → cellOf c.val i = cellOf R.val j

instance (c : SYT n μ) (k : ℕ) : Decidable (PA R c k) := by unfold PA; infer_instance

theorem PA_succ_iff (c : SYT n μ) {k : ℕ} (hk : k + 1 ≤ a) (han : a ≤ n) :
    PA R c (k + 1) ↔ PA R c k ∧ Sh c (k + 1) (lch R (k + 1) hk) := by
  constructor
  · intro hP
    refine ⟨fun i j hij hj => hP i j hij (by omega), fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · rw [mem_lch]
      exact ⟨⟨i.val, by omega⟩, hi, (hP i ⟨i.val, by omega⟩ rfl hi).symm⟩
    · obtain ⟨j, hj, hji⟩ := (mem_lch R).1 hi
      have := hP ⟨j.val, by omega⟩ j rfl hj
      rw [hji] at this
      have := cellOf_injective c.val this
      rw [← this]; exact hj
  · rintro ⟨hP, hS⟩ i j hij hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
    · exact hP i j hij hj'
    · obtain ⟨j', hj', hj'i⟩ := (mem_lch R).1 ((hS i).1 (by omega))
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h1 | h1
      · exfalso
        have := hP ⟨j'.val, by omega⟩ j' rfl h1
        rw [hj'i] at this
        have := cellOf_injective c.val this
        rw [Fin.ext_iff] at this; simp at this; omega
      · rw [← hj'i]; congr 1; exact Fin.ext (by omega)

theorem repA_chainE (hm : a ≤ n) : ∀ (k : ℕ) (hk : k ≤ a),
    repA n μ (chainE R hm k hk) = Matrix.diagonal fun c => if PA R c k then 1 else 0
  | 0, h0 => by
    rw [chainE, repA_E, Pr]
    congr 1
    funext c
    have h1 : PA R c 0 := fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)
    have h2 : Sh c 0 (lch R 0 h0) := fun i => by
      simp only [Nat.not_lt_zero, false_iff, mem_lch]
      rintro ⟨j, hj, -⟩; omega
    simp [h1, h2]
  | k + 1, hk => by
    rw [chainE, map_mul, repA_chainE hm k (by omega), repA_E, Pr, Matrix.diagonal_mul_diagonal]
    congr 1
    funext c
    by_cases h1 : PA R c k <;> by_cases h2 : Sh c (k + 1) (lch R (k + 1) hk) <;>
      simp [h1, h2, PA_succ_iff R c hk hm]

/-- The rational prefix indicator. -/
noncomputable def dRQ (c : SYT n μ) : ℚ := if PA R c a then 1 else 0

theorem prefInv_dRQ : PrefInv (n := n) (μ := μ) a (dRQ R) := by
  intro k hk c c' hak hcc
  have key : ∀ i : Fin n, i.val < a → cellOf c'.val i = cellOf c.val i := by
    intro i hi
    simp only [cellOf]
    rw [hcc]
    simp only [sw, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (fun h => by rw [h] at hi; simp at hi; omega)
      (fun h => by rw [h] at hi; simp at hi; omega)]
  simp only [dRQ, PA]
  congr 1
  apply propext
  constructor
  · intro h i j hij hj; rw [← key i (by omega)]; exact h i j hij hj
  · intro h i j hij hj; rw [key i (by omega)]; exact h i j hij hj

theorem dRQ_eq_d0 (c0 : SYT n μ) (h0 : PA R c0 a) : dRQ (n := n) (μ := μ) R = d0 a c0 := by
  funext c
  simp only [dRQ, d0]
  congr 1
  apply propext
  constructor
  · intro h i hi
    apply Subtype.ext
    change cellOf c.val i = cellOf c0.val i
    rw [h i ⟨i.val, hi⟩ rfl hi, h0 i ⟨i.val, hi⟩ rfl hi]
  · intro h i j hij hj
    have : cellOf c.val i = cellOf c0.val i := by simp only [cellOf]; rw [h i (by omega)]
    rw [this, h0 i j hij hj]

end Chain

section Column

variable {n : ℕ}

/-- The first-block factor `x₁ = (chain of R) e_β ∈ ℂ[S_{a+t}]`. -/
noncomputable def xOne {a t : ℕ} {γD : YoungDiagram} (R : SYT a γD) (β : Nat.Partition (a + t)) :
    MonoidAlgebra ℂ (Perm (Fin (a + t))) :=
  chainE R (Nat.le_add_right a t) a le_rfl * E le_rfl β

theorem isSA_xOne {a t : ℕ} {γD : YoungDiagram} (R : SYT a γD) (β : Nat.Partition (a + t)) :
    IsSA (xOne R β) :=
  (isSA_chainE R _ a le_rfl).mul (isSA_blockLeftAlg_centralIdempotent _ _)
    (E_comm_chainE R _ le_rfl β a le_rfl (Nat.le_add_right a t)).symm

/-- The refined column with chain prefix. -/
noncomputable def colX {a t : ℕ} (hn : a + t + t = n) {γD : YoungDiagram} (R : SYT a γD)
    (β : Nat.Partition (a + t)) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  blockLeftAlg (by omega : a + t ≤ n) (xOne R β) * signN a t hn.le *
    MonoidAlgebra.single (blockSwap a t) 1 *
    (blockLeftAlg (by omega : a + t ≤ n) (xOne R β) * signN a t hn.le)

theorem Phi_colX_nonneg {a t : ℕ} (hn : a + t + t = n) {γD : YoungDiagram} (R : SYT a γD)
    (β : Nat.Partition (a + t)) (d : ℕ) (v : Fin n → Fin d → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) : 0 ≤ Phi A (colX hn R β) :=
  Phi_col_nonneg hn (xOne R β) (isSA_xOne R β) d v A hA

variable {μ : YoungDiagram}

theorem repA_signN {a t : ℕ} (h : a + t + t ≤ n) :
    repA n μ (signN a t h) = (SQ (a + t) t h).map (algebraMap ℚ ℂ) := by
  simp only [signN, SQ, map_sum, map_smul, repA_single, one_smul, shiftHom_eq_segHom]
  ext i j
  simp [Matrix.sum_apply, Matrix.map_apply]

theorem repA_bla_xOne {a t : ℕ} (h : a + t ≤ n) {γD : YoungDiagram} (R : SYT a γD)
    (β : Nat.Partition (a + t)) :
    repA n μ (blockLeftAlg h (xOne R β)) = (Pj (dRQ R) β).map (algebraMap ℚ ℂ) := by
  rw [xOne, map_mul, bla_chainE, map_mul, repA_chainE, show blockLeftAlg h (E le_rfl β) = E h β by
    rw [E, blockLeftAlg_trans]; rfl, repA_E, Pj, PrQ, Pr, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_map (by simp)]
  congr 1
  funext c
  simp only [dRQ]
  split_ifs <;> simp

theorem Pj_mul_self {a t : ℕ} {d : SYT n μ → ℚ} (hd : ∀ c, d c * d c = d c)
    (β : Nat.Partition (a + t)) : Pj d β * Pj d β = Pj d β := by
  simp only [Pj, PrQ, Matrix.diagonal_mul_diagonal]
  congr 1
  funext c
  split_ifs <;> simp [hd]

theorem dRQ_idem {a : ℕ} {γD : YoungDiagram} (R : SYT a γD) (c : SYT n μ) :
    dRQ R c * dRQ R c = dRQ R c := by
  simp only [dRQ]; split_ifs <;> simp

/-- **Trace of the column** in the seminormal representation. -/
theorem trace_repA_colX {a t : ℕ} (hn : a + t + t = n) {γD : YoungDiagram} (R : SYT a γD)
    (β : Nat.Partition (a + t)) :
    Matrix.trace (repA n μ (colX hn R β)) =
      ((Matrix.trace (Pj (dRQ R) β * SQ (a + t) t hn.le * rep n μ (blockSwap a t)) : ℚ) : ℂ) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (SYT n μ) (SYT n μ) ℚ, Q = Pj (dRQ R) β * SQ (a + t) t hn.le :=
    ⟨_, rfl⟩
  obtain ⟨RW, hRW⟩ : ∃ RW : Matrix (SYT n μ) (SYT n μ) ℚ, RW = rep n μ (blockSwap a t) := ⟨_, rfl⟩
  have hQQ : Q * Q = Q := by
    rw [hQ]
    calc Pj (dRQ R) β * SQ (a + t) t hn.le * (Pj (dRQ R) β * SQ (a + t) t hn.le)
        = Pj (dRQ R) β * (SQ (a + t) t hn.le * Pj (dRQ R) β) * SQ (a + t) t hn.le := by
          simp only [mul_assoc]
      _ = Pj (dRQ R) β * (Pj (dRQ R) β * SQ (a + t) t hn.le) * SQ (a + t) t hn.le := by
          rw [← Pj_comm_SN hn.le β (prefInv_dRQ R)]
      _ = (Pj (dRQ R) β * Pj (dRQ R) β) * (SQ (a + t) t hn.le * SQ (a + t) t hn.le) := by
          simp only [mul_assoc]
      _ = Pj (dRQ R) β * SQ (a + t) t hn.le := by rw [Pj_mul_self (dRQ_idem R) β, SQ_mul_SQ]
  have hrep : repA n μ (colX hn R β) = (Q * RW * Q).map (algebraMap ℚ ℂ) := by
    simp only [colX, map_mul]
    rw [repA_bla_xOne, repA_signN, repA_single, one_smul, hQ, hRW]
    simp only [Matrix.map_mul]
  have e1 : Matrix.trace ((Q * RW * Q).map (algebraMap ℚ ℂ)) =
      algebraMap ℚ ℂ (Matrix.trace (Q * RW * Q)) :=
    (AddMonoidHom.map_trace (algebraMap ℚ ℂ) _).symm
  have e2 : Matrix.trace (Q * RW * Q) = Matrix.trace (Q * RW) := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hQQ]
  rw [hrep, e1, e2, ← hQ, ← hRW]
  exact eq_ratCast _ _

/-! ### The identity coefficient vanishes -/

/-- Permutations preserving the first `N` slots. -/
def PresN (N : ℕ) (g : Perm (Fin n)) : Prop := ∀ i : Fin n, i.val < N ↔ (g i).val < N

theorem PresN.mul {N : ℕ} {g h : Perm (Fin n)} (hg : PresN N g) (hh : PresN N h) :
    PresN N (g * h) := fun i => by rw [Perm.mul_apply, ← hg, hh]

theorem PresN.inv {N : ℕ} {g : Perm (Fin n)} (hg : PresN N g) : PresN N g⁻¹ := fun i => by
  rw [hg (g⁻¹ i)]; simp

/-- Support in a set of permutations. -/
def SuppIn (P : Perm (Fin n) → Prop) (x : MonoidAlgebra ℂ (Perm (Fin n))) : Prop :=
  ∀ g, x.coeff g ≠ 0 → P g

theorem SuppIn.mul {N : ℕ} {x y : MonoidAlgebra ℂ (Perm (Fin n))} (hx : SuppIn (PresN N) x)
    (hy : SuppIn (PresN N) y) : SuppIn (PresN N) (x * y) := by
  intro g hg
  rw [coeff_mul_fintype] at hg
  obtain ⟨h, -, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  have h1 := hx h (left_ne_zero_of_mul hh)
  have h2 := hy _ (right_ne_zero_of_mul hh)
  have := h1.mul h2
  rwa [mul_inv_cancel_left] at this

theorem SuppIn.add {P : Perm (Fin n) → Prop} {x y : MonoidAlgebra ℂ (Perm (Fin n))}
    (hx : SuppIn P x) (hy : SuppIn P y) : SuppIn P (x + y) := by
  intro g hg
  rw [MonoidAlgebra.coeff_add, _root_.add_apply] at hg
  by_contra hP
  exact hg (by rw [show x.coeff g = 0 by by_contra h'; exact hP (hx g h'),
    show y.coeff g = 0 by by_contra h'; exact hP (hy g h'), add_zero])

theorem SuppIn.smul {P : Perm (Fin n) → Prop} {x : MonoidAlgebra ℂ (Perm (Fin n))} (r : ℂ)
    (hx : SuppIn P x) : SuppIn P (r • x) := by
  intro g hg
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hg
  exact hx g (right_ne_zero_of_mul hg)

theorem SuppIn.single {P : Perm (Fin n) → Prop} {σ : Perm (Fin n)} (r : ℂ) (hσ : P σ) :
    SuppIn P (MonoidAlgebra.single σ r) := by
  intro g hg
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
  split_ifs at hg with hσg
  · exact hσg ▸ hσ
  · exact absurd rfl hg

theorem SuppIn.sum {P : Perm (Fin n) → Prop} {ι : Type*} (s : Finset ι)
    (x : ι → MonoidAlgebra ℂ (Perm (Fin n))) (hx : ∀ i ∈ s, SuppIn P (x i)) :
    SuppIn P (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro g hg; simp at hg
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

theorem suppIn_bla {N : ℕ} (hN : N ≤ n) (x : MonoidAlgebra ℂ (Perm (Fin N))) :
    SuppIn (PresN N) (blockLeftAlg hN x) := by
  induction x using MonoidAlgebra.induction_on with
  | of σ =>
    rw [MonoidAlgebra.of_apply, blockLeftAlg_single, blockPerm_one_right]
    refine SuppIn.single _ fun i => ?_
    by_cases hi : i.val < N
    · have e : i = Fin.castLE hN ⟨i.val, hi⟩ := Fin.ext rfl
      rw [e, embedPerm_apply_castLE]
      simp only [Fin.val_castLE]
      exact iff_of_true hi (σ _).isLt
    · rw [embedPerm_apply_of_le hN _ (by omega)]
  | add x y hx hy => rw [map_add]; exact hx.add hy
  | smul r x hx => rw [map_smul]; exact hx.smul r

theorem suppIn_signN {a t : ℕ} (h : a + t + t ≤ n) : SuppIn (PresN (a + t)) (signN a t h) := by
  refine SuppIn.sum _ _ fun σ _ => SuppIn.smul _ (SuppIn.single _ fun i => ?_)
  rw [shiftHom_eq_segHom]
  by_cases hi : InSeg (a + t) t i
  · obtain ⟨j, rfl⟩ : ∃ j : Fin t, i = ⟨a + t + j.val, by omega⟩ :=
      ⟨⟨i.val - (a + t), by simp only [InSeg] at hi; omega⟩,
        Fin.ext (by simp only [InSeg] at hi; simp; omega)⟩
    rw [segHom_apply_seg]
    simp
  · rw [segHom_apply_not _ _ _ _ hi]

theorem coeff_one_colX {a t : ℕ} (hn : a + t + t = n) (ht : 0 < t) {γD : YoungDiagram}
    (R : SYT a γD) (β : Nat.Partition (a + t)) : (colX hn R β).coeff 1 = 0 := by
  set q := blockLeftAlg (by omega : a + t ≤ n) (xOne R β) * signN a t hn.le with hq
  have hsq : SuppIn (PresN (a + t)) q := (suppIn_bla _ _).mul (suppIn_signN _)
  have hW : ¬ PresN (a + t) (blockSwap a t : Perm (Fin n)) := by
    intro hP
    have := (hP ⟨a, by omega⟩).1 (by simp; omega)
    rw [show (⟨a, by omega⟩ : Fin n) = ⟨a + 0, by omega⟩ from rfl,
      blockSwap_old hn.le 0 ht] at this
    simp at this
  change (q * MonoidAlgebra.single (blockSwap a t) 1 * q).coeff 1 = 0
  rw [coeff_mul_one]
  refine Finset.sum_eq_zero fun g _ => ?_
  by_contra hne
  have h2 := hsq _ (right_ne_zero_of_mul hne)
  have h1 := left_ne_zero_of_mul hne
  rw [coeff_mul_fintype'] at h1
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have hk2 := right_ne_zero_of_mul hk
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hk2
  have hkW : blockSwap a t = k := by
    by_contra h'
    rw [ite_eq_right (Ne.symm h')] at hk2
    exact hk2 rfl
  subst hkW
  have h3 := hsq _ (left_ne_zero_of_mul hk)
  have := h2.mul h3
  rw [← mul_assoc, inv_mul_cancel, one_mul] at this
  exact hW (by simpa using this.inv)

end Column

/-! ### Linear functionals of the coefficients -/

section Lin

variable {n : ℕ}

theorem lin_sum_smul {ι : Type*} (s : Finset ι) (w : ι → ℂ) (z : ι → MonoidAlgebra ℂ (Perm (Fin n)))
    (F : Perm (Fin n) → ℂ) :
    ∑ g, (∑ i ∈ s, w i • z i).coeff g * F g = ∑ i ∈ s, w i * ∑ g, (z i).coeff g * F g := by
  simp only [MonoidAlgebra.coeff_sum, _root_.sum_apply, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring

end Lin

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

open GZ Cone

variable {n : ℕ} {μ : YoungDiagram}

/-! ### Fillings from lists of cells -/

/-- The filling whose `i`-th entry is the `i`-th cell of a list. -/
noncomputable def filOfList (L : List (ℕ × ℕ)) (hlen : L.length = n) (hnd : L.Nodup)
    (hmem : ∀ x, x ∈ L ↔ x ∈ μ) : Fil n μ :=
  Equiv.ofBijective
    (fun i : Fin n => (⟨L[i.val]'(by omega), (YoungDiagram.mem_cells _).2 ((hmem _).1
      (List.getElem_mem _))⟩ : μ.cells))
    ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 (congrArg Subtype.val hij)),
      fun x => by
        obtain ⟨k, hk, hkx⟩ :=
          List.mem_iff_getElem.1 ((hmem x.val).2 ((YoungDiagram.mem_cells _).1 x.property))
        exact ⟨⟨k, by omega⟩, Subtype.ext hkx⟩⟩

section FilOfList

variable {L : List (ℕ × ℕ)} {hlen : L.length = n} {hnd : L.Nodup} {hmem : ∀ x, x ∈ L ↔ x ∈ μ}

theorem cellOf_filOfList (i : Fin n) :
    cellOf (filOfList L hlen hnd hmem) i = L[i.val]'(by omega) := rfl

theorem isStd_filOfList (hleg : L.Pairwise fun x y => ¬ y ≤ x) :
    IsStd (filOfList L hlen hnd hmem) := by
  intro i j hij
  rw [cellOf_filOfList, cellOf_filOfList] at hij
  by_contra hlt
  rw [not_le] at hlt
  exact List.pairwise_iff_getElem.1 hleg j.val i.val (by omega) (by omega) hlt hij

theorem mem_cellsIn_filOfList {p len : ℕ} {x : ℕ × ℕ} :
    x ∈ cellsIn (filOfList L hlen hnd hmem) p len ↔ x ∈ (L.drop p).take len := by
  rw [mem_cellsIn, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    refine ⟨i.val - p, by simp; omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop, cellOf_filOfList]
    congr 1; omega
  · rintro ⟨k, hk, rfl⟩
    simp only [List.length_take, List.length_drop] at hk
    refine ⟨⟨p + k, by omega⟩, ⟨by simp, by simp; omega⟩, ?_⟩
    rw [List.getElem_take, List.getElem_drop, cellOf_filOfList]

end FilOfList

theorem Vr_eq_ofFn {a t : ℕ} (h : a + t + t ≤ n) (c : SYT n μ) : ∀ (j : ℕ) (hj : j ≤ t),
    Vr h c j hj = List.ofFn (fun i : Fin j => cellOf c.val ⟨a + t + t - j + i.val, by omega⟩)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Vr, Vr_eq_ofFn h c j (by omega), List.ofFn_succ]
    refine List.cons_eq_cons.2 ⟨congrArg _ (Fin.ext ?_), congrArg List.ofFn (funext fun i =>
      congrArg _ (Fin.ext ?_))⟩
    · change a + t + t - j - 1 = a + t + t - (j + 1) + 0
      omega
    · change a + t + t - j + i.val = a + t + t - (j + 1) + (i.val + 1)
      omega

/-! ### Column-major lists -/

/-- The cells of a finset in column-major order. -/
noncomputable def cmList (U : Finset (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((U.image fun x => toLex (x.2, x.1)).sort).map fun k => ((ofLex k).2, (ofLex k).1)

theorem mem_cmList {U : Finset (ℕ × ℕ)} {x : ℕ × ℕ} : x ∈ cmList U ↔ x ∈ U := by
  simp only [cmList, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨k, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
  · intro hx; exact ⟨toLex (x.2, x.1), ⟨x, hx, rfl⟩, by simp⟩

theorem pairwise_cmList (U : Finset (ℕ × ℕ)) : (cmList U).Pairwise KeyLt := by
  have hs := List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort (U.image fun x => toLex (x.2, x.1)))
  rw [cmList, List.pairwise_map]
  refine hs.imp ?_
  intro k k' hkk
  simp only [KeyLt]
  rcases Prod.Lex.lt_iff.1 hkk with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2⟩

theorem nodup_cmList (U : Finset (ℕ × ℕ)) : (cmList U).Nodup := by
  refine (pairwise_cmList U).imp fun {x y} h hxy => ?_
  subst hxy
  rcases h with h | ⟨_, h⟩ <;> omega

theorem length_cmList (U : Finset (ℕ × ℕ)) : (cmList U).length = U.card := by
  rw [cmList, List.length_map, Finset.length_sort, Finset.card_image_of_injective]
  intro x y h
  simp only [toLex_inj, Prod.mk.injEq] at h
  exact Prod.ext h.2 h.1

theorem legal_of_keyLt {l : List (ℕ × ℕ)} (h : l.Pairwise KeyLt) : l.Pairwise fun x y => ¬ y ≤ x :=
  h.imp fun {x y} hxy hle => by
    obtain ⟨h1, h2⟩ := hle
    rcases hxy with h | ⟨h3, h4⟩ <;> omega

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

open GZ Cone

/-- The reference row-major tableau. -/
noncomputable def refT {a : ℕ} (γ : Nat.Partition a) : SYT a (YoungDiagram.ofPartition γ) :=
  ⟨tabCell γ, isStd_tabCell γ⟩

/-- Its cells in order. -/
noncomputable def refList {a : ℕ} (γ : Nat.Partition a) : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin a => cellOf (refT γ).val i

section RefList

variable {a : ℕ} (γ : Nat.Partition a)

theorem refList_length : (refList γ).length = a := List.length_ofFn

theorem mem_refList {x : ℕ × ℕ} : x ∈ refList γ ↔ x ∈ (YoungDiagram.ofPartition γ).cells := by
  simp only [refList, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact (YoungDiagram.mem_cells _).2 (cellOf_mem _ i)
  · intro hx; exact exists_cellOf _ ((YoungDiagram.mem_cells _).1 hx)

theorem refList_nodup : (refList γ).Nodup := List.nodup_ofFn.2 (cellOf_injective _)

theorem refList_legal : (refList γ).Pairwise fun x y => ¬ y ≤ x :=
  List.pairwise_ofFn.2 fun _i _j hij hle => absurd ((refT γ).property _ _ hle) (not_le.2 hij)

theorem refList_getElem (i : ℕ) (hi : i < (refList γ).length) :
    (refList γ)[i] = cellOf (refT γ).val ⟨i, by rw [refList_length] at hi; exact hi⟩ := by
  simp [refList]

end RefList

theorem cells_card (p : ℕ) (l : Nat.Partition p) : (YoungDiagram.ofPartition l).cells.card = p :=
  YoungDiagram.card_ofPartition l

section ColumnValue

variable {n a t : ℕ} (hn : a + t + t = n) (ν : Nat.Partition n) (γ : Nat.Partition a)
  (β : Nat.Partition (a + t))

/-- **Value of a column**: with a reference tableau of the slice built from lists. -/
theorem colX_value
    (hγβ : (YoungDiagram.ofPartition γ).cells ⊆ (YoungDiagram.ofPartition β).cells)
    (hβν : (YoungDiagram.ofPartition β).cells ⊆ (YoungDiagram.ofPartition ν).cells)
    (LO LN : List (ℕ × ℕ)) (hLOn : LO.Nodup)
    (hLOm : ∀ x, x ∈ LO ↔
      x ∈ (YoungDiagram.ofPartition β).cells \ (YoungDiagram.ofPartition γ).cells)
    (hLOl : LO.Pairwise fun x y => ¬ y ≤ x) (hLNn : LN.Nodup)
    (hLNm : ∀ x, x ∈ LN ↔
      x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells)
    (hLNl : LN.Pairwise fun x y => ¬ y ≤ x)
    (hZ : NoHoriz ((YoungDiagram.ofPartition β).cells \ (YoungDiagram.ofPartition γ).cells))
    (hU : NoHoriz ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells)) :
    Matrix.trace (Pj (μ := YoungDiagram.ofPartition ν) (dRQ (refT γ)) β * SQ (a + t) t hn.le *
      rep n _ (blockSwap a t)) =
      Kh ((YoungDiagram.ofPartition β).cells \ (YoungDiagram.ofPartition γ).cells) LN := by
  set Γ := (YoungDiagram.ofPartition γ).cells with hΓ
  set B := (YoungDiagram.ofPartition β).cells with hB
  set Nν := (YoungDiagram.ofPartition ν).cells with hNν
  have hOcard : (B \ Γ).card = t := by
    rw [Finset.card_sdiff_of_subset hγβ, hB, hΓ, cells_card, cells_card]; omega
  have hNcard : (Nν \ B).card = t := by
    rw [Finset.card_sdiff_of_subset hβν, hB, hNν, cells_card, cells_card]; omega
  have hLOlen : LO.length = t := by
    rw [← List.toFinset_card_of_nodup hLOn, ← hOcard]
    congr 1; ext x; rw [List.mem_toFinset, hLOm]
  have hLNlen : LN.length = t := by
    rw [← List.toFinset_card_of_nodup hLNn, ← hNcard]
    congr 1; ext x; rw [List.mem_toFinset, hLNm]
  have hΓB : ∀ x ∈ Γ, x ∈ B := fun x hx => hγβ hx
  have hmem1 : ∀ x, x ∈ refList γ ++ LO ↔ x ∈ B := by
    intro x
    rw [List.mem_append, mem_refList, hLOm, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hΓB x h
      · exact h
    · intro h; by_cases hx : x ∈ Γ
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
  set L := refList γ ++ LO ++ LN with hL
  have hlen : L.length = n := by
    simp only [hL, List.length_append, refList_length, hLOlen, hLNlen]; omega
  have hnd : L.Nodup := by
    rw [hL, List.nodup_append, List.nodup_append]
    refine ⟨⟨refList_nodup γ, hLOn, fun x hx y hy hxy => ?_⟩, hLNn, fun x hx y hy hxy => ?_⟩
    · subst hxy
      exact (Finset.mem_sdiff.1 ((hLOm x).1 hy)).2 ((mem_refList γ).1 hx)
    · subst hxy
      exact (Finset.mem_sdiff.1 ((hLNm x).1 hy)).2 ((hmem1 x).1 hx)
  have hmem : ∀ x, x ∈ L ↔ x ∈ YoungDiagram.ofPartition ν := by
    intro x
    rw [← YoungDiagram.mem_cells, hL, List.mem_append, hmem1, hLNm, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hβν h
      · exact h
    · intro h; by_cases hx : x ∈ B
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
  have hleg : L.Pairwise fun x y => ¬ y ≤ x := by
    rw [hL, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨refList_legal γ, hLOl, fun x hx y hy hyx => ?_⟩, hLNl, fun x hx y hy hyx => ?_⟩
    · have : y ∈ Γ := (YoungDiagram.ofPartition γ).isLowerSet hyx ((mem_refList γ).1 hx)
      exact (Finset.mem_sdiff.1 ((hLOm y).1 hy)).2 this
    · have : y ∈ B := (YoungDiagram.ofPartition β).isLowerSet hyx ((hmem1 x).1 hx)
      exact (Finset.mem_sdiff.1 ((hLNm y).1 hy)).2 this
  set c0 : SYT n (YoungDiagram.ofPartition ν) :=
    ⟨filOfList L hlen hnd hmem, isStd_filOfList hleg⟩ with hc0
  have hlen1 : (refList γ ++ LO).length = a + t := by
    simp only [List.length_append, refList_length, hLOlen]
  have hPA : PA (refT γ) c0 a := by
    intro i j hij hj
    change cellOf (filOfList L hlen hnd hmem) i = _
    rw [cellOf_filOfList]
    simp only [hL]
    rw [List.getElem_append_left (by omega),
      List.getElem_append_left (by rw [refList_length]; omega), refList_getElem]
    congr 1; exact Fin.ext (by simp; omega)
  have hO : cellsIn c0.val a t = B \ Γ := by
    ext x
    change x ∈ cellsIn (filOfList L hlen hnd hmem) a t ↔ _
    rw [mem_cellsIn_filOfList, hL, List.append_assoc, List.drop_left' (refList_length γ),
      List.take_left' hLOlen, hLOm]
  have hN : cellsIn c0.val (a + t) t = Nν \ B := by
    ext x
    change x ∈ cellsIn (filOfList L hlen hnd hmem) (a + t) t ↔ _
    rw [mem_cellsIn_filOfList, hL, List.drop_left' hlen1, List.take_of_length_le (by omega), hLNm]
  have hSh : Sh c0 (a + t) β := by
    intro i
    change i.val < a + t ↔ cellOf (filOfList L hlen hnd hmem) i ∈ B
    rw [cellOf_filOfList]
    simp only [hL]
    by_cases hi : i.val < a + t
    · rw [List.getElem_append_left (by omega)]
      exact iff_of_true hi ((hmem1 _).1 (List.getElem_mem _))
    · rw [List.getElem_append_right (by omega)]
      refine iff_of_false hi fun h => ?_
      exact (Finset.mem_sdiff.1 ((hLNm _).1 (List.getElem_mem _))).2 h
  have hVr : Vr hn.le c0 t le_rfl = LN := by
    rw [Vr_eq_ofFn hn.le c0 t le_rfl]
    refine List.ext_getElem ?_ ?_
    · rw [List.length_ofFn, hLNlen]
    · intro k h1 h2
      rw [List.getElem_ofFn]
      have e1 : cellOf c0.val ⟨a + t + t - t + k, by simp at h1; omega⟩ = L[a + t + k]'(by
          rw [hlen]; simp at h1; omega) := by
        change cellOf (filOfList L hlen hnd hmem) _ = _
        rw [cellOf_filOfList]
        congr 1
        change a + t + t - t + k = a + t + k
        omega
      rw [e1]
      simp only [hL]
      rw [List.getElem_append_right (as := refList γ ++ LO) (bs := LN) (by rw [hlen1]; omega)]
      congr 1
      rw [hlen1]; omega
  have hUZ : ∀ x ∈ cellsIn c0.val (a + t) t, ∀ z ∈ cellsIn c0.val a t, ¬ x ≤ z := by
    rw [hN, hO]
    intro x hx z hz hxz
    exact (Finset.mem_sdiff.1 hx).2
      ((YoungDiagram.ofPartition β).isLowerSet hxz (Finset.mem_sdiff.1 hz).1)
  rw [dRQ_eq_d0 _ c0 hPA,
    col_trace hn.le c0 hn (by rw [hO]; exact hZ) (by rw [hN]; exact hU) hUZ hSh, hO, hVr, hOcard]
  have he : Even ((t - 1) * t) := by rw [mul_comm]; exact Nat.even_mul_pred_self t
  rw [he.neg_one_pow, one_mul]

/-- A column whose slice is empty or whose new strip is not vertical has zero trace. -/
theorem colX_zero
    (hbad : ¬ ((YoungDiagram.ofPartition β).cells ⊆ (YoungDiagram.ofPartition ν).cells ∧
      NoHoriz ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells))) :
    Matrix.trace (Pj (μ := YoungDiagram.ofPartition ν) (dRQ (refT γ)) β * SQ (a + t) t hn.le *
      rep n _ (blockSwap a t)) = 0 := by
  refine col_trace_zero hn.le β hn (prefInv_dRQ _) fun c _ hs => ?_
  have hsub : (YoungDiagram.ofPartition β).cells ⊆ (YoungDiagram.ofPartition ν).cells := by
    intro x hx
    rw [sh_cells (by omega) hs, mem_prefixDiagram_iff] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (YoungDiagram.mem_cells _).2 (cellOf_mem _ i)
  have hnh : ¬ NoHoriz ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells) :=
    fun h => hbad ⟨hsub, h⟩
  simp only [NoHoriz, not_forall, not_not] at hnh
  obtain ⟨x, hx, hx'⟩ := hnh
  exact ⟨x, (YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx).1,
    (YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx').1, (Finset.mem_sdiff.1 hx).2,
    (Finset.mem_sdiff.1 hx').2⟩

/-- The character pairing of a column. -/
theorem tau_colX :
    tau ν (colX hn (refT γ) β) =
      (spechtChar ν 1 / Fintype.card (SYT n (YoungDiagram.ofPartition ν))) *
        ((Matrix.trace (Pj (μ := YoungDiagram.ofPartition ν) (dRQ (refT γ)) β *
          SQ (a + t) t hn.le * rep n _ (blockSwap a t)) : ℚ) : ℂ) := by
  rw [tau, sum_coeff_mul_spechtChar, trace_repA_colX]

end ColumnValue

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

theorem Ew_card : ∀ (V : List (ℕ × ℕ)) (Z S : Finset (ℕ × ℕ)), Ew Z V S ≠ 0 →
    S.card + V.length = Z.card
  | [], Z, S, h => by
    simp only [Ew] at h
    split_ifs at h with h'
    · subst h'; simp
    · exact absurd rfl h
  | v :: V, Z, S, h => by
    simp only [Ew] at h
    obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have := Ew_card V _ S (right_ne_zero_of_mul hne)
    rw [Finset.card_erase_of_mem hz] at this
    have := Finset.card_pos.2 ⟨z, hz⟩
    simp only [List.length_cons]
    omega

section Stages

variable (D : YoungDiagram) (r : ℕ)

/-- The long-block shape `(β, j)`: all rows above `r`, and `j` cells of row `r`. -/
def stageD (j : ℕ) : YoungDiagram where
  cells := D.cells.filter fun x => x.1 < r ∨ (x.1 = r ∧ x.2 < j)
  isLowerSet := by
    intro x y hyx hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨D.isLowerSet hyx hx.1, ?_⟩
    obtain ⟨h1, h2⟩ := hyx
    rcases hx.2 with h | ⟨h, h'⟩
    · left; omega
    · rcases lt_or_eq_of_le h1 with h3 | h3
      · left; omega
      · right; omega

theorem mem_stageD {j : ℕ} {x : ℕ × ℕ} :
    x ∈ (stageD D r j).cells ↔ x ∈ D ∧ (x.1 < r ∨ (x.1 = r ∧ x.2 < j)) := by
  simp [stageD, YoungDiagram.mem_cells]

/-- The old end cells of the last `q` rows above row `r`. -/
def Zset (q : ℕ) : Finset (ℕ × ℕ) := (Finset.Ico (r - q) r).image (zc D.rowLen)

/-- The first `j` cells of row `r`. -/
def Vlist (j : ℕ) : List (ℕ × ℕ) := List.ofFn fun c : Fin j => (r, c.val)

theorem Vlist_succ (j : ℕ) : Vlist r (j + 1) = Vlist r j ++ [(r, j)] := by
  simp only [Vlist]
  rw [List.ofFn_succ_last]
  simp

theorem mem_Vlist {j : ℕ} {x : ℕ × ℕ} : x ∈ Vlist r j ↔ x.1 = r ∧ x.2 < j := by
  simp only [Vlist, List.mem_ofFn]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨rfl, c.isLt⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x.2, h2⟩, by rw [← h1]⟩

/-- Legality of a removed set: closed downwards within a column of equal rows. -/
def LegalS (q : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  S ⊆ Zset D r q ∧ ∀ k k', r - q ≤ k → k ≤ k' → k' < r → D.rowLen k' = D.rowLen k →
    zc D.rowLen k ∈ S → zc D.rowLen k' ∈ S

variable {D r} {q : ℕ} (hr : D.colLen 0 = r + 1) (hq : D.rowLen r = q) (hqr : q ≤ r) (hq1 : 1 ≤ q)

include hq in
theorem rowLen_ge {k : ℕ} (hk : k ≤ r) : q ≤ D.rowLen k := hq ▸ D.rowLen_anti k r hk

include hr hq in
theorem mem_D_iff {x : ℕ × ℕ} : x ∈ D ↔ (x.1 < r ∧ x.2 < D.rowLen x.1) ∨ (x.1 = r ∧ x.2 < q) := by
  rw [YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · intro h
    have h1 : x.1 < r + 1 := by
      rw [← hr, ← YoungDiagram.mem_iff_lt_colLen]
      exact D.up_left_mem le_rfl (Nat.zero_le _) (YoungDiagram.mem_iff_lt_rowLen.2 h)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 h1) with h2 | h2
    · exact Or.inl ⟨h2, h⟩
    · right; refine ⟨h2, ?_⟩; rw [← hq, ← h2]; exact h
  · rintro (⟨-, h⟩ | ⟨h1, h2⟩)
    · exact h
    · rw [h1, hq]; exact h2

include hr hq in
theorem stageD_q : stageD D r q = D := by
  ext x
  simp only [← YoungDiagram.mem_cells, mem_stageD]
  rw [YoungDiagram.mem_cells, mem_D_iff hr hq]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩

include hr hq in
theorem stageD_succ {j : ℕ} (hj : j < q) :
    (stageD D r (j + 1)).cells = insert (r, j) (stageD D r j).cells ∧
      (r, j) ∉ (stageD D r j).cells := by
  have hrj : (r, j) ∈ D := by rw [mem_D_iff hr hq]; exact Or.inr ⟨rfl, hj⟩
  refine ⟨?_, fun h => by rw [mem_stageD] at h; omega⟩
  ext x
  simp only [Finset.mem_insert, mem_stageD]
  constructor
  · rintro ⟨hx, h | ⟨h1, h2⟩⟩
    · exact Or.inr ⟨hx, Or.inl h⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | h3
      · exact Or.inr ⟨hx, Or.inr ⟨h1, h3⟩⟩
      · left; exact Prod.ext h1 h3
  · rintro (rfl | ⟨hx, h | ⟨h1, h2⟩⟩)
    · exact ⟨hrj, Or.inr ⟨rfl, Nat.lt_succ_self j⟩⟩
    · exact ⟨hx, Or.inl h⟩
    · exact ⟨hx, Or.inr ⟨h1, by omega⟩⟩

include hr hq in
theorem card_stageD : ∀ j, j ≤ q → (stageD D r j).card + (q - j) = D.card := by
  intro j hj
  obtain ⟨d, rfl⟩ : ∃ d, j = q - d := ⟨q - j, by omega⟩
  induction d with
  | zero => simp [stageD_q hr hq]
  | succ d ih =>
    by_cases hd : d < q
    · have e := stageD_succ hr hq (j := q - (d + 1)) (by omega)
      rw [show q - (d + 1) + 1 = q - d by omega] at e
      have := ih (by omega)
      rw [YoungDiagram.card, YoungDiagram.card] at *
      rw [e.1, Finset.card_insert_of_notMem e.2] at this
      omega
    · rw [show q - (d + 1) = q - d by omega]; exact ih (by omega)

include hr hq hq1 in
theorem Zset_sub_stageD (j : ℕ) : Zset D r q ⊆ (stageD D r j).cells := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  rw [Finset.mem_Ico] at hk
  rw [mem_stageD, mem_D_iff hr hq]
  have := rowLen_ge hq (k := k) (by omega)
  exact ⟨Or.inl ⟨hk.2, by simp only [zc]; omega⟩, Or.inl hk.2⟩

include hqr in
theorem Zset_card : (Zset D r q).card = q := by
  rw [Zset, Finset.card_image_of_injective _ (fun k k' h => zc_inj _ h), Nat.card_Ico]; omega

include hq hq1 in
theorem contZ_Zset_ge {z : ℕ × ℕ} (hz : z ∈ Zset D r q) : (q : ℤ) - r ≤ contZ z := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
  rw [Finset.mem_Ico] at hk
  have := rowLen_ge hq (k := k) (by omega)
  rw [contZ_zc _ (by omega)]
  omega

include hq hq1 in
theorem injOn_Zset : Set.InjOn contZ (Zset D r q : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.mem_Ico] at hk hk'
  have h1 := rowLen_ge hq (k := k) (by omega)
  have h2 := rowLen_ge hq (k := k') (by omega)
  rw [contZ_zc _ (by omega), contZ_zc _ (by omega)] at hxy
  have : k = k' := by
    rcases lt_trichotomy k k' with h | h | h
    · have := D.rowLen_anti k k' h.le; omega
    · exact h
    · have := D.rowLen_anti k' k h.le; omega
  rw [this]

theorem contZ_Vlist {j : ℕ} {v : ℕ × ℕ} (hv : v ∈ Vlist r j) : contZ v < (j : ℤ) - r := by
  rw [mem_Vlist] at hv
  simp only [contZ, hv.1]
  omega

include hq hq1 in
theorem Vlist_below {j : ℕ} (hj : j ≤ q) : ∀ v ∈ Vlist r j, ∀ y ∈ Zset D r q, contZ v < contZ y :=
  fun v hv y hy => by
    have := contZ_Vlist hv
    have := contZ_Zset_ge hq hq1 hy
    omega

/-- The shape `γ_S = (β, j) ∖ S`. -/
def remD (j : ℕ) (S : Finset (ℕ × ℕ)) (hS : LegalS D r q S) (hj : j < q) : YoungDiagram where
  cells := (stageD D r j).cells \ S
  isLowerSet := by
    intro x y hyx hx
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hx ⊢
    refine ⟨(stageD D r j).isLowerSet hyx hx.1, fun hyS => hx.2 ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hS.1 hyS)
    rw [Finset.mem_Ico] at hk
    obtain ⟨h1, h2⟩ := hyx
    simp only [zc] at h1 h2
    rw [mem_stageD] at hx
    have hbk : 1 ≤ D.rowLen k := le_trans hq1 (rowLen_ge hq (k := k) (by omega))
    rcases hx.1.2 with h3 | ⟨h3, h4⟩
    · have h5 : x.2 < D.rowLen x.1 := YoungDiagram.mem_iff_lt_rowLen.1 hx.1.1
      have h6 := D.rowLen_anti k x.1 h1
      have h7 : D.rowLen x.1 = D.rowLen k := by omega
      have h8 : x = zc D.rowLen x.1 := Prod.ext rfl (by simp only [zc]; omega)
      rw [h8]
      exact hS.2 k x.1 hk.1 h1 h3 h7 hyS
    · have := rowLen_ge hq (k := k) (by omega)
      omega

theorem remD_cells {j : ℕ} {S : Finset (ℕ × ℕ)} {hS : LegalS D r q S} {hj : j < q} :
    (remD hq hq1 j S hS hj).cells = (stageD D r j).cells \ S := rfl

end Stages

end Seminormal
end Lieb

end

section

open Equiv Matrix

namespace Lieb
namespace Seminormal

section Classify

variable {D : YoungDiagram} {r q : ℕ}

/-- Stage `j` meets the output `ν`: `(β, j) ⊆ ν` with a vertical new strip. -/
def Valid (D : YoungDiagram) (r j : ℕ) (ν : YoungDiagram) : Prop :=
  (stageD D r j).cells ⊆ ν.cells ∧ NoHoriz (ν.cells \ (stageD D r j).cells)

instance (D : YoungDiagram) (r j : ℕ) (ν : YoungDiagram) : Decidable (Valid D r j ν) := by
  unfold Valid NoHoriz; infer_instance

/-- The chosen order of the new strip at stage `j`. -/
noncomputable def LNj (D : YoungDiagram) (r j : ℕ) (ν : YoungDiagram) : List (ℕ × ℕ) :=
  if (r, j) ∈ ν then (r, j) :: cmList (ν.cells \ (stageD D r (j + 1)).cells)
  else cmList (ν.cells \ (stageD D r j).cells)

theorem LNj_props (hr : D.colLen 0 = r + 1) (hq : D.rowLen r = q) {j : ℕ} (hj : j < q)
    (ν : YoungDiagram) :
    (LNj D r j ν).Nodup ∧ (∀ x, x ∈ LNj D r j ν ↔ x ∈ ν.cells \ (stageD D r j).cells) ∧
      (LNj D r j ν).Pairwise fun x y => ¬ y ≤ x := by
  obtain ⟨e1, e2⟩ := stageD_succ hr hq hj
  unfold LNj
  split_ifs with hrj
  · refine ⟨List.nodup_cons.2 ⟨fun h => ?_, nodup_cmList _⟩, fun x => ?_,
      List.pairwise_cons.2 ⟨fun y hy hyx => ?_, legal_of_keyLt (pairwise_cmList _)⟩⟩
    · rw [mem_cmList, Finset.mem_sdiff, e1] at h
      exact h.2 (Finset.mem_insert_self _ _)
    · rw [List.mem_cons, mem_cmList, Finset.mem_sdiff, Finset.mem_sdiff, e1, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨(YoungDiagram.mem_cells _).2 hrj, e2⟩
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x = (r, j)
        · exact Or.inl hx
        · exact Or.inr ⟨h1, fun h => h.elim hx h2⟩
    · rw [mem_cmList, Finset.mem_sdiff] at hy
      apply hy.2
      have hrjD : (r, j) ∈ D := by rw [mem_D_iff hr hq]; exact Or.inr ⟨rfl, hj⟩
      rw [mem_stageD]
      refine ⟨D.isLowerSet hyx hrjD, ?_⟩
      obtain ⟨h1, h2⟩ := hyx
      simp only at h1 h2
      rcases lt_or_eq_of_le h1 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, by omega⟩
  · exact ⟨nodup_cmList _, fun x => mem_cmList, legal_of_keyLt (pairwise_cmList _)⟩

/-- The contribution of stage `j` to the output `ν`. -/
noncomputable def kν (D : YoungDiagram) (r q j : ℕ) (ν : YoungDiagram) : ℚ :=
  if Valid D r j ν then (-1) ^ j * Kh (Zset D r q) (Vlist r j ++ LNj D r j ν) else 0

/-- The total coefficient of `ν`. -/
noncomputable def Kν (D : YoungDiagram) (r q : ℕ) (ν : YoungDiagram) : ℚ :=
  ∑ j ∈ Finset.range q, kν D r q j ν

variable (hr : D.colLen 0 = r + 1) (hq : D.rowLen r = q) (hqr : q ≤ r) (hq1 : 1 ≤ q)
include hr hq

theorem valid_bounds {j : ℕ} (hj : j < q) {ν : YoungDiagram} (hv : Valid D r j ν) :
    j ≤ ν.rowLen r ∧ ν.rowLen r ≤ j + 1 := by
  constructor
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · omega
    · have : (r, j - 1) ∈ ν.cells := hv.1 (by
        rw [mem_stageD, mem_D_iff hr hq]; exact ⟨Or.inr ⟨rfl, by omega⟩, Or.inr ⟨rfl, by omega⟩⟩)
      have := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 this)
      omega
  · by_contra hlt
    have h1 : (r, j) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    have h2 : (r, j + 1) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    refine hv.2 (r, j) ?_ ?_
    · rw [Finset.mem_sdiff, mem_stageD, YoungDiagram.mem_cells]; exact ⟨h1, by omega⟩
    · rw [Finset.mem_sdiff, mem_stageD, YoungDiagram.mem_cells]; exact ⟨h2, by omega⟩

theorem valid_up {j : ℕ} (hj : j + 1 < q + 1) {ν : YoungDiagram} (hv : Valid D r j ν)
    (hm : ν.rowLen r = j + 1) : Valid D r (j + 1) ν := by
  obtain ⟨e1, e2⟩ := stageD_succ hr hq (j := j) (by omega)
  refine ⟨?_, fun x hx hx' => hv.2 x ?_ ?_⟩
  · rw [e1]
    refine Finset.insert_subset ((YoungDiagram.mem_cells _).2
      (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))) hv.1
  · rw [Finset.mem_sdiff, e1, Finset.mem_insert, not_or] at hx
    exact Finset.mem_sdiff.2 ⟨hx.1, hx.2.2⟩
  · rw [Finset.mem_sdiff, e1, Finset.mem_insert, not_or] at hx'
    exact Finset.mem_sdiff.2 ⟨hx'.1, hx'.2.2⟩

theorem valid_down {j : ℕ} (hj : j + 1 < q + 1) {ν : YoungDiagram} (hv : Valid D r (j + 1) ν)
    (hm : ν.rowLen r = j + 1) : Valid D r j ν := by
  obtain ⟨e1, e2⟩ := stageD_succ hr hq (j := j) (by omega)
  have hsub : (stageD D r j).cells ⊆ (stageD D r (j + 1)).cells := by
    rw [e1]; exact Finset.subset_insert _ _
  refine ⟨hsub.trans hv.1, fun x hx hx' => ?_⟩
  by_cases h1 : x = (r, j)
  · subst h1
    have := (YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hx').1
    rw [YoungDiagram.mem_iff_lt_rowLen] at this
    simp only at this
    omega
  by_cases h2 : (x.1, x.2 + 1) = (r, j)
  · have hx1 : x.1 = r := congrArg Prod.fst h2
    have hx2 : x.2 + 1 = j := congrArg Prod.snd h2
    apply (Finset.mem_sdiff.1 hx).2
    rw [mem_stageD, mem_D_iff hr hq]
    exact ⟨Or.inr ⟨hx1, by omega⟩, Or.inr ⟨hx1, by omega⟩⟩
  refine hv.2 x ?_ ?_
  · rw [Finset.mem_sdiff, e1, Finset.mem_insert, not_or]
    exact ⟨(Finset.mem_sdiff.1 hx).1, h1, (Finset.mem_sdiff.1 hx).2⟩
  · rw [Finset.mem_sdiff, e1, Finset.mem_insert, not_or]
    exact ⟨(Finset.mem_sdiff.1 hx').1, h2, (Finset.mem_sdiff.1 hx').2⟩

theorem kν_eq_zero {j : ℕ} (hj : j < q) {ν : YoungDiagram}
    (hne : j + 1 ≠ ν.rowLen r) (hne' : j ≠ ν.rowLen r) : kν D r q j ν = 0 := by
  unfold kν
  split_ifs with hv
  · have := valid_bounds hr hq hj hv; omega
  · rfl

omit hr hq in
theorem cmList_empty : cmList ∅ = [] := by simp [cmList]

omit hr hq in
theorem LNj_of_mem {j : ℕ} {ν : YoungDiagram} (h : (r, j) ∈ ν) :
    LNj D r j ν = (r, j) :: cmList (ν.cells \ (stageD D r (j + 1)).cells) := by
  simp [LNj, h]

omit hr hq in
theorem LNj_of_notMem {j : ℕ} {ν : YoungDiagram} (h : (r, j) ∉ ν) :
    LNj D r j ν = cmList (ν.cells \ (stageD D r j).cells) := by
  simp [LNj, h]

include hqr hq1 in
/-- **The source** has a strictly negative coefficient. -/
theorem Kν_source : Kν D r q D < 0 := by
  have hq0 : q - 1 < q := by omega
  rw [Kν, Finset.sum_eq_single (q - 1)]
  · have hv : Valid D r (q - 1) D := by
      obtain ⟨e1, e2⟩ := stageD_succ hr hq (j := q - 1) hq0
      rw [show q - 1 + 1 = q by omega, stageD_q hr hq] at e1
      refine ⟨fun x hx => ?_, fun x hx hx' => ?_⟩
      · rw [e1]; exact Finset.mem_insert_of_mem hx
      · rw [e1, Finset.insert_sdiff_of_notMem _ e2, Finset.sdiff_self, insert_empty_eq,
          Finset.mem_singleton] at hx hx'
        rw [hx] at hx'
        simp at hx'
    have hrq : (r, q - 1) ∈ D := by rw [mem_D_iff hr hq]; exact Or.inr ⟨rfl, hq0⟩
    simp only [kν, hv, ite_true]
    rw [LNj_of_mem hrq, show q - 1 + 1 = q by omega, stageD_q hr hq, Finset.sdiff_self,
      cmList_empty, ← List.singleton_append, ← List.append_assoc, ← Vlist_succ,
      show q - 1 + 1 = q by omega, List.append_nil]
    have hs := Kh_sign (Vlist r q) (Zset D r q) (Vlist_below hq hq1 le_rfl) (injOn_Zset hq hq1)
      (by rw [Zset_card hqr, Vlist, List.length_ofFn])
    rw [Vlist, List.length_ofFn] at hs
    rw [Vlist]
    have e : ((-1 : ℚ)) ^ q = -(-1) ^ (q - 1) := by
      rw [show q = q - 1 + 1 by omega, pow_succ]; simp
    rw [e] at hs
    linarith
  · intro j hj hjne
    have hj' := Finset.mem_range.1 hj
    exact kν_eq_zero hr hq hj' (by omega) (by omega)
  · intro h; exact absurd (Finset.mem_range.2 hq0) h

include hqr hq1 in
/-- **Every other output** has a nonnegative coefficient, nonzero only below the source height. -/
theorem Kν_other {ν : YoungDiagram} (hcard : ν.card = D.card) (hne : ν ≠ D) :
    0 ≤ Kν D r q ν ∧ (Kν D r q ν ≠ 0 → ν.colLen 0 ≤ r) := by
  set m := ν.rowLen r with hm
  -- the valid stage `q - 1` with `m = q` forces `ν = D`
  have hforce : Valid D r (q - 1) ν → m = q → False := by
    intro hv hmq
    obtain ⟨e1, e2⟩ := stageD_succ hr hq (j := q - 1) (by omega)
    rw [show q - 1 + 1 = q by omega, stageD_q hr hq] at e1
    have hsub : D.cells ⊆ ν.cells := by
      rw [e1]
      exact Finset.insert_subset ((YoungDiagram.mem_cells _).2
        (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))) hv.1
    apply hne
    have := Finset.eq_of_subset_of_card_le hsub
      (by rw [← YoungDiagram.card, ← YoungDiagram.card, hcard])
    ext x
    rw [this]
  rcases Nat.lt_or_ge m 1 with hm0 | hm1
  · -- no cell in row `r`: old-row output
    have hm0' : m = 0 := by omega
    have hr0 : (r, 0) ∉ ν := by rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    have hK : Kν D r q ν = kν D r q 0 ν := by
      rw [Kν, Finset.sum_eq_single 0]
      · intro j hj hj0
        have hj' := Finset.mem_range.1 hj
        exact kν_eq_zero hr hq hj' (by omega) (by omega)
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    have hheight : ν.colLen 0 ≤ r := by
      by_contra hlt
      exact hr0 (YoungDiagram.mem_iff_lt_colLen.2 (by omega))
    rw [hK]
    refine ⟨?_, fun _ => hheight⟩
    unfold kν
    split_ifs with hv
    · simp only [Vlist, List.ofFn_zero, List.nil_append, pow_zero, one_mul]
      rw [LNj_of_notMem hr0]
      refine (Kh_pos (b := D.rowLen) (r0 := r - q) (r := r)
        (I := (Finset.range r).filter fun i => (i, D.rowLen i) ∈ ν)
        (fun k k' h _ => D.rowLen_anti k k' h)
        (fun k _ hk => le_trans hq1 (rowLen_ge hq (by omega)))
        (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
        (fun i hi hi0 hbi => ?_) _ (pairwise_cmList _) (fun x => ?_) ?_).le
      · rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 hi.1; omega), ?_⟩
        refine ν.isLowerSet ?_ hi.2
        exact ⟨by simp only; omega, by simp only; omega⟩
      · rw [mem_cmList, Finset.mem_sdiff, mem_stageD, YoungDiagram.mem_cells]
        constructor
        · rintro ⟨hx, hxs⟩
          have hx1 : x.1 < r := by
            by_contra hge
            exact hr0 (ν.isLowerSet (show (r, 0) ≤ x from ⟨by simp only; omega, Nat.zero_le _⟩) hx)
          have hxD : x ∉ D := fun h => hxs ⟨h, Or.inl hx1⟩
          rw [YoungDiagram.mem_iff_lt_rowLen, not_lt] at hxD
          have hx2 : x.2 = D.rowLen x.1 := by
            by_contra hne'
            have hy : (x.1, x.2 - 1) ∈ ν := ν.isLowerSet
              (show (x.1, x.2 - 1) ≤ x from ⟨le_rfl, Nat.sub_le _ _⟩) hx
            refine hv.2 (x.1, x.2 - 1) ?_ ?_
            · rw [Finset.mem_sdiff, mem_stageD, YoungDiagram.mem_cells]
              refine ⟨hy, fun h => ?_⟩
              have := YoungDiagram.mem_iff_lt_rowLen.1 h.1
              omega
            · rw [Finset.mem_sdiff, mem_stageD, YoungDiagram.mem_cells]
              have e : ((x.1, x.2 - 1).1, (x.1, x.2 - 1).2 + 1) = x :=
                Prod.ext rfl (show x.2 - 1 + 1 = x.2 by omega)
              rw [e]
              exact ⟨hx, fun h => hxs h⟩
          refine ⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 hx1, ?_⟩, ?_⟩
          · have e : (x.1, D.rowLen x.1) = x := Prod.ext rfl (show D.rowLen x.1 = x.2 by omega)
            rw [e]; exact hx
          · exact Prod.ext rfl (show x.2 = D.rowLen x.1 by omega)
        · rintro ⟨i, hi, rfl⟩
          rw [Finset.mem_filter] at hi
          refine ⟨hi.2, fun h => ?_⟩
          have := YoungDiagram.mem_iff_lt_rowLen.1 h.1
          exact absurd this (lt_irrefl _)
      · rw [length_cmList, Finset.card_sdiff_of_subset hv.1]
        have := card_stageD hr hq (j := 0) (Nat.zero_le _)
        rw [YoungDiagram.card, YoungDiagram.card] at this hcard
        omega
    · exact le_rfl
  rcases Nat.lt_or_ge m q with hmq | hmq
  · -- a bottom hook: stages `m - 1` and `m` cancel
    have hK : Kν D r q ν = kν D r q (m - 1) ν + kν D r q m ν := by
      rw [Kν, Finset.sum_eq_add (m - 1) m (by omega)]
      · intro j hj hj'
        have hj'' := Finset.mem_range.1 hj
        exact kν_eq_zero hr hq hj'' (by omega) (by omega)
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      · intro h; exact absurd (Finset.mem_range.2 hmq) h
    have hzero : Kν D r q ν = 0 := by
      rw [hK]
      have hm' : m - 1 + 1 = m := by omega
      by_cases hv : Valid D r (m - 1) ν
      · have hv' : Valid D r m ν := by
          have := valid_up hr hq (j := m - 1) (by omega) hv (by omega)
          rwa [hm'] at this
        have h1 : (r, m - 1) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
        have h2 : (r, m) ∉ ν := by rw [YoungDiagram.mem_iff_lt_rowLen]; omega
        simp only [kν, hv, hv', ite_true]
        rw [LNj_of_mem h1, LNj_of_notMem h2, hm', ← List.singleton_append, ← List.append_assoc,
          ← Vlist_succ, hm']
        have e : ((-1 : ℚ)) ^ m = -(-1) ^ (m - 1) := by
          rw [show m = m - 1 + 1 by omega, pow_succ]; simp
        rw [e]; ring
      · have hv' : ¬ Valid D r m ν := by
          intro h
          apply hv
          have h' : Valid D r (m - 1 + 1) ν := by rwa [hm']
          exact valid_down hr hq (by omega) h' (by omega)
        simp only [kν, hv, hv', ite_false, add_zero]
    rw [hzero]
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  · -- `m ≥ q`: only stage `q - 1` could meet `ν`, and it forces `ν = D`
    have hzero : Kν D r q ν = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      unfold kν
      split_ifs with hv
      · have hb := valid_bounds hr hq hj' hv
        exact (hforce (by rwa [show q - 1 = j by omega]) (by omega)).elim
      · rfl
    rw [hzero]
    exact ⟨le_rfl, fun h => absurd rfl h⟩

end Classify

end Seminormal
end Lieb

end

section

open Equiv Matrix
open scoped ComplexOrder

namespace Lieb
namespace Seminormal

open GZ Cone

/-- The data of the source shape `(β, q)` with `r` rows above its last row. -/
structure PeelData (n : ℕ) where
  /-- The diagram before its first column is peeled. -/
  D : YoungDiagram
  /-- The first-column height minus one. -/
  r : ℕ
  /-- The length of the bottom row of the original diagram. -/
  q : ℕ
  hr : D.colLen 0 = r + 1
  hq : D.rowLen r = q
  hqr : q ≤ r
  hq1 : 1 ≤ q
  hn : D.card = n

namespace PeelData

variable {n : ℕ} (P : PeelData n)

/-- The admissible column indices. -/
def Cond (j : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  j < P.q ∧ LegalS P.D P.r P.q S ∧ S.card = P.q - j

theorem two_t_le {j : ℕ} (hj : j ≤ P.q) : 2 * (P.q - j) ≤ n := by
  have h1 := card_stageD P.hr P.hq j hj
  have h2 : P.q ≤ (stageD P.D P.r j).card := by
    rw [YoungDiagram.card, ← Zset_card (D := P.D) P.hqr]
    exact Finset.card_le_card (Zset_sub_stageD P.hr P.hq P.hq1 j)
  have := P.hn
  omega

theorem card_stage' {j : ℕ} (hj : j ≤ P.q) :
    (stageD P.D P.r j).card = n - 2 * (P.q - j) + (P.q - j) := by
  have h1 := card_stageD P.hr P.hq j hj
  have h2 := P.two_t_le hj
  have := P.hn
  omega

theorem card_rem {j : ℕ} {S : Finset (ℕ × ℕ)} (hc : P.Cond j S) :
    (remD P.hq P.hq1 j S hc.2.1 hc.1).card = n - 2 * (P.q - j) := by
  have h1 := card_stageD P.hr P.hq j hc.1.le
  have h2 := P.two_t_le hc.1.le
  have h3 := P.hn
  simp only [YoungDiagram.card] at h1 h3 ⊢
  rw [remD_cells,
    Finset.card_sdiff_of_subset (hc.2.1.1.trans (Zset_sub_stageD P.hr P.hq P.hq1 j)), hc.2.2]
  omega

/-- The stage shape as a partition. -/
noncomputable def βP (j : ℕ) (hj : j ≤ P.q) : Nat.Partition (n - 2 * (P.q - j) + (P.q - j)) :=
  (stageD P.D P.r j).toPartition (P.card_stage' hj)

/-- The prefix shape as a partition. -/
noncomputable def γP (j : ℕ) (S : Finset (ℕ × ℕ)) (hc : P.Cond j S) :
    Nat.Partition (n - 2 * (P.q - j)) :=
  (remD P.hq P.hq1 j S hc.2.1 hc.1).toPartition (P.card_rem hc)

theorem hnj {j : ℕ} (hj : j ≤ P.q) : n - 2 * (P.q - j) + (P.q - j) + (P.q - j) = n := by
  have := P.two_t_le hj
  omega

open Classical in
/-- The column of index `(j, S)`. -/
noncomputable def col (j : ℕ) (S : Finset (ℕ × ℕ)) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  if hc : P.Cond j S then colX (P.hnj hc.1.le) (refT (P.γP j S hc)) (P.βP j hc.1.le) else 0

open Classical in
/-- Its rational trace in the representation `ν`. -/
noncomputable def TJS (j : ℕ) (S : Finset (ℕ × ℕ)) (ν : Nat.Partition n) : ℚ :=
  if hc : P.Cond j S then
    Matrix.trace (Pj (μ := YoungDiagram.ofPartition ν) (dRQ (refT (P.γP j S hc))) (P.βP j hc.1.le) *
      SQ _ (P.q - j) (P.hnj hc.1.le).le * rep n _ (blockSwap (n - 2 * (P.q - j)) (P.q - j)))
  else 0

theorem tau_col (j : ℕ) (S : Finset (ℕ × ℕ)) (ν : Nat.Partition n) :
    tau ν (P.col j S) =
      (spechtChar ν 1 / Fintype.card (SYT n (YoungDiagram.ofPartition ν))) *
        ((P.TJS j S ν : ℚ) : ℂ) := by
  unfold col TJS
  split_ifs with hc
  · exact tau_colX _ ν _ _
  · simp [tau]

theorem Phi_col_nonneg' (j : ℕ) (S : Finset (ℕ × ℕ)) (d : ℕ) (v : Fin n → Fin d → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) :
    0 ≤ Phi A (P.col j S) := by
  unfold col
  split_ifs with hc
  · exact Phi_colX_nonneg _ _ _ d v A hA
  · simp [Phi]

theorem coeff_one_col (j : ℕ) (S : Finset (ℕ × ℕ)) : (P.col j S).coeff 1 = 0 := by
  unfold col
  split_ifs with hc
  · exact coeff_one_colX _ (by have := hc.1; omega) _ _
  · simp

/-- A removed set that is not closed downwards gets weight zero. -/
theorem Ew_eq_zero_of_not_legal {j : ℕ} {S : Finset (ℕ × ℕ)} (hSZ : S ⊆ Zset P.D P.r P.q)
    (hS : ¬ LegalS P.D P.r P.q S) : Ew (Zset P.D P.r P.q) (Vlist P.r j) S = 0 := by
  simp only [LegalS, hSZ, true_and, not_forall] at hS
  obtain ⟨k, k', hk, hkk, hk'r, hb, hkS, hk'S⟩ := hS
  have hfind : ∀ d, zc P.D.rowLen (k + d) ∉ S → k + d < P.r →
      ∃ m, k ≤ m ∧ m + 1 ≤ k + d ∧ zc P.D.rowLen m ∈ S ∧ zc P.D.rowLen (m + 1) ∉ S := by
    intro d
    induction d with
    | zero => intro h; exact absurd hkS h
    | succ d ih =>
      intro hd hdr
      by_cases h : zc P.D.rowLen (k + d) ∈ S
      · exact ⟨k + d, by omega, by omega, h, hd⟩
      · obtain ⟨m, h1, h2, h3, h4⟩ := ih h (by omega)
        exact ⟨m, h1, by omega, h3, h4⟩
  obtain ⟨m, hm1, hm2, hmS, hm1S⟩ := hfind (k' - k) (by rwa [Nat.add_sub_cancel' hkk]) (by omega)
  have hbm : P.D.rowLen (m + 1) = P.D.rowLen m := by
    have := P.D.rowLen_anti k m hm1
    have := P.D.rowLen_anti m (m + 1) (Nat.le_succ m)
    have := P.D.rowLen_anti (m + 1) k' (by omega)
    omega
  have hbm1 : 1 ≤ P.D.rowLen m := le_trans P.hq1 (rowLen_ge P.hq (by omega))
  refine Ew_eq_zero_of_illegal _ _ S (zc P.D.rowLen m) (zc P.D.rowLen (m + 1)) hmS
    (Finset.mem_image.2 ⟨m + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩) hm1S ?_ hSZ
  rw [contZ_zc _ (by omega), contZ_zc _ hbm1, hbm]
  push_cast
  ring

theorem cond_of_Ew_ne_zero {j : ℕ} (hj : j < P.q) {S : Finset (ℕ × ℕ)}
    (hSZ : S ⊆ Zset P.D P.r P.q) (hne : Ew (Zset P.D P.r P.q) (Vlist P.r j) S ≠ 0) :
    P.Cond j S := by
  refine ⟨hj, ?_, ?_⟩
  · by_contra hl
    exact hne (P.Ew_eq_zero_of_not_legal hSZ hl)
  · have := Ew_card _ _ _ hne
    rw [Vlist, List.length_ofFn, Zset_card P.hqr] at this
    omega

theorem noHoriz_of_sub_Zset {S : Finset (ℕ × ℕ)} (hS : S ⊆ Zset P.D P.r P.q) : NoHoriz S := by
  intro x hx hx'
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hS hx)
  obtain ⟨k', -, hk'⟩ := Finset.mem_image.1 (hS hx')
  simp only [zc, Prod.mk.injEq] at hk'
  obtain ⟨h1, h2⟩ := hk'
  subst h1
  omega

theorem TJS_eval {j : ℕ} {S : Finset (ℕ × ℕ)} (hc : P.Cond j S) (ν : Nat.Partition n)
    (hv : Valid P.D P.r j (YoungDiagram.ofPartition ν)) :
    P.TJS j S ν = Kh S (LNj P.D P.r j (YoungDiagram.ofPartition ν)) := by
  unfold TJS
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  have hSst : S ⊆ (stageD P.D P.r j).cells := hc.2.1.1.trans (Zset_sub_stageD P.hr P.hq P.hq1 j)
  have eβ : YoungDiagram.ofPartition (P.βP j hc.1.le) = stageD P.D P.r j :=
    YoungDiagram.ofPartition_toPartition _
  have eγ : YoungDiagram.ofPartition (P.γP j S hc) = remD P.hq P.hq1 j S hc.2.1 hc.1 :=
    YoungDiagram.ofPartition_toPartition _
  have eO : (YoungDiagram.ofPartition (P.βP j hc.1.le)).cells \
      (YoungDiagram.ofPartition (P.γP j S hc)).cells = S := by
    rw [eβ, eγ, remD_cells, Finset.sdiff_sdiff_eq_self hSst]
  obtain ⟨hLNn, hLNm, hLNl⟩ := LNj_props P.hr P.hq hc.1 (YoungDiagram.ofPartition ν)
  have h := colX_value (P.hnj hc.1.le) ν (P.γP j S hc) (P.βP j hc.1.le)
    (by rw [eβ, eγ, remD_cells]; exact Finset.sdiff_subset)
    (by rw [eβ]; exact hv.1) (cmList S) (LNj P.D P.r j (YoungDiagram.ofPartition ν))
    (nodup_cmList S) (fun x => by rw [eO]; exact mem_cmList)
    (legal_of_keyLt (pairwise_cmList S)) hLNn (fun x => by rw [eβ]; exact hLNm x) hLNl
    (by rw [eO]; exact P.noHoriz_of_sub_Zset hc.2.1.1) (by rw [eβ]; exact hv.2)
  rw [h, eO]

theorem TJS_zero {j : ℕ} {S : Finset (ℕ × ℕ)} (ν : Nat.Partition n)
    (hv : ¬ Valid P.D P.r j (YoungDiagram.ofPartition ν)) : P.TJS j S ν = 0 := by
  unfold TJS
  split_ifs with hc
  · have eβ : YoungDiagram.ofPartition (P.βP j hc.1.le) = stageD P.D P.r j :=
      YoungDiagram.ofPartition_toPartition _
    refine colX_zero (P.hnj hc.1.le) ν _ _ fun h => hv ?_
    rw [eβ] at h
    exact h
  · rfl

theorem inner_sum {j : ℕ} (hj : j < P.q) (ν : Nat.Partition n) :
    ∑ S ∈ (Zset P.D P.r P.q).powerset, (-1) ^ j * Ew (Zset P.D P.r P.q) (Vlist P.r j) S *
      P.TJS j S ν = kν P.D P.r P.q j (YoungDiagram.ofPartition ν) := by
  unfold kν
  split_ifs with hv
  · rw [Kh_append, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    by_cases hE : Ew (Zset P.D P.r P.q) (Vlist P.r j) S = 0
    · rw [hE]; ring
    · rw [P.TJS_eval (P.cond_of_Ew_ne_zero hj (Finset.mem_powerset.1 hS) hE) ν hv]
      ring
  · refine Finset.sum_eq_zero fun S _ => ?_
    rw [P.TJS_zero ν hv, mul_zero]

/-- The certificate. -/
noncomputable def Y : MonoidAlgebra ℂ (Perm (Fin n)) :=
  ∑ x ∈ Finset.range P.q ×ˢ (Zset P.D P.r P.q).powerset,
    ((((-1) ^ x.1 * Ew (Zset P.D P.r P.q) (Vlist P.r x.1) x.2 : ℚ)) : ℂ) • P.col x.1 x.2

theorem tau_Y (ν : Nat.Partition n) :
    tau ν P.Y = (spechtChar ν 1 / Fintype.card (SYT n (YoungDiagram.ofPartition ν))) *
      ((Kν P.D P.r P.q (YoungDiagram.ofPartition ν) : ℚ) : ℂ) := by
  have htau : tau ν P.Y = ∑ x ∈ Finset.range P.q ×ˢ (Zset P.D P.r P.q).powerset,
      ((((-1) ^ x.1 * Ew (Zset P.D P.r P.q) (Vlist P.r x.1) x.2 : ℚ)) : ℂ) *
        tau ν (P.col x.1 x.2) := by
    unfold tau Y
    exact lin_sum_smul _ _ _ _
  rw [htau]
  simp only [tau_col]
  rw [Kν, ← Finset.sum_congr rfl fun j hj => P.inner_sum (Finset.mem_range.1 hj) ν,
    Finset.sum_product]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

theorem Phi_Y_nonneg (d : ℕ) (v : Fin n → Fin d → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r)) : 0 ≤ Phi A P.Y := by
  unfold Phi Y
  rw [lin_sum_smul]
  refine Finset.sum_nonneg fun x hx => mul_nonneg ?_ (P.Phi_col_nonneg' _ _ d v A hA)
  have hj := Finset.mem_range.1 (Finset.mem_product.1 hx).1
  have := Ew_sign (Vlist P.r x.1) (Zset P.D P.r P.q) x.2 (Vlist_below P.hq P.hq1 hj.le)
  rw [show (Vlist P.r x.1).length = x.1 by simp [Vlist]] at this
  rw [← Complex.ofReal_ratCast]
  exact Complex.zero_le_real.2 (by exact_mod_cast this)

theorem coeff_one_Y : P.Y.coeff 1 = 0 := by
  unfold Y
  rw [MonoidAlgebra.coeff_sum, _root_.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [MonoidAlgebra.coeff_smul_apply, coeff_one_col, smul_zero]

end PeelData

end Seminormal
end Lieb

end

section

open Equiv Matrix
open scoped ComplexOrder

namespace Lieb

open Seminormal GZ Cone

namespace Seminormal

theorem colLen_ofPartition {n : ℕ} (ν : Nat.Partition n) :
    (YoungDiagram.ofPartition ν).colLen 0 = ν.parts.card := by
  rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.length_sort]

/-- The peeling data of a partition whose smallest part is below its height. -/
noncomputable def peelData {n : ℕ} (p : Nat.Partition n) (hh : 2 ≤ p.parts.card)
    (hsmall : ∃ a ∈ p.parts, a < p.parts.card) : PeelData n where
  D := YoungDiagram.ofPartition p
  r := p.parts.card - 1
  q := (YoungDiagram.ofPartition p).rowLen (p.parts.card - 1)
  hr := by rw [colLen_ofPartition]; omega
  hq := rfl
  hqr := by
    obtain ⟨a, ha, hlt⟩ := hsmall
    have ha' : a ∈ (YoungDiagram.ofPartition p).rowLens := by
      rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort]; exact ha
    obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.1 ha'
    rw [YoungDiagram.get_rowLens] at hia
    have hi' : i < p.parts.card := by
      rw [YoungDiagram.length_rowLens, colLen_ofPartition] at hi; exact hi
    have := (YoungDiagram.ofPartition p).rowLen_anti i (p.parts.card - 1) (by omega)
    omega
  hq1 := by
    have : (p.parts.card - 1, 0) ∈ YoungDiagram.ofPartition p := by
      rw [YoungDiagram.mem_iff_lt_colLen, colLen_ofPartition]; omega
    rw [YoungDiagram.mem_iff_lt_rowLen] at this
    omega
  hn := YoungDiagram.card_ofPartition p

theorem spechtChar_one_real {n : ℕ} (ν : Nat.Partition n) :
    spechtChar ν 1 = ((Module.finrank ℂ (spechtSpace ν) : ℝ) : ℂ) := by
  rw [spechtChar_one_eq_finrank']; norm_cast

/-- The real coefficient of `ν` in the certificate. -/
noncomputable def coefF {n : ℕ} (P : PeelData n) (ν : Nat.Partition n) : ℝ :=
  (Module.finrank ℂ (spechtSpace ν) : ℝ) ^ 2 /
    (Fintype.card (SYT n (YoungDiagram.ofPartition ν)) : ℝ) *
    ((Kν P.D P.r P.q (YoungDiagram.ofPartition ν) : ℚ) : ℝ)

theorem coefF_eq {n : ℕ} (P : PeelData n) (ν : Nat.Partition n) :
    spechtChar ν 1 * tau ν P.Y = ((coefF P ν : ℝ) : ℂ) := by
  rw [P.tau_Y, coefF, spechtChar_one_real]
  push_cast
  ring

theorem coefF_scale_pos {n : ℕ} (ν : Nat.Partition n) :
    0 < (Module.finrank ℂ (spechtSpace ν) : ℝ) ^ 2 /
      (Fintype.card (SYT n (YoungDiagram.ofPartition ν)) : ℝ) := by
  have h1 : (Module.finrank ℂ (spechtSpace ν) : ℝ) ≠ 0 := by
    have := spechtChar_one_ne_zero' ν
    rw [spechtChar_one_real] at this
    exact_mod_cast this
  have h2 : (0 : ℝ) < Fintype.card (SYT n (YoungDiagram.ofPartition ν)) := by
    exact_mod_cast card_SYT_pos ν
  positivity

theorem sum_coefF {n : ℕ} (P : PeelData n) : ∑ ν, coefF P ν = 0 := by
  have h : ∑ ν : Nat.Partition n, spechtChar ν 1 * tau ν P.Y = 0 := by
    simp only [tau, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ => ?_
    have e : ∑ ν : Nat.Partition n, spechtChar ν 1 * (P.Y.coeff g * spechtChar ν g) =
        P.Y.coeff g * ∑ ν : Nat.Partition n, spechtChar ν g * spechtChar ν 1 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
    rw [e, sum_spechtChar_mul_spechtChar]
    by_cases hg : g = 1
    · rw [hg, P.coeff_one_Y, zero_mul]
    · have : conjCount g 1 = 0 := by
        rw [conjCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro π _ hπ
        apply hg
        have := congrArg (fun x => π⁻¹ * x * π) hπ
        simpa [mul_assoc] using this
      rw [this, Nat.cast_zero, mul_zero]
  simp only [coefF_eq] at h
  exact_mod_cast h

end Seminormal

/-- **Weak peeling**: a partition whose smallest part is below its height is dominated, for
every positive semidefinite matrix, by a fixed convex combination of partitions of
smaller height. -/
theorem weak_peeling_immanant_le {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition n)
    (hh : 2 ≤ p.parts.card) (hsmall : ∃ a ∈ p.parts, a < p.parts.card) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ (∑ ν, w ν = 1) ∧
      (∀ ν, w ν ≠ 0 → ν.parts.card < p.parts.card) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  have _hn := hn
  set P := peelData p hh hsmall with hP
  have hD : P.D = YoungDiagram.ofPartition p := rfl
  have hr : P.r = p.parts.card - 1 := rfl
  -- signs of the coefficients
  have hsrc : coefF P p < 0 := by
    have := Kν_source P.hr P.hq P.hqr P.hq1
    rw [coefF, ← hD]
    exact mul_neg_of_pos_of_neg (coefF_scale_pos p) (by exact_mod_cast this)
  have hoth : ∀ ν, ν ≠ p → 0 ≤ coefF P ν ∧ (coefF P ν ≠ 0 → ν.parts.card < p.parts.card) := by
    intro ν hν
    have hne : YoungDiagram.ofPartition ν ≠ P.D := fun h => hν (ofPartition_injective h)
    have hcard : (YoungDiagram.ofPartition ν).card = P.D.card := by
      rw [YoungDiagram.card_ofPartition, P.hn]
    obtain ⟨h1, h2⟩ := Kν_other P.hr P.hq P.hqr P.hq1 hcard hne
    refine ⟨mul_nonneg (coefF_scale_pos ν).le (by exact_mod_cast h1), fun hF => ?_⟩
    have hK : Kν P.D P.r P.q (YoungDiagram.ofPartition ν) ≠ 0 := by
      intro h0; apply hF; rw [coefF, h0]; simp
    have := h2 hK
    rw [colLen_ofPartition, hr] at this
    omega
  set c := -coefF P p with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  obtain ⟨w, hw⟩ : ∃ w : Nat.Partition n → ℝ, ∀ ν, w ν = if ν = p then 0 else coefF P ν / c :=
    ⟨_, fun _ => rfl⟩
  have hwp : w p = 0 := by simp [hw]
  have hwν : ∀ ν, ν ≠ p → w ν = coefF P ν / c := fun ν h => by simp [hw, h]
  refine ⟨w, fun ν => ?_, ?_, fun ν hν => ?_, ?_⟩
  · by_cases h : ν = p
    · rw [h, hwp]
    · rw [hwν ν h]; exact div_nonneg (hoth ν h).1 hcpos.le
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p), hwp, add_zero,
      Finset.sum_congr rfl fun ν hν => hwν ν (Finset.ne_of_mem_erase hν), ← Finset.sum_div]
    have := sum_coefF P
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)] at this
    rw [div_eq_one_iff_eq hcpos.ne', hc]
    linarith
  · by_cases h : ν = p
    · rw [h, hwp] at hν; exact absurd rfl hν
    · rw [hwν ν h] at hν
      exact (hoth ν h).2 fun h0 => hν (by rw [h0, zero_div])
  · intro A hA
    have hcone := sum_tau_normImmanant_nonneg P.Y (fun d v A hA => P.Phi_Y_nonneg d v A hA) hA
    simp only [coefF_eq] at hcone
    have hre : 0 ≤ ∑ ν, coefF P ν * (normImmanant ν A).re := by
      have := (Complex.le_def.1 hcone).1
      simpa [Complex.re_sum, Complex.re_ofReal_mul] using this
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)] at hre
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p), hwp, zero_mul, add_zero,
      Finset.sum_congr rfl fun ν hν => by rw [hwν ν (Finset.ne_of_mem_erase hν)]]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [le_div_iff₀ hcpos, hc]
    linarith

/-- **Height descent**: a maximizer of least height has every row at least as long as its height. -/
theorem height_descent_of_minHeight_maximizer {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (p : Nat.Partition n)
    (hmax : ∀ ν : Nat.Partition n, (normImmanant ν A).re ≤ (normImmanant p A).re)
    (hmin : ∀ ν : Nat.Partition n, (normImmanant ν A).re = (normImmanant p A).re →
      p.parts.card ≤ ν.parts.card) :
    (∀ a ∈ p.parts, p.parts.card ≤ a) ∧ p.parts.card * p.parts.card ≤ n := by
  have hrows : ∀ a ∈ p.parts, p.parts.card ≤ a := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha, hlt⟩ := hcon
    have hpos := p.parts_pos ha
    have hh : 2 ≤ p.parts.card := by omega
    obtain ⟨w, hw0, hw1, hwh, hwI⟩ := weak_peeling_immanant_le hn p hh ⟨a, ha, hlt⟩
    have hI := hwI A hA
    have hle : ∑ ν, w ν * (normImmanant ν A).re ≤ (normImmanant p A).re := by
      calc ∑ ν, w ν * (normImmanant ν A).re ≤ ∑ ν, w ν * (normImmanant p A).re :=
            Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_left (hmax ν) (hw0 ν)
        _ = (normImmanant p A).re := by rw [← Finset.sum_mul, hw1, one_mul]
    have hzero : ∑ ν, w ν * ((normImmanant p A).re - (normImmanant ν A).re) = 0 := by
      have e : ∑ ν, w ν * ((normImmanant p A).re - (normImmanant ν A).re) =
          (normImmanant p A).re - ∑ ν, w ν * (normImmanant ν A).re := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      rw [e]; linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ =>
      mul_nonneg (hw0 ν) (sub_nonneg.2 (hmax ν))).1 hzero
    obtain ⟨ν, -, hν⟩ : ∃ ν ∈ Finset.univ, w ν ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_eq_zero fun ν hν => hall ν hν] at hw1
      exact zero_ne_one hw1
    have heq : (normImmanant ν A).re = (normImmanant p A).re := by
      have := hterm ν (Finset.mem_univ ν)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hν
      · linarith
    have h1 := hmin ν heq
    have h2 := hwh ν hν
    omega
  refine ⟨hrows, ?_⟩
  have := Multiset.card_nsmul_le_sum hrows
  rw [p.parts_sum, smul_eq_mul] at this
  exact this

/-- **Bounded height**: some maximizer of least height has height at most `√n` and every row
at least
as long as its height. -/
theorem exists_boundedHeight_maximizer {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) :
    ∃ p : Nat.Partition n, (∀ ν : Nat.Partition n, (normImmanant ν A).re ≤ (normImmanant p A).re) ∧
      (∀ ν : Nat.Partition n, (normImmanant ν A).re = (normImmanant p A).re →
        p.parts.card ≤ ν.parts.card) ∧
      (∀ a ∈ p.parts, p.parts.card ≤ a) ∧ p.parts.card ^ 2 ≤ n := by
  obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image (Finset.univ : Finset (Nat.Partition n))
    (fun ν => (normImmanant ν A).re) ⟨Nat.Partition.indiscrete n, Finset.mem_univ _⟩
  set M := Finset.univ.filter fun ν : Nat.Partition n =>
    (normImmanant ν A).re = (normImmanant p0 A).re with hM
  obtain ⟨p, hpM, hpmin⟩ := Finset.exists_min_image M (fun ν => ν.parts.card)
    ⟨p0, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have hpval := (Finset.mem_filter.1 hpM).2
  have hmax : ∀ ν : Nat.Partition n, (normImmanant ν A).re ≤ (normImmanant p A).re := by
    intro ν; rw [hpval]; exact hp0 ν (Finset.mem_univ _)
  have hmin : ∀ ν : Nat.Partition n, (normImmanant ν A).re = (normImmanant p A).re →
      p.parts.card ≤ ν.parts.card := by
    intro ν hν
    exact hpmin ν (Finset.mem_filter.2 ⟨Finset.mem_univ _, hν.trans hpval⟩)
  obtain ⟨h1, h2⟩ := height_descent_of_minHeight_maximizer hn hA p hmax hmin
  exact ⟨p, hmax, hmin, h1, by rw [sq]; exact h2⟩

end Lieb

end

end
