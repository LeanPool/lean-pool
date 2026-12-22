/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanPool.PlanarHalvingLines.Forks.Steps

/-! # Dyadic cells and level indices for fork paths -/

@[expose] public section

noncomputable section

open Finset Real

namespace Halving.Forks

/-- The cw given by `2 / 2 ^ n`. -/
def cw (n : ℕ) : ℝ := 2 / 2 ^ n

/-- The cidx given by `⌊(x - θ) / cw n⌋`. -/
def cidx (θ : ℝ) (n : ℕ) (x : ℝ) : ℤ := ⌊(x - θ) / cw n⌋

theorem cw_pos (n : ℕ) : 0 < cw n := by unfold cw; positivity

theorem cw_succ (n : ℕ) : cw (n + 1) = cw n / 2 := by unfold cw; rw [pow_succ]; ring

theorem floor_two_mul_div (t : ℝ) : ⌊2 * t⌋ / 2 = ⌊t⌋ := by
  have h1 : (2 * ⌊t⌋ : ℤ) ≤ ⌊2 * t⌋ := by
    rw [Int.le_floor]; push_cast; linarith [Int.floor_le t]
  have h2 : ⌊2 * t⌋ < 2 * ⌊t⌋ + 2 := by
    rw [Int.floor_lt]; push_cast; linarith [Int.lt_floor_add_one t]
  omega

theorem cidx_succ (θ : ℝ) (n : ℕ) (x : ℝ) : cidx θ (n + 1) x / 2 = cidx θ n x := by
  unfold cidx
  rw [cw_succ, div_div_eq_mul_div, mul_comm, mul_div_assoc]
  exact floor_two_mul_div _

theorem cidx_succ_cases (θ : ℝ) (n : ℕ) (x : ℝ) :
    cidx θ (n + 1) x = 2 * cidx θ n x ∨ cidx θ (n + 1) x = 2 * cidx θ n x + 1 := by
  have := cidx_succ θ n x
  omega

theorem mem_cell {θ : ℝ} {n : ℕ} {x : ℝ} :
    θ + cidx θ n x * cw n ≤ x ∧ x < θ + (cidx θ n x + 1) * cw n := by
  unfold cidx
  have hw := cw_pos n
  constructor
  · have := Int.floor_le ((x - θ) / cw n)
    rw [le_div_iff₀ hw] at this
    linarith
  · have := Int.lt_floor_add_one ((x - θ) / cw n)
    rw [div_lt_iff₀ hw] at this
    linarith

theorem cidx_eq_iff {θ : ℝ} {n : ℕ} {x : ℝ} {k : ℤ} :
    cidx θ n x = k ↔ θ + k * cw n ≤ x ∧ x < θ + (k + 1) * cw n := by
  unfold cidx
  have hw := cw_pos n
  rw [Int.floor_eq_iff, le_div_iff₀ hw, div_lt_iff₀ hw]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem cidx_zero {θ x : ℝ} (h1 : θ ≤ x) (h2 : x < θ + 2) : cidx θ 0 x = 0 := by
  rw [cidx_eq_iff]
  simp [cw]
  constructor <;> linarith

/-- The cell tree data in the forks construction. -/
noncomputable def cellTree {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ℝ) (x : ι → ℝ)
    (hroot : ∀ i, θ ≤ x i ∧ x i < θ + 2) (D : ℕ)
    (hsep : ∀ i j, cidx θ D (x i) = cidx θ D (x j) → i = j) : NodeTree ι where
  node n i := Finset.univ.filter (fun j => cidx θ n (x j) = cidx θ n (x i))
  D := D
  mem_node n i := by simp
  node_zero i := by
    ext j
    simp [cidx_zero (hroot j).1 (hroot j).2, cidx_zero (hroot i).1 (hroot i).2]
  node_eq n i j hj := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    ext l
    simp [hj]
  node_succ_sub n i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← cidx_succ θ n (x j), ← cidx_succ θ n (x i), hj]
  sib_eq n i j hj hj' := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    have hl := cidx_succ_cases θ n (x l)
    have hi := cidx_succ_cases θ n (x i)
    have hjc := cidx_succ_cases θ n (x j)
    constructor
    · intro h
      have : cidx θ n (x l) = cidx θ n (x j) := by
        rw [← cidx_succ θ n (x l), ← cidx_succ θ n (x j), h]
      exact ⟨this.trans hj, fun h' => hj' (h.symm.trans h')⟩
    · rintro ⟨h1, h2⟩
      rw [hj] at hjc
      rw [h1] at hl
      omega
  node_D i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hsep j i h, fun h => h ▸ rfl⟩

theorem cellTree_node {ι : Type*} [Fintype ι] [DecidableEq ι] {θ : ℝ} {x : ι → ℝ}
    {hroot : ∀ i, θ ≤ x i ∧ x i < θ + 2} {D : ℕ}
    {hsep : ∀ i j, cidx θ D (x i) = cidx θ D (x j) → i = j} (n : ℕ) (i : ι) :
    (cellTree θ x hroot D hsep).node n i = Finset.univ.filter (fun j => cidx θ n (x j) =
        cidx θ n (x i)) :=
  rfl

/-- The flag config data used by `Forks`, carrying `m`, `F`, `hm`, `hF`, `u`. -/
structure FlagConfig (Φ : Type) [Fintype Φ] [DecidableEq Φ] where
  /-- The `m` component of `FlagConfig`, of type `ℕ`. -/
  m : ℕ
  /-- The `F` component of `FlagConfig`, of type `ℕ`. -/
  F : ℕ
  hm : 0 < m
  hF : 0 < F
  /-- The `u` component of `FlagConfig`, of type `Fin m → ℝ`. -/
  u : Fin m → ℝ
  /-- The `v` component of `FlagConfig`, of type `Fin m → ℝ`. -/
  v : Fin m → ℝ
  disj : ∀ t t' : Fin m, t < t' → v t ≤ u t'
  /-- The interval component of `FlagConfig`, of type `Φ → Fin m`. -/
  itv : Φ → Fin m
  hitv : ∀ t, (Finset.univ.filter (fun f => itv f = t)).card = F
  /-- The `S` component of `FlagConfig`, of type `Φ → ℝ`. -/
  S : Φ → ℝ
  hS : ∀ f, u (itv f) ≤ S f ∧ S f ≤ v (itv f)
  /-- The `r` component of `FlagConfig`, of type `Fin m → ℝ`. -/
  r : Fin m → ℝ
  hr : ∀ t, u t ≤ r t ∧ r t ≤ v t
  /-- The threshold parameter. -/
  θ : ℝ
  rootS : ∀ f, θ ≤ S f ∧ S f < θ + 2
  rootr : ∀ t, θ ≤ r t ∧ r t < θ + 2
  /-- The `D` component of `FlagConfig`, of type `ℕ`. -/
  D : ℕ
  sepS : ∀ f g, cidx θ D (S f) = cidx θ D (S g) → f = g
  sepr : ∀ t t', cidx θ D (r t) = cidx θ D (r t') → t = t'

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

/-- The real tree given by `cellTree C.θ C.S C.rootS C.D C.sepS`. -/
noncomputable def realTree : NodeTree Φ := cellTree C.θ C.S C.rootS C.D C.sepS

/-- The representative tree given by `cellTree C.θ C.r C.rootr C.D C.sepr`. -/
noncomputable def repTree : NodeTree (Fin C.m) := cellTree C.θ C.r C.rootr C.D C.sepr

theorem card_flags : Fintype.card Φ = C.m * C.F := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := C.itv) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rw [Finset.sum_congr rfl (fun t _ => C.hitv t)]
  simp

theorem straddle_le_one (α : ℝ) :
    (Finset.univ.filter (fun t : Fin C.m => C.u t < α ∧ α ≤ C.v t)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := C.disj t t' h; linarith [ht.2, ht'.1]
  · have := C.disj t' t h; linarith [ht.1, ht'.2]

theorem mass_compare (α β : ℝ) :
    |((Finset.univ.filter (fun f => α ≤ C.S f ∧ C.S f < β)).card : ℝ) / (C.m * C.F) -
      ((Finset.univ.filter (fun t => α ≤ C.r t ∧ C.r t < β)).card : ℝ) / C.m| ≤ 2 / C.m := by
  classical
  have hm : (0 : ℝ) < C.m := by exact_mod_cast C.hm
  have hF : (0 : ℝ) < C.F := by exact_mod_cast C.hF
  set inI : ℝ → Prop := fun x => α ≤ x ∧ x < β with hinI
  set A : Fin C.m → ℝ := fun t =>
    ((Finset.univ.filter (fun f => C.itv f = t ∧ inI (C.S f))).card : ℝ) with hA
  set B : Fin C.m → ℝ := fun t => if inI (C.r t) then 1 else 0 with hB
  have hsumA : ((Finset.univ.filter (fun f => α ≤ C.S f ∧ C.S f < β)).card : ℝ) = ∑ t, A t := by
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.sum_fiberwise_of_maps_to (g := C.itv) (t :=
        Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro t _
    simp only [hA]
    rw [Finset.card_filter, ← Finset.sum_filter]
    push_cast
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    simp only [hinI]
    split_ifs <;> simp_all
  have hsumB : ((Finset.univ.filter (fun t => α ≤ C.r t ∧ C.r t < β)).card : ℝ) = ∑ t, B t := by
    rw [Finset.card_filter]
    push_cast
    rfl
  have side : ∀ t : Fin C.m, ¬ (C.u t < α ∧ α ≤ C.v t) → ¬ (C.u t < β ∧ β ≤ C.v t) →
      ∀ x, C.u t ≤ x → x ≤ C.v t → (inI x ↔ inI (C.u t)) := by
    intro t h1 h2 x hx1 hx2
    simp only [hinI]
    push Not at h1 h2
    constructor
    · rintro ⟨a1, a2⟩
      by_cases hu : C.u t < α
      · have := h1 hu; linarith
      · push Not at hu
        exact ⟨hu, by linarith⟩
    · rintro ⟨a1, a2⟩
      by_cases hv : β ≤ C.v t
      · have := h2 (by linarith); linarith
      · push Not at hv
        exact ⟨by linarith, by linarith⟩
  have hAF : ∀ t, 0 ≤ A t ∧ A t ≤ C.F := by
    intro t
    refine ⟨Nat.cast_nonneg _, ?_⟩
    simp only [hA]
    rw [← C.hitv t]
    exact_mod_cast Finset.card_le_card (fun f hf => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢; exact hf.1)
  set strad : Fin C.m → Prop := fun t => (C.u t < α ∧ α ≤ C.v t) ∨ (C.u t < β ∧ β ≤ C.v t)
    with hstrad
  have hterm : ∀ t, |A t / C.F - B t| ≤ if strad t then 1 else 0 := by
    intro t
    by_cases hs : strad t
    · rw [ite_eq_left hs]
      have h1 := hAF t
      have h2 : 0 ≤ A t / C.F ∧ A t / C.F ≤ 1 := ⟨div_nonneg h1.1 hF.le, (div_le_one hF).mpr h1.2⟩
      simp only [hB]
      rw [abs_le]
      split_ifs <;> constructor <;> linarith
    · rw [ite_eq_right hs]
      simp only [hstrad, not_or] at hs
      have hside := side t hs.1 hs.2
      by_cases hin : inI (C.u t)
      · have hAe : A t = C.F := by
          simp only [hA]
          rw [← C.hitv t]
          congr 2
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h, _⟩; exact h
          · intro h
            refine ⟨h, ?_⟩
            have := C.hS f
            rw [h] at this
            exact (hside _ this.1 this.2).mpr hin
        have hBe : B t = 1 := by
          simp only [hB]
          rw [ite_eq_left ((hside _ (C.hr t).1 (C.hr t).2).mpr hin)]
        rw [hAe, hBe, div_self hF.ne']; simp
      · have hAe : A t = 0 := by
          simp only [hA]
          rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro f - ⟨h, hf⟩
          have := C.hS f
          rw [h] at this
          exact hin ((hside _ this.1 this.2).mp hf)
        have hBe : B t = 0 := by
          simp only [hB]
          rw [ite_eq_right (fun h => hin ((hside _ (C.hr t).1 (C.hr t).2).mp h))]
        rw [hAe, hBe]; simp
  have hstrad2 : ∑ t, (if strad t then (1 : ℝ) else 0) ≤ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 := C.straddle_le_one α
    have h2 := C.straddle_le_one β
    have : (Finset.univ.filter strad) ⊆ (Finset.univ.filter (fun t : Fin C.m => C.u t < α ∧ α ≤
        C.v t)) ∪
        (Finset.univ.filter (fun t : Fin C.m => C.u t < β ∧ β ≤ C.v t)) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hstrad] at ht ⊢
      exact ht
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have : ((Finset.univ.filter strad).card : ℝ) ≤ 2 := by exact_mod_cast (by omega : _ ≤ 2)
    exact this
  rw [hsumA, hsumB]
  have e : (∑ t, A t) / (C.m * C.F) - (∑ t, B t) / C.m = (∑ t, (A t / C.F - B t)) / C.m := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    field_simp
  rw [e, abs_div, abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  calc |∑ t, (A t / C.F - B t)| ≤ ∑ t, |A t / C.F - B t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, (if strad t then (1 : ℝ) else 0) := Finset.sum_le_sum (fun t _ => hterm t)
    _ ≤ 2 := hstrad2

end FlagConfig

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

/-- The with representative data in the flag config construction. -/
def withRep (ω : Fin C.m → Φ) (hω : ∀ t, C.itv (ω t) = t) : FlagConfig Φ where
  m := C.m
  F := C.F
  hm := C.hm
  hF := C.hF
  u := C.u
  v := C.v
  disj := C.disj
  itv := C.itv
  hitv := C.hitv
  S := C.S
  hS := C.hS
  r := fun t => C.S (ω t)
  hr := fun t => by
    have h := C.hS (ω t)
    rw [hω t] at h
    exact h
  θ := C.θ
  rootS := C.rootS
  rootr := fun t => C.rootS (ω t)
  D := C.D
  sepS := C.sepS
  sepr := fun t t' h => by
    have e : ω t = ω t' := C.sepS _ _ h
    calc t = C.itv (ω t) := (hω t).symm
      _ = C.itv (ω t') := by rw [e]
      _ = t' := hω t'

end FlagConfig

section cells

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {θ : ℝ} {x : ι → ℝ}
  {hroot : ∀ i, θ ≤ x i ∧ x i < θ + 2} {D : ℕ}
  {hsep : ∀ i j, cidx θ D (x i) = cidx θ D (x j) → i = j}

/-- The filtered set `Finset.univ.filter (fun i => cidx θ n (x i) = k)` used by `Forks`. -/
noncomputable def cellSet (θ : ℝ) (x : ι → ℝ) (n : ℕ) (k : ℤ) : Finset ι :=
  Finset.univ.filter (fun i => cidx θ n (x i) = k)

theorem cellTree_node_eq {n : ℕ} {k : ℤ} {i : ι} (hi : i ∈ cellSet θ x n k) :
    (cellTree θ x hroot D hsep).node n i = cellSet θ x n k := by
  rw [cellTree_node]
  unfold cellSet at hi ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [hi]

theorem cellSet_split (n : ℕ) (k : ℤ) :
    cellSet θ x n k = cellSet θ x (n + 1) (2 * k) ∪ cellSet θ x (n + 1) (2 * k + 1) ∧
      Disjoint (cellSet θ x (n + 1) (2 * k)) (cellSet θ x (n + 1) (2 * k + 1)) := by
  constructor
  · ext i
    simp only [cellSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := cidx_succ θ n (x i)
    have h2 := cidx_succ_cases θ n (x i)
    constructor
    · intro h; rw [h] at h2; exact h2
    · rintro (h | h) <;> rw [h] at h1 <;> omega
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega

theorem cellTree_child {n : ℕ} {k : ℤ} {i : ι} (hi : i ∈ cellSet θ x n k) :
    ((cellTree θ x hroot D hsep).node (n + 1) i = cellSet θ x (n + 1) (2 * k) ∧
      (cellTree θ x hroot D hsep).sib n i = cellSet θ x (n + 1) (2 * k + 1)) ∨
    ((cellTree θ x hroot D hsep).node (n + 1) i = cellSet θ x (n + 1) (2 * k + 1) ∧
      (cellTree θ x hroot D hsep).sib n i = cellSet θ x (n + 1) (2 * k)) := by
  have hs := cellSet_split (θ := θ) (x := x) n k
  have hik : cidx θ n (x i) = k := by
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
  rcases cidx_succ_cases θ n (x i) with h | h
  · left
    have e1 : (cellTree θ x hroot D hsep).node (n + 1) i = cellSet θ x (n + 1) (2 * k) := by
      apply cellTree_node_eq
      simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and]; rw [h, hik]
    refine ⟨e1, ?_⟩
    unfold NodeTree.sib
    rw [e1, cellTree_node_eq hi, hs.1, Finset.union_sdiff_left]
    exact Finset.sdiff_eq_self_of_disjoint hs.2.symm
  · right
    have e1 : (cellTree θ x hroot D hsep).node (n + 1) i = cellSet θ x (n + 1) (2 * k + 1) := by
      apply cellTree_node_eq
      simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and]; rw [h, hik]
    refine ⟨e1, ?_⟩
    unfold NodeTree.sib
    rw [e1, cellTree_node_eq hi, hs.1, Finset.union_sdiff_right]
    exact Finset.sdiff_eq_self_of_disjoint hs.2

theorem cellTree_rare_iff {l : ℝ} {n : ℕ} {k : ℤ} {i : ι} (hi : i ∈ cellSet θ x n k) :
    (cellTree θ x hroot D hsep).rare l n i ↔
      (min ((cellSet θ x (n + 1) (2 * k)).card : ℝ) ((cellSet θ x (n + 1) (2 * k + 1)).card : ℝ))
        < l * (cellSet θ x n k).card := by
  unfold NodeTree.rare
  rw [cellTree_node_eq hi]
  rcases cellTree_child (hroot := hroot) (hsep := hsep) hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, min_comm]

theorem cellTree_sum_inc (n : ℕ) (k : ℤ) :
    ∑ i ∈ cellSet θ x n k, (cellTree θ x hroot D hsep).inc n i =
      ((cellSet θ x (n + 1) (2 * k)).card : ℝ) *
          Real.log (((cellSet θ x n k).card : ℝ) / (cellSet θ x (n + 1) (2 * k)).card) +
        ((cellSet θ x (n + 1) (2 * k + 1)).card : ℝ) *
          Real.log (((cellSet θ x n k).card : ℝ) / (cellSet θ x (n + 1) (2 * k + 1)).card) := by
  have hs := cellSet_split (θ := θ) (x := x) n k
  conv_lhs => rw [hs.1]
  rw [Finset.sum_union hs.2]
  have e1 : ∀ i ∈ cellSet θ x (n + 1) (2 * k), (cellTree θ x hroot D hsep).inc n i =
      Real.log (((cellSet θ x n k).card : ℝ) / (cellSet θ x (n + 1) (2 * k)).card) := by
    intro i hi
    have hi' : i ∈ cellSet θ x n k := by rw [hs.1]; exact Finset.mem_union_left _ hi
    unfold NodeTree.inc
    rw [cellTree_node_eq hi', cellTree_node_eq hi]
  have e2 : ∀ i ∈ cellSet θ x (n + 1) (2 * k + 1), (cellTree θ x hroot D hsep).inc n i =
      Real.log (((cellSet θ x n k).card : ℝ) / (cellSet θ x (n + 1) (2 * k + 1)).card) := by
    intro i hi
    have hi' : i ∈ cellSet θ x n k := by rw [hs.1]; exact Finset.mem_union_right _ hi
    unfold NodeTree.inc
    rw [cellTree_node_eq hi', cellTree_node_eq hi]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem cellSet_card_split (n : ℕ) (k : ℤ) :
    ((cellSet θ x n k).card : ℝ) = (cellSet θ x (n + 1) (2 * k)).card + (cellSet θ x (n + 1) (2 *
        k + 1)).card := by
  classical
  have hs := cellSet_split (θ := θ) (x := x) n k
  rw [hs.1, Finset.card_union_of_disjoint hs.2]
  push_cast; ring

end cells

theorem log_three_gt_one : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

end Halving.Forks
