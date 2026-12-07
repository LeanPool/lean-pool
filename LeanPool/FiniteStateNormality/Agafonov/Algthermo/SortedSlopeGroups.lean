/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AffineNormality
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Contiguous slope groups

Finite affine coordinates fit into ordered groups of contiguous offsets.
-/

@[expose] public section



namespace Agafonov.Algthermo
open scoped BigOperators
open Filter

/-- The distinct slopes index nonempty offset intervals, each starting at an
actual least offset of that slope. Every original form has a slot in its interval. -/
theorem exists_sorted_slope_groups {A : Type*} [Fintype A] [Nonempty A]
    (slope : A → ℕ) (offset : A → ℤ) (positive : ∀ a, 0 < slope a) :
    let S := (Finset.univ : Finset A).image slope
    ∃ s : Fin S.card → ℕ, StrictMono s ∧ (∀ i, 0 < s i) ∧ 0 < S.card ∧
      ∃ c : Fin S.card → ℤ, ∃ L : Fin S.card → ℕ, (∀ i, 0 < L i) ∧
        (∀ i, ∃ a, slope a = s i ∧ offset a = c i ∧
          ∀ b, slope b = s i → c i ≤ offset b) ∧
        ∀ a, ∃ i, ∃ j : Fin (L i), s i = slope a ∧ c i + (j.val : ℤ) = offset a := by
  classical
  let S := (Finset.univ : Finset A).image slope
  let e := S.orderIsoOfFin rfl
  let s (i : Fin S.card) : ℕ := (e i).val
  have witness (i : Fin S.card) : ∃ a, slope a = s i := by
    obtain ⟨a, _, H⟩ := Finset.mem_image.mp (e i).property
    exact ⟨a, H⟩
  let T (i : Fin S.card) : Finset ℤ :=
    ((Finset.univ : Finset A).filter (fun a => slope a = s i)).image offset
  have hT (i : Fin S.card) : (T i).Nonempty := by
    obtain ⟨a, ha⟩ := witness i
    exact ⟨offset a, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩⟩
  let c (i : Fin S.card) := (T i).min' (hT i)
  let L (i : Fin S.card) := ((T i).max' (hT i) - c i).toNat + 1
  have hcard : 0 < S.card := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact Finset.card_pos.mpr ⟨slope a, Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  refine ⟨s, fun i j hij => e.strictMono hij, ?_, hcard, c, L, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := witness i
    exact ha ▸ positive a
  · intro i
    exact Nat.zero_lt_succ _
  · intro i
    obtain ⟨a, ha, hc⟩ := Finset.mem_image.mp ((T i).min'_mem (hT i))
    refine ⟨a, (Finset.mem_filter.mp ha).2, hc, ?_⟩
    intro b hb
    exact (T i).min'_le _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
      rfl⟩)
  · intro a
    let sj : S := ⟨slope a, Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
    let i := e.symm sj
    have hs : s i = slope a := congrArg Subtype.val (e.apply_symm_apply sj)
    have hmem : offset a ∈ T i :=
      Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm⟩, rfl⟩
    have lo : c i ≤ offset a := (T i).min'_le _ hmem
    have hi : offset a ≤ (T i).max' (hT i) := (T i).le_max' _ hmem
    have hL : (offset a - c i).toNat < L i := by
      change (offset a - c i).toNat < ((T i).max' (hT i) - c i).toNat + 1
      omega
    exact ⟨i, ⟨_,hL⟩, hs, by change c i + ((offset a - c i).toNat : ℤ) = offset a; omega⟩

/-- All base addresses of a finite family of positive slopes are nonnegative
outside one bounded set of times; negative offsets are allowed. -/
theorem eventually_nonnegative_slope_bases {I : Type*} [Finite I]
    (s : I → ℕ) (c : I → ℤ) (hs : ∀ i, 0 < s i) :
    ∀ᶠ t : ℕ in atTop, ∀ i, 0 ≤ (s i : ℤ) * (t : ℤ) + c i := by
  apply eventually_all.mpr
  intro i
  apply eventually_atTop.mpr
  refine ⟨(-c i).toNat, fun t ht => ?_⟩
  have ho : -c i ≤ (t : ℤ) := by omega
  have hn : (1 : ℤ) ≤ (s i : ℤ) := by
    have := hs i
    omega
  have hmul := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ (t : ℤ) from Int.natCast_nonneg t)
  rw [Int.one_mul] at hmul
  omega

/-- The contiguous word events in the definition of joint normality are
rectangle-word equality on every time with nonnegative base addresses. -/
theorem grouped_word_event {I C : Type*} (s : I → ℕ) (c : I → ℤ) (L : I → ℕ)
    (x : ℕ → C) (t : ℕ) (w : (Σ i, Fin (L i)) → C)
    (h : ∀ i, 0 ≤ (s i : ℤ) * (t : ℤ) + c i) :
    (∀ i, ∃ n : ℕ, (n : ℤ) = (s i : ℤ) * (t : ℤ) + c i ∧
      List.ofFn (fun j : Fin (List.ofFn (fun k : Fin (L i) => w ⟨i,k⟩)).length =>
        x (n + j.val)) = List.ofFn (fun k : Fin (L i) => w ⟨i,k⟩)) ↔
    (fun j : Σ i, Fin (L i) =>
      x (((s j.1 : ℤ) * (t : ℤ) + c j.1).toNat + j.2.val)) = w := by
  simp only [List.length_ofFn, List.ofFn_inj]
  constructor
  · intro H
    funext j
    obtain ⟨n, hn, Hn⟩ := H j.1
    have E : ((s j.1 : ℤ) * (t : ℤ) + c j.1).toNat = n := by simp [← hn]
    rw [E]
    exact congrFun Hn j.2
  · intro H i
    refine ⟨_, Int.toNat_of_nonneg (h i), ?_⟩
    funext j
    exact congrFun H ⟨i,j⟩

open Topology

private theorem count_le_add_cutoff (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (B N : ℕ) (h : ∀ t ≥ B, P t → Q t) :
    ((Finset.range N).filter P).card ≤ ((Finset.range N).filter Q).card + B := by
  classical
  have sub : (Finset.range N).filter P ⊆ (Finset.range N).filter Q ∪ Finset.range B := by
    intro t ht
    obtain ⟨hN, hP⟩ := Finset.mem_filter.mp ht
    by_cases hb : B ≤ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hN,h t hb hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (Nat.lt_of_not_ge hb))
  have H := Finset.card_union_le ((Finset.range N).filter Q) (Finset.range B)
  rw [Finset.card_range] at H
  exact (Finset.card_le_card sub).trans H

/-- Changing an event on a bounded set preserves its limiting relative frequency. -/
theorem event_frequency_limit_of_eventually_iff (P Q : ℕ → Prop) {z : ℝ}
    (same : ∀ᶠ t : ℕ in atTop, P t ↔ Q t)
    (lim : Tendsto (frequency P) atTop (𝓝 z)) :
    Tendsto (frequency Q) atTop (𝓝 z) := by
  classical
  obtain ⟨B,hB⟩ := eventually_atTop.mp same
  have error : Tendsto (fun N : ℕ => (B : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv]
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (B : ℝ)
  have lower : Tendsto (fun N => frequency P N - (B : ℝ) / (N : ℝ)) atTop (𝓝 z) := by
    simpa only [sub_zero] using lim.sub error
  have upper : Tendsto (fun N => frequency P N + (B : ℝ) / (N : ℝ)) atTop (𝓝 z) := by
    simpa only [add_zero] using lim.add error
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · apply Eventually.of_forall
    intro N
    apply sub_le_iff_le_add.mpr
    unfold frequency
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (count_le_add_cutoff P Q B N (fun t ht => (hB t ht).mp))
  · apply Eventually.of_forall
    intro N
    unfold frequency
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (count_le_add_cutoff Q P B N (fun t ht => (hB t ht).mpr))

end Agafonov.Algthermo
