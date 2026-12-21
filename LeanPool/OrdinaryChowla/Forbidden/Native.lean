/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Forbidden.Forms
public import LeanPool.OrdinaryChowla.Forbidden.Single
public import LeanPool.OrdinaryChowla.Horizontal.Approx
public import LeanPool.OrdinaryChowla.Lift.Arcs
public import LeanPool.OrdinaryChowla.MarkedGraph.Graph
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.AdaptedBinomialFactorization
public import Mathlib.Data.Finset.Functor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Forbidden labels for the polynomial orbits of the selected tests -/

@[expose] public section
noncomputable section

/-! ## Removing forbidden labels from the actual graph of tests -/

section

open Finset Chowla.Clusters Chowla.Lift Chowla.MarkedGraph
namespace Chowla.Forbidden

variable {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ : ℝ}

open scoped Classical in
private def banned (E : Edges ι) (B : ι → Finset ℕ) : Finset (Arc ι) :=
  univ.biUnion fun x => ((row E univ x).filter fun a =>
    a.2.1 ∈ B x ∨ a.2.2 ∈ B x).image (Prod.mk x)

private lemma mem_banned {x y : ι} {p q : ℕ} {B : ι → Finset ℕ} :
    (x, y, p, q) ∈ banned E B ↔ (p, q) ∈ E x y ∧ (p ∈ B x ∨ q ∈ B x) := by
  classical
  simp [banned]

private lemma banned_bound (a : Labelling E U) (B : ι → Finset ℕ) :
    ((banned E B).card : ℝ) ≤ 2 * (∑ i, ((B i).card : ℝ)) * U.card := by
  classical
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum, mul_sum, sum_mul]
  refine sum_le_sum fun x _ => ?_
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  let S := (row E univ x).filter fun a => a.2.1 ∈ B x ∨ a.2.2 ∈ B x
  have hle := a.delete_cost univ x (B x) (B x) false S
    (filter_subset _ _) (fun z hz => (mem_filter.mp hz).2.imp_right Or.inl)
  apply (Nat.cast_le.mpr hle).trans
  simp only [Bool.toNat_false, add_zero, Nat.cast_mul, ← two_mul]
  exact le_rfl

/-- A weighted cost bound suffices. This allows a few vertices to lose
every label, while all other vertices lose only the exceptional ones. -/
theorem prune (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ) (B : ι → Finset ℕ)
    (hb : 8 * (∑ i, ((B i).card : ℝ)) ≤ δ * height X h * U.card) :
    ∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ / 2) ∧
      ∀ ⦃i l p q⦄, (p, q) ∈ E' i l → p ∉ B i ∧ q ∉ B i ∧ q ∉ B l ∧ p ∉ B l := by
  classical
  let D := banned E B
  have hsub := remove_le E D
  refine ⟨remove E D, hsub, ⟨a.positions.sub hsub, a.balanced.remove D, ?_, ?_, ?_⟩, ?_⟩
  · have hc := banned_bound a.positions.labelling B
    have hd := remove_cost E D
    have he := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) U.card)
    change (D.card : ℝ) ≤ _ at hc
    linarith only [a.dense, hc, hd, he]
  · exact fun _ _ _ _ he => a.off (hsub _ _ he)
  · intro i l p q he
    have hq := a.positions.qpos
    exact (mul_le_mul_of_nonneg_right (half_le_self hδ)
      (show 0 ≤ MarkedGraph.width h Q by
        unfold MarkedGraph.width; positivity)).trans (a.large (hsub _ _ he))
  intro i l p q he
  obtain ⟨he', h₁, h₂⟩ := mem_remove.mp he
  have hx : ¬(p ∈ B i ∨ q ∈ B i) := fun hx => h₁ (mem_banned.mpr ⟨he', hx⟩)
  have hy : ¬(q ∈ B l ∨ p ∈ B l) := fun hy => h₂ (mem_banned.mpr ⟨a.balanced he', hy⟩)
  exact ⟨(not_or.mp hx).1, (not_or.mp hx).2, not_or.mp hy⟩

/-- Delete both directions at an exceptional set V and both labels at
both endpoints everywhere else. Cost is polynomial in the label bound. -/
theorem prune_outside (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ)
    (V : Finset ι) (B : ι → Finset ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hv : 16 * (V.card : ℝ) ≤ δ * height X h)
    (hk : 32 * K ≤ δ * U.card)
    (hb : ∀ i ∉ V, ((B i).card : ℝ) ≤ K) :
    ∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ / 2) ∧
      ∀ ⦃i l p q⦄, (p, q) ∈ E' i l → i ∉ V ∧ l ∉ V ∧
        p ∉ B i ∧ q ∉ B i ∧ q ∉ B l ∧ p ∉ B l := by
  classical
  let C (i : ι) := if i ∈ V then U else B i
  have hc : (∑ i, ((C i).card : ℝ)) ≤ V.card * (U.card : ℝ) +
      (univ : Finset ι).card * K := by
    calc
      _ ≤ ∑ i, ((if i ∈ V then (U.card : ℝ) else 0) + K) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ V
        · simpa only [C, ite_eq_left hi] using le_add_of_nonneg_right (a := (U.card : ℝ)) hK
        simpa only [C, ite_eq_right hi, zero_add] using hb i hi
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp
  have hmass : 8 * (∑ i, ((C i).card : ℝ)) ≤ δ * height X h * U.card := by
    have h₁ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) U.card)
    have h₂ := mul_le_mul_of_nonneg_right hk a.positions.ypos.le
    have h₃ := mul_le_mul_of_nonneg_right (a.positions.card_bound univ) hK
    linarith only [hc, h₁, h₂, h₃]
  obtain ⟨E', hs, ha, he⟩ := prune a hδ C hmass
  refine ⟨E', hs, ha, ?_⟩
  intro i l p q hm
  have ht := he hm
  obtain ⟨hp, hq⟩ := ha.positions.labels hm
  have hi : i ∉ V := fun hi => ht.1 (by simpa only [C, ite_eq_left hi] using hp)
  have hl : l ∉ V := fun hl => ht.2.2.1 (by simpa only [C, ite_eq_left hl] using hq)
  exact ⟨hi, hl, by simpa only [C, ite_eq_right hi, ite_eq_right hl] using ht⟩

end Chowla.Forbidden

end

/-! ## Cofactor windows and denominator clearing -/

section

open Finset Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.Forbidden

variable {P : Finset ℕ} {Q R K c : ℝ} {d : ℕ} {F : ℝ → ℝ}

/-- The denominator is common to all coefficients on this window. Error
is measured after clearing it. -/
def Approx (d : ℕ) (F : ℝ → ℝ) (c R K : ℝ) : Prop :=
  ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ K ∧
    ∀ t : ℝ, |t - c| ≤ R → |(m : ℝ) * F t - rightEval d D t| ≤ K

/-- The cofactor radius R/Q contains the full pullback of the original
interval under t ↦ p t, since each label p is at least Q. -/
def Cofactor (d : ℕ) (F : ℝ → ℝ) (c R K Q : ℝ) (p : ℕ) : Prop :=
  Approx d (fun t => F (p * t)) (c / p) (R / Q) K

lemma Approx.mono {K' : ℝ} (h : Approx d F c R K) (hle : K ≤ K') :
    Approx d F c R K' := by
  obtain ⟨D, m, hm, hk, h⟩ := h
  exact ⟨D, m, hm, hk.trans hle, fun t ht => (h t ht).trans hle⟩

lemma Approx.on_block {z h : ℕ} (a : Approx d F z h K) :
    ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ K ∧
      ∀ n ∈ Ico z (z + h), |(m : ℝ) * F n - rightEval d D n| ≤ K := by
  obtain ⟨D, m, hm, hk, hD⟩ := a
  refine ⟨D, m, hm, hk, fun n hn => hD _ ?_⟩
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h₁)), sub_le_iff_le_add', ← Nat.cast_add]
  exact Nat.cast_le.mpr h₂.le

lemma Cofactor.pullback {p : ℕ} (hQ : 0 < Q) (hp : Q ≤ (p : ℝ))
    (a : Cofactor d F c R K Q p) :
    ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ K ∧
      ∀ t : ℝ, |t - c| ≤ R → |(m : ℝ) * F t - rightEval d D (t / p)| ≤ K := by
  obtain ⟨D, m, hm, hk, hD⟩ := a
  refine ⟨D, m, hm, hk, ?_⟩
  intro t ht
  have hp' := hQ.trans_le hp
  have hb : |t / p - c / p| ≤ R / Q := by
    rw [← sub_div, abs_div, abs_of_pos hp']
    exact (div_le_div_of_nonneg_right ht hp'.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans ht) hQ hp)
  simpa only [mul_div_cancel₀ _ hp'.ne'] using hD (t / p) hb

/-- Run the forbidden-label test for every form and every admissible
denominator. The denominator can depend on the prime being tested. -/
theorem cofactor_exclusion {ι : Type*} {f : ι → ℝ → ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hu : ∀ p ∈ P, Q ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Q)
    (hQ : 1 ≤ Q) (hK : 0 ≤ K)
    (hr : (2 * Q) ^ 4 * max 1 (Poly.interpolation d * (2 * K)) < R)
    (A : Finset ι) (hx : ∀ i ∈ A, ¬Approx d (f i) c R K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 * (A.card * ⌊K⌋₊) ∧
      ∀ i ∈ A, ∀ p ∈ P, p ∉ bad → ¬Cofactor d (f i) c R K Q p := by
  let S := A ×ˢ Icc 1 ⌊K⌋₊
  let g (a : ι × ℕ) (t : ℝ) := (a.2 : ℝ) * f a.1 t
  have he : ∀ a ∈ S, ∀ D : ℕ → ℤ,
      ¬∀ t : ℝ, |t - c| ≤ R → |g a t - rightEval d D t| ≤ K := by
    intro a ha D hD
    obtain ⟨hi, hm⟩ := mem_product.mp ha
    obtain ⟨hm', hk⟩ := mem_Icc.mp hm
    exact hx a.1 hi ⟨D, a.2, hm', (Nat.le_floor_iff hK).mp hk, hD⟩
  obtain ⟨B, hB, hb⟩ := finite_one hp (fun p hp' => (hu p hp').2) (by linarith) hr S he
  refine ⟨B, by simpa only [S, card_product, Nat.card_Icc, Nat.add_sub_cancel] using hB, ?_⟩
  intro i hi p hp' hpb hc
  obtain ⟨D, m, hm, hk, hD⟩ := hc.pullback (zero_lt_one.trans_le hQ) (hu p hp').1
  have hs : (i, m) ∈ S :=
    mem_product.mpr ⟨hi, mem_Icc.mpr ⟨hm, (Nat.le_floor_iff hK).mpr hk⟩⟩
  exact hb (i, m) hs p hp' hpb D hD

end Chowla.Forbidden

end

/-! ## The horizontal dichotomy on a labelled graph -/

section

open Finset Module Chowla.Lift Chowla.MarkedGraph
namespace Chowla.Forbidden

variable {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ K : ℝ}
  {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m d : ℕ}

omit [Fintype ι] in
/-- Either some test holds on many vertices or a small exceptional set
contains every occurrence. The number of tests is bounded by N. -/
private lemma split_tests [Finite ι] {α : Type*} (A : Finset α) {N : ℕ} (hN : 0 < N) (hA :
    A.card ≤ N)
    (g : α → ι → Prop) {Y : ℝ} (hY : 0 ≤ Y) :
    (∃ a ∈ A, ∃ V : Finset ι, Y < 16 * (N : ℝ) * V.card ∧ ∀ i ∈ V, g a i) ∨
    (∃ V : Finset ι, 16 * (V.card : ℝ) ≤ Y ∧ ∀ i ∉ V, ∀ a ∈ A, ¬g a i) := by
  let _ := Fintype.ofFinite ι
  classical
  let S (a : α) := univ.filter fun i => g a i
  by_cases hs : ∃ a ∈ A, Y < 16 * (N : ℝ) * (S a).card
  · obtain ⟨a, ha, hy⟩ := hs
    exact .inl ⟨a, ha, S a, hy, fun i hi => (mem_filter.mp hi).2⟩
  push Not at hs
  right
  refine ⟨A.biUnion S, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : 0 < (N : ℝ))
    calc
      _ ≤ (N : ℝ) * (16 * (∑ a ∈ A, ((S a).card : ℝ))) := by
        rw [← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le)
            (by norm_num)) (by positivity)
      _ = ∑ a ∈ A, 16 * (N : ℝ) * (S a).card := by rw [← mul_sum]; ring
      _ ≤ ∑ _a ∈ A, Y := sum_le_sum hs
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) hY
  exact fun i hi a ha hg => hi (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ i, hg⟩⟩)

/-- Both orientations are available on the retained graph and both
labels avoid the exceptional set at each endpoint. -/
def Clear (E : Edges ι) (z : ι → ℕ) (e : Basis (Fin m) ℚ L)
    (F : (L →ₗ[ℚ] ℚ) → ι → ℝ → ℝ) (d h : ℕ) (K Q : ℝ) : Prop :=
  ∀ ⦃i l p q⦄, (p, q) ∈ E i l → ∀ χ ∈ forms e ⌊K⌋₊,
    ¬Approx d (F χ i) (z i) h K ∧
    ¬Cofactor d (F χ i) (z i) h K Q p ∧
    ¬Cofactor d (F χ i) (z i) h K Q q

/-- Either a common original obstruction occurs on many vertices, or
all cofactor obstructions disappear after a bounded loss of density. -/
theorem dichotomy (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ)
    (e : Basis (Fin m) ℚ L) (F : (L →ₗ[ℚ] ℚ) → ι → ℝ → ℝ)
    (hK : 0 ≤ K)
    (hr : (2 * Q) ^ 4 * max 1 (Poly.interpolation d * (2 * K)) < h)
    (hc : 32 * (labelBound m ⌊K⌋₊ : ℝ) ≤ δ * U.card) :
    (∃ χ ∈ forms e ⌊K⌋₊, ∃ V : Finset ι,
      δ * height X h < 16 * (formBound m ⌊K⌋₊ : ℝ) * V.card ∧
      ∀ i ∈ V, Approx d (F χ i) (z i) h K) ∨
    (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ / 2) ∧
      Clear E' z e F d h K Q) := by
  classical
  let H := ⌊K⌋₊
  have hN : 0 < formBound m H := by unfold formBound; positivity
  rcases split_tests (forms e H) hN (card_forms e H)
      (fun χ i => Approx d (F χ i) (z i) h K)
      (mul_nonneg hδ a.positions.ypos.le) with h | ⟨V, hv, hx⟩
  · exact .inl h
  right
  choose! B hsize hav using fun i hi =>
    cofactor_exclusion a.positions.primes a.positions.band a.positions.hQ hK hr
      (forms e H) (f := fun χ => F χ i) (hx i hi)
  have hsize' : ∀ i ∉ V, ((B i).card : ℝ) ≤ labelBound m H := by
    intro i hi
    exact Nat.cast_le.mpr ((hsize i hi).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right H (card_forms e H))))
  obtain ⟨E', hs, hg, he⟩ := prune_outside a hδ V B (by positivity) hv hc hsize'
  refine ⟨E', hs, hg, ?_⟩
  intro i l p q hm χ hχ
  obtain ⟨hi, _, hp, hq, _⟩ := he hm
  obtain ⟨hp', hq'⟩ := hg.positions.labels hm
  exact ⟨hx i hi χ hχ, hav i hi χ hχ p hp' hp, hav i hi χ hχ q hq' hq⟩

end Chowla.Forbidden

end

open Finset Module OAI.Erdos3
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal Lift MarkedGraph
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d A : ℕ} {G : Geometry s d} {ι : Type*}

/-- Real interpolation of the original orbit evaluated by a horizontal form. -/
def orbit (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (t : ℝ) : ℝ :=
  Subdirect.realForm χ (G.model.filtration.realification.polynomialOrbitRealEval
    (fun _ : Unit => 1) (fun _ => t) T.orbit).coord

theorem orbit_nat (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (n : ℕ) :
    orbit χ T n = Subdirect.realForm χ
      (G.model.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (n : ℤ)) T.orbit).coord := by
  unfold orbit
  rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer]
  simp only [Int.cast_natCast]

theorem Approx.horizontal {χ : G.L →ₗ[ℚ] ℚ} {T : Nil G} {z h : ℕ} {K : ℝ}
    (a : Approx A (orbit χ T) z h K) :
    Horizontal.Approx χ T A z h K := by
  obtain ⟨D, m, hm, hk, ht⟩ := a.on_block
  exact ⟨D, m, hm, hk, fun n hn => by rw [← orbit_nat]; exact ht n hn⟩

variable [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ K : ℝ}

/-- Every bounded nonzero horizontal character is excluded from the
cofactor comparison on both sides of a retained edge. -/
def Safe (E : Edges ι) (z : ι → ℕ) (T : ι → Nil G) (A h : ℕ) (K Q : ℝ) : Prop :=
  ∀ ⦃i l p q⦄, (p, q) ∈ E i l → ∀ χ ∈ forms G.model.basis ⌊K⌋₊,
    ¬Cofactor A (orbit χ (T i)) (z i) h K Q q ∧
    ¬Cofactor A (orbit χ (T l)) (z l) h K Q p

theorem native (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ) (T : ι → Nil G)
    (hK : 0 ≤ K)
    (hr : (2 * Q) ^ 4 * max 1 (Poly.interpolation A * (2 * K)) < h)
    (hc : 32 * (labelBound d ⌊K⌋₊ : ℝ) ≤ δ * U.card) :
    (∃ χ ∈ forms G.model.basis ⌊K⌋₊, ∃ V : Finset ι,
      δ * height X h < 16 * (formBound d ⌊K⌋₊ : ℝ) * V.card ∧
      ∀ i ∈ V, Horizontal.Approx χ (T i) A (z i) h K) ∨
    (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ / 2) ∧
      Safe E' z T A h K Q) := by
  rcases dichotomy a hδ G.model.basis (fun χ i => orbit χ (T i)) hK hr hc with
    ⟨χ, hχ, V, hv, hV⟩ | ⟨E', hs, hg, he⟩
  · exact .inl ⟨χ, hχ, V, hv, fun i hi => (hV i hi).horizontal⟩
  right
  refine ⟨E', hs, hg, ?_⟩
  intro i l p q hm χ hχ
  exact ⟨(he hm χ hχ).2.2, (he (hg.balanced hm) χ hχ).2.2⟩

end Chowla.Forbidden
