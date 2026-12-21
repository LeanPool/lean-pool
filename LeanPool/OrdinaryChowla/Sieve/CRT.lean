/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Bounds
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The full-modulus residue model

A CRT idempotent permits one to translate the first block of residues
independently of a disjoint second block. For a system of additive
forms, surjectivity of each pair then identifies the local moments.
The ambient modulus may be arbitrarily large. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

variable {G H κ ι : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

lemma expect_translate (f : G → ℝ) (y : G) :
    (𝔼 x, f (x + y)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight y) _ _ (fun _ => rfl)

lemma expect_hom (L : G →+ H) (hL : Function.Surjective L) (f : H → ℝ) :
    (𝔼 x, f (L x)) = 𝔼 y, f y := by
  have h (y : H) : (𝔼 x, f (L x + y)) = 𝔼 x, f (L x) := by
    obtain ⟨z, rfl⟩ := hL y
    simp only [← map_add]
    exact expect_translate (fun x => f (L x)) z
  calc
    _ = 𝔼 y, 𝔼 x, f (L x + y) := by simp only [h, Fintype.expect_const]
    _ = 𝔼 x, 𝔼 y, f (L x + y) := expect_comm _ _ _
    _ = _ := by
      have ht (x : G) : (𝔼 y, f (L x + y)) = 𝔼 y, f y :=
        Fintype.expect_equiv (Equiv.addLeft (L x)) _ _ (fun _ => rfl)
      simp only [ht, Fintype.expect_const]

lemma expect_hom_value [DecidableEq H] (L : G →+ H) (hL : Function.Surjective L) (b : H) :
    (𝔼 x, if L x = b then (1 : ℝ) else 0) = (Fintype.card H : ℝ)⁻¹ := by
  rw [expect_hom L hL (fun y => if y = b then (1 : ℝ) else 0)]
  simp

/-- A coordinate switch equal to 1 on S and 0 on T. -/
lemma crt_switch {q : κ → ℕ} (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (S T : Finset κ) (hd : Disjoint S T) :
    ∃ d : ℕ, (∀ p ∈ S, (d : ZMod (q p)) = 1) ∧
      (∀ p ∈ T, (d : ZMod (q p)) = 0) := by
  have h : (∏ p ∈ S, q p).Coprime (∏ p ∈ T, q p) := by
    refine Nat.coprime_prod_left_iff.mpr fun i hi => Nat.coprime_prod_right_iff.mpr fun j hj =>
      hc i j (fun h => disjoint_left.mp hd hi (h.symm ▸ hj))
  obtain ⟨d, hd1, hd0⟩ := Nat.chineseRemainder h 1 0
  refine ⟨d, fun p hp => ?_, fun p hp => ?_⟩
  · simpa using (ZMod.natCast_eq_natCast_iff d 1 (q p)).mpr
      (hd1.of_dvd (dvd_prod_of_mem q hp))
  · simpa using (ZMod.natCast_eq_natCast_iff d 0 (q p)).mpr
      (hd0.of_dvd (dvd_prod_of_mem q hp))

variable [DecidableEq ι]

/-- Recording a zero set separately at each prime. -/
def record {q : κ → ℕ} (S : Finset ι) (L : ∀ p, ι → G →+ ZMod (q p))
    (b : ∀ p, ι → ZMod (q p)) (x : G) (p : κ) : Finset ι :=
  S.filter fun i => L p i x = b p i

omit [DecidableEq ι] in
lemma record_independent {q : κ → ℕ} (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (V : Finset ι) (L : ∀ p, ι → G →+ ZMod (q p)) (b : ∀ p, ι → ZMod (q p)) :
    Independent (record V L b) := by
  intro S T hd f g hf hg
  obtain ⟨d, h1, h0⟩ := crt_switch hc S T hd
  have hf' (x y : G) : f (record V L b (x + d • y)) = f (record V L b (x + y)) := by
    apply hf
    intro p hp
    simp only [record, map_add, map_nsmul, nsmul_eq_mul, h1 p hp, one_mul]
  have hg' (x y : G) : g (record V L b (x + d • y)) = g (record V L b x) := by
    apply hg
    intro p hp
    simp only [record, map_add, map_nsmul, nsmul_eq_mul, h0 p hp, zero_mul, add_zero]
  have h (y : G) :
      (𝔼 x, f (record V L b (x + y)) * g (record V L b x)) =
        𝔼 x, f (record V L b x) * g (record V L b x) := by
    have hh := expect_translate (fun x => f (record V L b x) * g (record V L b x)) (d • y)
    simpa only [hf', hg'] using hh
  calc
    _ = 𝔼 y, 𝔼 x, f (record V L b (x + y)) * g (record V L b x) := by
      simp only [h, Fintype.expect_const]
    _ = 𝔼 x, 𝔼 y, f (record V L b (x + y)) * g (record V L b x) := expect_comm _ _ _
    _ = _ := by
      have ht (x : G) : (𝔼 y, f (record V L b (x + y))) = 𝔼 y, f (record V L b y) :=
        Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      simp only [← expect_mul, ht, ← mul_expect]

theorem record_law {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (hc : ∀ i j, i ≠ j → (q i).Coprime (q j)) (V : Finset ι)
    (L : ∀ p, ι → G →+ ZMod (q p)) (b : ∀ p, ι → ZMod (q p))
    (hs : ∀ p, ∀ i ∈ V, Function.Surjective (L p i))
    (hp : ∀ p, ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Function.Surjective ((L p i).prod (L p j))) :
    ResidueLaw q V (record V L b) := by
  refine ⟨record_independent hc V L b, ?_, ?_⟩
  · intro p i hi
    have : NeZero (q p) := ⟨by have := hq p; omega⟩
    simpa only [record, hit, mem_filter, hi, true_and, ZMod.card] using!
      expect_hom_value (L p i) (hs p i hi) (b p i)
  · intro p i hi j hj hij
    have : NeZero (q p) := ⟨by have := hq p; omega⟩
    have he (x : G) : hit i (record V L b x p) * hit j (record V L b x p) =
        if ((L p i).prod (L p j)) x = (b p i, b p j) then (1 : ℝ) else 0 := by
      simp only [record, hit, mem_filter, hi, hj, true_and, AddMonoidHom.prod_apply,
        Prod.mk.injEq]
      by_cases hi' : L p i x = b p i <;> simp [hi']
    simp only [he, expect_hom_value _ (hp p i hi j hj hij), Fintype.card_prod, ZMod.card,
      Nat.cast_mul, mul_inv, sq]

variable {Q : ℕ} [NeZero Q]

/-- A full residue experiment on a group projecting onto every residue pair. -/
theorem residue_law {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (hc : ∀ i j, i ≠ j → (q i).Coprime (q j)) (hd : ∀ p, q p ∣ Q)
    (V : Finset ι) (L : ι → G →+ ZMod Q) (a : ι → ℕ)
    (hs : ∀ i ∈ V, Function.Surjective (L i))
    (hp : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Function.Surjective ((L i).prod (L j))) :
    ResidueLaw q V (fun x p => V.filter fun i => q p ∣ (L i x).val + a i) := by
  let C (p : κ) := ZMod.castHom (hd p) (ZMod (q p))
  let A (p : κ) (i : ι) := (C p).toAddMonoidHom.comp (L i)
  let b (p : κ) (i : ι) := -(a i : ZMod (q p))
  have h (x : G) (p : κ) : V.filter (fun i => q p ∣ (L i x).val + a i) = record V A b x p := by
    refine filter_congr fun i _ => ?_
    change q p ∣ (L i x).val + a i ↔ C p (L i x) = -(a i : ZMod (q p))
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← eq_neg_iff_add_eq_zero]
    simp only [C, ZMod.castHom_apply, ZMod.cast_eq_val]
  simp only [h]
  apply record_law hq hc V A b
  · intro p i hi
    exact (ZMod.castHom_surjective (hd p)).comp (hs i hi)
  · intro p i hi j hj hij z
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective (hd p) z.1
    obtain ⟨b, hb⟩ := ZMod.castHom_surjective (hd p) z.2
    obtain ⟨x, hx⟩ := hp i hi j hj hij (a, b)
    simp only [AddMonoidHom.prod_apply, Prod.mk.injEq] at hx
    exact ⟨x, Prod.ext (by change C p (L i x) = z.1; rw [hx.1]; exact ha)
      (by change C p (L j x) = z.2; rw [hx.2]; exact hb)⟩

end Chowla.Sieve
