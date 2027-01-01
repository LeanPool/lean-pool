/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.DirectionGraphCI.ModDirLinearized

import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The BBBSSz (1999) and Ball (2003) Direction Theorem over Finite Fields

This module proves the complete Blokhuis–Ball–Brouwer–Storme–Szőnyi (1999) and Ball (2003)
Direction Theorem for arbitrary functions `f : F → F` on a finite field `F` of cardinality
`q = p ^ h` (`p = ringChar F`, `h = Module.finrank (ZMod p) F`), together with its direct bridge
to `K`-linear endomorphisms of finite field extensions `E / K`:

1. **Ball's subfield-linearity theorem**
   (`FiniteField.isSubfieldLinearGraph_of_two_lt_maxDirectionPrimePow`):
   if `2 < s = p ^ e` and `f 0 = 0`, then there exists a subfield `K : Subfield F` with
   `Nat.card K = s` such that `IsSubfieldLinearGraph K f` (equivalently, the graph of `f` is a
   `K`-subspace of `F × F`).
2. **Direction-set trichotomy (`FiniteField.directionSet_trichotomy`)**: letting
   `N = (directionSet f).ncard`, `IsMaxDirectionPrimePow e f`, and `s = p ^ e`, one of three
   cases holds:
   * `s = 1`, `q + 3 ≤ 2 * N`, and `N ≤ q + 1`;
   * `e ∣ h`, `1 < s`, `s < q`, `q / s + 1 ≤ N`, and `(s - 1) * N ≤ q - 1`;
   * `s = q` and `N = 1`.
3. **Bridge to `K`-linear endomorphisms (`FiniteField.isLinearOver_of_linearMap_minWeight`)**:
   if `E / K` is a finite extension of finite fields, `f : E →ₗ[K] E`, and `d ≥ 1` is maximal
   such that every `a ∈ directionSet f` satisfies
   `d ≤ Module.finrank K (LinearMap.ker (f - LinearMap.mulLeft K a))`, then
   `d ∣ Module.finrank K E` and `f` is linear over `IntermediateField.frobeniusPow K E d`.

## Main declarations

* `FiniteField.isSubfieldLinearGraph_of_two_lt_maxDirectionPrimePow`: Ball's (2003) theorem that
  `2 < p ^ e` and `f 0 = 0` imply `K`-linearity of `f` over the subfield `K ≤ F` of size `p ^ e`.
* `FiniteField.directionSet_trichotomy`: the complete BBBSSz (1999) + Ball (2003) trichotomy
  on `(s, N)` and divisibility `e ∣ h`.
* `FiniteField.isLinearOver_of_linearMap_minWeight`: bridge to `K`-linear maps `E →ₗ[K] E` and
  `IntermediateField.frobeniusPow K E d`.
-/

@[expose] public section
open Polynomial

namespace FiniteField

section MainTheorems

variable {F : Type*} [Field F] [Finite F]

/-- Elementary `natCard` of a finite field as `ringChar F ^ Module.finrank (ZMod (ringChar F)) F`.
-/
private lemma natCard_eq_ringChar_pow_finrank [Algebra (ZMod (ringChar F)) F] :
    Nat.card F = ringChar F ^ Module.finrank (ZMod (ringChar F)) F := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod (ringChar F)) (V := F), Nat.card_zmod]

/-- Pure arithmetic contradiction used in Ball's subfield-linearity proof: for integers
`p ≥ 2`, `s ≥ 3`, `q > 0` with `s ∣ q`, the three inequalities
`a * (s - 1) + b * (p * s - 1) ≤ q - 1`, `q / s + 1 ≤ a + b`, and `a * (s - 1) + 1 ≤ b`
are inconsistent. -/
private lemma ball_counting_contradiction {p s q a b : ℕ}
    (hp2 : 2 ≤ p) (hs3 : 3 ≤ s) (hsdvdq : s ∣ q) (hq_pos : 0 < q)
    (hI : a * (s - 1) + b * (p * s - 1) ≤ q - 1)
    (hII : q / s + 1 ≤ a + b)
    (hIII : a * (s - 1) + 1 ≤ b) : False := by
  have hps1 : 1 ≤ p * s := by nlinarith
  have hupper : a * (s - 1) * (p * s) + p * s ≤ q := by
    have h1 : (a * (s - 1) + 1) * (p * s - 1) ≤ b * (p * s - 1) :=
      Nat.mul_le_mul_right _ hIII
    have h2 : a * (s - 1) + (a * (s - 1) + 1) * (p * s - 1) =
        a * (s - 1) * (p * s) + (p * s - 1) := by
      have hsub : a * (s - 1) * (p * s - 1) + a * (s - 1) = a * (s - 1) * (p * s) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hps1]
      rw [Nat.add_mul, one_mul]; omega
    omega
  have hlower : (p - 1) * s * q + p * s ^ 2 ≤ a * (p - 1) * s ^ 2 + q := by
    have h1 : (p * s - 1) * (q / s + 1) ≤ (p * s - 1) * (a + b) :=
      Nat.mul_le_mul_left _ hII
    have hsplit : (p * s - 1) * a = a * ((p - 1) * s) + a * (s - 1) := by
      have hps : (p - 1) * s + (s - 1) = p * s - 1 := by
        have h1' : (p - 1) * s + s = p * s := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        omega
      rw [← hps, Nat.add_mul, mul_comm ((p - 1) * s) a, mul_comm (s - 1) a]
    have h2 : (p * s - 1) * (a + b) =
        a * ((p - 1) * s) + (a * (s - 1) + b * (p * s - 1)) := by
      rw [Nat.mul_add, hsplit, add_assoc, mul_comm (p * s - 1) b]
    have h3 : (p * s - 1) * (q / s + 1) ≤ a * ((p - 1) * s) + (q - 1) := by omega
    have h4 := Nat.mul_le_mul_left s h3
    have hlhs : s * ((p * s - 1) * (q / s + 1)) = (p * s - 1) * (q + s) := by
      calc s * ((p * s - 1) * (q / s + 1))
          = (p * s - 1) * (s * (q / s) + s) := by ring
        _ = (p * s - 1) * (q + s) := by rw [Nat.mul_div_cancel' hsdvdq]
    rw [hlhs] at h4
    have hlhs_add : (p * s - 1) * (q + s) + (q + s) = p * s * (q + s) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hps1]
    have hrhs_add : s * (q - 1) + s = s * q := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
    have hpq_add : (p - 1) * s * q + s * q = p * s * q := by
      rw [← Nat.add_mul, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have hstep : p * s * (q + s) ≤ s * (a * ((p - 1) * s)) + s * q + q := by
      have hdist : s * (a * ((p - 1) * s) + (q - 1)) =
          s * (a * ((p - 1) * s)) + s * (q - 1) := Nat.mul_add _ _ _
      omega
    have heq1 : p * s * (q + s) = p * s * q + p * s ^ 2 := by ring
    have heq2 : s * (a * ((p - 1) * s)) = a * (p - 1) * s ^ 2 := by ring
    omega
  have hmul1 : p * (s - 1) * ((p - 1) * s * q + p * s ^ 2) ≤
      p * (s - 1) * (a * (p - 1) * s ^ 2 + q) := Nat.mul_le_mul_left _ hlower
  have hmul2 : (p - 1) * s * (a * (s - 1) * (p * s) + p * s) ≤ (p - 1) * s * q :=
    Nat.mul_le_mul_left _ hupper
  have ha_eq : p * (s - 1) * (a * (p - 1) * s ^ 2) = (p - 1) * s * (a * (s - 1) * (p * s)) := by
    ring
  have hcomb : p * (s - 1) * ((p - 1) * s * q + p * s ^ 2) + (p - 1) * s * (p * s) ≤
      (p - 1) * s * q + p * (s - 1) * q := by
    have he1 : p * (s - 1) * (a * (p - 1) * s ^ 2 + q) =
        p * (s - 1) * (a * (p - 1) * s ^ 2) + p * (s - 1) * q := Nat.mul_add _ _ _
    have he2 : (p - 1) * s * (a * (s - 1) * (p * s) + p * s) =
        (p - 1) * s * (a * (s - 1) * (p * s)) + (p - 1) * s * (p * s) := Nat.mul_add _ _ _
    omega
  have hcoeff : (p - 1) * s + p * (s - 1) < p * (s - 1) * ((p - 1) * s) := by
    have hA : 4 ≤ p * (s - 1) := Nat.mul_le_mul hp2 (by omega : 2 ≤ s - 1)
    have hB : 3 ≤ (p - 1) * s := Nat.mul_le_mul (by omega : 1 ≤ p - 1) hs3
    nlinarith
  have hq_lt : ((p - 1) * s + p * (s - 1)) * q < (p * (s - 1) * ((p - 1) * s)) * q :=
    Nat.mul_lt_mul_of_pos_right hcoeff hq_pos
  have heq_l : (p * (s - 1) * ((p - 1) * s)) * q = p * (s - 1) * ((p - 1) * s * q) := by ring
  have heq_r : ((p - 1) * s + p * (s - 1)) * q = (p - 1) * s * q + p * (s - 1) * q := by ring
  have hdist : p * (s - 1) * ((p - 1) * s * q + p * s ^ 2) =
      p * (s - 1) * ((p - 1) * s * q) + p * (s - 1) * (p * s ^ 2) := Nat.mul_add _ _ _
  omega

/-- A value attained on every minimum-size direction through the origin must vanish. -/
private theorem eq_zero_of_mem_all_direction_images {e : ℕ} {f : F → F}
    (hmax : IsMaxDirectionPrimePow e f) (hs2 : 2 < ringChar F ^ e)
    (hlt : ringChar F ^ e < Nat.card F) (hf0 : f 0 = 0) {y : F}
    (hy : ∀ d ∈ directionSet f, lineIntersectionCount f d 0 = ringChar F ^ e →
      ∃ x, f x - d * x = y) : y = 0 := by
  classical
  let _ := Fintype.ofFinite F
  set p := ringChar F
  set s := p ^ e
  set q := Nat.card F
  have hp : p.Prime := CharP.char_is_prime F p
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h0 ↦ by simp [s, h0] at hs2
  have he : HasLineMultiplicityDvd s f := (isMaxDirectionPrimePow_iff.mp hmax).1
  by_contra hy0
  set D_exact : Finset F :=
    Finset.univ.filter fun d : F ↦ d ∈ directionSet f ∧ lineIntersectionCount f d 0 = s
  set D : Finset F := Finset.univ.filter fun d : F ↦ d ∈ directionSet f
  set D_bad : Finset F := D \ D_exact
  have hD_sub : D_exact ⊆ D := fun d hd ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2.1⟩
  set a := D_exact.card
  set b := D_bad.card
  set N := (directionSet f).ncard
  have hD_card : D.card = N := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [D]
  have hab : a + b = N := by
    rw [← hD_card, add_comm, show b + a = (D \ D_exact).card + D_exact.card from rfl,
      Finset.card_sdiff_add_card_eq_card hD_sub]
  have hbad_ge : ∀ d ∈ D_bad, p * s ≤ lineIntersectionCount f d 0 := by
    intro d hd
    have hdD : d ∈ directionSet f := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2
    have hne_s : lineIntersectionCount f d 0 ≠ s := fun heq ↦
      (Finset.mem_sdiff.mp hd).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD, heq⟩)
    set Sd : Finset F := Finset.univ.filter fun c : F ↦ 0 < lineIntersectionCount f d c
    have hconst : ∀ c ∈ Sd, lineIntersectionCount f d c = lineIntersectionCount f d 0 := by
      intro c hc
      have hpos : 0 < lineIntersectionCount f d c := (Finset.mem_filter.mp hc).2
      rw [lineIntersectionCount_def] at hpos
      obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      have hcx : c = f x - d * x := (Set.mem_ofPred_eq.mp hx).symm
      rw [hcx, ← show f 0 - d * 0 = 0 by simp [hf0]]
      exact uniform_lineIntersectionCount_of_one_lt_pow he he1 d x 0
    have hsum : ∑ c ∈ Sd, lineIntersectionCount f d c = q := by
      rw [Finset.sum_subset (Finset.subset_univ Sd)]
      · exact sum_lineIntersectionCount f d
      · intro c _ hc
        simp only [Sd, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
        exact hc
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hsum
    have hdvd_q : lineIntersectionCount f d 0 ∣ q := ⟨Sd.card, by linarith⟩
    obtain ⟨h, _, hcard⟩ := FiniteField.card F p
    have hdvd_pow : lineIntersectionCount f d 0 ∣ p ^ (h : ℕ) := by
      have hqh : q = p ^ (h : ℕ) := by
        change Nat.card F = _; rw [Nat.card_eq_fintype_card]; exact hcard
      rwa [hqh] at hdvd_q
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pow
    have hs_dvd : p ^ e ∣ p ^ t := by rw [← ht]; exact he d hdD 0
    have hle_t : e ≤ t := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hs_dvd
    have hne_t : t ≠ e := fun hte ↦ hne_s (ht.trans (congrArg (p ^ ·) hte))
    have hdvd_ps : p * s ∣ lineIntersectionCount f d 0 := by
      rw [ht, show p * s = p ^ (e + 1) by rw [pow_succ']]
      exact pow_dvd_pow p (by omega)
    have hpos : 0 < lineIntersectionCount f d 0 := by
      rw [lineIntersectionCount_def]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨0, by simp [hf0]⟩
    exact Nat.le_of_dvd hpos hdvd_ps
  have hI : a * (s - 1) + b * (p * s - 1) ≤ q - 1 := by
    let fib : F → Finset F := fun d ↦
      ((Finset.univ : Finset F).erase 0).filter fun x : F ↦ f x - d * x = 0
    have hdisj : Set.PairwiseDisjoint (↑D : Set F) fib := by
      intro d₁ _ d₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hx₁).1).1
        have h1 : f x - d₁ * x = 0 := (Finset.mem_filter.mp hx₁).2
        have h2 : f x - d₂ * x = 0 := (Finset.mem_filter.mp hx₂).2
        have hsub : (d₁ - d₂) * x = 0 := by linear_combination -h1 + h2
        exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hx0))
    have hfib_card : ∀ d : F, (fib d).card + 1 = lineIntersectionCount f d 0 := by
      intro d
      have hset : (insert (0 : F) (fib d) : Finset F) =
          Finset.univ.filter (fun x : F ↦ f x - d * x = 0) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, true_and, fib]
        by_cases hx : x = 0
        · subst hx; simp [hf0]
        · simp [hx]
      rw [← Finset.card_insert_of_notMem (by simp [fib] : (0 : F) ∉ fib d), hset,
        lineIntersectionCount_def, ← Set.ncard_coe_finset]
      congr 1; ext x; simp
    have hbi_le : (D.biUnion fib).card ≤ q - 1 := by
      have hsub : D.biUnion fib ⊆ (Finset.univ : Finset F).erase 0 := fun x hx ↦ by
        rcases Finset.mem_biUnion.mp hx with ⟨d, _, hxd⟩; exact (Finset.mem_filter.mp hxd).1
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card] at hle
    rw [Finset.card_biUnion hdisj] at hbi_le
    have hsplit : ∑ d ∈ D, (fib d).card =
        ∑ d ∈ D_exact, (fib d).card + ∑ d ∈ D_bad, (fib d).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hD_sub]
    have h1 : a * (s - 1) ≤ ∑ d ∈ D_exact, (fib d).card := by
      calc a * (s - 1) = ∑ _d ∈ D_exact, (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ d ∈ D_exact, (fib d).card := Finset.sum_le_sum fun d hd ↦ by
            have hc := hfib_card d; have hkd := (Finset.mem_filter.mp hd).2.2; omega
    have h2 : b * (p * s - 1) ≤ ∑ d ∈ D_bad, (fib d).card := by
      calc b * (p * s - 1) = ∑ _d ∈ D_bad, (p * s - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ d ∈ D_bad, (fib d).card := Finset.sum_le_sum fun d hd ↦ by
            have hc := hfib_card d; have hge := hbad_ge d hd; omega
    omega
  have hII : q / s + 1 ≤ a + b := by
    rw [hab]
    exact (exists_dir_exact_lineSize_and_lower_bound hmax he1 hlt).2
  have hIII : a * (s - 1) + 1 ≤ b := by
    have hsum_y : ∑ d : F, lineIntersectionCount f d y = q - 1 := by
      have hterm : ∀ d : F, lineIntersectionCount f d y =
          (((Finset.univ : Finset F).erase 0).filter fun x : F ↦ f x - d * x = y).card := by
        intro d
        rw [lineIntersectionCount_def, ← Set.ncard_coe_finset]
        congr 1; ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, and_true, iff_and_self]
        intro h hx0
        subst hx0
        rw [hf0, mul_zero, sub_zero] at h
        exact hy0 h.symm
      simp_rw [hterm]
      rw [← Finset.card_biUnion]
      · have huniv : Finset.univ.biUnion
            (fun d : F ↦ ((Finset.univ : Finset F).erase 0).filter
              fun x : F ↦ f x - d * x = y) = (Finset.univ : Finset F).erase 0 := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
            Finset.mem_erase, and_true]
          constructor
          · rintro ⟨_, hx, _⟩; exact hx
          · intro hx
            refine ⟨(f x - y) / x, hx, ?_⟩
            rw [div_mul_cancel₀ _ hx]; ring
        rw [huniv, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ← Nat.card_eq_fintype_card]
      · intro d₁ _ d₂ _ hne
        exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hx₁).1).1
          have h1 : f x - d₁ * x = y := (Finset.mem_filter.mp hx₁).2
          have h2 : f x - d₂ * x = y := (Finset.mem_filter.mp hx₂).2
          have hsub : (d₁ - d₂) * x = 0 := by linear_combination -h1 + h2
          exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hx0))
    set Dc : Finset F := Finset.univ \ D
    have hdisj_ex_c : Disjoint D_exact Dc :=
      Finset.disjoint_left.mpr fun d hd hdc ↦ (Finset.mem_sdiff.mp hdc).2 (hD_sub hd)
    have hle_sum : ∑ d ∈ D_exact, lineIntersectionCount f d y +
        ∑ d ∈ Dc, lineIntersectionCount f d y ≤ ∑ d : F, lineIntersectionCount f d y := by
      rw [← Finset.sum_union hdisj_ex_c]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hsum_ex : ∑ d ∈ D_exact, lineIntersectionCount f d y = a * s := by
      have hterm : ∀ d ∈ D_exact, lineIntersectionCount f d y = s := by
        intro d hd
        obtain ⟨x, hx⟩ := hy d (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2
        rw [← hx, ← (Finset.mem_filter.mp hd).2.2, ← show f 0 - d * 0 = 0 by simp [hf0]]
        exact uniform_lineIntersectionCount_of_one_lt_pow he he1 d x 0
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hsum_c : ∑ d ∈ Dc, lineIntersectionCount f d y = q - (a + b) := by
      have hterm : ∀ d ∈ Dc, lineIntersectionCount f d y = 1 := by
        intro d hd
        have hnotD : d ∉ directionSet f := fun hmem ↦
          (Finset.mem_sdiff.mp hd).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        exact lineIntersectionCount_eq_one_of_notMem_directionSet hnotD y
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← Nat.card_eq_fintype_card,
        hD_card, ← hab]
    have hNq : a + b ≤ q := by
      rw [hab, ← hD_card]
      calc D.card ≤ (Finset.univ : Finset F).card := Finset.card_le_univ D
        _ = q := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [hsum_y, hsum_ex, hsum_c] at hle_sum
    have has_eq : a * (s - 1) + a = a * s := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s)]
    omega
  exact ball_counting_contradiction hp.two_le (by omega)
    (hasLineMultiplicityDvd_dvd_natCard he) Nat.card_pos hI hII hIII

/-- **Ball (2003) Subfield-Linearity Theorem**: let `f : F → F` be a function on a finite field `F`
with `f 0 = 0`, and let `e` be the maximal prime-power exponent satisfying
`IsMaxDirectionPrimePow e f`. If `2 < ringChar F ^ e`, then there exists a subfield
`K : Subfield F` of cardinality `ringChar F ^ e` such that `IsSubfieldLinearGraph K f`
(equivalently, the graph `{(x, f x) | x : F}` is a `K`-subspace of `F × F`). -/
theorem isSubfieldLinearGraph_of_two_lt_maxDirectionPrimePow {e : ℕ} {f : F → F}
    (hmax : IsMaxDirectionPrimePow e f) (hs2 : 2 < ringChar F ^ e) (hf0 : f 0 = 0) :
    ∃ K : Subfield F, Nat.card K = ringChar F ^ e ∧ IsSubfieldLinearGraph K f := by
  classical
  let _ := Fintype.ofFinite F
  set p := ringChar F; set s := p ^ e; set q := Nat.card F
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h0 ↦ by simp [s, h0] at hs2
  have hs_le_q : s ≤ q := hasLineMultiplicityDvd_le_natCard (isMaxDirectionPrimePow_iff.mp hmax).1
  by_cases hsq : s = q
  · have hq_dvd : HasLineMultiplicityDvd q f := hsq ▸ (isMaxDirectionPrimePow_iff.mp hmax).1
    obtain ⟨d, c, hf⟩ := (hasLineMultiplicityDvd_natCard_iff_exists_affine f).mp hq_dvd
    have hc0 : c = 0 := by have h0 := hf 0; rw [hf0, mul_zero, zero_add] at h0; exact h0.symm
    refine ⟨⊤, ?_, ?_, ?_⟩
    · have heq : (⊤ : Subfield F) ≃ F :=
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, trivial⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq]; exact hsq.symm
    · intro x y; rw [hf (x + y), hf x, hf y, hc0]; ring
    · intro k _ x; rw [hf (k * x), hf x, hc0]; ring
  have hlt : s < q := lt_of_le_of_ne hs_le_q hsq
  have he : HasLineMultiplicityDvd s f := (isMaxDirectionPrimePow_iff.mp hmax).1
  obtain ⟨⟨d₀, _, hkd₀⟩, _⟩ := exists_dir_exact_lineSize_and_lower_bound hmax he1 hlt
  rw [hf0] at hkd₀
  obtain ⟨⟨K, hKcard⟩, _, _, _, _, _⟩ :=
    exists_linearized_image_poly hmax hs2 hlt hf0 hkd₀
  have hK_pow : ∀ c ∈ K, c ^ s = c := by
    intro c hc
    let _ := Fintype.ofFinite K
    have hKc : Fintype.card K = s := by rw [← Nat.card_eq_fintype_card]; exact hKcard
    let kc : K := ⟨c, hc⟩
    have hpow : kc ^ Fintype.card K = kc := FiniteField.pow_card kc
    rw [hKc] at hpow
    exact congrArg Subtype.val hpow
  set D_exact : Finset F :=
    Finset.univ.filter fun d : F ↦ d ∈ directionSet f ∧ lineIntersectionCount f d 0 = s
  have hU_exists : ∀ d ∈ D_exact, ∃ u : Polynomial F,
      (∀ a b : F, u.eval (a + b) = u.eval a + u.eval b) ∧
      (∀ c ∈ K, ∀ x : F, u.eval (c * x) = c * u.eval x) ∧
      (∀ c : F, u.eval c = 0 ↔ ∃ x : F, f x - d * x = c) := by
    intro d hd
    have hmem := (Finset.mem_filter.mp hd).2
    obtain ⟨_, u, _, hadd, hsmul, heval⟩ :=
      exists_linearized_image_poly hmax hs2 hlt hf0 hmem.2
    exact ⟨u, hadd, fun c hc x ↦ hsmul c (hK_pow c hc) x, heval⟩
  choose u hu_add hu_smul hu_eval using hU_exists
  let W : Submodule K (F × F) := {
    carrier := {P : F × F | ∀ d (hd : d ∈ D_exact), (u d hd).eval (P.2 - d * P.1) = 0}
    zero_mem' := fun d hd ↦ by
      change (u d hd).eval (0 - d * 0) = 0
      rw [mul_zero, sub_zero, hu_eval d hd 0]
      exact ⟨0, by simp [hf0]⟩
    add_mem' := fun {P₁ P₂} h₁ h₂ d hd ↦ by
      change (u d hd).eval ((P₁.2 + P₂.2) - d * (P₁.1 + P₂.1)) = 0
      have hre : (P₁.2 + P₂.2) - d * (P₁.1 + P₂.1) = (P₁.2 - d * P₁.1) + (P₂.2 - d * P₂.1) := by
        ring
      rw [hre, hu_add d hd, h₁ d hd, h₂ d hd, add_zero]
    smul_mem' := fun c {P} hP d hd ↦ by
      change (u d hd).eval (c.val * P.2 - d * (c.val * P.1)) = 0
      have hre : c.val * P.2 - d * (c.val * P.1) = c.val * (P.2 - d * P.1) := by ring
      rw [hre, hu_smul d hd c.val c.property, hP d hd, mul_zero]
  }
  have hG_sub_W : ∀ x : F, (x, f x) ∈ W := fun x d hd ↦
    (hu_eval d hd (f x - d * x)).mpr ⟨x, rfl⟩
  have hW_vert : ∀ y : F, (0, y) ∈ W → y = 0 := by
    intro y hyW
    apply eq_zero_of_mem_all_direction_images hmax hs2 hlt hf0
    intro d hd hsize
    have hd' : d ∈ D_exact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hsize⟩
    apply (hu_eval d hd' y).mp
    simpa using hyW d hd'
  have hW_eq_G : (W : Set (F × F)) = {P : F × F | P.2 = f P.1} := by
    ext ⟨x, y⟩
    constructor
    · intro hxy
      have hsub : (0, y - f x) ∈ W := by
        have h1 := W.sub_mem hxy (hG_sub_W x)
        simpa using h1
      exact sub_eq_zero.mp (hW_vert (y - f x) hsub)
    · intro hxy
      change y = f x at hxy
      rw [hxy]
      exact hG_sub_W x
  exact ⟨K, hKcard, (isSubfieldLinearGraph_iff_exists_submodule K f).mpr ⟨W, hW_eq_G⟩⟩

/-- **The BBBSSz (1999) + Ball (2003) Direction Theorem**: let `F` be a finite field of
characteristic `p = ringChar F`, cardinality `q = Nat.card F`, and prime-field degree
`h = Module.finrank (ZMod p) F`. Let `f : F → F` be any function, let `N = (directionSet f).ncard`,
and let `e : ℕ` be the unique maximal exponent with `IsMaxDirectionPrimePow e f` (writing
`s = p ^ e`). Then one of the following three mutually exclusive cases holds:
1. `s = 1`, `q + 3 ≤ 2 * N`, and `N ≤ q + 1`;
2. `e ∣ h`, `1 < s`, `s < q`, `q / s + 1 ≤ N`, and `(s - 1) * N ≤ q - 1`;
3. `s = q` and `N = 1`. -/
theorem directionSet_trichotomy [Algebra (ZMod (ringChar F)) F] {e : ℕ} {f : F → F}
    (hmax : IsMaxDirectionPrimePow e f) :
    (ringChar F ^ e = 1 ∧ Nat.card F + 3 ≤ 2 * (directionSet f).ncard ∧
        (directionSet f).ncard ≤ Nat.card F + 1) ∨
      (e ∣ Module.finrank (ZMod (ringChar F)) F ∧ 1 < ringChar F ^ e ∧
        ringChar F ^ e < Nat.card F ∧
        Nat.card F / ringChar F ^ e + 1 ≤ (directionSet f).ncard ∧
        (ringChar F ^ e - 1) * (directionSet f).ncard ≤ Nat.card F - 1) ∨
      (ringChar F ^ e = Nat.card F ∧ (directionSet f).ncard = 1) := by
  classical
  let _ := Fintype.ofFinite F
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hN_le_q : (directionSet f).ncard ≤ Nat.card F := by
    have := Set.ncard_le_ncard (Set.subset_univ (directionSet f)) (Set.toFinite _)
    rwa [Set.ncard_univ] at this
  have he : HasLineMultiplicityDvd (ringChar F ^ e) f := (isMaxDirectionPrimePow_iff.mp hmax).1
  have hs_le_q : ringChar F ^ e ≤ Nat.card F := hasLineMultiplicityDvd_le_natCard he
  by_cases he0 : e = 0
  · subst he0
    left
    exact ⟨pow_zero (ringChar F), case_s_eq_one_bound hmax, by omega⟩
  · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
    have hs_gt1 : 1 < ringChar F ^ e := one_lt_pow₀ hp.one_lt he0
    by_cases hsq : ringChar F ^ e = Nat.card F
    · right; right
      have hq_dvd : HasLineMultiplicityDvd (Nat.card F) f := hsq ▸ he
      exact ⟨hsq, (hasLineMultiplicityDvd_natCard_iff_ncard_eq_one f).mp hq_dvd⟩
    · right; left
      have hlt : ringChar F ^ e < Nat.card F := lt_of_le_of_ne hs_le_q hsq
      have hlow : Nat.card F / ringChar F ^ e + 1 ≤ (directionSet f).ncard :=
        (exists_dir_exact_lineSize_and_lower_bound hmax he1 hlt).2
      have hup : (ringChar F ^ e - 1) * (directionSet f).ncard ≤ Nat.card F - 1 :=
        upper_bound_of_one_lt_pow he (by omega)
      have he_dvd : e ∣ Module.finrank (ZMod (ringChar F)) F := by
        by_cases hs2 : 2 < ringChar F ^ e
        · let g : F → F := fun x ↦ f x - f 0
          have hmax_g : IsMaxDirectionPrimePow e g := by
            have := (isMaxDirectionPrimePow_affine (a := (1 : F)) one_ne_zero 0 (-f 0)
              (e := e) (f := f)).mpr hmax
            simpa [g, sub_eq_add_neg] using this
          obtain ⟨K, hKcard, _⟩ :=
            isSubfieldLinearGraph_of_two_lt_maxDirectionPrimePow hmax_g hs2 (sub_self (f 0))
          have hq_eq : Nat.card F = ringChar F ^ Module.finrank (ZMod (ringChar F)) F :=
            natCard_eq_ringChar_pow_finrank
          have hpow : (ringChar F ^ e) ^ Module.finrank K F = Nat.card F := by
            rw [← hKcard, ← Module.natCard_eq_pow_finrank (K := K) (V := F)]
          rw [hq_eq, ← pow_mul] at hpow
          exact ⟨Module.finrank K F, (Nat.pow_right_injective hp.two_le hpow).symm⟩
        · have he_eq1 : e = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ e := by omega
            have h4 : 4 ≤ ringChar F ^ e := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ ringChar F ^ 2 := Nat.pow_le_pow_left hp.two_le 2
                _ ≤ ringChar F ^ e := Nat.pow_le_pow_right hp.pos hge2
            omega
          rw [he_eq1]
          exact one_dvd _
      exact ⟨he_dvd, hs_gt1, hlt, hlow, hup⟩

end MainTheorems

end FiniteField
