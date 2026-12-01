/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.SimultaneousPaddedFactors
public import LeanPool.BurnsideX.Proof.Turns.SharedFirstTriangle
public import LeanPool.BurnsideX.Proof.Turns.SharedTriangleOutputs
public import LeanPool.BurnsideX.Proof.Turns.ComplementReduced
public import LeanPool.BurnsideX.ART.Turns.ComplementLength

/-! # The common first triangle of turns at nested periodic occurrences -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- In the interior range needed for occurrence transport, two maximal
occurrences with the same left endpoint and period have turn diagrams with
one first correcting triangle. Their retained complement middles have a
common prefix losing fewer than thirty periods from the shorter complement.
All factors, triangles and the aligned period at the common cut are
constructed from the preceding rank. -/
theorem exists_prefix_rank_turns (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (A : Bool → FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hA : ∀ t, A t ∈ canonicalWords n (r - 1))
    (L : List (Fin m × Bool)) (u R : Bool → List (Fin m × Bool))
    (hmax : ∀ t, IsMaximalRankOccurrence n r (A t) L (u t) (R t))
    (K : Bool → ℕ) (hu : ∀ t, u t <+: (List.replicate (K t) a.toWord).flatten)
    (hprefix : u false <+: u true)
    (hlo : ∀ t, 16 * a.toWord.length ≤ (u t).length)
    (hhi : ∀ t, (u t).length ≤ (n - 46) * a.toWord.length) :
    ∃ B : Bool → FreeGroup (Fin m), ∃ p d₁ d₂ d₃ : FreeGroup (Fin m),
    ∃ q e₁ e₂ e₃ : Bool → FreeGroup (Fin m), ∃ v' : Bool → List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧ L = p.toWord ++ d₁.toWord ∧
      (∀ t, IsRankTurn n r (A t) (B t) ∧
        B t = rankCanonicalForm n (r - 1)
          (FreeGroup.mk L * ((a ^ n)⁻¹ * FreeGroup.mk (u t)) * FreeGroup.mk (R t)) ∧
        IsCanonicalTriangle n (r - 1) (e₁ t) (e₂ t) (e₃ t) ∧ v' t ≠ [] ∧
        R t = (e₂ t).toWord ++ (q t).toWord ∧
        ((a ^ n)⁻¹ * FreeGroup.mk (u t)).toWord = d₂.toWord ++ v' t ++ (e₁ t).toWord ∧
        (B t).toWord = p.toWord ++ d₃.toWord ++ v' t ++ (e₃ t).toWord ++ (q t).toWord ∧
        ((a ^ n)⁻¹ * FreeGroup.mk (u t)).toWord.length < (v' t).length + 30 * a.toWord.length) ∧
      ∃ x : List (Fin m × Bool), ∃ b : FreeGroup (Fin m),
        b ^ n ∈ relators n r ∧ b.toWord.length = a.toWord.length ∧
        x <+: (List.replicate n b.toWord).flatten ∧ 16 * a.toWord.length ≤ x.length ∧
        (∀ t, x <+: v' t) ∧
        min (((a ^ n)⁻¹ * FreeGroup.mk (u false)).toWord.length)
          (((a ^ n)⁻¹ * FreeGroup.mk (u true)).toWord.length) <
            x.length + 30 * a.toWord.length := by
  have haprop := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  have hane : a.toWord ≠ [] := fun h => haprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr hane
  have hremainder (t : Bool) : ∃ k : ℕ, ∃ b : List (Fin m × Bool),
      b <+: a.toWord ∧ b.length < a.toWord.length ∧
      u t = (List.replicate k a.toWord).flatten ++ b :=
    PowerRemainder.exists_of_prefix_power a.toWord (u t) hane (K t) (hu t)
  choose k b hb hbshort hdecomp using hremainder
  have hlen (t : Bool) : (u t).length = k t * a.toWord.length + (b t).length := by
    rw [hdecomp t, List.length_append, PowerRemainder.length_flatten_replicate]
  have hk (t : Bool) : 15 ≤ k t := by
    have hlow := hlo t
    have hrem := hbshort t
    have hlength := hlen t
    by_contra hsmall
    have hmul := Nat.mul_le_mul_right a.toWord.length (show k t ≤ 14 by omega)
    omega
  have hsize (t : Bool) : (u t).length ≤ n * a.toWord.length :=
    (hhi t).trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 46))
  have hkn (t : Bool) : k t ≤ n := by
    have hlength := hlen t
    have hupper := hsize t
    exact le_of_mul_le_mul_right (by omega : k t * a.toWord.length ≤ n * a.toWord.length) hapos
  have hkorder : k false ≤ k true := by
    rw [← PowerRemainder.quotient_eq_of_decomposition a.toWord (u false) (b false) hane
      (k false) (hbshort false) (hdecomp false),
      ← PowerRemainder.quotient_eq_of_decomposition a.toWord (u true) (b true) hane
        (k true) (hbshort true) (hdecomp true)]
    exact Nat.div_le_div_right hprefix.length_le
  let v := fun t => (a ^ n)⁻¹ * FreeGroup.mk (u t)
  have hcomp (t : Bool) := complement_prefix_and_length a haprop.2 n (u t) (K t)
    (hu t) (hsize t) (v t) rfl
  have hvlong (t : Bool) : 46 * a.toWord.length ≤ (v t).toWord.length := by
    have hsum := (hcomp t).2
    have hupper := hhi t
    have hsplit : (n - 46) * a.toWord.length + 46 * a.toWord.length = n * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 46 ≤ n)]
    omega
  have hvne (t : Bool) : v t ≠ 1 := by
    intro heq
    have hlong := hvlong t
    rw [heq, FreeGroup.toWord_one, List.length_nil] at hlong
    have hpos := Nat.mul_pos (by omega : 0 < 46) hapos
    omega
  have hred (t : Bool) : FreeGroup.IsReduced (L ++ (v t).toWord ++ R t) :=
    (hmax t).isReduced_complement m n hm hn hbound r hprev (A t) L (u t) (R t)
      a ha (k t) (b t) (hb t) (hdecomp t) (v t) rfl (hvne t)
  have hword (t : Bool) :
      (A t).toWord = L ++ (List.replicate (k t) a.toWord).flatten ++ b t ++ R t := by
    simpa only [hdecomp t, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r (A t) L (u t) (R t)).mp (hmax t)).2.1
  obtain ⟨Y, X, Z₁, Z₂, Z₃, hZ₁, _, hword₁, hfactors⟩ :=
    exists_simultaneous_canonical_padded_turn_factors m n hm hn hbound r hr hprev
      a A ha hA L b R hb k 30 hk (fun t => by have := hkn t; omega) (by omega) hword
  have hZ₂ (t : Bool) := (hfactors t).1
  have hZ₃ (t : Bool) := (hfactors t).2.1
  have hword₂ (t : Bool) := (hfactors t).2.2.2.2.2.1
  have hword₃ (t : Bool) := (hfactors t).2.2.2.2.2.2.1
  have hnormalize (t : Bool) := (hfactors t).2.2.2.2.2.2.2
  obtain ⟨p, d₁, d₂, d₃, W, hD, hL, _, hfirst⟩ :=
    exists_shared_first_turn_triangle m n hm hn hbound r hr hprev
      a (A true) Z₁ X Y Z₂ ha L (u true) (R true) (hmax true) (K true) (hu true)
      hZ₁ hZ₂ 30 k (by omega) (hkn true) hkorder hword₁ hword₂
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    rw [inv_pow]
    exact relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hdperiod : d₂.toWord <:+:
      (List.replicate (30 + n - k true) (a⁻¹).toWord).flatten := by
    rw [(hfirst true).1]
    exact List.infix_append_left
  have hdshort : d₂.toWord.length < 15 * a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using
      rank_fractional_infix_length_lt_of_powerFreeModulo m n hm hn hbound r hr hprev
        a⁻¹ d₂ hainv 15 (30 + n - k true) hD.free.2.1 d₂.toWord
          (List.infix_refl _) hdperiod
  let T := fun t => FreeGroup.invRev (b t) ++
    (List.replicate 30 (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord
  have hrem (t : Bool) := complement_word_append_inverse_remainder a haprop.2 n (k t)
    (hkn t) (b t) (u t) (hb t) (hdecomp t) (hsize t) (v t) rfl
  have hrawcap (t : Bool) : (v t).toWord ++ T t = d₂.toWord ++ W t ++ (Y⁻¹).toWord := by
    calc
      _ = ((v t).toWord ++ FreeGroup.invRev (b t)) ++
          (List.replicate 30 (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord := by
        simp only [T, List.append_assoc]
      _ = (List.replicate (n - k t) (a⁻¹).toWord).flatten ++
          (List.replicate 30 (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord := by rw [hrem t]
      _ = (List.replicate (30 + n - k t) (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord := by
        rw [← List.flatten_append, ← List.replicate_add,
          show n - k t + 30 = 30 + n - k t by have := hkn t; omega]
      _ = _ := by rw [(hfirst t).1]
  have hcut (t : Bool) : ∃ middle : List (Fin m × Bool),
      (v t).toWord = d₂.toWord ++ middle ∧ W t ++ (Y⁻¹).toWord = middle ++ T t := by
    have hdpre : d₂.toWord <+: (v t).toWord ++ T t :=
      ⟨W t ++ (Y⁻¹).toWord, by simpa only [List.append_assoc] using (hrawcap t).symm⟩
    have hdv : d₂.toWord <+: (v t).toWord :=
      List.prefix_of_prefix_length_le hdpre ⟨T t, rfl⟩ (by have := hvlong t; omega)
    obtain ⟨middle, hmiddle⟩ := hdv
    refine ⟨middle, hmiddle.symm, ?_⟩
    apply List.append_cancel_left (as := d₂.toWord)
    simpa only [← hmiddle, List.append_assoc] using (hrawcap t).symm
  choose middle hmiddle hseam using hcut
  let F := fun t => rankCanonicalForm n (r - 1) (Z₁ * Z₂ t)
  have hFword (t : Bool) : (F t).toWord =
      (p.toWord ++ d₃.toWord ++ middle t) ++ T t := by
    calc
      _ = p.toWord ++ d₃.toWord ++ (W t ++ (Y⁻¹).toWord) := by
        simpa only [F, List.append_assoc] using (hfirst t).2.1
      _ = _ := by rw [hseam t]; simp only [List.append_assoc]
  have hZ₃word (t : Bool) : (Z₃ t).toWord = FreeGroup.invRev (T t) ++ R t := by
    simpa only [T, FreeGroup.invRev_append, invRev_flatten_replicate,
      FreeGroup.toWord_inv, FreeGroup.invRev_invRev, List.append_assoc] using hword₃ t
  have hredRight (t : Bool) : FreeGroup.IsReduced ((v t).toWord ++ R t) := by
    apply (hred t).infix
    exact ⟨L, [], by simp only [List.append_nil, List.append_assoc]⟩
  obtain ⟨q, e₁, e₂, e₃, v', houtputs, x, c, hc, hclen, hxperiod, hxlong, hx, hbudget⟩ :=
    exists_shared_prefix_after_two_triangle_outputs m n hm hn hbound r hr hprev
      a⁻¹ p d₁ d₂ d₃ hainv hD F Z₃
      (fun t => rankCanonicalForm_mem (hprev (r - 1) le_rfl) _) hZ₃
      L R (fun t => (v t).toWord) middle T n hL hmiddle hFword hZ₃word hredRight
      (fun t => (hcomp t).1)
      (fun t => by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hvlong t)
  let B := fun t => rankCanonicalForm n (r - 1) (FreeGroup.mk L * v t * FreeGroup.mk (R t))
  have hB (t : Bool) : rankCanonicalForm n (r - 1) (F t * Z₃ t) = B t := by
    simpa only [F, B, v, rankCanonicalForm_mul_left (hprev (r - 1) le_rfl), hdecomp t]
      using hnormalize t
  refine ⟨B, p, d₁, d₂, d₃, q, e₁, e₂, e₃, v', hD, hL, ?_, x, c, hc, ?_, hxperiod, ?_, hx, ?_⟩
  · intro t
    have hturn : IsRankTurn n r (A t) (B t) := by
      apply (isRankTurn_iff n r (A t) (B t)).mpr
      refine ⟨hA t, L, u t, R t, a, K t, hmax t, ha, hu t, ?_⟩
      simp only [B, v, mul_assoc]
    have hv'long : 16 * a.toWord.length ≤ (v' t).length := by
      have hlong := hxlong
      have hlen := (hx t).length_le
      simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlong.trans hlen
    have hv'ne : v' t ≠ [] := by
      intro heq
      rw [heq, List.length_nil] at hv'long
      have hpos := Nat.mul_pos (by omega : 0 < 16) hapos
      omega
    refine ⟨hturn, rfl, (houtputs t).1, hv'ne, (houtputs t).2.1, (houtputs t).2.2.1, ?_, ?_⟩
    · simpa only [hB t] using (houtputs t).2.2.2.1
    · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using (houtputs t).2.2.2.2
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hclen
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hxlong
  · simpa only [v, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hbudget

end BurnsideX.Proof
