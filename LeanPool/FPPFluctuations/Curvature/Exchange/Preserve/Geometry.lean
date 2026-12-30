/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii

/-! Midpoint bounds and the alignment of the exchange windows with dyadic shell endpoints. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

/-- Layer edges have midpoints strictly between their two cuts. -/
theorem preserve_midpoint_in_layer {L : ℕ} (hL : 0 < L) {i : ℤ} {e : Edge 1}
    (he : InLayer L i e) :
    (i : ℝ) * L < (edgeMidpoint e).1 ∧ (edgeMidpoint e).1 < (i + 1 : ℝ) * L := by
  have hs := (inLayer_iff_mem_stripEdgeSet hL i e).mp he
  obtain ⟨e, heMem⟩ := e
  induction e using Sym2.ind with
  | mk u v =>
    have hu := hs.1 u (Sym2.mem_mk_left _ _)
    have hv := hs.1 v (Sym2.mem_mk_right _ _)
    have hsum (c : ℤ) (hc : c ∈ ({i * L, (i + 1) * L} : Set ℤ))
        (huv : u.1 + v.1 = c + c) (hu' : u.1 ≤ c ∧ v.1 ≤ c ∨ c ≤ u.1 ∧ c ≤ v.1) :
        False := by
      apply hs.2
      refine ⟨c, hc, fun x hx => ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> omega
    have hlo : i * L + i * L < u.1 + v.1 := by
      by_contra! h
      exact hsum _ (Or.inl rfl) (by omega) (Or.inr ⟨hu.1, hv.1⟩)
    have hhi : u.1 + v.1 < (i + 1) * L + (i + 1) * L := by
      by_contra! h
      exact hsum _ (Or.inr rfl) (by omega) (Or.inl ⟨hu.2, hv.2⟩)
    have hlo' : (((i * L : ℤ) + i * L : ℤ) : ℝ) < ((u.1 + v.1 : ℤ) : ℝ) := by
      exact_mod_cast hlo
    have hhi' : ((u.1 + v.1 : ℤ) : ℝ) < ((((i + 1) * L : ℤ) + (i + 1) * L : ℤ) : ℝ) := by
      exact_mod_cast hhi
    change _ < ((u.1 + v.1 : ℤ) : ℝ) / 2 ∧ ((u.1 + v.1 : ℤ) : ℝ) / 2 < _
    push_cast at hlo' hhi' ⊢
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩

/-- Bounds for a band of layers in horizontal coordinates relative to the site's cut. -/
theorem preserve_midpoint_in_band {L d : ℕ} (hL : 0 < L) {o : Site} {I : ℤ × ℤ}
    {e : Edge 1} (he : e ∈ layerBand L ((o.1 : ℤ) + I.1) ((o.1 : ℤ) + I.2)) :
    (I.1 : ℝ) * L < (edgeMidpoint e).1 - ((siteVertex L d o).1 : ℝ) ∧
    (edgeMidpoint e).1 - ((siteVertex L d o).1 : ℝ) < (I.2 : ℝ) * L := by
  obtain ⟨hn, hlo, hhi⟩ := he
  have hm := preserve_midpoint_in_layer hL (i := layerOf L e) ⟨hn, rfl⟩
  have hlo' : (o.1 : ℝ) + (I.1 : ℝ) ≤ (layerOf L e : ℝ) := by exact_mod_cast hlo
  have hhi' : (layerOf L e : ℝ) + 1 ≤ (o.1 : ℝ) + (I.2 : ℝ) := by
    exact_mod_cast (show layerOf L e + 1 ≤ (o.1 : ℤ) + I.2 by omega)
  simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
  exact ⟨by linarith only [hm.1, mul_le_mul_of_nonneg_right hlo' (Nat.cast_nonneg L)],
    by linarith only [hm.2, mul_le_mul_of_nonneg_right hhi' (Nat.cast_nonneg L)]⟩

/-- The horizontal coordinates of the change belong to the closed annulus. -/
theorem preserve_change_time {t r W D : ℝ} {o : Vertex 1} {c : RCoord}
    (hc : c ∈ changeRegion t r W D o) :
    r / 2 ≤ |(edgeMidpoint c.2).1 - (o.1 : ℝ)| ∧
      |(edgeMidpoint c.2).1 - (o.1 : ℝ)| ≤ 2 * r := by
  simp only [changeRegion, mem_union, primarySlab, mem_ofPred_eq] at hc
  rcases hc with ((⟨_, hl, hh, _⟩ | ⟨_, hl, hh, _⟩) | ⟨_, hl, hh, _⟩) | ⟨_, hl, hh, _⟩
  all_goals
    refine ⟨le_abs.mpr ?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

private theorem preserve_fourShells_eq {L r a : ℕ} (hL : 0 < L) (hr : r = 2 ^ (a + 1) * L) :
    fourShells L r = {(-((2 : ℤ) ^ (a + 2)), -((2 : ℤ) ^ (a + 1))),
      (-((2 : ℤ) ^ (a + 1)), -((2 : ℤ) ^ a)), ((2 : ℤ) ^ a, (2 : ℤ) ^ (a + 1)),
      ((2 : ℤ) ^ (a + 1), (2 : ℤ) ^ (a + 2))} := by
  have hdiv : r / L = 2 ^ (a + 1) := by rw [hr, Nat.mul_div_cancel _ hL]
  have hdiv₂ : r / (2 * L) = 2 ^ a := by
    rw [hr, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
  have hdivZ : (r : ℤ) / (L : ℤ) = 2 ^ (a + 1) := by exact_mod_cast hdiv
  simp only [fourShells, hdiv, hdiv₂, hdivZ, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : ℤ) ^ (a + 2) = 2 * 2 ^ (a + 1) by rw [pow_succ, mul_comm]]

private theorem preserve_shell_position {K j : ℕ} {I : ℤ × ℤ}
    (hI : I ∈ shellIntervals K) :
    let q : ℤ := 2 ^ j
    (-q ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ q) ∨ I.2 ≤ -q ∨ q ≤ I.1 := by
  dsimp only
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  have hp (i : ℕ) : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by decide)
  have hm {i j : ℕ} (h : i ≤ j) : (2 : ℤ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by decide) h
  rcases hI with ((rfl | rfl) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
  · exact Or.inl ⟨by have := hp j; omega, by decide, hp j⟩
  · exact Or.inl ⟨by have := hp j; omega, by decide, by have := hp j; omega⟩
  · by_cases hi : i < j
    · exact Or.inl ⟨by have := hp j; have := hp i; omega, hm (by omega), hm hi⟩
    · exact Or.inr (Or.inr (hm (by omega)))
  · by_cases hi : i < j
    · exact Or.inl ⟨neg_le_neg (hm hi), neg_le_neg (hm (by omega)),
        by have := hp j; have := hp i; omega⟩
    · exact Or.inr (Or.inl (neg_le_neg (hm (by omega))))

/-- An exterior shell lies entirely on one side of the aligned hole. -/
theorem preserve_outer_shell {L K j : ℕ} {h r : ℝ} {I : ℤ × ℤ}
    (hI : I ∈ shellIntervals K) (hq : (2 : ℝ) ^ j * L = h * r)
    (hOut : ¬ InHole L h r I) :
    (I.2 : ℝ) * L ≤ -(h * r) ∨ h * r ≤ (I.1 : ℝ) * L := by
  have hl : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rcases preserve_shell_position (j := j) hI with ⟨ha, hab, hb⟩ | hlft | hrgt
  · have ha' : -((2 : ℝ) ^ j) ≤ (I.1 : ℝ) := by exact_mod_cast ha
    have hb' : (I.2 : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hb
    have hab' : (I.1 : ℝ) ≤ (I.2 : ℝ) := by exact_mod_cast hab
    exfalso
    apply hOut
    constructor
    · rw [← hq]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ha', hab'.trans hb'⟩) hl
    · rw [← hq]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ha'.trans hab', hb'⟩) hl
  · have hlft' : (I.2 : ℝ) ≤ -((2 : ℝ) ^ j) := by exact_mod_cast hlft
    left
    rw [← hq, ← neg_mul]
    exact mul_le_mul_of_nonneg_right hlft' hl
  · have hrgt' : (2 : ℝ) ^ j ≤ (I.1 : ℝ) := by exact_mod_cast hrgt
    exact Or.inr (hq ▸ mul_le_mul_of_nonneg_right hrgt' hl)

/-- The four protected shells lie on either side of the inner half-radius. -/
theorem preserve_fourShells_exterior {L r a : ℕ} (hL : 0 < L) (hr : r = 2 ^ (a + 1) * L)
    {I : ℤ × ℤ} (hI : I ∈ fourShells L r) :
    (I.2 : ℝ) * L ≤ -(r : ℝ) / 2 ∨ (r : ℝ) / 2 ≤ (I.1 : ℝ) * L := by
  rw [preserve_fourShells_eq hL hr] at hI
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ a * L := by positivity
  rcases hI with rfl | rfl | rfl | rfl <;>
    simp only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat, hr, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] <;> rw [pow_succ (2 : ℝ) a]
  · exact Or.inl (by nlinarith only [hpow])
  · exact Or.inl (by ring_nf; rfl)
  · exact Or.inr (by ring_nf; rfl)
  · exact Or.inr (by nlinarith only [hpow])

/-- Every shell other than the four protected shells misses the open annulus of changed layer
edges, including when a shell endpoint is exactly at one of the change cuts. -/
theorem preserve_shell_avoids_change {L r a K : ℕ} (hL : 0 < L) (hr : r = 2 ^ (a + 1) * L)
    {I : ℤ × ℤ} (hI : I ∈ shellIntervals K) (hFour : I ∉ fourShells L r) {d : ℕ} {o : Site}
    {t W D : ℝ} {c : RCoord}
    (hc : c.2 ∈ layerBand L ((o.1 : ℤ) + I.1) ((o.1 : ℤ) + I.2)) :
    c ∉ changeRegion t r W D (siteVertex L d o) := by
  intro hchange
  have hmid := preserve_midpoint_in_band (d := d) hL hc
  have hb := preserve_change_time hchange
  have hpow (i j : ℕ) (h : i ≤ j) : (2 : ℝ) ^ i * L ≤ (2 : ℝ) ^ j * L :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (Nat.cast_nonneg L)
  have hhalf : (r : ℝ) / 2 = (2 : ℝ) ^ a * L := by
    rw [hr]
    push_cast
    rw [pow_succ]
    ring
  have htwice : 2 * (r : ℝ) = (2 : ℝ) ^ (a + 2) * L := by
    rw [hr]
    push_cast
    rw [show a + 2 = (a + 1) + 1 by omega, pow_succ]
    ring
  have inside {x : ℝ} (hx : -(r : ℝ) / 2 < x ∧ x < (r : ℝ) / 2)
      (h : (r : ℝ) / 2 ≤ |x|) : False := by
    apply (not_lt_of_ge h)
    exact abs_lt.mpr ⟨by linarith only [hx.1], hx.2⟩
  rw [preserve_fourShells_eq hL hr] at hFour
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with ((rfl | rfl) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
  · have hp : (L : ℝ) ≤ (r : ℝ) / 2 := by rw [hhalf]; simpa using hpow 0 a (by omega)
    simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul] at hmid
    exact inside ⟨by linarith only [hmid.1, hp, Nat.cast_nonneg (α := ℝ) L],
      hmid.2.trans_le hp⟩ hb.1
  · have hp : (L : ℝ) ≤ (r : ℝ) / 2 := by rw [hhalf]; simpa using hpow 0 a (by omega)
    simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, neg_mul, one_mul] at hmid
    exact inside ⟨by linarith only [hmid.1, hp],
      by linarith only [hmid.2, hp, Nat.cast_nonneg (α := ℝ) L]⟩ hb.1
  · simp only [Int.cast_pow, Int.cast_ofNat] at hmid
    by_cases hi : i < a
    · have hp := hpow (i + 1) a (by omega)
      rw [← hhalf] at hp
      exact inside ⟨by linarith only [hmid.1, show 0 ≤ (2 : ℝ) ^ i * L by positivity,
        Nat.cast_nonneg (α := ℝ) r], hmid.2.trans_le hp⟩ hb.1
    · by_cases hj : a + 2 ≤ i
      · have hp := hpow (a + 2) i hj
        rw [← htwice] at hp
        exact (not_lt_of_ge (abs_le.mp hb.2).2) (hp.trans_lt hmid.1)
      · have he : i = a ∨ i = a + 1 := by omega
        rcases he with rfl | rfl <;>
          exact hFour (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  · simp only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat, neg_mul] at hmid
    by_cases hi : i < a
    · have hp := hpow (i + 1) a (by omega)
      rw [← hhalf] at hp
      exact inside ⟨by linarith only [hmid.1, hp],
        by linarith only [hmid.2, show 0 ≤ (2 : ℝ) ^ i * L by positivity,
          Nat.cast_nonneg (α := ℝ) r]⟩ hb.1
    · by_cases hj : a + 2 ≤ i
      · have hp := hpow (a + 2) i hj
        rw [← htwice] at hp
        linarith only [hp, hmid.2, (abs_le.mp hb.2).1]
      · have he : i = a ∨ i = a + 1 := by omega
        rcases he with rfl | rfl <;>
          exact hFour (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])

/-- At sufficiently large (k), every marked radius aligns the dyadic window with a cut at a
power of two layers, with at least two layers in its half-window. -/
theorem preserve_mark_alignment {h₀ : ℝ} (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (j : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ r ∈ markRadii h₀ k,
      ∃ a : ℕ, r = 2 ^ (a + 1) * k ^ 19 ∧
        ∃ v : ℕ, 1 ≤ v ∧ (2 : ℝ) ^ v * (k ^ 19 : ℕ) = (2 : ℝ)⁻¹ ^ j * r ∧
          ⌊(2 : ℝ)⁻¹ ^ j * r / (k ^ 19 : ℕ)⌋₊ = 2 ^ v := by
  obtain ⟨K, hK⟩ := pow_dvd_of_mem_markRadii h₀ hh₀ hh₀' (j + 1)
  refine ⟨max 1 K, fun k hk r hr => ?_⟩
  obtain ⟨i, _, hi, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hEq : (((2 ^ i : ℕ) : ℝ) * (k ^ 19 : ℕ)) = 1 * r := by rw [hi]; push_cast; ring
  have hdvd := hK k ((le_max_right _ _).trans hk) r hr 1 (Or.inl rfl) (2 ^ i) hEq
  have hj : j + 1 ≤ i := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
  let v := i - j
  have hiv : j + v = i := by dsimp [v]; omega
  have hv : 1 ≤ v := by dsimp [v]; omega
  have hL : (0 : ℝ) < (k ^ 19 : ℕ) := by
    exact_mod_cast (pow_pos (show 0 < k from lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_left _ _).trans hk)) 19)
  have htime : (2 : ℝ) ^ v * (k ^ 19 : ℕ) = (2 : ℝ)⁻¹ ^ j * r := by
    rw [hi, ← hiv]
    push_cast
    rw [pow_add, inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  refine ⟨i - 1, ?_, v, hv, htime, ?_⟩
  · rwa [show i - 1 + 1 = i by omega]
  · rw [← htime, mul_div_cancel_right₀ _ hL.ne']
    exact_mod_cast (Nat.floor_natCast (R := ℝ) (2 ^ v))

end FPPCurvature
