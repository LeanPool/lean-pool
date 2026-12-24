/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Gram.WeightedPair
public import LeanPool.OrdinaryChowla.Ladder.Parameters
public import LeanPool.OrdinaryChowla.Raising.Inputs
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The selected prime bands for the weighted change of length -/

@[expose] public section
noncomputable section

/-! ## Simultaneous removal with the old prime weight in place

The reciprocal-mass condition includes the second moment of the old
mark. All periods are held fixed before passing to large centers.
-/

section

open Finset Function Filter

namespace Chowla.Gram
open Erase (modulus)
open Levels Levels.Band Levels.Harmonic
open Law (primes mem_primes)

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {X Y R ρ ε : ℝ} {h k H : ℕ}

/-- Size hypotheses in the short-prime regime. -/
structure Auxiliary (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) (R : ℝ) : Prop where
  reciprocal : ∀ i ∈ s, oldBound H / mass (P i) ≤ R
  lower : ∀ i ∈ s, ∀ p ∈ P i, 3 * R ^ 9 ≤ (p : ℝ)
  upper : ∀ i ∈ s, ∀ p ∈ P i, p < H

/-- Covering hypotheses at the two lengths. -/
structure WeightedWindows (W : Waves) (H h k : ℕ) (R ρ : ℝ) : Prop where
  scale : 1 ≤ R
  length : 3 * R ^ 9 ≤ H
  first : H ≤ h
  second : H ≤ k
  net : LooseNet W (3 * h) R ρ
  net' : LooseNet W (3 * k) R ρ

lemma Auxiliary.separate (hp : Auxiliary s P H R) (i : ι) (hi : i ∈ s) :
    Disjoint (P i) (primes H) :=
  disjoint_left.mpr fun p h h' => (hp.upper i hi p h).not_ge (mem_primes.mp h').1.1

lemma Auxiliary.rows (hp : Auxiliary s P H R) (hr : 1 ≤ R)
    (hl : 3 * R ^ 9 ≤ H) (hh : H ≤ h) (i : ι) (hi : i ∈ s) :
    ∀ p ∈ P i, 2 / (p : ℝ) + 1 / ((3 * h : ℕ) : ℝ) ≤ 1 / R ^ 9 := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hpos : 0 < 3 * R ^ 9 := by positivity
  have hu : 3 * R ^ 9 ≤ ((3 * h : ℕ) : ℝ) := hl.trans (by exact_mod_cast (show H ≤ 3 * h by omega))
  intro p hm
  apply (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hpos
    (hp.lower i hi p hm)) (one_div_le_one_div_of_le hpos hu)).trans
  exact le_of_eq (by field_simp; ring)

/-- The averaging window accommodates the single and pairwise moduli. -/
def Room (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) (X : ℝ) : Prop :=
  (∀ i ∈ s, ((modulus (P i) * oldPeriod H : ℕ) : ℝ) ≤ X) ∧
  ∀ i ∈ s, ∀ j ∈ s,
    ((modulus (P i) * (modulus (P j) * oldPeriod H) : ℕ) : ℝ) ≤ X / 32

lemma Room.mono (ha : Room s P H X) (h : X ≤ Y) : Room s P H Y :=
  ⟨fun i hi => (ha.1 i hi).trans h,
    fun i hi j hj => (ha.2 i hi j hj).trans (div_le_div_of_nonneg_right h (by norm_num))⟩

lemma eventually_room (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) :
    ∀ᶠ X : ℝ in atTop, Room s P H X := by
  unfold Room
  apply Eventually.and
  · exact (eventually_all_finset s).mpr fun i _ => eventually_ge_atTop _
  · refine (eventually_all_finset s).mpr fun i _ =>
      (eventually_all_finset s).mpr fun j _ => ?_
    filter_upwards [eventually_ge_atTop
      (((modulus (P i) * (modulus (P j) * oldPeriod H) : ℕ) : ℝ) * 32)] with X h
    exact (le_div_iff₀ (by norm_num : (0 : ℝ)<32)).mpr h

lemma weighted_control (hw : ∀ i ∈ s, 0 ≤ w i) (hp : Bands s P w)
    (hc : Auxiliary s P H R) (hr : 1 ≤ R) (hl : 3 * R ^ 9 ≤ H) (hh : H ≤ h)
    (hn : LooseNet W (3 * h) R ρ) (hH : (primes H).Nonempty)
    (hx : 64 * (h : ℝ) ≤ X) (hroom : Room s P H X) :
    Control s w ε (100 * (768 + weightedPrice R ρ * ∑ i ∈ s, w i))
      (fun i => Removes W (Wave.weighted H) (P i) X h ε) := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hh' : 0 < h := by
    have hH' : 0 < H := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 3 * R ^ 9) hl)
    exact hH'.trans_le hh
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hρ : 0 ≤ ρ := by obtain ⟨_, hnet, _⟩ := hn; exact hnet.nonneg
  have hδ : 0 ≤ weightedPrice R ρ := by unfold weightedPrice; positivity
  refine control_of_pair (Valid := fun i => Valid W (P i) X h) hw hδ
    (by norm_num) (by norm_num) (fun n _ => weighted_nonneg H n) (signs_energy hX hH) ?_ ?_ ?_
  · rintro i hi _ ⟨a, _, ha, rfl⟩
    exact weighted_diagonal hh' hH (hp.prime i hi) (hp.nonempty i hi) (hc.separate i hi)
      (hroom.1 i hi) (hp.weight i hi) ha
  · rintro i hi j hj hne _ _ ⟨a, wa, ha, rfl⟩ ⟨b, _, hb, rfl⟩
    exact weighted_off hn hh' hr (hp.prime i hi) (hp.nonempty i hi) (hc.reciprocal i hi)
      (hc.rows hr hl hh i hi) (hp.prime j hj) (hp.nonempty j hj) (hc.reciprocal j hj)
      (hp.disjoint hi hj hne) hH (hc.separate i hi) (hc.separate j hj)
      (hroom.2 i hi j hj) hx wa ha hb
  · intro i _
    obtain ⟨a, ha, hb⟩ := witness W (P i) X ε h (Wave.weighted H)
    exact ⟨a, ha, by rw [weighted_pair]; exact hb⟩

/-- Four simultaneous weighted removals for every sufficiently large
first center and all second centers at least as large. -/
theorem weightedFour (hw : ∀ i ∈ s, 0 ≤ w i) (he : 0 ≤ ε)
    (hp : Bands s P w) (hq : Bands s Q w)
    (hc : WeightedWindows W H h k R ρ) (hH : (primes H).Nonempty)
    (hl : Auxiliary s P H R) (hl' : Auxiliary s Q H R)
    (hb : 4 * (100 * (768 + weightedPrice R ρ * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε ^ 2) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ≤ Y → ∃ i ∈ s,
      Removes W (Wave.weighted H) (P i) X h ε ∧
      Removes W (Wave.weighted H) (Q i) X h ε ∧
      Removes W (Wave.weighted H) (P i) Y k ε ∧
      Removes W (Wave.weighted H) (Q i) Y k ε := by
  filter_upwards [eventually_room s P H, eventually_room s Q H,
    eventually_ge_atTop (64 * (h : ℝ)), eventually_ge_atTop (64 * (k : ℝ))] with X hpX hqX hh hk
  intro Y hXY
  exact select_four hw he
    (weighted_control hw hp hl hc.scale hc.length hc.first hc.net hH hh hpX)
    (weighted_control hw hq hl' hc.scale hc.length hc.first hc.net hH hh hqX)
    (weighted_control hw hp hl hc.scale hc.length hc.second hc.net' hH
      (hk.trans hXY) (hpX.mono hXY))
    (weighted_control hw hq hl' hc.scale hc.length hc.second hc.net' hH
      (hk.trans hXY) (hqX.mono hXY)) hb

/-- A convenient sufficient condition on the total available mass and
the two tunable error parameters. -/
lemma weighted_budget {S : ℝ} (hS : 0 < S) (h₁ : 10 ^ 6 < S * ε ^ 2)
    (h₂ : 10 ^ 8 / R ≤ ε ^ 2) (h₃ : 10 ^ 8 * ρ ≤ ε ^ 2) :
    4 * (100 * (768 + weightedPrice R ρ * S)) < S * ε ^ 2 := by
  unfold weightedPrice
  have ha := mul_le_mul_of_nonneg_left h₂ hS.le
  have hb := mul_le_mul_of_nonneg_left h₃ hS.le
  simp only [div_eq_mul_inv] at ha ⊢
  linarith only [ha, hb, h₁]

end Chowla.Gram

end

open Filter Finset

namespace Chowla.Gram
open Levels Levels.Band Levels.Harmonic Ladder
open Law (primes)
open Raise (Relative AtomNet)

/-- At each fixed mesh the logarithmic covering number grows at most
like some power of the logarithm of the block length. -/
structure PolyNet (W : Waves) : Prop where
  relative : Relative W
  cover : ∀ η : ℝ, 0 < η → ∃ A : ℕ,
    ∀ᶠ h : ℕ in atTop, AtomNet W h η (Real.log h ^ A)

/-- Selected bands for changing lengths from H to B*H through a
common upper length (C*B)*H. -/
structure Choice (W : Waves) (B H : ℕ) (X δ : ℝ) (L : ℕ) (κ : ℝ)
    (C : ℕ) (P Q : Finset ℕ) : Prop where
  base : 2 ≤ C
  large : Real.log H ^ L ≤ (C : ℝ)
  small : (↑(2 * (C * B)) : ℝ) ≤ (H : ℝ) ^ (1 / 100 : ℝ)
  prime : ∀ p ∈ P, Nat.Prime p
  prime' : ∀ q ∈ Q, Nat.Prime q
  nonempty : P.Nonempty
  nonempty' : Q.Nonempty
  separate : Disjoint P Q
  range : ∀ p ∈ P, C * B < p ∧ (p : ℝ) < (↑(C * B) : ℝ) * (2 : ℝ) ^ (width δ)
  range' : ∀ q ∈ Q, C < q ∧ (q : ℝ) < (C : ℝ) * (2 : ℝ) ^ (width δ)
  coprime : ∀ p ∈ P, p.Coprime ((C * B) * H)
  coprime' : ∀ q ∈ Q, q.Coprime ((C * B) * H)
  dense : ((primes (C * B)).card : ℝ) ≤ κ * P.card
  cap : ∀ p ∈ P, weight P p * (primes (C * B)).card ≤ κ
  count : (↑(C * B) : ℝ) ≤ 8 * Real.log (↑(C * B) : ℝ) * (primes (C * B)).card
  remove : Removes W (Wave.weighted H) P X H (goal δ)
  cross₁ : Removes W (Wave.weighted H) Q X H (goal δ)
  cross₂ : Removes W (Wave.weighted H) P ((B : ℝ) * X) (B * H) (goal δ)
  remove' : Removes W (Wave.weighted H) Q ((B : ℝ) * X) (B * H) (goal δ)

variable {W : Waves} {h : ℕ} {η R A : ℝ}

/-- The relative atom dictionary supplies the moving product dictionary. -/
lemma loose_of_atom (hw : Relative W) (hn : AtomNet W h η A) (hη : 0 ≤ η)
    (hR : Real.log 4 + 2 * A ≤ R) : LooseNet W h R η := by
  obtain ⟨D, hd, hcard, hm, hclose⟩ := hn
  have hD : 0 < D.card := card_pos.mpr hd
  refine ⟨D, ⟨hd, hη, fun d hd v _ => W.bound (hm d hd) v, ?_⟩, ?_⟩
  · intro z a ha
    obtain ⟨d, hd, hc⟩ := hclose _ (hw.read_mem z ha)
    refine ⟨d, hd, fun v hv => ?_⟩
    rw [norm_sub_rev]
    exact hc v (mem_range.mp hv)
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith

lemma small_of_atom (hw : Relative W) (hn : AtomNet W h η A) (hη : 0 ≤ η)
    (hR : Real.log 4 + 2 * A ≤ R) (he : η ≤ 1 / R) : SmallNet W h R := by
  obtain ⟨D, hd, hc⟩ := loose_of_atom hw hn hη hR
  exact ⟨D, η, hd, he, hc⟩

end Chowla.Gram
