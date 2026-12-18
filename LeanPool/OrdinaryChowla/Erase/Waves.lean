/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Erase.Approximation
public import LeanPool.OrdinaryChowla.Law.Band
public import LeanPool.OrdinaryChowla.Law.Jensen
public import LeanPool.OrdinaryChowla.Law.Quadratic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unmarking the largest wave pairing

The maximizing wave is selected from the unweighted word alone.
A single real array per possible word is therefore enough, regardless
of the size of the finite wave family.
-/

@[expose] public section
noncomputable section

/-! ## Prime deletion in an ordinary cutoff law

The entire dictionary may depend on the cutoff. At a given position the
selector may read all the residues before choosing the dictionary entry.
The cost comes from the cardinality bound and from the time mass.
-/

section

open Filter Finset
open scoped BigOperators Topology
namespace Chowla.Law

/-- The normalized discrepancy on a single real array. -/
def primeGap (P : ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  𝔼 p ∈ primes P, 𝔼 v ∈ range P, (Erase.mark p (n + v) - 1) * A p v

lemma primeGap_abs (P : ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) :
    |primeGap P A n| =
      ‖Erase.discrepancy P (primes P) (fun p v => (A p v : ℂ)) n‖ := by
  have he : (primeGap P A n : ℂ) =
      Erase.discrepancy P (primes P) (fun p v => (A p v : ℂ)) n := by
    simp only [primeGap, expect_eq_sum_div_card, Erase.discrepancy, Erase.row,
      card_range, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  rw [← he, Complex.norm_real, Real.norm_eq_abs]

variable {P : ℕ} {D : Type*} {t : ℝ}

lemma primeGap_bound (hP : 0 < P) (hs : (primes P).Nonempty)
    {A : ℕ → ℕ → ℝ} (hA : ∀ p ∈ primes P, ∀ v ∈ range P, |A p v| ≤ 1) (n : ℕ) :
    |primeGap P A n| ≤ 3 := by
  rw [primeGap_abs]
  apply Erase.norm_discrepancy_three hP hs
    (fun p hp => ⟨(mem_primes.mp hp).1.1, (mem_primes.mp hp).1.2.le⟩)
  intro p hp v hv
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hA p hp v hv

lemma bdd_primeGap (hP : 0 < P) (hs : (primes P).Nonempty)
    {A : D → ℕ → ℕ → ℝ} (hA : ∀ d, ∀ p ∈ primes P, ∀ v ∈ range P, |A d p v| ≤ 1)
    (pick : ℕ → ℕ → D) : Bdd (fun X n => primeGap P (A (pick X n)) n) :=
  ⟨3, fun X n => primeGap_bound hP hs (hA (pick X n)) n⟩

/-- Real prime deletion, uniform in a cutoff-dependent dictionary. -/
theorem I_abs_primeGap_family (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    [Fintype D] {A : ℕ → D → ℕ → ℕ → ℝ}
    (hA : ∀ X d, ∀ p ∈ primes P, ∀ v ∈ range P, |A X d p v| ≤ 1)
    (pick : ℕ → ℕ → D) (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => |primeGap P (A X (pick X n)) n|) ≤
      b * Erase.price (primes P).card (Fintype.card D) t := by
  let : Nonempty D := ⟨pick 0 0⟩
  let f : Obs := fun X n => |primeGap P (A X (pick X n)) n|
  have hf : Bdd f := by
    refine ⟨3, fun X n => ?_⟩
    rw [abs_abs]
    exact primeGap_bound hP hs (hA _ _) n
  change I u b f ≤ _
  by_cases hb : b = 0
  · subst b
    rw [I_congr u 0 (g := fun _ _ => 0) (fun X n hn hx => by omega), I_zero]
    simp
  have hb' : 0 < b := Nat.pos_of_ne_zero hb
  let S := primes P
  let q := Erase.modulus S
  let c := Erase.price S.card (Fintype.card D) t
  have hmul : Tendsto (fun X => b * X) (u.U : Filter ℕ) atTop :=
    (tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hb') tendsto_id).mono_left u.large
  have hq := (tendsto_const_div_atTop_nhds_zero_nat (q : ℝ)).comp hmul
  have hT : Tendsto (fun X => (b : ℝ) * ((1 + (q : ℝ) / ((b * X : ℕ) : ℝ)) * c))
      (u.U : Filter ℕ) (𝓝 ((b : ℝ) * c)) := by
    simpa only [Function.comp_apply, add_zero, one_mul] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add hq).mul_const c).const_mul (b : ℝ)
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf) hT
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  let G (d : D) (p v : ℕ) : ℂ := A X d p v
  have hg : Erase.Bounded P S G := by
    intro d p hp v hv
    simp only [G, Complex.norm_real, Real.norm_eq_abs]
    exact hA X d p hp v hv
  have he : raw b f X = b * mean (b * X)
      (fun n => ‖Erase.discrepancy P S (G (pick X n)) n‖) := by
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb'
    simp only [raw, f, primeGap_abs, S, G, mean, Nat.cast_mul]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (Erase.adaptive_ordinary_bound hP
    (fun p hp => (mem_primes.mp hp).2) hs
    (fun p hp => ⟨(mem_primes.mp hp).1.1, (mem_primes.mp hp).1.2.le⟩)
    hg (pick X) ht ht' (Nat.mul_pos hb' hX)) (Nat.cast_nonneg _)

/-- Real prime deletion for any selector, including selectors observing the full sample. -/
theorem I_abs_primeGap (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    [Fintype D] {A : D → ℕ → ℕ → ℝ}
    (hA : ∀ d, ∀ p ∈ primes P, ∀ v ∈ range P, |A d p v| ≤ 1)
    (pick : ℕ → ℕ → D) (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => |𝔼 p ∈ primes P, 𝔼 v ∈ range P,
      (Erase.mark p (n + v) - 1) * A (pick X n) p v|) ≤
      b * Erase.price (primes P).card (Fintype.card D) t :=
  I_abs_primeGap_family u b hP hs (A := fun _ => A) (fun _ => hA) pick ht ht'

end Chowla.Law

end

/-! ## Removing the prime mark on products of sliding words

For a fixed shift set, all required positions lie in a bounded number
of consecutive blocks. The time cutoff for each prime is recovered from
a single integer threshold. Clipping makes unused dictionary entries harmless.
-/

section

open Finset
open scoped BigOperators
namespace Chowla.Law

variable {P : ℕ} {s : Finset ℕ} {C : Obs} {D : Finset (Fin P → ℝ)}

/-- Clipping has no effect on an actual unit-bounded observation. -/
lemma clip_eq_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : clip x = x := by
  obtain ⟨lo, hi⟩ := abs_le.mp h
  rw [clip, min_eq_right hi, max_eq_right lo]

namespace SlideCode

lemma cutoff_exists (P X n : ℕ) : ∃ k, n ≤ k * X ∨ 2 * P ≤ k :=
  ⟨2 * P, Or.inr le_rfl⟩

/-- Ceiling of the time, truncated at the upper end of the prime band.
The definition also applies for a zero cutoff. -/
def cutoff (P X n : ℕ) : Fin (2 * P + 2) :=
  ⟨Nat.find (cutoff_exists P X n), by
    have h := Nat.find_min' (cutoff_exists P X n)
      (show n ≤ 2 * P * X ∨ 2 * P ≤ 2 * P from Or.inr le_rfl)
    omega⟩

lemma cutoff_le {p : ℕ} (hp : p ∈ primes P) (X n : ℕ) :
    (cutoff P X n).val ≤ p ↔ n ≤ p * X := by
  change Nat.find (cutoff_exists P X n) ≤ p ↔ _
  constructor
  · intro h
    rcases Nat.find_spec (cutoff_exists P X n) with he | he
    · exact he.trans (Nat.mul_le_mul_right X h)
    · exact ((mem_primes.mp hp).1.2.not_ge (he.trans h)).elim
  · exact fun h => Nat.find_min' (cutoff_exists P X n) (Or.inl h)

/-- Blocks needed for all positions `v+p*h`. -/
abbrev Blocks (s : Finset ℕ) := Fin (2 * s.sup id + 1)

/-- Cutoff and dictionary entries encoding the blocks in a window. -/
abbrev Code (s : Finset ℕ) (D : Finset (Fin P → ℝ)) :=
  Fin (2 * P + 2) × (Blocks s → ↥D)

lemma card_code (s : Finset ℕ) (D : Finset (Fin P → ℝ)) :
    Fintype.card (Code s D) = (2 * P + 2) * D.card ^ (2 * s.sup id + 1) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]

/-- Read the cutoff and the dictionary entry at each block start. -/
def choose (s : Finset ℕ) (hD : Slides P C D) (X n : ℕ) : Code s D :=
  (cutoff P X n, fun k => ⟨word P C X (n + k.val * P), hD X (n + k.val * P)⟩)

/-- Clipped letter decoded using the block quotient and remainder. -/
def letter (hP : 0 < P) (d : Code s D) (j : ℕ) : ℝ :=
  if h : j / P < 2 * s.sup id + 1 then
    clip ((d.2 ⟨j / P, h⟩).val ⟨j % P, Nat.mod_lt j hP⟩)
  else 0

lemma abs_letter (hP : 0 < P) (d : Code s D) (j : ℕ) :
    |letter hP d j| ≤ 1 := by
  unfold letter
  split
  · exact abs_clip _
  simp

lemma position_lt (hP : 0 < P) {p v h : ℕ} (hp : p ∈ primes P)
    (hv : v ∈ range P) (hh : h ∈ s) :
    (v + p * h) / P < 2 * s.sup id + 1 := by
  refine (Nat.div_lt_iff_lt_mul hP).mpr ?_
  have hm := Nat.mul_le_mul (mem_primes.mp hp).1.2.le
    (show h ≤ s.sup id from le_sup (f := id) hh)
  have hv' := mem_range.mp hv
  rw [show (2 * s.sup id + 1) * P = P + 2 * P * s.sup id by ring]
  omega

lemma letter_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n j : ℕ) (hj : j / P < 2 * s.sup id + 1) :
    letter hP (choose s hD X n) j = C X (n + j) := by
  unfold letter
  rw [dite_eq_left hj]
  change clip (C X (n + (j / P) * P + j % P)) = _
  rw [clip_eq_of_abs_le_one (hC _ _), Nat.add_assoc, Nat.mul_comm,
    Nat.add_comm (P * (j / P)), Nat.mod_add_div]

/-- Every prime reads the same blocks and the same time threshold. -/
def array (hP : 0 < P) (d : Code s D) (p v : ℕ) : ℝ :=
  (if d.1.val ≤ p then (P : ℝ) / p else 0) *
    ∏ h ∈ s, letter hP d (v + p * h)

lemma abs_array (hP : 0 < P) (d : Code s D) (p : ℕ) (hp : p ∈ primes P)
    (v : ℕ) (_hv : v ∈ range P) :
    |array hP d p v| ≤ 1 := by
  rw [array, abs_mul, abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_letter _ _ _))).trans ?_
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (mem_primes.mp hp).1.1) (Nat.cast_nonneg _)
  simp

lemma array_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) {p v : ℕ} (hp : p ∈ primes P) (hv : v ∈ range P) :
    array hP (choose s hD X n) p v = factor P p X n * step s C p v X n := by
  have ht : (choose s hD X n).1.val ≤ p ↔ n ≤ p * X := cutoff_le hp X n
  rw [array, if_congr ht rfl rfl, factor, step]
  apply congrArg (fun w : ℝ => (if n ≤ p * X then (P : ℝ) / p else 0) * w)
  refine prod_congr rfl fun h hh => ?_
  rw [letter_choose hP hC hD _ _ _ (position_lt hP hp hv hh), Nat.add_assoc]

lemma primeGap_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) :
    primeGap P (array hP (choose s hD X n)) n =
      marked P s C X n - unmarked P s C X n := by
  rw [primeGap, marked, unmarked, ← expect_sub_distrib]
  refine expect_congr rfl fun p hp => ?_
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun v hv => ?_
  rw [array_choose hP hC hD X n hp hv, sub_mul, one_mul]

end SlideCode

/-- The unmarking estimate for a fixed finite pattern of sites. -/
theorem I_marked_sub_unmarked (u : Cut) (s : Finset ℕ) (hP : 0 < P)
    (hs : (primes P).Nonempty) (hC : UnitBound C) (hD : Slides P C D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    |I u (2 * P) (marked P s C) - I u (2 * P) (unmarked P s C)| ≤
      (2 * P : ℝ) * Erase.price (primes P).card
        ((2 * P + 2) * D.card ^ (2 * s.sup id + 1)) t := by
  have h := I_abs_primeGap u (2 * P) hP hs
    (A := SlideCode.array (s := s) (D := D) hP)
    (SlideCode.abs_array hP) (SlideCode.choose s hD) ht ht'
  change I u (2 * P) (fun X n => |primeGap P
    (SlideCode.array hP (SlideCode.choose s hD X n)) n|) ≤ _ at h
  simp only [SlideCode.primeGap_choose hP hC hD, SlideCode.card_code,
    Nat.cast_mul, Nat.cast_ofNat] at h
  have h₁ := bdd_marked P s hC
  have h₂ := bdd_unmarked P s hC
  rw [← I_sub _ _ h₁ h₂]
  exact (abs_I_le u (2 * P) (h₁.sub h₂)).trans h

end Chowla.Law

end

open Finset
open scoped BigOperators
namespace Chowla.Law

variable {P : ℕ} {C : Obs} {D : Finset (Fin P → ℝ)}
variable {J : Type*} [Fintype J] [Nonempty J]

lemma primeGap_same_row (hs : (primes P).Nonempty) (a : ℕ → ℝ) (X n : ℕ) :
    (P : ℝ) * primeGap P (fun _ => a) n =
      ∑ i : Fin P, (markMean P X (n + i.val) - 1) * a i.val := by
  rw [primeGap, expect_comm]
  calc
    _ = ∑ v ∈ range P, 𝔼 p ∈ primes P, (Erase.mark p (n + v) - 1) * a v := by
      simpa only [card_range] using card_mul_expect (range P)
        (fun v => 𝔼 p ∈ primes P, (Erase.mark p (n + v) - 1) * a v)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      rw [← expect_mul, expect_sub_distrib, expect_const hs, markMean]

namespace WaveCode

/-- Test the real supporting wave for a dictionary entry. Only the
amplitude is clipped, to allow unused entries outside the unit ball. -/
def array (W : J → Fin P → ℂ) (d : ↥D) (_p v : ℕ) : ℝ :=
  if h : v < P then
    clip (d.val ⟨v, h⟩) * selectedWave W d.val ⟨v, h⟩
  else 0

lemma abs_array (W : J → Fin P → ℂ) (hW : ∀ j i, ‖W j i‖ ≤ 1)
    (d : ↥D) (p : ℕ) (_hp : p ∈ primes P) (v : ℕ) (hv : v ∈ range P) :
    |array W d p v| ≤ 1 := by
  rw [array, dite_eq_left (mem_range.mp hv), abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ((abs_selectedWave_le W _ _).trans (hW _ _))).trans (abs_clip _)

/-- Pick the observed word, without any residue information in the entry. -/
def pick (hD : Slides P C D) (X n : ℕ) : ↥D := ⟨word P C X n, hD X n⟩

lemma array_pick (W : J → Fin P → ℂ) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) (i : Fin P) :
    array W (pick hD X n) 0 i.val =
      C X (n + i.val) * waveTest W (fun _ _ => 1) C i X n := by
  rw [array, dite_eq_left i.isLt]
  have hw : (waveWord (fun _ _ => 1) C X n : Fin P → ℝ) = word P C X n := by
    funext i
    exact one_mul _
  simp only [pick, word, clip_eq_of_abs_le_one (hC _ _), waveTest, hw, one_mul]

lemma gap_support (hs : (primes P).Nonempty) (W : J → Fin P → ℂ)
    (hC : UnitBound C) (hD : Slides P C D) (X n : ℕ) :
    waveMax W (fun _ _ => 1) C X n - waveMax W (markMean P) C X n ≤
      (P : ℝ) * |primeGap P (array W (pick hD X n)) n| := by
  let g : Obs := fun X n => markMean P X n * C X n
  have hg : waveMax W (fun _ _ => 1) g X n = waveMax W (markMean P) C X n := by
    have hw : (waveWord (fun _ _ => 1) g X n : Fin P → ℝ) = waveWord (markMean P) C X n := by
      funext i
      exact one_mul _
    simp only [waveMax, hw]
  rw [← hg]
  apply (waveMax_sub_le W (fun _ _ => 1) C g X n).trans
  calc
    _ = -((P : ℝ) * primeGap P (array W (pick hD X n)) n) := by
      have hr : array W (pick hD X n) = (fun _ => array W (pick hD X n) 0) := rfl
      rw [hr, primeGap_same_row hs _ X n, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [array_pick W hC hD]
      dsimp only [g]
      ring
    _ ≤ _ := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)

end WaveCode

/-- Integral comparison of unnormalized maxima. The price only involves
the number of words, independently of the number of waves. -/
theorem I_waveMax_sub_markMean (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D) (W : J → Fin P → ℂ)
    (hW : ∀ j i, ‖W j i‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (waveMax W (fun _ _ => 1) C) - I u b (waveMax W (markMean P) C) ≤
      P * (b * Erase.price (primes P).card D.card t) := by
  have h₁ := (bdd_const 1).waveMax hC.bdd W
  have hm : Bdd (markMean P) := ⟨2 * P, markMean_bound P⟩
  have h₂ := hm.waveMax hC.bdd W
  have hA := WaveCode.abs_array (D := D) W hW
  have hG := (bdd_primeGap hP hs hA (WaveCode.pick hD)).abs
  rw [← I_sub u b h₁ h₂]
  apply (I_mono u b (h₁.sub h₂) ((bdd_const (P : ℝ)).mul hG)
    (WaveCode.gap_support hs W hC hD)).trans
  rw [I_const_mul u b _ hG]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he := I_abs_primeGap u b hP hs hA (WaveCode.pick hD) ht ht'
  rw [Fintype.card_coe] at he
  exact he

/-- The normalized form of the unmarking estimate for wave maxima. -/
theorem I_waveMax_one_le_markMean (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D) (W : J → Fin P → ℂ)
    (hW : ∀ j i, ‖W j i‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (waveMax W (fun _ _ => 1) C) / P ≤ I u b (waveMax W (markMean P) C) / P +
      b * Erase.price (primes P).card D.card t := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast hP
  rw [add_comm, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hp, mul_comm _ (P : ℝ)]
  exact I_waveMax_sub_markMean u b hP hs hC hD W hW ht ht'

end Chowla.Law
