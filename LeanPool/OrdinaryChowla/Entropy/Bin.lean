/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Density
public import LeanPool.OrdinaryChowla.Entropy.Haar
public import LeanPool.OrdinaryChowla.Entropy.Incidence
public import LeanPool.OrdinaryChowla.Rows.Flags
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The residue densities attached to one prime bin -/

@[expose] public section
noncomputable section

/-! ## Explicit bounds on the extra marks and bin weight

For primes at most 2x, reciprocal sum at most one half and bin size
m at least two, the extra marks are bounded by 8x/m. This bound also
controls the second moment of the bin average of the extra marks.
-/

section

open Finset Chowla.Erase
namespace Chowla.Entropy

variable {T : Type*}

private theorem one_sub_le_prod {a : T → ℝ}
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, a t ≤ 1) (S : Finset T) :
    1 - ∑ t ∈ S, a t ≤ ∏ t ∈ S, (1 - a t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    rw [sum_insert ht, prod_insert ht]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hb t)))
    linarith [mul_nonneg (ha t) (sum_nonneg (s := S) fun j _ => ha j)]

/-- A uniform upper bound on the exclusion factor at any subset. -/
theorem exclusion_prod_le [Fintype T] {r : T → ℕ}
    (hp : ∀ t, (r t).Prime) (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1 / 2)
    (z : ℕ) (S : Finset T) :
    ∏ t ∈ S, exclusion (r t) z ≤ 2 := by
  have hp' (t : T) : (r t : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (hp t).one_lt.le)
  have hs := (sum_le_sum_of_subset_of_nonneg (s := S) (t := univ)
    (f := fun t => (r t : ℝ)⁻¹) (subset_univ S) (fun _ _ _ => by positivity)).trans hsum
  have hprod : 1 / 2 ≤ ∏ t ∈ S, (1 - (r t : ℝ)⁻¹) :=
    le_trans (by linarith : 1 / 2 ≤ 1 - ∑ t ∈ S, (r t : ℝ)⁻¹)
      (one_sub_le_prod (fun t => by positivity) hp' S)
  calc
    _ ≤ ∏ t ∈ S, (1 - (r t : ℝ)⁻¹)⁻¹ := by
      refine prod_le_prod₀ (fun t _ => exclusion_nonneg (hp t) z) fun t _ => ?_
      unfold exclusion
      split
      · exact inv_nonneg.mpr (sub_nonneg.mpr (hp' t))
      · exact le_rfl
    _ ≤ 2 := by
      rw [prod_inv_distrib, inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hprod)]
      linarith

variable [Fintype T] [DecidableEq T] {r : T → ℕ}

/-- A nonzero extra mark singles out a unique other prime divisor. -/
theorem extra_support {z : ℕ} {t : T} (h : extra r z t ≠ 0) :
    ∃ s, s ≠ t ∧ r s ∣ z ∧ ∀ u, u ≠ t → r u ∣ z → u = s := by
  unfold extra extraMark at h
  obtain ⟨s, hs, hne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have hd : r s ∣ z := by
    by_contra hn
    exact hne (by simp [mark, hn])
  refine ⟨s, (mem_erase.mp hs).1, hd, fun u hut hu => ?_⟩
  by_contra hus
  have hmem := mem_erase.mpr ⟨hus, mem_erase.mpr ⟨hut, mem_univ u⟩⟩
  exact (right_ne_zero_of_mul hne) (prod_eq_zero hmem (by simp [exclusion, hu]))

/-- Uniform cap for a bin with sufficiently small reciprocal sum. -/
theorem extra_le {x : ℝ} (hx : 0 ≤ x) (hm : 2 ≤ Fintype.card T)
    (hp : ∀ t, (r t).Prime) (hr : ∀ t, (r t : ℝ) ≤ 2 * x)
    (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1 / 2) (z : ℕ) (t : T) :
    extra r z t ≤ 8 * x / Fintype.card T := by
  by_cases h : extra r z t = 0
  · rw [h]
    positivity
  obtain ⟨s, hst, _, huniq⟩ := extra_support h
  have hcard : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hm
  have hpos : 0 < (Fintype.card T : ℝ) - 1 := by linarith
  have hpos' : 0 < (Fintype.card T : ℝ) := by linarith
  unfold extra extraMark
  rw [sum_eq_single_of_mem s (mem_erase.mpr ⟨hst, mem_univ _⟩)]
  · have he := exclusion_prod_le hp hsum z ((univ.erase t).erase s)
    have hprod := prod_nonneg (s := (univ.erase t).erase s) (fun j _ => exclusion_nonneg (hp j) z)
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ((mark_le _ _).trans (hr s)) he hprod (by positivity))
      (inv_nonneg.mpr hpos.le)) ?_
    field_simp
    nlinarith
  intro u hu hus
  have hd : ¬ r u ∣ z := fun hd => hus (huniq u (mem_erase.mp hu).1 hd)
  simp [mark, hd]

/-- The bin average of the two-mark product has at most two nonzero terms. -/
theorem binWeight_le_of_cap {x R : ℝ}
    (hx : 0 ≤ x) (hR : 0 ≤ R) (hp : ∀ t, (r t).Prime)
    (hr : ∀ t, (r t : ℝ) ≤ 2 * x)
    (hcap : ∀ t z, extra r z t ≤ R) (z : ℕ) :
    binWeight r z ≤ (Fintype.card T : ℝ)⁻¹ * (2 * (2 * x * R)) := by
  unfold binWeight
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h : ∑ t, mark (r t) z * extra r z t = 0
  · rw [h]
    positivity
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨s, hst, _, huniq⟩ := extra_support (right_ne_zero_of_mul ht)
  have hle (u : T) : mark (r u) z * extra r z u ≤ 2 * x * R :=
    mul_le_mul ((mark_le _ _).trans (hr u)) (hcap u z) (extra_nonneg hp z u) (by positivity)
  rw [← sum_subset (subset_univ ({s, t} : Finset T)) ?_, sum_pair hst, two_mul]
  · exact add_le_add (hle s) (hle t)
  intro u _ hu
  have hd : ¬ r u ∣ z := by
    intro hd
    have hut : u ≠ t := fun he => hu (by simp [he])
    exact hu (by simp [huniq u hut hd])
  simp [mark, hd]

theorem binWeight_le {x : ℝ} (hx : 0 ≤ x) (hm : 2 ≤ Fintype.card T)
    (hp : ∀ t, (r t).Prime) (hr : ∀ t, (r t : ℝ) ≤ 2 * x)
    (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1 / 2) (z : ℕ) :
    binWeight r z ≤ (8 * x / Fintype.card T) ^ 2 := by
  refine le_trans (binWeight_le_of_cap hx (by positivity) hp hr
    (fun t y => extra_le hx hm hp hr hsum y t) z) ?_
  rw [div_eq_mul_inv]
  nlinarith [sq_nonneg (x * (Fintype.card T : ℝ)⁻¹)]

end Chowla.Entropy

end

/-! ## Arithmetic of a single bin -/

section

open Finset Chowla.Erase Chowla.Rows
open scoped BigOperators
namespace Chowla.Entropy

variable {T : Type*} [Fintype T] [DecidableEq T] {r : T → ℕ}

theorem extra_flags (r : T → ℕ) (t : T) :
    Flags ((univ.erase t).image r) (fun z => extra r z t) := by
  intro x y h
  have he (s : T) (hs : s ∈ univ.erase t) : r s ∣ x ↔ r s ∣ y :=
    h (r s) (mem_image_of_mem _ hs)
  unfold extra extraMark
  refine congrArg (_ * ·) <| sum_congr rfl fun s hs => ?_
  have hm : mark (r s) x = mark (r s) y := by simp only [mark, he s hs]
  dsimp only
  rw [hm]
  refine congrArg (_ * ·) <| prod_congr rfl fun j hj => ?_
  simp only [exclusion, he j (mem_erase.mp hj).2]

theorem binWeight_flags (r : T → ℕ) :
    Flags (univ.image r) (binWeight r) := by
  intro x y h
  unfold binWeight
  refine congrArg (_ * ·) <| sum_congr rfl fun t ht => ?_
  have he : extra r x t = extra r y t :=
    extra_flags r t _ _ fun p hp => h p (image_mono r (erase_subset _ _) hp)
  simp only [he, mark, h (r t) (mem_image_of_mem _ ht)]

namespace Haar

theorem of_flags {S : Finset ℕ} {F : ℕ → ℝ} {m : ℕ}
    (h : Flags S F) (hd : ∀ p ∈ S, p ∣ m) : Depends m F := by
  intro x y he
  refine h x y fun p hp => ?_
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    show x % p = y % p from he.of_dvd (hd p hp)]

theorem depends_extra (r : T → ℕ) (t : T) :
    Depends (∏ i ∈ univ.erase t, r i) (fun z => extra r z t) := by
  refine of_flags (extra_flags r t) (fun p hp => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact dvd_prod_of_mem _ hi

theorem depends_binWeight (r : T → ℕ) : Depends (∏ i, r i) (binWeight r) := by
  refine of_flags (binWeight_flags r) (fun p hp => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact dvd_prod_of_mem _ hi

variable (M : ℕ) [NeZero M]

theorem mean_extra (hp : ∀ i, (r i).Prime) (hi : Function.Injective r)
    (hd : ∀ i, r i ∣ M) (hm : 2 ≤ Fintype.card T) (t : T) :
    mean M (fun z => extra r z t) = 1 := by
  have hc : Pairwise (fun i j => (r i).Coprime (r j)) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)
  have hmain (s : T) :
      mean M (fun z => mark (r s) z * ∏ j ∈ (univ.erase t).erase s, exclusion (r j) z) = 1 := by
    let S := (univ.erase t).erase s
    have hcop : (r s).Coprime (∏ j ∈ S, r j) :=
      Nat.Coprime.prod_right fun _ hj => hc (Ne.symm (mem_erase.mp hj).1)
    have he := Depends.prod (q := r) (F := fun i => exclusion (r i)) S
      (fun i _ => Depends.exclusion (r i))
    rw [mean_mul M (hd s) (prod_dvd M hc hd S) hcop (Depends.mark _) he,
      mean_mark M (hd s), mean_prod M hc hd (fun i => Depends.exclusion (r i))]
    simp only [mean_exclusion M (hp _) (hd _), prod_const_one, one_mul]
  have hcard : (1 : ℝ) < Fintype.card T := by
    exact_mod_cast (show 1 < Fintype.card T by omega)
  unfold extra extraMark
  rw [mean_const_mul, mean_sum M _ (fun s z => mark (r s) z *
    ∏ j ∈ (univ.erase t).erase s, exclusion (r j) z)]
  simp only [hmain, sum_const, card_erase_of_mem (mem_univ t), card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_sub (show 1 ≤ Fintype.card T by omega), Nat.cast_one]
  exact inv_mul_cancel₀ (sub_pos.mpr hcard).ne'

theorem mean_binWeight (hp : ∀ i, (r i).Prime) (hi : Function.Injective r)
    (hd : ∀ i, r i ∣ M) (hm : 2 ≤ Fintype.card T) :
    mean M (binWeight r) = 1 := by
  have hc : Pairwise (fun i j => (r i).Coprime (r j)) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)
  have hmain (t : T) : mean M (fun z => mark (r t) z * extra r z t) = 1 := by
    have hcop : (r t).Coprime (∏ j ∈ univ.erase t, r j) :=
      Nat.Coprime.prod_right fun _ hj => hc (Ne.symm (mem_erase.mp hj).1)
    rw [mean_mul M (hd t) (prod_dvd M hc hd _) hcop (Depends.mark _) (depends_extra r t),
      mean_mark M (hd t), mean_extra M hp hi hd hm t, one_mul]
  unfold binWeight
  rw [mean_const_mul, mean_sum M _ (fun t z => mark (r t) z * extra r z t)]
  simp only [hmain, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (show Fintype.card T ≠ 0 by omega))

end Haar
end Chowla.Entropy

end

/-! ## Prime bins and slots -/

section

open Finset
namespace Chowla.Entropy

/-- One prime bin. Finer bounds on the width will be imposed separately. -/
structure Bin where
  /-- Lower scale of the primes in the bin. -/
  x : ℝ
  /-- Finite set of primes in the bin. -/
  S : Finset ℕ
  hx : 1 ≤ x
  hm : 2 ≤ S.card
  hp : ∀ p ∈ S, Nat.Prime p
  lo : ∀ p ∈ S, x ≤ p
  hi : ∀ p ∈ S, (p : ℝ) ≤ 2 * x
  small : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 1 / 2

namespace Bin

variable (b : Bin)
/-- Choice of one prime in the bin. -/
abbrev Letter := ↥b.S
/-- Number of primes in the bin. -/
def m : ℕ := b.S.card
/-- Common modulus for the divisibility tests in the bin. -/
def q : ℕ := Erase.modulus b.S
/-- Upper bound used for the weight of a bin. -/
def cap : ℝ := 8 * b.x / b.m
/-- Bin size normalized by its prime scale. -/
def mass : ℝ := b.m / b.x
end Bin

/-- A finite family of pairwise disjoint bins. -/
structure Slot where
  /-- Number of disjoint bins in the slot. -/
  count : ℕ
  pos : 0 < count
  /-- Bin at each label of the slot. -/
  bin : Fin count → Bin
  disj : ∀ i j, i ≠ j → Disjoint (bin i).S (bin j).S

namespace Slot
variable (s : Slot)
/-- Index of a bin within a slot. -/
abbrev Label := Fin s.count
/-- Total mass of the bins in a slot. -/
def V : ℝ := ∑ i, (s.bin i).mass
/-- Probability of choosing a given bin in proportion to its mass. -/
def prior (i : s.Label) : ℝ := (s.bin i).mass / s.V
/-- Union of all the prime sets in the slot. -/
def S : Finset ℕ := univ.biUnion (fun i => (s.bin i).S)
/-- Product of the individual bin moduli. -/
def q : ℕ := ∏ i, (s.bin i).q
end Slot

end Chowla.Entropy

end

open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Bin
open Haar

variable (b : Bin)

instance : Nonempty b.Letter :=
  Set.Nonempty.to_subtype (show (b.S : Set ℕ).Nonempty from
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) b.hm))

/-- Divisibility mark for the chosen prime. -/
def K (t : b.Letter) : ℕ → ℝ := mark t.val
/-- Auxiliary weight contributed by the other primes when a letter is selected. -/
def U (t : b.Letter) (z : ℕ) : ℝ := extra (fun i : b.Letter => i.val) z t
/-- Mean product of a letter's mark and its auxiliary weight. -/
def L : ℕ → ℝ := binWeight (fun i : b.Letter => i.val)
/-- Mean divisibility mark of a uniformly chosen letter. -/
def V (z : ℕ) : ℝ := 𝔼 t : b.Letter, b.K t z
/-- Mean auxiliary weight of a uniformly chosen letter. -/
def A (z : ℕ) : ℝ := 𝔼 t : b.Letter, b.U t z

theorem card : Fintype.card b.Letter = b.m := Fintype.card_coe _
theorem m_pos : 0 < b.m := lt_of_lt_of_le (by decide : 0 < 2) b.hm
theorem q_pos : 0 < b.q := modulus_pos b.hp
theorem x_pos : 0 < b.x := zero_lt_one.trans_le b.hx
theorem mass_pos : 0 < b.mass := div_pos (by exact_mod_cast b.m_pos) b.x_pos
theorem cap_pos : 0 < b.cap :=
  div_pos (mul_pos (by norm_num) b.x_pos) (by exact_mod_cast b.m_pos)

theorem q_eq : b.q = ∏ t : b.Letter, t.val := (prod_coe_sort b.S id).symm
theorem prime (t : b.Letter) : t.val.Prime := b.hp _ t.property
theorem coprime : Pairwise (fun i j : b.Letter => i.val.Coprime j.val) :=
  fun i j h => (Nat.coprime_primes (b.prime i) (b.prime j)).mpr (fun he => h (Subtype.ext he))
theorem dvd_q (t : b.Letter) : t.val ∣ b.q := dvd_modulus t.property
theorem small' : ∑ t : b.Letter, (t.val : ℝ)⁻¹ ≤ 1 / 2 :=
  (sum_coe_sort b.S (fun p => (p : ℝ)⁻¹)).le.trans b.small
theorem hm' : 2 ≤ Fintype.card b.Letter := b.card.symm ▸ b.hm

theorem U_le (t : b.Letter) (z : ℕ) : b.U t z ≤ b.cap := by
  rw [cap, ← b.card]
  exact extra_le b.x_pos.le b.hm' b.prime (fun i => b.hi _ i.property) b.small' z t

theorem L_le (z : ℕ) : b.L z ≤ b.cap ^ 2 := by
  rw [cap, ← b.card]
  exact binWeight_le b.x_pos.le b.hm' b.prime (fun i => b.hi _ i.property) b.small' z

theorem A_le (z : ℕ) : b.A z ≤ b.cap :=
  (expect_le_expect (s := univ) (f := fun i => b.U i z)
    (g := fun _ => b.cap) (fun i _ => b.U_le i z)).trans_eq (Fintype.expect_const _)

theorem mass_cap : b.mass * b.cap = 8 := by
  have h : 0 < (b.m : ℝ) := by exact_mod_cast b.m_pos
  have hx := b.x_pos
  unfold mass cap
  field_simp

theorem mass_le_one : b.mass ≤ 1 := by
  have h : ∑ _t : b.Letter, 1 / (2 * b.x) ≤ 1 / 2 :=
    (sum_le_sum (fun t _ => one_div_le_one_div_of_le
      (show 0 < (t.val : ℝ) by exact_mod_cast (b.prime t).pos) (b.hi _ t.property))).trans
      (by simpa only [one_div] using b.small')
  rw [sum_const, card_univ, b.card, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_le_iff₀ (mul_pos (by norm_num) b.x_pos)] at h
  exact div_le_one_of_le₀ (by linarith) b.x_pos.le

theorem cap_big : 8 ≤ b.cap := by
  rw [← b.mass_cap]
  exact mul_le_of_le_one_left b.cap_pos.le b.mass_le_one

theorem L_eq (z : ℕ) : b.L z = 𝔼 t : b.Letter, b.K t z * b.U t z := by
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul]
  rfl

variable {M : ℕ} [NeZero M] (hd : b.q ∣ M)
include hd

theorem K_density (t : b.Letter) : Density M t.val (b.K t) :=
  mark_density ((b.dvd_q t).trans hd)

theorem U_density (t : b.Letter) : Density M b.q (b.U t) := by
  refine ⟨hd, ?_, fun z => extra_nonneg b.prime z t,
    mean_extra M b.prime Subtype.val_injective (fun i => (b.dvd_q i).trans hd) b.hm' t⟩
  rw [b.q_eq]
  exact (depends_extra _ t).of_dvd (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _))

theorem L_density : Density M b.q b.L := by
  refine ⟨hd, ?_, binWeight_nonneg b.prime,
    mean_binWeight M b.prime Subtype.val_injective (fun i => (b.dvd_q i).trans hd) b.hm'⟩
  rw [b.q_eq]
  exact depends_binWeight _

omit hd in
private theorem uniform_sum : ∑ _t : b.Letter, (b.m : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, b.card, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast b.m_pos.ne')

omit hd in
theorem V_eq : b.V = mixture (fun _ => (b.m : ℝ)⁻¹) b.K := by
  funext z
  simp only [V, mixture, ← mul_sum, expect_eq_sum_div_card, card_univ, b.card, div_eq_inv_mul]

omit hd in
theorem A_eq : b.A = mixture (fun _ => (b.m : ℝ)⁻¹) b.U := by
  funext z
  simp only [A, mixture, ← mul_sum, expect_eq_sum_div_card, card_univ, b.card, div_eq_inv_mul]

theorem V_density : Density M b.q b.V := by
  rw [b.V_eq]
  exact density_mixture hd b.dvd_q (fun _ => by positivity) b.uniform_sum (b.K_density hd)

theorem A_density : Density M b.q b.A := by
  rw [b.A_eq]
  exact density_mixture hd (fun _ => dvd_refl _) (fun _ => by positivity)
    b.uniform_sum (b.U_density hd)

theorem second_A : second M b.A ≤ b.cap := (b.A_density hd).second_le b.A_le

theorem second_V : second M b.V ≤ b.cap := by
  rw [b.V_eq]
  have h := second_mixture_le b.coprime (fun _ => by positivity) b.uniform_sum (b.K_density hd)
    (δ := b.cap / 4) (by
      intro i
      have hi := ((b.K_density hd i).second_le (mark_le i.val)).trans (b.hi _ i.property)
      have hm : (0 : ℝ) < b.m := by exact_mod_cast b.m_pos
      unfold cap
      field_simp
      linarith)
  exact h.trans (by linarith [b.cap_big])

end Chowla.Entropy.Bin
