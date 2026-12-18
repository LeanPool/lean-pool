/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Slot
import Mathlib.Tactic.Positivity

/-! # A fixed tuple of prime bins -/

@[expose] public section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy

variable {ι : Type*} [Fintype ι]

/-- The uniform mean on a product is the product of the means. -/
theorem expect_prod_letters [DecidableEq ι] {T : ι → Type*} [∀ i, Fintype (T i)]
    (F : ∀ i, T i → ℝ) :
    (𝔼 d : ∀ i, T i, ∏ i, F i (d i)) = ∏ i, 𝔼 t, F i t := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_pi, Nat.cast_prod,
    prod_div_distrib, Fintype.prod_sum]

namespace Fixed
open Haar
variable (b : ι → Bin)

/-- One choice of a prime in each bin. -/
abbrev Choice := ∀ i, (b i).Letter

/-- Prime represented by a letter of the specified bin. -/
def r (i : ι) (t : (b i).Letter) : ℕ := t.val
/-- Dilation step obtained by multiplying the selected primes. -/
def d (c : Choice b) : ℕ := step (r b) c
/-- Product of auxiliary weights for the fixed choices of letters. -/
def U (c : Choice b) (z : ℕ) : ℝ := ∏ i, (b i).U (c i) z
/-- Product of the averaged bin weights. -/
def L (z : ℕ) : ℝ := ∏ i, (b i).L z
/-- Mean divisibility mark of the step over all choices of letters. -/
def V [DecidableEq ι] (z : ℕ) : ℝ := 𝔼 c : Choice b, mark (d b c) z
/-- Mean auxiliary weight over all choices of letters. -/
def A [DecidableEq ι] (z : ℕ) : ℝ := 𝔼 c : Choice b, U b c z
/-- Common modulus for the fixed collection of bins. -/
def q : ℕ := ∏ i, (b i).q
/-- Primes appearing in at least one bin. -/
def S : Finset ℕ := univ.biUnion (fun i => (b i).S)
/-- Primes left in the bins after removing each selected letter. -/
def off (c : Choice b) : Finset ℕ :=
  univ.biUnion (fun i => (b i).S.erase (c i).val)
/-- Product of the individual weight caps. -/
def cap : ℝ := ∏ i, (b i).cap
/-- Product of the prime scales. -/
def X : ℝ := ∏ i, (b i).x
/-- Different bins have disjoint prime sets. -/
def Separate : Prop := Pairwise (fun i j => Disjoint (b i).S (b j).S)

theorem q_pos : 0 < q b := prod_pos fun i _ => (b i).q_pos
theorem cap_pos : 0 < cap b := prod_pos fun i _ => (b i).cap_pos
theorem X_pos : 0 < X b := prod_pos fun i _ => (b i).x_pos
theorem d_pos (c : Choice b) : 0 < d b c := prod_pos fun i _ => ((b i).prime (c i)).pos

theorem X_le (c : Choice b) : X b ≤ d b c := by
  unfold d step
  rw [Nat.cast_prod]
  exact prod_le_prod₀ (fun i _ => (b i).x_pos.le) (fun i _ => (b i).lo _ (c i).property)

theorem U_nonneg (c : Choice b) (z : ℕ) : 0 ≤ U b c z :=
  prod_nonneg fun i _ => extra_nonneg (b i).prime _ _

theorem U_le (c : Choice b) (z : ℕ) : U b c z ≤ cap b :=
  prod_le_prod₀ (fun i _ => extra_nonneg (b i).prime _ _) (fun i _ => (b i).U_le _ _)

theorem L_nonneg (z : ℕ) : 0 ≤ L b z :=
  prod_nonneg fun i _ => binWeight_nonneg (b i).prime _

theorem L_le (z : ℕ) : L b z ≤ (cap b) ^ 2 := by
  rw [cap, ← prod_pow]
  exact prod_le_prod₀ (fun i _ => binWeight_nonneg (b i).prime _) (fun i _ => (b i).L_le z)

theorem dvd_q (i : ι) : (b i).q ∣ q b :=
  dvd_prod_of_mem (fun i => (b i).q) (mem_univ i)

theorem U_flags (c : Choice b) : Rows.Flags (off b c) (U b c) := by
  intro x y he
  refine prod_congr rfl fun i _ => extra_flags _ (c i) x y fun p hp => he p ?_
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_erase.mpr
    ⟨fun h => (mem_erase.mp ht).1 (Subtype.ext h), t.property⟩⟩

theorem L_flags : Rows.Flags (S b) (L b) := by
  intro x y he
  refine prod_congr rfl fun i _ => binWeight_flags _ x y fun p hp => he p ?_
  obtain ⟨t, _, rfl⟩ := mem_image.mp hp
  exact mem_biUnion.mpr ⟨i, mem_univ _, t.property⟩

theorem off_subset (c : Choice b) : off b c ⊆ S b :=
  biUnion_mono fun _ _ => erase_subset _ _

theorem prime {p : ℕ} (hp : p ∈ S b) : p.Prime := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (b i).hp p hi

theorem prime_dvd_q {p : ℕ} (hp : p ∈ S b) : p ∣ q b := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (dvd_modulus hi).trans (dvd_q b i)

theorem L_dep : Depends (q b) (L b) := of_flags (L_flags b) (fun _ h => prime_dvd_q b h)

theorem U_dep (c : Choice b) : Depends (q b) (U b c) :=
  of_flags (U_flags b c) (fun _ h => prime_dvd_q b (off_subset b c h))

variable {b} (hs : Separate b)
include hs

omit [Fintype ι] in
theorem Separate.disjoint (i j : ι) (h : i ≠ j) :
    Disjoint (b i).S (b j).S := hs h

omit [Fintype ι] in
theorem Separate.coprime : Pairwise (fun i j => (b i).q.Coprime (b j).q) :=
  fun _ _ h => Bin.coprime_of_disjoint (hs h)

omit [Fintype ι] in
theorem Separate.sep (i j : ι) (t : (b i).Letter) (u : (b j).Letter)
    (he : r b i t = r b j u) : i = j := by
  by_contra h
  exact disjoint_left.mp (hs h) t.property (show t.val ∈ (b j).S by
    rw [show t.val = u.val from he]; exact u.property)

theorem Separate.off_coprime (c : Choice b) {p : ℕ} (hp : p ∈ off b c) :
    p.Coprime (d b c) := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨hne, hi⟩ := mem_erase.mp hi
  refine Nat.Coprime.prod_right fun j _ =>
    (Nat.coprime_primes ((b i).hp _ hi) ((b j).prime (c j))).mpr ?_
  intro he
  by_cases h : i = j
  · subst j
    exact hne he
  exact disjoint_left.mp (hs h) hi (he.symm ▸ (c j).property)

theorem Separate.U_mul (c : Choice b) (n : ℕ) : U b c (d b c * n) = U b c n :=
  (U_flags b c).mul (fun _ hp => hs.off_coprime c hp) n

theorem Separate.q_dvd {M : ℕ} (hd : ∀ p ∈ S b, p ∣ M) : q b ∣ M := by
  refine prod_dvd M hs.coprime (fun i => ?_) univ
  rw [(b i).q_eq]
  exact prod_dvd M (b i).coprime
    (fun t => hd _ (mem_biUnion.mpr ⟨i, mem_univ i, t.property⟩)) univ

theorem Separate.mark_d (c : Choice b) (z : ℕ) :
    mark (d b c) z = ∏ i, (b i).K (c i) z :=
  mark_step (r b) (fun i => (b i).prime) hs.sep c z

variable {M : ℕ} [NeZero M] (hd : q b ∣ M)
include hd

theorem Separate.L_density : Density M (q b) (L b) :=
  density_prod hs.coprime fun i => (b i).L_density ((dvd_q b i).trans hd)

theorem Separate.U_density (c : Choice b) : Density M (q b) (U b c) :=
  density_prod hs.coprime fun i => (b i).U_density ((dvd_q b i).trans hd) (c i)

variable [DecidableEq ι]
omit hd in
theorem Separate.V_eq (z : ℕ) : V b z = ∏ i, (b i).V z := by
  simp only [V, hs.mark_d]
  exact expect_prod_letters (fun i t => (b i).K t z)

omit hs hd in
theorem A_eq (b : ι → Bin) (z : ℕ) : A b z = ∏ i, (b i).A z :=
  expect_prod_letters (fun i t => (b i).U t z)

omit hd in
theorem Separate.L_eq (z : ℕ) :
    L b z = 𝔼 c : Choice b, mark (d b c) z * U b c z := by
  simp only [L, Bin.L_eq, hs.mark_d, U, ← prod_mul_distrib]
  exact (expect_prod_letters (fun i t => (b i).K t z * (b i).U t z)).symm

theorem Separate.V_density : Density M (q b) (V b) := by
  rw [funext hs.V_eq]
  exact density_prod hs.coprime fun i => (b i).V_density ((dvd_q b i).trans hd)

theorem Separate.second_V : second M (V b) ≤ cap b := by
  rw [funext hs.V_eq, second_prod hs.coprime
    (fun i => (b i).V_density ((dvd_q b i).trans hd))]
  exact prod_le_prod₀ (fun i _ => second_nonneg _ _)
    (fun i _ => (b i).second_V ((dvd_q b i).trans hd))

omit hd in
theorem Separate.V_flags : Rows.Flags (S b) (V b) := by
  intro x y he
  rw [hs.V_eq x, hs.V_eq y]
  refine prod_congr rfl fun i _ => expect_congr rfl fun t _ => ?_
  have hp : t.val ∈ S b := mem_biUnion.mpr ⟨i, mem_univ i, t.property⟩
  simp only [Bin.K, mark, he _ hp]

end Fixed
end Chowla.Entropy
