/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Upper
public import LeanPool.OrdinaryChowla.Rows.Setting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The fitted composite and prime rows -/

@[expose] public section
noncomputable section

/-! ## The common public record

For a prime query at a site v, the decoder reconstructs the row residue from
the hypothesis that the site is a hit. The record itself stores no such
prime or residue. All dictionary ties use one fixed rule.
-/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {J α β : Type*} [Fintype J] {M P H m p : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ : ℝ}

/-- An auxiliary letter paired with its public residue. -/
abbrev Alphabet (β : Type*) (m : ℕ) (b : J → Bin) := β × Fin (m * Fixed.q b)

/-- Weight for fitting the row of the selected divisor. -/
def trainD (b : J → Bin) (W : ℕ → ℝ) (c : Fixed.Choice b) :=
  tilt (Fixed.d b c) W (Fixed.U b c)

/-- Weight for fitting a prime row against a marked divisor row. -/
def trainP (b : J → Bin) (W : ℕ → ℝ) (p : ℕ) (c : Fixed.Choice b) :=
  tilt p W (Erase.mark (Fixed.d b c))

namespace Setting

variable (s : Setting M P H m b W B R δ)

theorem public_pos (s : Setting M P H m b W B R δ) : 0 < m * Fixed.q b :=
  Nat.mul_pos s.m_pos (Fixed.q_pos _)

/-- The stored upper word and the public starting residue. -/
def record (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n : ℕ) :
    Alphabet β m b :=
  (z X n, ⟨n % (m * Fixed.q b), Nat.mod_lt _ s.public_pos⟩)

theorem record_mod (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n) :
    (s.record z X n).2.val ≡ n [MOD m * Fixed.q b] := by
  simp [record, Nat.ModEq]

theorem D_dep (s : Setting M P H m b W B R δ) (c : Fixed.Choice b) :
    Depends (m * Fixed.q b) (trainD b W c) :=
  (((Depends.mark _).of_dvd ((d_dvd b c).trans (dvd_mul_left _ m))).mul
    (s.depends.of_dvd (dvd_mul_right _ _))).mul
    ((Fixed.U_dep b c).of_dvd (dvd_mul_left _ m))

theorem P_dep (s : Setting M P H m b W B R δ) (c : Fixed.Choice b) (p : ℕ) :
    Depends (p * (m * Fixed.q b)) (trainP b W p c) :=
  (((Depends.mark _).of_dvd (dvd_mul_right _ _)).mul
    (s.depends.of_dvd ((dvd_mul_right _ (Fixed.q b)).trans (dvd_mul_left _ p)))).mul
    ((Depends.mark _).of_dvd (((d_dvd b c).trans (dvd_mul_left _ m)).trans
      (dvd_mul_left _ p)))

theorem prime_public (s : Setting M P H m b W B R δ) (hp : p ∈ primes P) :
    p.Coprime (m * Fixed.q b) := by
  refine (s.prime_cop p hp).symm.mul_right ?_
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun q hq => ?_
  exact s.prime_suffix hp (mem_biUnion.mpr ⟨i, mem_univ _, hq⟩)

/-- Chinese remainder representative satisfying the prime and public residue conditions. -/
def query (s : Setting M P H m b W B R δ) (d : Alphabet β m b)
    (hp : p ∈ primes P) (v : ℕ) : ℕ :=
  (Nat.chineseRemainder (s.prime_public hp) (p - v%p) d.2.val).val

theorem query_mod (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n : ℕ)
    (hp : p ∈ primes P) (v : ℕ) (hv : p ∣ n + v) :
    s.query (s.record z X n) hp v ≡ n [MOD p * (m * Fixed.q b)] := by
  have he : p ∣ (p - v%p) + v := by
    rw [dvd_at_remainder, Nat.sub_add_cancel (Nat.mod_lt _ (mem_primes.mp hp).2.pos).le]
  have h : p - v%p ≡ n [MOD p] :=
    Nat.ModEq.add_right_cancel' v ((Nat.modEq_zero_iff_dvd.mpr he).trans
      (Nat.modEq_zero_iff_dvd.mpr hv).symm)
  have hs := (Nat.chineseRemainder (s.prime_public hp) (p - v%p)
    (s.record z X n).2.val).prop
  exact (Nat.modEq_and_modEq_iff_modEq_mul (s.prime_public hp)).mp
    ⟨hs.1.trans h, hs.2.trans (s.record_mod z X n)⟩

variable [Fintype α] [Nonempty α]

/-- The two lifted dictionaries. -/
def Dwords (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ) (c : Fixed.Choice b) :=
  liftWords (s.composite c).divisor (s.composite c).short A

/-- Candidate row words obtained by lifting the shorter words along a prime. -/
def Pwords (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ) (hp : p ∈ primes P) :=
  liftWords (s.prime hp).divisor (s.prime hp).short A

/-- The fitted composite label and its block. -/
def Dletter (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P * H) → ℝ) (d : Alphabet β m b) (c : Fixed.Choice b) : α :=
  best (fun a => distance (trainD b W c) d.2.val (s.Dwords A c a) (U d.1))

/-- Best fitting divisor word for the recorded letter and the choice of divisors. -/
def Dword (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P * H) → ℝ) (d : Alphabet β m b) (c : Fixed.Choice b) : Fin (P * H) → ℝ :=
  s.Dwords A c (s.Dletter A U d c)

/-- Divisor word read from the record at a given cutoff and starting point. -/
def Dblock (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P * H) → ℝ) (z : ℕ → ℕ → β) (c : Fixed.Choice b) : Block (P * H) :=
  fun X n => s.Dword A U (s.record z X n) c

variable [DecidableEq J]

/-- Prime letter minimizing the mean discrepancy against the fitted divisor words. -/
def Pletter (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P * H) → ℝ) (d : Alphabet β m b) (hp : p ∈ primes P) (n : ℕ) : α :=
  best (fun a => objective (trainP b W p) n (s.Dword A U d) (s.Pwords A hp a))

/-- Prime word decoded from the minimizing letter. -/
def Pword (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P * H) → ℝ) (d : Alphabet β m b) (hp : p ∈ primes P) (n : ℕ) :
    Fin (P * H) → ℝ :=
  s.Pwords A hp (s.Pletter A U d hp n)

/-- Prime word selected for each cutoff and starting position. -/
def Pblock (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P * H) → ℝ) (z : ℕ → ℕ → β) (hp : p ∈ primes P) : Block (P * H) :=
  fun X n => s.Pword A U (s.record z X n) hp n

/-- This decoder uses only the record, the queried prime and the queried site. -/
def decode (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P * H) → ℝ) (d : Alphabet β m b) (p : ℕ) (v : Fin (P * H)) : ℝ :=
  if hp : p ∈ primes P then s.Pword A U d hp (s.query d hp v.val) v else 0

include s
variable {A : α → Fin H → ℝ} (U : β → Fin (P * H) → ℝ) (z : ℕ → ℕ → β)

theorem decodes (h : ∀ a i, |A a i| ≤ 1) :
    Combine.Decodes P H B W (s.record z) (s.decode A U) := by
  constructor
  · intro d p hp v
    rw [decode, dite_eq_left hp]
    exact lift_one h (s.prime hp).divisor (s.prime hp).short _ _
  refine ⟨fun d v => W (d.2.val + v.val), fun d v => ⟨s.nonneg _, s.bound _⟩, ?_⟩
  intro X n v
  exact s.depends _ _ (((s.record_mod z X n).of_dvd (dvd_mul_right _ _)).add_right _)

theorem decode_hit (A : α → Fin H → ℝ) (X n : ℕ)
    (hp : p ∈ primes P) (v : Fin (P * H)) (hv : p ∣ n + v.val) :
    s.decode A U (s.record z X n) p v = s.Pblock A U z hp X n v := by
  have he := s.query_mod z X n hp v.val hv
  let d := s.record z X n
  have hh (a) :
      objective (trainP b W p) (s.query d hp v.val) (s.Dword A U d) (s.Pwords A hp a) =
      objective (trainP b W p) n (s.Dword A U d) (s.Pwords A hp a) := by
    refine expect_congr rfl fun c _ => expect_congr rfl fun i _ => ?_
    exact congrArg (· * _) (s.P_dep c p _ _ (he.add_right i.val))
  rw [decode, dite_eq_left hp]
  unfold Pblock Pword Pletter
  rw [funext hh]

omit [DecidableEq J] in
theorem Dbest (A : α → Fin H → ℝ) (X n : ℕ) (c : Fixed.Choice b) (a : α) :
    distance (trainD b W c) n (s.Dblock A U z c X n) (U (z X n)) ≤
      distance (trainD b W c) n (s.Dwords A c a) (U (z X n)) := by
  have he (w : Fin (P * H) → ℝ) : distance (trainD b W c) n w (U (z X n)) =
      distance (trainD b W c) (s.record z X n).2.val w (U (z X n)) := by
    refine expect_congr rfl fun i _ => ?_
    exact congrArg (· * _) (s.D_dep c _ _ ((s.record_mod z X n).symm.add_right i.val))
  rw [he, he (s.Dwords A c a)]
  exact best_le (fun a => distance (trainD b W c) (s.record z X n).2.val
    (s.Dwords A c a) (U (z X n))) a

end Setting
end Chowla.Rows

end

/-! ## Bounds and identities for the reference weights -/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)
variable {J : Type*} [Fintype J] {M P H m p : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ : ℝ}

/-- Uniform bound for the enlarged training weights. -/
def maxWeight (P : ℕ) (B R : ℝ) : ℝ := B * (1 + R + 5 * P)

/-- Lower measure after the choices inside a fixed suffix have been averaged. -/
def lowerW [DecidableEq J] (b : J → Bin) (W : ℕ → ℝ) (P n : ℕ) : ℝ :=
  W n * (1 + Fixed.A b n + Fixed.V b n + top P n)

/-- Upper envelope given by the product of the base weight and the bin weights. -/
def upperW (b : J → Bin) (W : ℕ → ℝ) (n : ℕ) : ℝ :=
  W n * Fixed.L b n

namespace Setting
variable (s : Setting M P H m b W B R δ)
include s

theorem cap_nonneg : 0 ≤ maxWeight P B R := by
  have := s.B_nonneg
  have := s.R_nonneg
  unfold maxWeight
  positivity

theorem fullD_mul (c : Fixed.Choice b) (n) :
    full W (Fixed.U b c) (top P) (Fixed.d b c * n) = full W (Fixed.U b c) (top P) n := by
  rw [full, s.Wd, s.separate.U_mul, (top_flags P).mul (fun _ h => (s.composite_prime c h).symm)]
  rfl

theorem fullD_bound (c : Fixed.Choice b) (n) :
    full W (Fixed.U b c) (top P) n ≤ maxWeight P B R := by
  have ht := top_nonneg P n
  have hu := Fixed.U_nonneg b c n
  refine mul_le_mul (s.bound n) ?_ (by positivity) s.B_nonneg
  linarith [(Fixed.U_le b c n).trans s.cap, top_le P n, Nat.cast_nonneg (α := ℝ) P]

theorem trainD_bdd (c : Fixed.Choice b) : Bdd fun _ n => trainD b W c n :=
  (s.composite c).tilt_bdd (s.U_aux c)

theorem trainD_nonneg (c : Fixed.Choice b) (n) : 0 ≤ trainD b W c n :=
  (s.composite c).tilt_nonneg (s.U_aux c) n

theorem trainP_bdd (hp : p ∈ primes P) (c : Fixed.Choice b) :
    Bdd fun _ n => trainP b W p c n :=
  (s.prime hp).mark_bdd.mul
    <| ((Depends.mark _).of_dvd ((d_dvd b c).trans s.suffix_dvd)).bdd

theorem trainP_nonneg (hp : p ∈ primes P) (c : Fixed.Choice b) (n) :
    0 ≤ trainP b W p c n := mul_nonneg ((s.prime hp).mark_nonneg _) (Erase.mark_nonneg _ _)

theorem errD_nonneg (c : Fixed.Choice b) {N : ℕ} {Y a : Block N} (u : Cut) (k : ℕ)
    (ha : One a) (hy : One Y) : 0 ≤ err u k (trainD b W c) a Y :=
  err_nonneg u k (s.trainD_bdd c) (s.trainD_nonneg c) ha hy

omit [NeZero M] s in
theorem prime_swap (c : Fixed.Choice b) (n) :
    (𝔼 p ∈ primes P, trainP b W p c n) = tilt (Fixed.d b c) W (top P) n := by
  unfold trainP tilt rowWeight top markMean
  rw [← expect_mul, ← expect_mul]
  ring

theorem W_bdd : Bdd fun _ n => W n := (s.depends.of_dvd s.base_dvd).bdd

theorem upper_bdd : Bdd fun _ n => upperW b W n :=
  s.W_bdd.mul ((Fixed.L_dep b).of_dvd s.suffix_dvd).bdd

theorem upper_nonneg (n) : 0 ≤ upperW b W n :=
  mul_nonneg (s.nonneg _) (Fixed.L_nonneg _ _)

variable [DecidableEq J]

theorem fullP_mul (hp : p ∈ primes P) (n) :
    full W (Fixed.V b) (otherMark P p) (p * n) = full W (Fixed.V b) (otherMark P p) n := by
  have hc (r) (hr : r ∈ (primes P).erase p) : r.Coprime p :=
    (Nat.coprime_primes (mem_primes.mp (mem_of_mem_erase hr)).2 (mem_primes.mp hp).2).mpr
      (mem_erase.mp hr).1
  rw [full, s.Wp p hp, s.separate.V_flags.mul (fun _ h => (s.prime_suffix hp h).symm),
    (other_flags P p).mul hc]
  rfl

theorem V_le (n) : Fixed.V b n ≤ 3 * (P : ℝ) := by
  unfold Fixed.V
  refine (expect_le_expect (g := fun _ => (3 : ℝ) * P) ?_).trans_eq (Fintype.expect_const _)
  intro c _
  unfold Erase.mark
  split
  · exact_mod_cast s.hi c
  positivity

theorem fullP_bound (hp : p ∈ primes P) (n) :
    full W (Fixed.V b) (otherMark P p) n ≤ maxWeight P B R := by
  have ht := other_nonneg P p n
  have hv := (s.V_aux hp).nonneg n
  refine mul_le_mul (s.bound n) ?_ (by positivity) s.B_nonneg
  linarith only [s.V_le n, (other_le P p n).trans (top_le P n), s.R_nonneg]

omit [NeZero M] s in
theorem A_nonneg (n) : 0 ≤ Fixed.A b n :=
  expect_nonneg fun _ _ => Fixed.U_nonneg _ _ _

theorem V_nonneg (n) : 0 ≤ Fixed.V b n :=
  (s.separate.V_density s.suffix_dvd).nonneg n

theorem lower_bdd : Bdd fun _ n => lowerW b W P n := by
  have hA := bdd_expect univ (fun c _ n => Fixed.U b c n)
    (fun c _ => (s.U_aux c).depends.bdd)
  have hV := ((s.separate.V_density s.suffix_dvd).depends.of_dvd s.suffix_dvd).bdd
  have ht := (top_flags P).depends s.prime_dvd
  exact s.W_bdd.mul ((((bdd_const 1).add hA).add hV).add ht.bdd)

theorem lower_nonneg (n) : 0 ≤ lowerW b W P n :=
  mul_nonneg (s.nonneg _) (add_nonneg (add_nonneg
    (add_nonneg zero_le_one (A_nonneg (b := b) n)) (s.V_nonneg n)) (top_nonneg _ _))

theorem lowerD (n) :
    (𝔼 c, full W (Fixed.U b c) (top P) n) ≤ lowerW b W P n := by
  simp only [full, ← mul_expect, expect_add_distrib, Fintype.expect_const]
  unfold lowerW Fixed.A
  exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right (s.V_nonneg n)) le_rfl)
    (s.nonneg n)

theorem lowerP (p n) : full W (Fixed.V b) (otherMark P p) n ≤ lowerW b W P n := by
  refine mul_le_mul_of_nonneg_left ?_ (s.nonneg n)
  linarith only [A_nonneg (b := b) n, other_le P p n]

theorem upperD (n) :
    (𝔼 c, trainD b W c n) = upperW b W n := by
  rw [upperW, s.separate.L_eq, mul_expect]
  refine expect_congr rfl fun c _ => ?_
  unfold trainD tilt rowWeight
  ring

omit [NeZero M] s in
theorem trainP_avg (p n) : (𝔼 c, trainP b W p c n) = tilt p W (Fixed.V b) n := by
  unfold trainP tilt Fixed.V
  rw [mul_expect]

end Setting
end Chowla.Rows

end

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)

variable {J α β : Type*} [Fintype J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P * H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s ha

theorem one_D (U : β → Fin (P * H) → ℝ) (z : ℕ → ℕ → β) (c : Fixed.Choice b) :
    One (s.Dblock A U z c) :=
  fun _ _ _ => lift_one ha (s.composite c).divisor (s.composite c).short _ _

include hu in
theorem train_composite (u : Cut) (k : ℕ) (hy : UnitBound Y) (c : Fixed.Choice b) :
    err u k (trainD b W c) (s.Dblock A U z c)
        (pull (s.composite c).divisor (s.composite c).short (select A a)) ≤
      8 * err u k (trainD b W c)
        (pull (s.composite c).divisor (s.composite c).short (select A a)) (view (P * H) Y) +
      8 * err u k (trainD b W c) (view (P * H) Y) (select U z) := by
  have h := train u k (β := Unit) (Ω := fun _ => trainD b W c)
    (W := trainD b W c) (Q := fun _ => select U z)
    (fun _ => s.trainD_bdd c) (fun _ => s.trainD_nonneg c)
    (fun _ => Fintype.expect_const _) (s.one_D ha U z c)
    (one_pull (s.composite c).divisor (s.composite c).short (one_select ha a))
    (fun _ => one_select hu z) (one_view hy (P * H))
  simp only [objective, Fintype.expect_const] at h
  exact h fun X n => s.Dbest U z A X n c (a X (origin (Fixed.d b c) n))

include hu in
theorem composite_fit (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t * H * δ) (c : Fixed.Choice b)
    (hkl : k ≤ Fixed.d b c * l) (hl : Fixed.d b c * l ≤ F) :
    err u k (out (Fixed.d b c) W (top P)) (s.Dblock A U z c) (view (P * H) Y) ≤
      32 * (6 * (Fixed.d b c : ℝ) * (err u l (full W (Fixed.U b c) (top P))
        (select A a) (view H Y) + maxWeight P B R * (4 * τ)) +
        err u k (trainD b W c) (view (P * H) Y) (select U z)) + 138 * k * δ :=
  (s.composite c).fit (s.U_aux c) (s.top_aux c) hr hc ha
    (fun X n => s.Dletter A U (s.record z X n) c) a hy hkl hl
    (s.fullD_mul c) s.cap_nonneg (s.fullD_bound c)
    (s.train_composite ha hu a z u k hy.bound c)

variable [DecidableEq J]

theorem one_P (U : β → Fin (P * H) → ℝ) (z : ℕ → ℕ → β) (hp : p ∈ primes P) :
    One (s.Pblock A U z hp) :=
  fun _ _ _ => lift_one ha (s.prime hp).divisor (s.prime hp).short _ _

theorem train_prime (U : β → Fin (P * H) → ℝ) (u : Cut) (k : ℕ) (hy : UnitBound Y)
    (hp : p ∈ primes P) :
    err u k (tilt p W (Fixed.V b)) (s.Pblock A U z hp)
        (pull (s.prime hp).divisor (s.prime hp).short (select A a)) ≤
      8 * err u k (tilt p W (Fixed.V b))
        (pull (s.prime hp).divisor (s.prime hp).short (select A a)) (view (P * H) Y) +
      8 * (𝔼 c, err u k (trainP b W p c) (view (P * H) Y) (s.Dblock A U z c)) := by
  refine train u k (s.trainP_bdd hp) (s.trainP_nonneg hp) (trainP_avg p)
    (s.one_P ha U z hp)
    (one_pull (s.prime hp).divisor (s.prime hp).short (one_select ha a))
    (s.one_D ha U z) (one_view hy (P * H)) ?_
  intro X n
  exact best_le (fun j => objective (trainP b W p) n (s.Dword A U (s.record z X n))
    (s.Pwords A hp j)) (a X (origin p n))

theorem prime_fit (U : β → Fin (P * H) → ℝ) (hy : Fit u F Y τ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (α × α)) + 18 ≤ t * H * δ)
    (hp : p ∈ primes P) (hkl : k ≤ p * l) (hl : p * l ≤ F) :
    err u k (out p W (otherMark P p)) (s.Pblock A U z hp) (view (P * H) Y) ≤
      32 * (6 * (p : ℝ) * (err u l (full W (Fixed.V b) (otherMark P p))
        (select A a) (view H Y) + maxWeight P B R * (4 * τ)) +
        (𝔼 c, err u k (trainP b W p c) (view (P * H) Y) (s.Dblock A U z c))) + 138 * k * δ :=
  (s.prime hp).fit (s.V_aux hp) (s.other_aux hp) hr hc ha
    (fun X n => s.Pletter A U (s.record z X n) hp n) a hy hkl hl
    (s.fullP_mul hp) s.cap_nonneg (s.fullP_bound hp)
    (s.train_prime ha a z U u k hy.bound hp)

end Setting
end Chowla.Rows
