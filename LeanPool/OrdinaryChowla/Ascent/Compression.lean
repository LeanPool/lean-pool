/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ascent.Pull
public import LeanPool.OrdinaryChowla.Ascent.Word
public import LeanPool.OrdinaryChowla.Entropy.Ascend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row compression for one fixed choice of bins -/

@[expose] public section
noncomputable section

/-! ## Raising the residue weight by a tuple of independent bins -/

section

open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Weight

variable {ι : Type*} [Fintype ι] (w : Weight) {b : ι → Bin}

/-- The new weight uses the product of the old period and all bin primes. -/
def extend (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M) : Weight where
  M := w.M * Fixed.q b
  pos := Nat.mul_pos w.pos (Fixed.q_pos _)
  W := fun z => w.W z * Fixed.L b z
  nonneg := fun z => mul_nonneg (w.nonneg _) (Fixed.L_nonneg _ _)
  periodic := (w.periodic.of_dvd (dvd_mul_right _ _)).mul
    ((Fixed.L_dep b).of_dvd (dvd_mul_left _ _))
  invariant := by
    intro d hd z
    obtain ⟨h₁, h₂⟩ := Nat.coprime_mul_iff_right.mp hd
    rw [w.invariant d h₁ z, (Fixed.L_flags b).mul
      (fun _ hp => h₂.symm.coprime_dvd_left (Fixed.prime_dvd_q b hp)) z]
  mass := by
    intro u k
    let : NeZero (w.M * Fixed.q b) := ⟨(Nat.mul_pos w.pos (Fixed.q_pos _)).ne'⟩
    have hL := hs.L_density (M := w.M * Fixed.q b) (dvd_mul_left _ _)
    have hm : w.M ∣ w.M * Fixed.q b := dvd_mul_right _ _
    have hw := w.periodic.of_dvd hm
    rw [Haar.I_eq_mean u k _ (hw.mul (hL.depends.of_dvd hL.divides)),
      Haar.mean_mul _ hm hL.divides hc.symm w.periodic hL.depends, hL.integral, mul_one]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (w.mean_le u hm)

theorem extend_bound {B R : ℝ} (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hw : ∀ z, w.W z ≤ B) (hR : Fixed.cap b ≤ R) (z : ℕ) :
    (w.extend hs hc).W z ≤ B * R ^ 2 :=
  mul_le_mul (hw z) ((Fixed.L_le _ _).trans
    (pow_le_pow_left₀ (Fixed.cap_pos b).le hR 2))
    (Fixed.L_nonneg _ _) ((w.nonneg z).trans (hw z))

theorem d_dvd_q (b : ι → Bin) (c : Fixed.Choice b) : Fixed.d b c ∣ Fixed.q b :=
  prod_dvd_prod_of_dvd (fun i => (c i).val) (fun i => (b i).q)
    (fun i _ => (b i).dvd_q _)

theorem row_invariant (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (c : Fixed.Choice b) (z : ℕ) :
    w.W (Fixed.d b c * z) * Fixed.U b c (Fixed.d b c * z) = w.W z * Fixed.U b c z := by
  rw [w.invariant _ (hc.coprime_dvd_left (d_dvd_q b c)), hs.U_mul c]

theorem row_bdd (b : ι → Bin) (c : Fixed.Choice b) :
    Bdd (fun _ n => w.W n * Fixed.U b c n) := by
  let : NeZero (Fixed.q b) := ⟨(Fixed.q_pos b).ne'⟩
  exact w.bdd.mul (Fixed.U_dep b c).bdd

/-- Total normalized incidence weight on the block. -/
theorem block_mass (u : Cut) {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    I u t (fun _ n => (t : ℝ)⁻¹ * ∑ v : Fin N, w.W (n + v) / N) ≤ 1 := by
  have hsum : Bdd (fun _ n => ∑ v : Fin N, w.W (n + v)) :=
    bdd_sum univ (fun v : Fin N => fun _ n => w.W (n + v))
      fun v _ => (w.periodic.shift v).bdd
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [I_const_mul u t _ (hsum.mul (bdd_const _)), I_mul_const u t hsum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (w.mean_block u t N) (by positivity)) (by positivity))
  exact le_of_eq (by field_simp)

end Chowla.Ascent.Weight

end

/-! ## Public residues and the tuple of row messages -/

section

open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] {H N : ℕ}
  (w : Weight) (b : ι → Bin) (a : Code H)

/-- Public residue of the starting point modulo the combined period. -/
abbrev Public := Fin (w.M * Fixed.q b)
/-- A dictionary word for each choice of divisors. -/
abbrev Private := Fixed.Choice b → ↥a.book

/-- Public residue and private words read from the block starting at `n`. -/
def label (X n : ℕ) : Public w b × Private b a :=
  (⟨n % (w.M * Fixed.q b), Nat.mod_lt _ (Nat.mul_pos w.pos (Fixed.q_pos _))⟩,
    fun c => ⟨a.read X (base (Fixed.d b c) n), a.mem _ _⟩)

/-- The message selected by a particular divisor choice. -/
def messages (_ : Public w b) (c : Fixed.Choice b) (i : Private b a) : ↥a.book := i c

/-- Predicted sign from a dictionary entry, adjusted by the Liouville sign of the divisor. -/
def read (hsize : ∀ c, N ≤ Fixed.d b c * H)
    (_ : Public w b) (v : Fin N) (c : Fixed.Choice b) (x : ↥a.book) : ℝ :=
  L (Fixed.d b c) * x.val (index (Fixed.d_pos b c) (hsize c) v)

/-- Periodic weight at the translated public residue. -/
def lower (z : Public w b) (v : Fin N) : ℝ := w.W (z.val + v)

theorem read_bound (hsize : ∀ c, N ≤ Fixed.d b c * H)
    (z : Public w b) (v : Fin N) (c : Fixed.Choice b) (x : ↥a.book) :
    |read w b a hsize z v c x| ≤ 1 := by
  rw [read, abs_mul, abs_L_eq (Fixed.d_pos b c), one_mul]
  exact a.bound x.val x.property _

theorem residue (X n v : ℕ) :
    (label w b a X n).1.val + v ≡ n + v [MOD w.M * Fixed.q b] :=
  (Nat.mod_modEq n (w.M * Fixed.q b)).add_right v

theorem upper_at (X n : ℕ) (v : Fin N) :
    lower w b (label w b a X n).1 v *
      Fixed.L b ((label w b a X n).1.val + v) = w.W (n + v) * Fixed.L b (n + v) :=
  congrArg₂ (· * ·) (w.periodic _ _ ((residue w b a X n v).of_dvd (dvd_mul_right _ _)))
    (Fixed.L_dep b _ _ ((residue w b a X n v).of_dvd (dvd_mul_left _ _)))

variable [DecidableEq ι]

/-- Incidence weights on divisor choices at each public residue and offset. -/
def weights (N : ℕ) : Public w b → Fin N → Fixed.Choice b → ℝ :=
  incidence (Fixed.r b) Fin.val (lower w b)

theorem mass (hs : Fixed.Separate b) (X n : ℕ) (v : Fin N) :
    rowMass (weights w b N (label w b a X n).1 v) =
      (w.W (n + v) * Fixed.L b (n + v)) / N := by
  apply Eq.trans (incidence_mass (Fixed.r b) Fin.val (lower w b)
    (fun i => (b i).prime) hs.sep (label w b a X n).1 v)
  exact congrArg (· / (N : ℝ)) (upper_at w b a X n v)

theorem at_position (X n : ℕ) (v : Fin N) (c : Fixed.Choice b) :
    weights w b N (label w b a X n).1 v c =
      (Fintype.card (Fixed.Choice b) : ℝ)⁻¹ / N *
        (w.W (n + v) * Fixed.U b c (n + v) * Erase.mark (Fixed.d b c) (n + v)) := by
  let y := (label w b a X n).1.val + v
  have hw : w.W y = w.W (n + v) :=
    w.periodic _ _ ((residue w b a X n v).of_dvd (dvd_mul_right _ _))
  have hq : y ≡ n + v.val [MOD Fixed.q b] :=
    (residue w b a X n v).of_dvd (dvd_mul_left _ _)
  have hu := Fixed.U_dep b c _ _ hq
  have hd := Haar.Depends.mark (Fixed.d b c) _ _ (hq.of_dvd (Weight.d_dvd_q b c))
  change (Fintype.card (Fixed.Choice b) : ℝ)⁻¹ / N * w.W y *
    Erase.mark (Fixed.d b c) y * Fixed.U b c y = _
  rw [hw, hu, hd]
  ring

/-- Prediction risk before the private messages are compressed. -/
def input (u : Cut) (t : ℕ)
    (hsize : ∀ c, N ≤ Fixed.d b c * H) (f : Obs) : ℝ :=
  Ordinary.risk u t (fun _ _ => (t : ℝ)⁻¹) (label w b a) (weights w b N)
    (fun v X n => f X (n + v)) (readRows (messages w b a) (read w b a hsize))

theorem input_eq (u : Cut) (t : ℕ) (hsize : ∀ c, N ≤ Fixed.d b c * H) {f : Obs}
    (hf : UnitBound f) :
    input w b a u t hsize f = 𝔼 c : Fixed.Choice b,
      I u t (rowLoss (Fixed.d_pos b c) (hsize c)
        (fun z => w.W z * Fixed.U b c z) a f) / (t * (N : ℝ)) := by
  let F (c : Fixed.Choice b) := rowLoss (Fixed.d_pos b c) (hsize c)
    (fun z => w.W z * Fixed.U b c z) a f
  have hb (c) : Bdd (F c) :=
    rowLoss_bdd _ _ (w.row_bdd b c) _ hf.bdd
  rw [expect_eq_sum_div_card, ← sum_div, ← I_sum u t univ F (fun c _ => hb c)]
  have hs := bdd_sum univ F (fun c _ => hb c)
  rw [div_eq_mul_inv, div_eq_mul_inv, ← I_mul_const u t hs,
    ← I_mul_const u t (hs.mul (bdd_const _))]
  apply I_congr
  intro X n _ _
  simp only [at_position]
  simp only [readRows, Function.comp_apply, read, messages, F, rowLoss, label]
  rw [sum_comm]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun c _ => sum_congr rfl fun v _ => ?_
  rw [card_univ]
  ring

end Chowla.Ascent.Packet

end

/-! ## Extracting the next ordinary code from the finite decoder -/

section

open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H N : ℕ} (u : Cut) (t : ℕ)
  (w : Weight) (b : ι → Bin) (a : Code H)

theorem choice_card : Fintype.card (Fixed.Choice b) ≤ ⌊Fixed.X b⌋₊ := by
  apply Nat.le_floor
  rw [Fintype.card_pi, Nat.cast_prod]
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro i _
  rw [(b i).card]
  exact (div_le_one (b i).x_pos).mp (b i).mass_le_one

/-- Normalized loss of a word determined by the packet labels. -/
theorem output_eq (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (Z : Public w b → Fin N → Private b a → ℝ) (a' : Code N)
    (ha : ∀ X n v, a'.read X n v = Z (label w b a X n).1 v (label w b a X n).2)
    {f : Obs} (hf : UnitBound f) :
    Ordinary.singleRisk u t (fun _ _ => (t : ℝ)⁻¹) (label w b a) (weights w b N)
      (fun v X n => f X (n + v)) Z = err u t f (w.extend hs hc).W a' := by
  have h := blockLoss_bdd a' hf.bdd (w.extend hs hc).bdd
  rw [err, div_eq_mul_inv, ← I_mul_const u t h]
  apply I_congr
  intro X n _ _
  simp only [mass w b a hs, ha, blockLoss, mul_sum, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  simp only [Weight.extend]
  rw [mul_inv]
  ring

omit [DecidableEq ι] in
theorem cost_le {M d : ℕ} (a' : Code N) (hM : 0 < M) {C θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hd : d ≤ ⌊Fixed.X b⌋₊)
    (h : (a'.book.card : ℝ) ≤ M * Real.exp (θ * (d * C))) :
    a'.cost ≤ Real.log (2 * (M : ℝ)) + θ * ⌊Fixed.X b⌋₊ * C := by
  have ha : (0 : ℝ) < a'.book.card := by exact_mod_cast a'.card_pos
  rw [Code.cost, Real.log_le_iff_le_exp (by positivity), Real.exp_add,
    Real.exp_log (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  rw [← mul_assoc, mul_assoc θ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hC) hθ)) (by positivity)

theorem extract (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hsize : ∀ c, N ≤ Fixed.d b c * H)
    {C θ β J : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (h : Ordinary.StageOutput u t (fun _ _ => (t : ℝ)⁻¹) (label w b a)
      (weights w b N) (messages w b a) (read w b a hsize) C θ β J) :
    ∃ a' : Code N,
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ) : ℝ)) + θ * ⌊Fixed.X b⌋₊ * C ∧
      ∀ f : Obs, UnitBound f →
        √(err u t f (w.extend hs hc).W a') ≤
          √(input w b a u t hsize f) + 2 * √β + √(√(8 * J)) := by
  obtain ⟨S, _, hbound, hcost, he⟩ := h
  let p := Ordinary.labelMass u t (fun _ _ => (t : ℝ)⁻¹) (label w b a)
  let Z := decoded p (weights w b N) (messages w b a) (read w b a hsize) S
  let a' : Code N := {
    book := dictionary p (weights w b N) (messages w b a) (read w b a hsize) S
    read := fun X n v => Z (label w b a X n).1 v (label w b a X n).2
    mem := fun X n => decoded_mem_dictionary p _ _ _ _ _ _
    bound := hbound }
  refine ⟨a', cost_le b a' (Nat.mul_pos w.pos (Fixed.q_pos _)) hC hθ (choice_card b) ?_, ?_⟩
  · rw [show Fintype.card (Public w b) = _ from Fintype.card_fin _] at hcost
    exact hcost
  intro f hf
  rw [← output_eq u t w b a hs hc Z a' (fun _ _ _ => rfl) hf]
  exact he (fun v X n => f X (n + v)) (fun v => hf.bdd.comp (· + v.val))

end Chowla.Ascent.Packet

end

open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H N D t : ℕ}
  (u : Cut) (w : Weight) (b : ι → Bin) (a : Code H)

theorem compression (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hwide : ∀ p ∈ Fixed.S b, H ≤ p) (ht : 0 < t) (hN : 0 < N)
    (hsize : ∀ c, N ≤ Fixed.d b c * H)
    {K B ρ θ : ℝ} (hk : ∀ c, (Fixed.d b c : ℝ) * H / N ≤ K)
    (hB : 0 < B) (hw : ∀ z, w.W z ≤ B)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (ha : a.cost ≤ H * ρ / B) :
    ∃ a' : Code N,
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ) : ℝ)) +
        θ * ⌊Fixed.X b⌋₊ * (H * ρ / B) ∧
      ∀ f : Obs, UnitBound f →
        √(err u t f (w.extend hs hc).W a') ≤
          √(input w b a u t hsize f) + 2 * √(((2 : ℝ) ^ Fintype.card ι)⁻¹) +
            √(√(8 * (K * ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ρ * Fixed.cap b / θ))) := by
  classical
  refine extract u t w b a hs hc hsize (by positivity) hθ.le ?_
  have hn : I u t (fun _ _ => (t : ℝ)⁻¹) ≤ 1 := by
    rw [I_const, mul_inv_cancel₀ (by positivity)]
  have hm : I u t (fun _ n => (t : ℝ)⁻¹ * ∑ v : Fin N,
      (w.W (n + v) * Fixed.L b (n + v)) / N) ≤ 1 :=
    (w.extend hs hc).block_mass u ht hN
  refine Ordinary.prime_stage (M := fun _ _ => ↥a.book) u t (fun _ _ => (t : ℝ)⁻¹)
    (label w b a) (Fixed.r b) Fin.val (lower w b)
    (messages w b a) (read w b a hsize) B K ρ θ (fun i => (b i).cap)
    (fun i => (b i).prime) (fun i t => hwide _ (mem_biUnion.mpr
      ⟨i, mem_univ _, t.property⟩)) (fun _ => Subtype.val_injective)
    hs.sep hN hsize hk (bdd_const _) (fun _ _ => by positivity) hn hB
    (fun _ _ => w.nonneg _) (fun _ _ => hw _) (fun i => (b i).U_le)
    ?_ hρ hθ ?_ (read_bound w b a hsize)
  · refine le_trans (le_of_eq (I_congr u t (fun X n _ _ => ?_))) hm
    exact congrArg (_ * ·) (sum_congr rfl (fun v _ => congrArg (· / (N : ℝ))
      (upper_at w b a X n v)))
  · intro z c
    rw [Fintype.card_coe]
    exact a.card_le_exp.trans (Real.exp_le_exp.mpr ha)

theorem input_le (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D)
    (hsize : ∀ c, D * H ≤ Fixed.d b c * H)
    (hDd : ∀ c, D ≤ Fixed.d b c)
    {K : ℝ} (hk : ∀ c, (Fixed.d b c : ℝ) ≤ K * D)
    {f : Obs} (hf : UnitBound f) :
    input w b a u (D * t) hsize f ≤
      K ^ 2 * (𝔼 c, err u t (pull (Fixed.d b c) f)
        (fun n => w.W n * Fixed.U b c n) a) := by
  rw [input_eq w b a u (D * t) hsize hf, mul_expect]
  refine expect_le_expect fun c _ => norm_rowLoss u ht hH hD (Fixed.d_pos b c)
    (hDd c) (hsize c) (hk c) (fun z => mul_nonneg (w.nonneg _) (Fixed.U_nonneg b c z))
    (w.row_bdd b c) (w.row_invariant hs hc c) a hf

end Chowla.Ascent.Packet
