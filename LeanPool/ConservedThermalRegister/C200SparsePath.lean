/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.CarryBounds
public import LeanPool.ConservedThermalRegister.C200PhysicalStorage
public import LeanPool.ConservedThermalRegister.U3.Address
public import LeanPool.ConservedThermalRegister.U3.Projection
public import LeanPool.ConservedThermalRegister.U3.Weights
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Sparse Path -/

@[expose] public section
namespace C200.Physical.Patch
open U3 Finset C200.Entropy.Pulse
noncomputable section

/-- Signed multiplicity of each original adjacent triple used by exact
deepest-first address normalization. -/
def coeffs : (n : ℕ) → (Fin n → ℤ) → Carry → Fin n → ℤ
  | 0, _, _ => fun i => i.elim0
  | n + 1, x, c =>
    Fin.snoc (coeffs n (fun i => x i.castSucc) (carryStep (x (Fin.last n)) c))
      (quot (x (Fin.last n)) c)

/-- Value of the integer combination of physically available moves on a patch
against an arbitrary integer test coordinate. -/
def trip (f : ℕ → ℤ) (i : ℕ) :=
  2 * f i - f (i + 1) + 2 * f (i + 2)

/-- Identity as raw integer vectors, not merely a modular charge invariant.
Normalizing a rotor block uses exactly its computed signed triple counts,
producing the binary residual and the two anchor coefficients. -/
theorem raw_decomposition (n : ℕ) (x : Fin n → ℤ) (c : Carry) (f : ℕ → ℤ) :
    (∑ i : Fin n, x i * f (i.val + 2)) + c.1 * f (n + 1) + c.2 * f n =
      (∑ i : Fin n, bit ((C200.Entropy.Pulse.normalize n x c).1 i) * f (i.val + 2)) +
            (∑ i : Fin n, coeffs n x c i * trip f i.val) +
          (C200.Entropy.Pulse.normalize n x c).2.1 * f 1 +
        (C200.Entropy.Pulse.normalize n x c).2.2 * f 0 :=
  by
  induction n generalizing c with
  | zero => simp [coeffs, C200.Entropy.Pulse.normalize]
  | succ n ih =>
    let X (i : Fin n) := x i.castSucc
    let y := x (Fin.last n)
    let t := quot y c
    let c' := carryStep y c
    have h := ih X c'
    have s := digit_split y c
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
      C200.Entropy.Pulse.normalize, coeffs, Fin.snoc_castSucc, Fin.snoc_last]
    change
      (∑ i : Fin n, X i * f (i.val + 2)) + y * f (n + 2) + c.1 * f (n + 2) + c.2 * f (n + 1) =
        (∑ i : Fin n, bit ((C200.Entropy.Pulse.normalize n X c').1 i) * f (i.val + 2)) +
                bit (emit y c) * f (n + 2) +
              ((∑ i : Fin n, coeffs n X c' i * trip f i.val) + t * trip f n) +
            (C200.Entropy.Pulse.normalize n X c').2.1 * f 1 +
          (C200.Entropy.Pulse.normalize n X c').2.2 * f 0
    dsimp only [c', carryStep] at h ⊢
    unfold trip at h ⊢
    dsimp only [t] at *
    linear_combination h + f (n + 2) * s

/-- Total signed-triple word length grows only linearly in depth times the
input magnitude: the existing exact carry norm is an isometry with drift. -/
theorem coeffs_length (n : ℕ) (x : Fin n → ℤ) (c : Carry) :
    (∑ i : Fin n, |(coeffs n x c i : ℝ)|) ≤
      n * (‖carryCoord c‖ + ∑ i : Fin n, (|(x i : ℝ)| + 1)) :=
  by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    let X (i : Fin n) := x i.castSucc
    let y := x (Fin.last n)
    let c' := carryStep y c
    have h := ih X c'
    have step := carry_step_norm y c
    have co := (coord_components c').2
    have one : |(quot y c : ℝ)| ≤ ‖carryCoord c'‖ :=
      by
      change |(↑((-2) * quot y c : ℤ) : ℝ)| ≤ 2 * ‖carryCoord c'‖ at co
      push_cast at co; rw [abs_mul] at co; norm_num at co; linarith
    let T := ‖carryCoord c‖ + ∑ i : Fin n, (|(X i : ℝ)| + 1) + (|(y : ℝ)| + 1)
    have lh : ‖carryCoord c'‖ + (∑ i : Fin n, (|(X i : ℝ)| + 1)) ≤ T := by
      dsimp [T, c']
      linarith
    have bound : |(quot y c : ℝ)| ≤ T :=
      by
      have nonneg : 0 ≤ ∑ i : Fin n, (|(X i : ℝ)| + 1) := sum_nonneg fun _ _ => by positivity
      linarith
    simp only [Fin.sum_univ_castSucc, coeffs, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_succ]
    change
      (∑ i : Fin n, |(coeffs n X c' i : ℝ)|) + |(quot y c : ℝ)| ≤
        (↑n + 1) * (‖carryCoord c‖ + ((∑ i : Fin n, (|(X i : ℝ)| + 1)) + (|(y : ℝ)| + 1)))
    rw [← add_assoc (‖carryCoord c‖)]; change _ ≤ (↑n + 1) * T
    rw [add_mul, one_mul];
    exact add_le_add (h.trans (mul_le_mul_of_nonneg_left lh (Nat.cast_nonneg _))) bound

/-- Every residue is emitted by at most 2^d-1 unit moves at the final dry
site, using the actual odd native weight F_d, even before any neutral move. -/
theorem tip_generator (n : ℕ) (g : G (n + 1)) :
    ∃ q : ℕ, q < 2 ^ (n + 1) ∧ (F (n + 1) : G (n + 1)) * (q : G (n + 1)) = g :=
  by
  let d := n + 1
  let a := F d
  have odd : a % 2 = 1 := F_odd n
  have div : (2 : ℤ) ∣ 1 - a := by omega
  have hmod : ((1 - a * invApprox a d : ℤ) : G d) = 0 :=
    by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    rw [inv_error]; push_cast; exact pow_dvd_pow_of_dvd div d
  let t : G d := (invApprox a d : ℤ) * g
  refine ⟨t.val, t.val_lt, ?_⟩
  change (a : G d) * (t.val : G d) = g
  rw [ZMod.natCast_zmod_val]
  push_cast at hmod
  have one : (a : G d) * (invApprox a d : ℤ) = 1 := by linear_combination -hmod
  change _ * (_ * g) = _; rw [← mul_assoc, one, one_mul]

/-- A physical word at the terminal contact removes any raw input's charge
leaving a block whose canonical binary address literally vanishes. -/
theorem residual_zero (n : ℕ) (x : Fin (n + 1) → ℤ) :
    ∃ q : ℕ,
      q < 2 ^ (n + 1) ∧
        (C200.Entropy.Pulse.normalize (n + 1)
              (fun i => x i - (if i = Fin.last n then (q : ℤ) else 0)) (0, 0)).1 =
          fun _ => false :=
  by
  obtain ⟨q, hq, hg⟩ := tip_generator n (Q x)
  let v (i : Fin (n + 1)) : ℤ := if i = Fin.last n then -(q : ℤ) else 0
  have hv : Q v = -Q x :=
    by
    rw [show Q v = ((W (n + 1) (Fin.last n) * (-(q : ℤ)) : ℤ) : G (n + 1)) from Q_unit _ _ _]
    simp only [W, Fin.val_last, Nat.sub_self, pow_zero, one_mul, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast]
    rw [mul_neg, hg]
  refine ⟨q, hq, ?_⟩
  apply addr_injective (n + 1)
  rw [local_address]
  have eqv : (fun i => x i - (if i = Fin.last n then (q : ℤ) else 0)) = x + v := by
    funext i
    by_cases h : i = Fin.last n <;> simp [v, h, sub_eq_add_neg]
  rw [eqv, Q_add, hv, add_neg_cancel]
  simp [addr, Q, raw_weighted, bit]

end
end C200.Physical.Patch

namespace C200.Physical.Patch
open U3 Finset C200.Entropy.Pulse
noncomputable section

/-- A single dry-site increment after subtracting the charge-cancelling signed
tip contact. This is a raw integer displacement, not a class modulo charge. -/
def corrected {n : ℕ} (j : Fin (n + 1)) (q : ℕ) (i : Fin (n + 1)) : ℤ :=
  (if i = j then 1 else 0) - (if i = Fin.last n then (q : ℤ) else 0)

/-- Its magnitude costs only the one unit target, the q tip contacts and the
per-site unit overhead used by the signed carry estimate. -/
theorem correction_size (n : ℕ) (j : Fin (n + 1)) (q : ℕ) :
    (∑ i : Fin (n + 1), (|(corrected j q i : ℝ)| + 1)) ≤ 1 + q + (n + 1 : ℕ) :=
  by
  have pt (i : Fin (n + 1)) :
    |(corrected j q i : ℝ)| ≤
      (if i = j then (1 : ℝ) else 0) + (if i = Fin.last n then (q : ℝ) else 0) :=
    by
    unfold corrected
    split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;>
      linarith [(Nat.cast_nonneg q : 0 ≤ (q : ℝ))]
  calc
    _ ≤
        ∑ i : Fin (n + 1),
          (((if i = j then (1 : ℝ) else 0) + (if i = Fin.last n then (q : ℝ) else 0)) + 1) :=
      sum_le_sum fun i _ => add_le_add (pt i) le_rfl
    _ = _ := by simp [sum_add_distrib]

/-- For every dry unit a true integer combination of available patch moves
exists. Its length (absolute signed multiplicities) is at most
(n+5)(2^(n+1)+n+2)+2^(n+1) in a patch with n+1 dry sites and two anchors.
The equality holds coordinate by coordinate, not only in the cyclic quotient. -/
theorem patch_unit_generators (n : ℕ) (j : Fin (n + 1)) :
    ∃ (q : ℕ) (t : Fin (n + 1) → ℤ) (a b : ℤ),
      q < 2 ^ (n + 1) ∧
        (∀ f : ℕ → ℤ,
            f (j.val + 2) = q * f (n + 2) + (∑ i, t i * trip f i.val) + a * f 1 + b * f 0) ∧
          ((q : ℝ) + (∑ i, |(t i : ℝ)|) + |(a : ℝ)| + |(b : ℝ)| ≤
            (n + 5 : ℝ) * (2 ^ ((n + 1) : ℕ) + n + 2) + 2 ^ ((n + 1) : ℕ)) :=
  by
  obtain ⟨q, hq, hzero⟩ := residual_zero n (fun i => if i = j then (1 : ℤ) else 0)
  let x := corrected j q
  let t := coeffs (n + 1) x (0, 0)
  let out := (C200.Entropy.Pulse.normalize (n + 1) x (0, 0)).2
  have hz : (C200.Entropy.Pulse.normalize (n + 1) x (0, 0)).1 = fun _ => false := hzero
  refine ⟨q, t, out.1, out.2, hq, ?_, ?_⟩
  · intro f
    have h := raw_decomposition (n + 1) x (0, 0) f
    simp only [hz, bit, Bool.false_eq_true, ite_false, zero_mul, sum_const_zero, add_zero,
      zero_add] at h
    have hraw : (∑ i : Fin (n + 1), x i * f (i.val + 2)) = f (j.val + 2) - q * f (n + 2) := by
      simp [x, corrected, sub_mul, sum_sub_distrib, ite_mul]
    rw [hraw] at h
    change
      f (j.val + 2) - q * f (n + 2) =
        (∑ i, t i * trip f i.val) + out.1 * f 1 + out.2 * f 0 at h
    linarith
  · let S := ∑ i : Fin (n + 1), (|(x i : ℝ)| + 1)
    have dx := coeffs_length (n + 1) x (0, 0)
    have co := terminal_l1 (n + 1) x
    have zer : carryCoord (0, 0) = 0 := by simp [carryCoord]
    rw [zer, norm_zero, zero_add] at dx
    change (∑ i, |(t i : ℝ)|) ≤ (↑(n + 1 : ℕ) : ℝ) * S at dx
    change |(out.1 : ℝ)| + |(out.2 : ℝ)| ≤ 4 * S at co
    have small : S ≤ 1 + (q : ℝ) + (n + 1 : ℕ) := correction_size n j q
    have qq : (q : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hq.le
    push_cast at dx small
    have sz : S ≤ (2 : ℝ) ^ (n + 1) + n + 2 := by linarith
    have prod := mul_le_mul_of_nonneg_left sz (by positivity : (0 : ℝ) ≤ n + 5)
    nlinarith

end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
noncomputable section

/-- Number of signed moves of type c after r rounds. Across N rounds it
increments by zero or precisely one allowed signed elementary move. -/
def rounded (N r : ℕ) (c : ℤ) : ℤ :=
  if c < 0 then -⌊(r : ℝ) * |(c : ℝ)| / N⌋ else ⌊(r : ℝ) * |(c : ℝ)| / N⌋

/-- At intermediate ties the counters may be one grid tick ahead. Even then
they differ by at most one from the common straight-line interpolation. -/
theorem rounded_error {N : ℕ} (hN : 0 < N) (r : ℕ) (c : ℤ) (hc : |(c : ℝ)| ≤ N) (b : Bool) :
    |(rounded N (r + (if b then 1 else 0)) c : ℝ) - (r : ℝ) / N * c| ≤ 1 :=
  by
  have NN : 0 < (N : ℝ) := by exact_mod_cast hN
  let y := (r : ℝ) * |(c : ℝ)| / N
  let s := |(c : ℝ)| / (N : ℝ)
  have hs : 0 ≤ s ∧ s ≤ 1 := ⟨div_nonneg (abs_nonneg _) NN.le, (div_le_one NN).mpr hc⟩
  have pos (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) : |(↑⌊y + v⌋ : ℝ) - y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (y + v), Int.lt_floor_add_one (y + v)]
  have eqv : (r : ℝ) / N * c = if c < 0 then -y else y :=
    by
    unfold y; split
    · rename_i h; rw [abs_of_neg (by exact_mod_cast h)]; ring
    · rename_i h; rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt h)]; ring
  have s0 : |(↑⌊y⌋ : ℝ) - y| ≤ 1 := by simpa using pos 0 (by norm_num)
  have s1 := pos s hs
  have ide : ((r : ℝ) + 1) * |(c : ℝ)| / N = y + s := by dsimp [y, s]; ring
  rw [eqv];
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero, rounded] <;>
      split_ifs <;>
    push_cast
  all_goals try rw [neg_sub_neg, abs_sub_comm]
  all_goals
    first
    | exact s0
    | (rw [ide]; exact s1)

/-- Each active coordinate changes by at most one between consecutive ticks.
It never fires in the wrong direction. -/
theorem rounded_increment {N : ℕ} (hN : 0 < N) (r : ℕ) (c : ℤ) (hc : |(c : ℝ)| ≤ N) :
    rounded N (r + 1) c - rounded N r c = 0 ∨
      rounded N (r + 1) c - rounded N r c = (if c < 0 then -1 else 1) :=
  by
  have NN : 0 < (N : ℝ) := by exact_mod_cast hN
  let a := (r : ℝ) * |(c : ℝ)| / N
  let b := ((r + 1 : ℕ) : ℝ) * |(c : ℝ)| / N
  have hb : b = a + |(c : ℝ)| / N := by dsimp [a, b]; push_cast; ring
  have h₁ : ⌊a⌋ ≤ ⌊b⌋ :=
    Int.floor_mono (by rw [hb]; exact le_add_of_nonneg_right (by positivity))
  have h₂ : ⌊b⌋ ≤ ⌊a⌋ + 1 := by
    rw [← Int.floor_add_one]; apply Int.floor_mono; rw [hb]
    linarith [(div_le_one NN).mpr hc]
  unfold rounded;
  change
    (if c < 0 then -⌊b⌋ else ⌊b⌋) - (if c < 0 then -⌊a⌋ else ⌊a⌋) = 0 ∨
      (if c < 0 then -⌊b⌋ else ⌊b⌋) - (if c < 0 then -⌊a⌋ else ⌊a⌋) =
        (if c < 0 then -1 else 1)
  split_ifs <;> omega

/-- Last tick has consumed exactly the requested integer multiplicity; first
tick has consumed none, regardless of its sign. -/
theorem rounded_end {N : ℕ} (hN : 0 < N) (c : ℤ) : rounded N 0 c = 0 ∧ rounded N N c = c :=
  by
  have NN : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [rounded, Nat.cast_zero, zero_mul, zero_div, Int.floor_zero, neg_zero, ite_self,
    true_and]
  rw [mul_div_cancel_left₀ _ NN]
  by_cases h : c < 0
  · simp [h, abs_of_neg (by exact_mod_cast h : (c : ℝ) < 0), ← Int.cast_neg]
  · simp [h, abs_of_nonneg (by exact_mod_cast le_of_not_gt h : 0 ≤ (c : ℝ))]

/-- Signed prefix displacement for a sign-coherent schedule of columns along
one common interpolation line. The within-round cut is a finite type index. -/
def gridPos {q L : ℕ} (N r cut : ℕ) (coef : Fin q → ℤ) (cols : Fin q → Fin L → ℤ)
    (j : Fin L) : ℤ :=
  ∑ i, rounded N (r + (if i.val < cut then 1 else 0)) (coef i) * cols i j

/-- Every raw prefix remains within the row l1 norm of its spatial column
matrix from the straight segment, irrespective of how large its signed counts are. -/
theorem grid_near_line {q L N : ℕ} (hN : 0 < N) (r cut : ℕ) (coef : Fin q → ℤ)
    (hc : ∀ i, |(coef i : ℝ)| ≤ N) (cols : Fin q → Fin L → ℤ) (j : Fin L) :
    |(gridPos N r cut coef cols j : ℝ) -
          (r : ℝ) / N * (∑ i : Fin q, (coef i : ℝ) * (cols i j : ℝ))| ≤
      ∑ i : Fin q, |(cols i j : ℝ)| :=
  by
  have each (i : Fin q) :
    |(rounded N (r + (if i.val < cut then 1 else 0)) (coef i) : ℝ) - (r : ℝ) / N * (coef i)| ≤
      1 :=
    by simpa using rounded_error hN r (coef i) (hc i) (decide (i.val < cut))
  unfold gridPos; push_cast; rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤
        ∑ i : Fin q,
          |(rounded N (r + (if i.val < cut then 1 else 0)) (coef i) : ℝ) * cols i j -
              (r : ℝ) / N * ((coef i : ℝ) * cols i j)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum; intro i _
      rw [← mul_assoc, ← sub_mul, abs_mul]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (each i) (abs_nonneg (cols i j : ℝ))

end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section
/-- Unnormalized linear energy increment for a fixed starting configuration. -/
def lin {L : ℕ} (u : ℝ) (x v : Fin L → ℤ) : ℝ :=
  ∑ i, ((x i : ℝ) - u) * (v i : ℝ)

/-- Actual patch energy difference equals the linear term plus displacement-square cost. -/
theorem energy_shift {L : ℕ} (u : ℝ) (x v : Fin L → ℤ) :
    latticeEnergy u (x + v) = latticeEnergy u x + 2 * lin u x v + latticeEnergy 0 v :=
  by
  unfold latticeEnergy lin
  simp only [mul_sum, ← sum_add_distrib, Pi.add_apply, Int.cast_add, sub_zero]
  apply sum_congr rfl; intro i _; ring

/-- Prefix displacement after rooting the cyclic list at a new pivot. For a
wrapped prefix exactly one full target displacement e must be added. -/
def rotateP {I : Type*} [LinearOrder I] {L : ℕ} (p : I → Fin L → ℤ) (e : Fin L → ℤ)
    (s i : I) : Fin L → ℤ :=
  if i < s then p i - p s + e else p i - p s

/-- One common pivot works for every intermediate state of the reordered physical
word and every unbounded starting rotor: maximum energy ≤ larger endpoint +225L.
No tail cut, reversal, or sign-dependent alteration to the generator is needed. -/
theorem rotation_barrier {I : Type*} [Finite I] [Nonempty I] [LinearOrder I] {L : ℕ} (u : ℝ)
    (x e : Fin L → ℤ) (p : I → Fin L → ℤ) (he : ∀ j, |(e j : ℝ)| ≤ 1)
    (hp : ∀ i j, |(p i j : ℝ)| ≤ 7) :
    ∃ s : I,
      ∀ i : I,
        (∀ j, |((rotateP p e s i j : ℤ) : ℝ)| ≤ 15) ∧
          latticeEnergy u (x + rotateP p e s i) ≤
            max (latticeEnergy u x) (latticeEnergy u (x + e)) + 225 * L :=
  by
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨s, _, hs⟩ := univ.exists_max_image (fun i : I => lin u x (p i)) univ_nonempty
  refine ⟨s, ?_⟩; intro i
  have mx := hs i (mem_univ i)
  have hb (j : Fin L) : |((rotateP p e s i j : ℤ) : ℝ)| ≤ 15 :=
    by
    unfold rotateP;
    split <;> simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, abs_le]
    all_goals
      have a := abs_le.mp (hp s j)
      have b := abs_le.mp (hp i j)
      have c := abs_le.mp (he j)
      constructor <;> linarith
  refine ⟨hb, ?_⟩
  have qa : latticeEnergy 0 (rotateP p e s i) ≤ 225 * L :=
    by
    unfold latticeEnergy
    calc
      _ ≤ ∑ _ : Fin L, (225 : ℝ) :=
        sum_le_sum fun j _ => by
          rw [sub_zero, ← sq_abs]
          nlinarith [sq_nonneg (15 - |((rotateP p e s i j : ℤ) : ℝ)|),
            mul_nonneg (sub_nonneg.mpr (hb j))
              (by positivity : 0 ≤ 15 + |((rotateP p e s i j : ℤ) : ℝ)|)]
      _ = _ := by simp [mul_comm]
  rw [energy_shift]
  have nonneg : 0 ≤ latticeEnergy 0 e := sum_nonneg fun _ _ => sq_nonneg _
  have plain : lin u x (p i - p s) = lin u x (p i) - lin u x (p s) := by
    simp [lin, Pi.sub_apply, mul_sub, sum_sub_distrib]
  have wrap : lin u x (p i - p s + e) = lin u x (p i) - lin u x (p s) + lin u x e := by
    simp [lin, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rcases lt_or_ge i s with h | h
  · have inside : lin u x (rotateP p e s i) ≤ lin u x e := by
      rw [rotateP, ite_eq_left h, wrap]; linarith
    have ep := le_max_right (latticeEnergy u x) (latticeEnergy u (x + e))
    linarith [energy_shift u x e]
  · have inside : lin u x (rotateP p e s i) ≤ 0 := by
      rw [rotateP, ite_eq_right (not_lt.mpr h), plain]; linarith
    linarith [le_max_left (latticeEnergy u x) (latticeEnergy u (x + e))]

/-- Uniform lower bound on the genuine Gibbs mass of every state of the pivoted
word, relative to the worse of the desired elementary step's endpoint masses. -/
theorem rotated_gibbs_cost {I : Type*} [Finite I] [Nonempty I] [LinearOrder I] {L : ℕ}
    (u : ℝ) {T : ℝ} (hT : 0 < T) (x e : Fin L → ℤ) (p : I → Fin L → ℤ)
    (he : ∀ j, |(e j : ℝ)| ≤ 1) (hp : ∀ i j, |(p i j : ℝ)| ≤ 7) :
    ∃ s : I,
      ∀ i : I,
        ee (-(225 * L) / (2 * T)) * min (gibbsProduct u T x) (gibbsProduct u T (x + e)) ≤
          gibbsProduct u T (x + rotateP p e s i) :=
  by
  obtain ⟨s, hs⟩ := rotation_barrier u x e p he hp; refine ⟨s, ?_⟩; intro i
  have b := (hs i).2
  have bd (z : Fin L → ℤ)
    (mz : max (latticeEnergy u x) (latticeEnergy u (x + e)) = latticeEnergy u z) :
    ee (-(225 * L) / (2 * T)) * gibbsProduct u T z ≤ gibbsProduct u T (x + rotateP p e s i) :=
    by
    rw [gaussian_atom u hT z, gaussian_atom u hT (x + rotateP p e s i), ← mul_assoc, ← ee_add]
    apply mul_le_mul_left; apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
    rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity); rw [mz] at b; linarith
  rcases le_total (latticeEnergy u x) (latticeEnergy u (x + e)) with l | l
  · exact (mul_le_mul_right (min_le_right _ _) _).trans (bd _ (max_eq_right l))
  · exact (mul_le_mul_right (min_le_left _ _) _).trans (bd _ (max_eq_left l))

end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
noncomputable section

/-- Triple columns plus exactly two anchor units and the terminal contact.
The two anchors are the only units not counted as dry contacts in the first patch. -/
abbrev Column (n : ℕ) :=
  Fin (n + 1) ⊕ Fin 3

/-- Kronecker unit vector at a physical spatial index. -/
def delta (j r : ℕ) : ℤ :=
  if r = j then 1 else 0

/-- Spatial index of the first/second anchor or the terminal contacted dry site. -/
def contact (n : ℕ) (i : Fin 3) :=
  if i = 0 then 0 else if i = 1 then 1 else n + 2

/-- Native 2,-1,2 triple or the corresponding signed unit at a patch contact. -/
def matrix (n : ℕ) (i : Column n) (j : Fin (n + 3)) : ℤ :=
  i.elim (fun t => trip (delta j.val) t.val) (fun k => delta j.val (contact n k))

/-- A spatial row can be hit from each offset by at most one triple. -/
theorem offset_count (n offset j : ℕ) :
    (∑ i : Fin n, ((delta j (i.val + offset) : ℤ) : ℝ)) ≤ 1 :=
  by
  by_cases ex : ∃ i : Fin n, i.val + offset = j
  · obtain ⟨i, hi⟩ := ex
    have iff (v : Fin n) : v.val + offset = j ↔ v = i :=
      by
      constructor
      · intro h; apply Fin.ext; omega
      · rintro rfl; exact hi
    simp [delta, iff]
  · push Not at ex; simp [delta, ex]

/-- The three contact positions are distinct even at the smallest patch. -/
theorem contact_inj (n : ℕ) : Function.Injective (contact n) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [contact] at h ⊢

/-- For every physical patch size the absolute row sum of this exact sparse
generator matrix is ≤6, without multiplying by the number of columns. -/
theorem matrix_row (n : ℕ) (j : Fin (n + 3)) :
    (∑ i : Column n, |((matrix n i j : ℤ) : ℝ)|) ≤ 6 := by
  classical
  let f := delta j.val
  have nonneg (r : ℕ) : 0 ≤ (f r : ℝ) := by dsimp [f, delta]; split <;> norm_num
  have col (i : Fin (n + 1)) :
    |((trip f i.val : ℤ) : ℝ)| ≤
      2 * (f i.val : ℝ) + (f (i.val + 1) : ℝ) + 2 * (f (i.val + 2) : ℝ) :=
    by
    unfold trip; push_cast; rw [abs_le]
    constructor <;> linarith [nonneg i.val, nonneg (i.val + 1), nonneg (i.val + 2)]
  have cct : (∑ i : Fin 3, (f (contact n i) : ℝ)) ≤ 1 :=
    by
    by_cases ex : ∃ i : Fin 3, contact n i = j.val
    · obtain ⟨i, hi⟩ := ex
      have iff (t : Fin 3) : contact n t = j.val ↔ t = i := by
        rw [← hi]
        exact (contact_inj n).eq_iff
      simp [f, delta, iff]
    · push Not at ex; simp [f, delta, ex]
  rw [Fintype.sum_sum_type]
  change
    (∑ i : Fin (n + 1), |((trip f i.val : ℤ) : ℝ)|) + (∑ k : Fin 3, |(f (contact n k) : ℝ)|) ≤
      6
  simp_rw [abs_of_nonneg (nonneg _)]
  have hsum := sum_le_sum (s := univ) (fun i _ => col i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have c0 : (∑ i : Fin (n + 1), (f i.val : ℝ)) ≤ 1 := by
    simpa [f] using offset_count (n + 1) 0 j.val
  have c1 := offset_count (n + 1) 1 j.val
  have c2 := offset_count (n + 1) 2 j.val
  change (∑ i : Fin (n + 1), (f (i.val + 1) : ℝ)) ≤ 1 at c1
  change (∑ i : Fin (n + 1), (f (i.val + 2) : ℝ)) ≤ 1 at c2
  linarith

/-- Read the three word coefficients in the same order as the three units. -/
def contactCoeffs (q : ℕ) (a b : ℤ) (i : Fin 3) : ℤ :=
  if i = 0 then b else if i = 1 then a else q

/-- Absolute coefficient mass of the three actual contact moves. -/
theorem contact_cost (q : ℕ) (a b : ℤ) :
    (∑ i : Fin 3, |(contactCoeffs q a b i : ℝ)|) = (q : ℝ) + |(a : ℝ)| + |(b : ℝ)| := by
  norm_num [Fin.sum_univ_three, contactCoeffs]; ring

/-- The native generator matrix sends a norm-controlled integral coefficient
vector to every desired dry unit. No stronger set of unit moves is used. -/
theorem sparse_basis (n : ℕ) (j : Fin (n + 1)) :
    ∃ c : Column n → ℤ,
      (∀ z : Fin (n + 3), (∑ i, c i * matrix n i z) = delta z.val (j.val + 2)) ∧
        (∑ i, |(c i : ℝ)|) ≤ (n + 5 : ℝ) * (2 ^ ((n + 1) : ℕ) + n + 2) + 2 ^ ((n + 1) : ℕ) :=
  by
  obtain ⟨q, t, a, b, _, word, cost⟩ := patch_unit_generators n j
  let c : Column n → ℤ := Sum.elim t (contactCoeffs q a b)
  refine ⟨c, ?_, ?_⟩
  · intro z
    have h := word (delta z.val)
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, matrix]
    rw [Fin.sum_univ_three]
    simpa [contact, contactCoeffs, add_assoc, add_comm, add_left_comm] using h.symm
  · rw [Fintype.sum_sum_type]; dsimp [c]; rw [contact_cost]
    linarith

end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
noncomputable section

/-- One grid substep affects exactly the selected signed native column. -/
theorem grid_substep {q L : ℕ} (N r : ℕ) (coef : Fin q → ℤ) (cols : Fin q → Fin L → ℤ)
    (t : Fin q) (j : Fin L) :
    gridPos N r (t.val + 1) coef cols j - gridPos N r t.val coef cols j =
      (rounded N (r + 1) (coef t) - rounded N r (coef t)) * cols t j :=
  by
  unfold gridPos; rw [← sum_sub_distrib, sum_eq_single t]
  · simp [sub_mul]
  · intro i _ hi
    have ne : i.val ≠ t.val := fun e => hi (Fin.ext e)
    have iff : i.val < t.val + 1 ↔ i.val < t.val := by omega
    simp [iff]
  · simp

/-- The beginning of the next round agrees with the end of the previous one. -/
theorem grid_next {q L : ℕ} (N r : ℕ) (coef : Fin q → ℤ) (cols : Fin q → Fin L → ℤ) :
    gridPos N (r + 1) 0 coef cols = gridPos N r q coef cols := by
  funext j; unfold gridPos
  apply sum_congr rfl; intro i _; simp [i.isLt]

/-- Grid position for an ordinary nonnegative integer step number. -/
def tickPos {q L : ℕ} (N t : ℕ) (coef : Fin q → ℤ) (cols : Fin q → Fin L → ℤ) :=
  gridPos N (t / q) (t % q) coef cols

/-- Each clock tick is a no-op or one positively/negatively oriented allowed edge. -/
theorem tick_step {q L N : ℕ} (qpos : 0 < q) (Npos : 0 < N) (coef : Fin q → ℤ)
    (hc : ∀ i, |(coef i : ℝ)| ≤ N) (cols : Fin q → Fin L → ℤ) (t : ℕ) :
    ∃ i : Fin q,
      ∃ b : ℤ,
        (b = 0 ∨ b = 1 ∨ b = -1) ∧
          ∀ j, tickPos N (t + 1) coef cols j - tickPos N t coef cols j = b * cols i j :=
  by
  let i : Fin q := ⟨t % q, Nat.mod_lt _ qpos⟩
  let r := t / q
  let b := rounded N (r + 1) (coef i) - rounded N r (coef i)
  refine ⟨i, b, ?_, ?_⟩
  · rcases rounded_increment Npos r (coef i) (hc i) with h | h
    · exact Or.inl h
    · change b = _ at h; by_cases neg : coef i < 0 <;> simp [neg] at h <;> simp [h]
  · intro j
    have mo : (t + 1) % q = (t % q + 1) % q := Nat.mod_add_mod t q 1 |>.symm
    by_cases h : t % q + 1 = q
    · have mod0 : (t + 1) % q = 0 := by rw [mo, h, Nat.mod_self]
      rw [tickPos, mod0, Nat.succ_div_of_mod_eq_zero mod0, grid_next]
      simpa [r, i, b, tickPos, h] using grid_substep N (t / q) coef cols i j
    · have lt : t % q + 1 < q := by have := i.isLt; dsimp [i] at this; omega
      have modn : (t + 1) % q = t % q + 1 := mo.trans (Nat.mod_eq_of_lt lt)
      have ne : (t + 1) % q ≠ 0 := by omega
      rw [tickPos, Nat.succ_div_of_mod_ne_zero ne, modn]
      exact grid_substep N (t / q) coef cols i j

/-- The grid starts at zero, ends at the represented target, and the path takes
N times the number of signed column types elementary opportunities. -/
theorem tick_ends {q L N : ℕ} (hq : 0 < q) (hp : 0 < N) (c : Fin q → ℤ)
    (A : Fin q → Fin L → ℤ) :
    tickPos N 0 c A = 0 ∧ ∀ j, tickPos N (N * q) c A j = ∑ i, c i * A i j :=
  by
  constructor
  · funext j; simp [tickPos, gridPos, (rounded_end hp _).1]
  · intro j; simp [tickPos, gridPos, Nat.mul_div_cancel _ hq, (rounded_end hp _).2]

/-- If the represented displacement is a positive spatial unit and the column
matrix has row norm at most six, every preterminal raw prefix is ≤7 per site. -/
theorem tick_box {q L N : ℕ} (hq : 0 < q) (hp : 0 < N) (c : Fin q → ℤ)
    (hc : ∀ i, |(c i : ℝ)| ≤ N) (A : Fin q → Fin L → ℤ) (rows : ∀ j, (∑ i, |(A i j : ℝ)|) ≤ 6)
    (target : ∀ j, |(∑ i, c i * A i j : ℤ)| ≤ 1) (t : ℕ) (ht : t ≤ N * q) (j : Fin L) :
    |(tickPos N t c A j : ℝ)| ≤ 7 :=
  by
  have rle : t / q ≤ N := (Nat.div_le_div_right ht).trans_eq (Nat.mul_div_cancel _ hq)
  have b := grid_near_line hp (t / q) (t % q) c hc A j
  let s := ∑ i : Fin q, (c i : ℝ) * (A i j : ℝ)
  have qs : |s| ≤ 1 := by dsimp [s]; exact_mod_cast target j
  have scale : |((t / q : ℕ) : ℝ) / (N : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by exact_mod_cast hp)).mpr (by exact_mod_cast rle)
  have ss : |((t / q : ℕ) : ℝ) / N * s| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul scale qs (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  change |(tickPos N t c A j : ℝ) - ((t / q : ℕ) : ℝ) / N * s| ≤ _ at b
  have br := b.trans (rows j)
  linarith [abs_sub_abs_le_abs_sub (tickPos N t c A j : ℝ) (((t / q : ℕ) : ℝ) / N * s)]

end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
noncomputable section

/-- Infinite lift of a finite displacement word with displacement e per lap. -/
def lap {L : ℕ} (K : ℕ) (p : ℕ → Fin L → ℤ) (e : Fin L → ℤ) (t : ℕ) (j : Fin L) : ℤ :=
  p (t % K) j + (t / K : ℕ) * e j

/-- Wrapping a word from its last state to the first state of its next lap
still uses the original last elementary move, not a new artificial edge. -/
theorem lap_increment {L K : ℕ} (hK : 0 < K) (p : ℕ → Fin L → ℤ) (e : Fin L → ℤ)
    (p0 : p 0 = 0) (pk : p K = e) (t : ℕ) (j : Fin L) :
    lap K p e (t + 1) j - lap K p e t j = p (t % K + 1) j - p (t % K) j :=
  by
  have mo : (t + 1) % K = (t % K + 1) % K := (Nat.mod_add_mod t K 1).symm
  unfold lap
  by_cases h : t % K + 1 = K
  · have z : (t + 1) % K = 0 := by rw [mo, h, Nat.mod_self]
    rw [Nat.succ_div_of_mod_eq_zero z, z, h, p0, pk]; simp only [Pi.zero_apply, zero_add];
    push_cast; ring
  · have lt : t % K + 1 < K := by have := Nat.mod_lt t hK; omega
    have mo' := mo.trans (Nat.mod_eq_of_lt lt)
    rw [Nat.succ_div_of_mod_ne_zero (by omega : (t + 1) % K ≠ 0), mo']; ring

/-- A full wrap of the lifted word adds exactly e. -/
theorem lap_period {L K : ℕ} (hK : 0 < K) (p : ℕ → Fin L → ℤ) (e : Fin L → ℤ) (t : ℕ) :
    lap K p e (t + K) = lap K p e t + e := by
  funext j
  simp [lap, Nat.add_div_right _ hK, add_mul, add_assoc]

/-- A pivoted prefix of length less than K is the ordinary difference of the
two corresponding prefixes, plus one target only on wrap. -/
theorem lap_prefix {L K : ℕ} (hK : 0 < K) (p : ℕ → Fin L → ℤ) (e : Fin L → ℤ) (s : Fin K)
    (t : ℕ) (ht : t < K) :
    lap K p e (s.val + t) - lap K p e s.val =
      rotateP (fun i : Fin K => p i.val) e s ⟨(s.val + t) % K, Nat.mod_lt _ hK⟩ :=
  by
  have ss : s.val < K := s.isLt
  by_cases h : s.val + t < K
  · have ge : ¬(⟨(s.val + t) % K, Nat.mod_lt _ hK⟩ : Fin K) < s := by
      change ¬(s.val + t) % K < s.val; rw [Nat.mod_eq_of_lt h]; omega
    unfold rotateP; rw [ite_eq_right ge]; funext j;
    simp [lap, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt ss,
      Nat.div_eq_of_lt ss]
  · let w := s.val + t - K
    have sume : s.val + t = K + w := by dsimp [w]; omega
    have lo : w < s.val := by dsimp [w]; omega
    have lt : w < K := lo.trans ss
    have md : (s.val + t) % K = w := by rw [sume, Nat.add_mod_left, Nat.mod_eq_of_lt lt]
    have dv : (s.val + t) / K = 1 := by rw [sume, Nat.add_div_left _ hK, Nat.div_eq_of_lt lt]
    have pred : (⟨(s.val + t) % K, Nat.mod_lt _ hK⟩ : Fin K) < s := by
      change (s.val + t) % K < s.val; rw [md]; exact lo
    unfold rotateP; rw [ite_eq_left pred]; funext j;
    simp [lap, md, dv, Nat.mod_eq_of_lt ss, Nat.div_eq_of_lt ss]; ring

/-- Uniform actual-path construction from a bounded prefix list. A maximum-energy
cyclic pivot is selected separately at every raw starting point. Its elementary
moves are those of the original path and every inside state is uniformly local. -/
theorem pivot_path {L q K : ℕ} (hK : 0 < K) (u : ℝ) (x e : Fin L → ℤ) (A : Fin q → Fin L → ℤ)
    (p : ℕ → Fin L → ℤ) (p0 : p 0 = 0) (pk : p K = e)
    (step :
      ∀ t : ℕ,
        t < K →
          ∃ i : Fin q,
            ∃ b : ℤ, (b = 0 ∨ b = 1 ∨ b = -1) ∧ ∀ j, p (t + 1) j - p t j = b * A i j)
    (he : ∀ j, |(e j : ℝ)| ≤ 1) (hp : ∀ t : Fin K, ∀ j, |(p t.val j : ℝ)| ≤ 7) :
    ∃ v : ℕ → Fin L → ℤ,
      v 0 = x ∧
        v K = x + e ∧
          (∀ t : ℕ,
              t < K →
                ∃ i : Fin q,
                  ∃ b : ℤ, (b = 0 ∨ b = 1 ∨ b = -1) ∧ ∀ j, v (t + 1) j - v t j = b * A i j) ∧
            ∀ t : ℕ,
              t ≤ K →
                (∀ j, |((v t j : ℤ) : ℝ) - (x j : ℝ)| ≤ 15) ∧
                  latticeEnergy u (v t) ≤
                    max (latticeEnergy u x) (latticeEnergy u (x + e)) + 225 * L :=
  by
  let _ : NeZero K := ⟨hK.ne'⟩
  obtain ⟨s, hs⟩ := rotation_barrier u x e (fun i : Fin K => p i.val) he hp
  let v (t : ℕ) := x + (lap K p e (s.val + t) - lap K p e s.val)
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · simp [v]
  · rw [show v K = x + (lap K p e (s.val + K) - lap K p e s.val) from rfl, lap_period hK];
    abel
  · intro t _; have pos := Nat.mod_lt (s.val + t) hK
    obtain ⟨i, b, hb, heq⟩ := step _ pos
    refine ⟨i, b, hb, ?_⟩; intro j
    have inc := lap_increment hK p e p0 pk (s.val + t) j
    change x j + (_ - _) - (x j + (_ - _)) = _
    rw [show s.val + (t + 1) = s.val + t + 1 by omega]
    linarith [heq j]
  · intro t ht; rcases lt_or_eq_of_le ht with h | h
    · let z : Fin K := ⟨(s.val + t) % K, Nat.mod_lt _ hK⟩
      have eqv : v t = x + rotateP (fun i : Fin K => p i.val) e s z := by
        unfold v
        rw [lap_prefix hK _ _ _ _ h]
      rw [eqv]; refine ⟨?_, (hs z).2⟩
      intro j; simpa using (hs z).1 j
    · subst t
      have last : v K = x + e := by dsimp [v]; rw [lap_period hK]; abel
      rw [last]; constructor
      · intro j; simpa using (he j).trans (by norm_num : (1 : ℝ) ≤ 15)
      · exact le_trans (le_max_right _ _) (le_add_of_nonneg_right (by positivity))

end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
noncomputable section

/-- Safe integer number of grid rounds, strictly larger than the full
absolute coefficient length for a native unit on a patch of n+3 sites. -/
def rounds (n : ℕ) :=
  (n + 5) * (2 ^ (n + 1) + n + 2) + 2 ^ (n + 1) + 1

/-- Uniform elementary-path length. This bounds opportunities, including harmless zero steps.
-/
def ticks (n : ℕ) :=
  rounds n * Fintype.card (Column n)

/-- Every dry single-site step on the full unbounded patch has a route using
only the actual physical sparse moves. Its length depends only on patch size,
all intermediate states are within 15 of the initial site-wise integer state,
and the true quadratic energy barrier is additive in patch size only. -/
theorem native_patch_path (n : ℕ) (j0 : Fin (n + 1)) (u : ℝ) (x : Fin (n + 3) → ℤ) :
    let e := fun z : Fin (n + 3) => delta z.val (j0.val + 2)
    ∃ v : ℕ → Fin (n + 3) → ℤ,
      v 0 = x ∧
        v (ticks n) = x + e ∧
          (∀ t : ℕ,
              t < ticks n →
                ∃ i : Column n,
                  ∃ b : ℤ,
                    (b = 0 ∨ b = 1 ∨ b = -1) ∧ ∀ j, v (t + 1) j - v t j = b * matrix n i j) ∧
            ∀ t : ℕ,
              t ≤ ticks n →
                (∀ j, |(v t j : ℝ) - (x j : ℝ)| ≤ 15) ∧
                  latticeEnergy u (v t) ≤
                    max (latticeEnergy u x) (latticeEnergy u (x + e)) + 225 * (n + 3 : ℕ) :=
  by
  classical
  let q := Fintype.card (Column n)
  let E : Fin q ≃ Column n := (Fintype.equivFin _).symm
  let e := fun z : Fin (n + 3) => delta z.val (j0.val + 2)
  obtain ⟨a, repr, cost⟩ := sparse_basis n j0
  let c (i : Fin q) := a (E i)
  let A (i : Fin q) := matrix n (E i)
  let N := rounds n
  have hq : 0 < q := Fintype.card_pos
  have hN : 0 < N := by exact Nat.zero_lt_succ _
  have hc (i : Fin q) : |(c i : ℝ)| ≤ N :=
    by
    have h :=
      Finset.single_le_sum (f := fun i : Column n => |(a i : ℝ)|) (fun b _ => abs_nonneg _)
        (mem_univ (E i))
    have hh := h.trans cost
    dsimp [c, N, rounds]; push_cast; linarith
  have rows (j : Fin (n + 3)) : (∑ i, |(A i j : ℝ)|) ≤ 6 :=
    (E.sum_comp _).trans_le (matrix_row n j)
  have target (j : Fin (n + 3)) : (∑ i, c i * A i j) = e j :=
    (E.sum_comp (fun i => a i * matrix n i j)).trans (repr j)
  have unit (j : Fin (n + 3)) : |e j| ≤ 1 := by dsimp [e, delta]; split <;> norm_num
  have hu (j : Fin (n + 3)) : |(e j : ℝ)| ≤ 1 := by exact_mod_cast unit j
  let p := fun t => tickPos N t c A
  have ends := tick_ends hq hN c A
  have pk : p (N * q) = e := funext (fun j => (ends.2 j).trans (target j))
  have step (t : ℕ) (_ : t < N * q) := tick_step hq hN c hc A t
  have box (t : Fin (N * q)) (j : Fin (n + 3)) : |(p t.val j : ℝ)| ≤ 7 :=
    tick_box hq hN c hc A rows (fun j => (target j) ▸ unit j) _ t.isLt.le j
  obtain ⟨v, v0, vk, hstep, bar⟩ :=
    pivot_path (Nat.mul_pos hN hq) u x e A p ends.1 pk step hu box
  refine ⟨v, v0, vk, ?_, bar⟩; intro t ht; obtain ⟨i, b, hb, st⟩ := hstep t ht
  exact ⟨E i, b, hb, st⟩

end
end C200.Physical.Patch
