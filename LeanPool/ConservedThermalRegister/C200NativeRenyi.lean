/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200BlockRenyi
public import LeanPool.ConservedThermalRegister.C200FixedCarries

/-! # Instantiate the spatial product moment inequalities on the original native charge. -/

@[expose] public section

namespace C200.Coding
open U3 Finset C200.Entropy.Pulse
open scoped ENNReal
noncomputable section

/-- Pushing independent unbounded blocks through arbitrary local descriptor
maps produces exactly the product of the local descriptor laws. -/
theorem product_image {X D : Type*} (w : X → ℝ≥0∞) (b : X → D) (n : ℕ) :
    Physical.epush (fun x : Fin n → X => ∏ i, w (x i)) (fun x => b ∘ x) = fun z =>
      ∏ i, Physical.epush w b (z i) :=
  by
  classical
  funext z
  unfold Physical.epush
  rw [← raw_grid_factor n (fun i a => if b a = z i then w a else 0)]
  apply tsum_congr; intro x
  by_cases e : b ∘ x = z
  · rw [ite_eq_left e]; apply prod_congr rfl; intro i _
    exact (ite_eq_left (congrFun e i)).symm
  · rw [ite_eq_right e]; symm
    have diff : ∃ i, b (x i) ≠ z i := by by_contra! h; exact e (funext h)
    obtain ⟨i, hi⟩ := diff; exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- The true mass of a length-n block, jointly over its terminal and local
native phase, including all raw-integer preimages. -/
def descriptorLaw {X T A : Type*} (w : X → ℝ≥0∞) (b : X → T × A) (t : T) (a : A) :=
  Physical.epush w b (t, a)

/-- Genuine conditional phase law at each terminal. A harmless point mass is
used only at zero-mass terminals, never to truncate a positive-mass boundary. -/
def phaseGiven {T A : Type*} [Fintype A] [DecidableEq A] (w : T → A → ℝ≥0∞) (a₀ : A) (t : T)
    (a : A) :=
  if (∑ z, w t z) = 0 then (if a = a₀ then 1 else 0) else w t a / (∑ z, w t z)

/-- Disintegration and normalization on the exact signed terminal law. -/
theorem split_descriptor {T A : Type*} [Fintype A] [DecidableEq A] (w : T → A → ℝ≥0∞)
    (wn : ∑' t, ∑ a, w t a = 1) (a₀ : A) (t : T) :
    (∑ a, phaseGiven w a₀ t a) = 1 ∧ ∀ a, (∑ z, w t z) * phaseGiven w a₀ t a = w t a :=
  by
  have le : (∑ z, w t z) ≤ 1 := (le_tsum (f := fun t => ∑ z, w t z) t).trans wn.le
  have finite := (le.trans_lt ENNReal.one_lt_top).ne
  by_cases z : (∑ a, w t a) = 0
  · have atom (a) : w t a = 0 :=
      (single_le_sum (fun _ _ => zero_le) (mem_univ a)).trans_eq z |>.antisymm (zero_le)
    simp [phaseGiven, atom]
  · constructor
    · simp only [phaseGiven, z, ↓reduceIte, div_eq_mul_inv, ← sum_mul]
      exact ENNReal.mul_inv_cancel z finite
    · intro a; simp only [phaseGiven, z, ↓reduceIte, div_eq_mul_inv]
      rw [mul_left_comm, ENNReal.mul_inv_cancel z finite, mul_one]

/-- Pushforward of a real specimen's independent raw blocks equals the published
mixture-of-injective-maps block law after exact terminal/phase disintegration. -/
theorem actual_block_law {X T A Y : Type*} [Fintype A] [DecidableEq A] [DecidableEq Y] (n : ℕ)
    (w : X → ℝ≥0∞) (wn : ∑' x, w x = 1) (b : X → T × A) (a₀ : A)
    (f : (Fin n → T) → (Fin n → A) → Y) :
    let V := descriptorLaw w b
    let m := fun t => ∑ a, V t a
    Physical.epush (fun x : Fin n → X => ∏ i, w (x i))
        (fun x => f (fun i => (b (x i)).1) (fun i => (b (x i)).2)) =
      blockLaw n m (phaseGiven V a₀) f :=
  by
  classical
  let V := descriptorLaw w b
  have vn : (∑' t, ∑ a, V t a) = 1 :=
    by
    have h := Physical.epush_eval w b (fun _ => 1)
    simp only [mul_one, wn] at h
    rw [tsum_prod'] at h; simpa only [tsum_fintype, V, descriptorLaw] using h
  have split := split_descriptor V vn a₀
  let g (v : Fin n → T × A) := f (fun i => (v i).1) (fun i => (v i).2)
  have h := Physical.epush_comp (fun x : Fin n → X => ∏ i, w (x i)) (fun x => b ∘ x) g
  rw [product_image] at h
  refine h.symm.trans ?_
  funext y; unfold blockLaw; rw [mix_eq_epush]; unfold Physical.epush
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => T) (fun _ => A)
  rw [← e.tsum_eq _]
  apply tsum_congr; intro x
  have fe : f (e x).1 (e x).2 = g x := rfl
  by_cases eq : g x = y
  · simp only [fe, eq, ↓reduceIte]
    change
      (∏ i, V (x i).1 (x i).2) =
        (∏ i, ∑ a, V (x i).1 a) * (∏ i, phaseGiven V a₀ (x i).1 (x i).2)
    rw [← prod_mul_distrib]; simp only [fun i => (split (x i).1).2 (x i).2]
  · simp only [fe, eq, ↓reduceIte]

/-- Record the actual zero-started signed terminal integers and the actual
local cyclic charge for every row of the same spatial block. The raw alphabet
X permits shared coordinates across rows, as in one blank minus K readouts. -/
def nativeDescriptor {X : Type*} (q n : ℕ) (digit : Fin q → X → ℤ) (x : Fin n → X) :
    (Fin q → Carry) × (Fin q → G n) :=
  (fun j => (normalize n (digit j ∘ x) (0, 0)).2, fun j => U3.Q (digit j ∘ x))

/-- Actual reconstruction from a tuple of native descriptors. -/
def bundleGlue (q k n : ℕ) (t : Fin k → Fin q → Carry) (a : Fin k → Fin q → G n) :
    Fin q → G (k * n) := fun j => glued k n (fun i => t i j) (fun i => a i j)

/-- The reconstruction at each fixed terminal tuple is injective in all local
phases even after transposing block/row coordinates. -/
theorem bundleGlue_inj (q k n : ℕ) (t : Fin k → Fin q → Carry) :
    Function.Injective (bundleGlue q k n t) :=
  by
  intro a b h; funext i j
  exact congrFun (glued_injective k n _ (congrFun h j)) i

/-- The reconstructed output is exactly the true native charge in global depth
kn, on arbitrary raw integer rows, without independence inside a column. -/
theorem bundleGlue_native {X : Type*} (q k n : ℕ) (digit : Fin q → X → ℤ)
    (x : Fin k → Fin n → X) :
    bundleGlue q k n (fun i => (nativeDescriptor q n digit (x i)).1)
        (fun i => (nativeDescriptor q n digit (x i)).2) =
      fun j => U3.Q (digit j ∘ (blockEquiv X k n).symm x) :=
  by
  funext j
  let xs := (blockEquiv X k n).symm x
  have h := Q_blocks (k := k) (n := n) (fun i : Fin (k * n) => digit j (xs i)) id
  have pe (i : Fin k) (b : Fin n) : xs (finProdFinEquiv (i, b)) = x i b :=
    congrFun (congrFun ((blockEquiv X k n).apply_symm_apply x) i) b
  simp only [blockEquiv_apply, id_eq, pe] at h
  refine Eq.trans ?_ h.symm
  unfold bundleGlue glued
  apply sum_congr rfl; intro i _
  exact readWindow_actual (by have := i.isLt; nlinarith) _

/-- The two printed Rényi inequalities on the ACTUAL global native charge;
instantiate digit with the K signed shared-write/read differences or with
their side differences. A whole depth kn comprises k unrestricted iid spatial
blocks (whose interior digit coordinates can have any joint law w). -/
theorem native_power_bracket {X : Type*} (q k n : ℕ) (digit : Fin q → X → ℤ)
    (w : (Fin n → X) → ℝ≥0∞) (wn : ∑' x, w x = 1) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let P :=
      Physical.epush (fun x : Fin k → Fin n → X => ∏ i, w (x i))
        (fun x j => U3.Q (digit j ∘ (blockEquiv X k n).symm x))
    let V := descriptorLaw w (nativeDescriptor q n digit)
    let m := fun t => ∑ a, V t a
    let c := phaseGiven V (0 : Fin q → G n)
    (∑ y, P y ^ (1 - s)) ≤ (∑' t, ∑ a, (V t a) ^ (1 - s)) ^ k ∧
      (∑ y, P y ^ (1 + s)) ≤ (∑' t, m t * ∑ a, (c t a) ^ (1 + s)) ^ k :=
  by
  let D := nativeDescriptor q n digit
  let V := descriptorLaw w D
  let m := fun t => ∑ a, V t a
  let c := phaseGiven V (0 : Fin q → G n)
  have mn : ∑' t, m t = 1 :=
    by
    have hh := Physical.epush_eval w D (fun _ => 1)
    simp only [mul_one, wn] at hh
    rw [tsum_prod'] at hh; simpa only [m, V, descriptorLaw, tsum_fintype] using hh
  have cp := split_descriptor V mn (0 : Fin q → G n)
  have eq := actual_block_law k w wn D (0 : Fin q → G n) (bundleGlue q k n)
  have same :
    (fun x => bundleGlue q k n (fun i => (D (x i)).1) (fun i => (D (x i)).2)) =
      (fun x j => U3.Q (digit j ∘ (blockEquiv X k n).symm x)) :=
    funext (bundleGlue_native q k n digit)
  rw [same] at eq
  dsimp only; rw [eq]
  constructor
  · have h := block_renyi_low k m c mn (fun t => (cp t).1) (bundleGlue q k n) hs hs'
    rw [tsum_fintype] at h
    have e (t a) : m t * c t a = V t a := (cp t).2 a
    simp_rw [e] at h
    exact h
  · exact block_renyi_high k m c mn (bundleGlue q k n) (bundleGlue_inj q k n) hs.le

end
end C200.Coding
