/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkAverage
public import LeanPool.EffectiveBGT.WalkDiffuse

/-! A polynomial lower bound for the signal of a nearly commuting covariance. -/

@[expose] public noncomputable section
namespace BGT.Walks.Orbit
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {N : ℕ} {A δ : ℝ} (O : Orbit P ι N A δ)

theorem scalar_step {v : ι → ℝ} (hv : len v ≤ 1) {x : G} (hx : x ∈ P.dom ^ (4 * N)) :
    |P.avg (fun s => O.U x *ᵥ O.b s ⬝ᵥ v)| ≤ δ := by
  have e : P.avg (fun s => O.U x *ᵥ O.b s ⬝ᵥ v) =
      v ⬝ᵥ P.meanVec (fun s => O.b (x * s) - O.b x) := by
    rw [P.dot_mean]
    exact P.congr fun s hs => by rw [O.diff hx (O.base hs), dotProduct_comm]
  rw [e]
  exact (dot_le _ _).trans ((mul_le_mul hv (O.mean_shift hx) (len_nn _) zero_le_one).trans_eq
    (one_mul _))

theorem scalar_mean {v : ι → ℝ} (hv : len v ≤ 1) {n : ℕ} (hn : n ≤ 4 * N) :
    (P.walk n).avg (fun x => O.b x ⬝ᵥ v) ≤ (n : ℝ) * δ := by
  induction n with
  | zero => simp [O.zero]
  | succ n ih =>
    have h : n ≤ 4 * N := by omega
    rw [P.walk_last]
    refine le_trans ((P.walk n).mono (g := fun x => O.b x ⬝ᵥ v + δ) ?_) ?_
    · intro x hx
      rw [Law.walk_dom] at hx
      have bx := O.pad hx h
      have eq : P.avg (fun s => O.b (x * s) ⬝ᵥ v) =
          P.avg (fun s => O.b x ⬝ᵥ v + O.U x *ᵥ O.b s ⬝ᵥ v) :=
        P.congr fun s hs => by rw [O.add bx (O.base hs), add_dotProduct]
      rw [eq, P.add, P.const]
      exact add_le_add_right ((abs_le.mp (O.scalar_step hv bx)).2) _
    rw [Law.add, Law.const, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (ih h) _

theorem scalar_square_step {v : ι → ℝ} (hv : len v ≤ 1) {n : ℕ} (hn : n ≤ 4 * N)
    {x : G} (hx : x ∈ P.dom ^ n) :
    P.avg (fun s => (O.b (x * s) ⬝ᵥ v) ^ 2) ≤ (O.b x ⬝ᵥ v) ^ 2 +
      P.avg (fun s => (O.U x *ᵥ O.b s ⬝ᵥ v) ^ 2) + 2 * n * A * δ := by
  have b := O.pad hx hn
  have eq : P.avg (fun s => (O.b (x * s) ⬝ᵥ v) ^ 2) = P.avg (fun s =>
      (O.b x ⬝ᵥ v) ^ 2 + (O.U x *ᵥ O.b s ⬝ᵥ v) ^ 2 +
      2 * (O.b x ⬝ᵥ v) * (O.U x *ᵥ O.b s ⬝ᵥ v)) :=
    P.congr fun s hs => by rw [O.add b (O.base hs), add_dotProduct]; ring
  rw [eq, P.add, P.add, P.const, P.mul]
  have one := (dot_le (O.b x) v).trans ((mul_le_of_le_one_right (len_nn _) hv).trans
    (O.q_bound hn hx))
  have p := mul_le_mul one (O.scalar_step hv b) (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg n) O.ap)
  rw [← abs_mul] at p
  linarith only [(le_abs_self _).trans p]

theorem scalar_second {v : ι → ℝ} (hv : len v ≤ 1) {n : ℕ} (hn : n ≤ 4 * N) :
    (P.walk n).avg (fun x => (O.b x ⬝ᵥ v) ^ 2) ≤
      (n : ℝ) * (O.sample n).avg (fun w => (w ⬝ᵥ v) ^ 2) + (n : ℝ) ^ 2 * A * δ := by
  rw [O.sample_avg]
  induction n with
  | zero => simp [O.zero]
  | succ n ih =>
    have h : n ≤ 4 * N := by omega
    rw [P.walk_last, sum_range_succ]
    refine le_trans ((P.walk n).mono (g := fun x => (O.b x ⬝ᵥ v) ^ 2 +
      P.avg (fun s => (O.U x *ᵥ O.b s ⬝ᵥ v) ^ 2) + 2 * n * A * δ) ?_) ?_
    · intro x hx
      rw [Law.walk_dom] at hx
      exact O.scalar_square_step hv h hx
    rw [Law.add, Law.add, Law.const, Nat.cast_succ,
      O.edge_avg n (fun w => (w ⬝ᵥ v) ^ 2)]
    linarith only [ih h, mul_nonneg O.ap O.dp]

theorem blocks {l : ℕ} (hl : l ≤ N) {t : ℝ} (tp : 0 ≤ t) (small : mass (O.M l) ≤ t ^ 2)
    (drift : (l : ℝ) * A * δ ≤ t) : Blocks P N l A δ (2 * t) O.q O.test := by
  have eq {x y : G} (hx : x ∈ P.dom ^ N) (hy : y ∈ P.dom ^ l) (z : G) :
      O.test (x * y) z - O.test x z = O.b y ⬝ᵥ (shift (O.act x).symm *ᵥ direction (O.b z)) := by
    rw [test, test, ← sub_dotProduct, O.diff (O.pad hx (by omega)) (O.pad hy (by omega))]
    exact moved_adj _ _ _
  have lenv (x z : G) : len (shift (O.act x).symm *ᵥ direction (O.b z)) ≤ 1 := by
    rw [moved_len]; exact len_dir _
  refine ⟨fun z => by simp [test, O.zero], fun _ hx _ hy => O.reversal hx hy,?_,?_,?_⟩
  · intro x hx z _ y hy
    rw [eq hx hy]
    exact (dot_le _ _).trans ((mul_le_of_le_one_right (len_nn _) (lenv x z)).trans
      (O.q_bound (by omega) hy))
  · intro x hx z _
    refine le_trans ?_ (O.scalar_mean (lenv x z) (n := l) (by omega))
    exact (P.walk l).mono fun y hy => (eq hx (by rwa [← P.walk_dom]) z).le
  · intro x hx z _
    let v := shift (O.act x).symm *ᵥ direction (O.b z)
    refine le_trans ((P.walk l).mono (g := fun y => (O.b y ⬝ᵥ v) ^ 2) ?_) ?_
    · intro y hy
      rw [eq hx (by rwa [← P.walk_dom] : y ∈ P.dom ^ l) z]
    have b := ((O.sample l).cov_test v (lenv x z) tp small)
    have h := O.scalar_second (lenv x z) (n := l) (by omega)
    linarith only [h, mul_le_mul_of_nonneg_left b (Nat.cast_nonneg l),
      mul_le_mul_of_nonneg_left drift (Nat.cast_nonneg l)]

theorem signal_lower {L u m : ℕ} (hm : 0 < m) (eL : L = 2 ^ m) (hu : 1048576 ≤ u)
    (ul : u ≤ L) (sym : P.Symm) (vol : (P.dom ^ (L ^ entropyEndpointExponent)).card ≤ L ^ u)
    (W : Orbit P ι (L ^ entropyEndpointExponent) L (((L : ℝ) ^ 5000)⁻¹)) :
    (1 / (u : ℝ) ^ 2) ^ 2 < 2 * W.signal (W.M (2 * L ^ entropyBlockExponent)) := by
  have lu : 1048576 ≤ (u : ℝ) := by exact_mod_cast hu
  have ul' : (u : ℝ) ≤ L := by exact_mod_cast ul
  have lo : 4 ≤ (L : ℝ) := by linarith
  have one : 1 ≤ (L : ℝ) := by linarith
  have up : 0 < (u : ℝ) := by linarith
  have lp : 0 < L := by omega
  have hi := Nat.pow_le_pow_right lp (by decide : entropyBlockExponent ≤ entropyEndpointExponent)
  apply lt_of_lt_of_le _ (W.double_signal sym (by positivity) hi)
  by_contra! h
  have radial : 4 * ((2 * L ^ entropyEndpointExponent : ℕ) : ℝ) * L * (((L : ℝ) ^ 5000)⁻¹) ≤ 1 := by
    push_cast
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc
      _ ≤ (L : ℝ) * (L * L ^ entropyEndpointExponent) * L := by gcongr; linarith
      _ = (L : ℝ) ^ (entropyEndpointExponent + 3) := by
        rw [pow_add]
        ring
      _ ≤ _ := pow_le_pow_right₀ one (by decide)
  have drift : ((L ^ entropyBlockExponent : ℕ) : ℝ) * L * (((L : ℝ) ^ 5000)⁻¹) ≤ 1 / (u : ℝ) ^ 2
      := by
    rw [Nat.cast_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ (L : ℝ) ^ entropyBlockExponent * L * L ^ 2 := by gcongr
      _ = (L : ℝ) ^ (entropyBlockExponent + 3) := by
        rw [pow_add]
        ring
      _ ≤ _ := pow_le_pow_right₀ one (by decide)
  have b := W.blocks hi (by positivity) h drift
  rw [← mul_div_assoc, mul_one] at b
  exact diffusion_impossible hm eL hu ul W.unit sym vol (W.radial radial) b

end BGT.Walks.Orbit
