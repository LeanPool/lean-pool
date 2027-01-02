/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Quadratic
public import LeanPool.Gichev.Extension.Rescale

/-!
# Harmonicity and independence from the Niven equations
-/

@[expose] public section

noncomputable section
namespace Niven
open MvPolynomial Conic Finset
variable {m k e f : ℕ} {t : ℝ} {x : Roots m}

/-- Niven form obtained by multiplying the endpoint monomial by the quadratic factors. -/
def H (e f : ℕ) (t : ℝ) (r : Roots m) := W e f * ∏ i, K t (r i)

theorem H_deg (e f : ℕ) (t : ℝ) (r : Roots m) :
    (H e f t r).IsHomogeneous (e + f + m * 2) := by
  have hw : (W e f).IsHomogeneous (e + f) := by
    simpa [W] using ((isHomogeneous_X ℝ (0 : Fin 3)).pow e).mul
      ((isHomogeneous_X ℝ (2 : Fin 3)).pow f)
  have hk : (∏ i, K t (r i)).IsHomogeneous (m * 2) := by
    simpa using IsHomogeneous.prod univ (fun i => K t (r i)) (fun _ => 2)
      (fun i _ => Q_homogeneous _ _ _)
  exact hw.mul hk

/-- All root parameters avoid the three poles at zero, `t` and one. -/
def Good (t : ℝ) (r : Roots m) := ∀ i, r i ≠ 0 ∧ r i ≠ t ∧ r i ≠ 1

theorem node_good (ht : t ∈ Set.Ioo (0 : ℝ) 1) (h : ∀ s, 0 < gaps k t x s) :
    Good t (node k t x) := by
  intro i
  obtain ⟨hl, hr, hn⟩ := node_bounds ht h i
  exact ⟨hl.ne', hn, hr.ne⟩

theorem lap_H (he : e ≤ 1) (hf : f ≤ 1) {r : Roots m}
    (good : Good t r) (inj : Function.Injective r)
    (eq : ∀ i, ((1 : ℝ) + 2 * e) / r i + 1 / (r i - t) + ((1 : ℝ) + 2 * f) / (r i - 1) +
        4 * (∑ j, 1 / (r i - r j)) = 0) : lap (H e f t r) = 0 := by
  let u : Fin m → Form := fun i =>
    C (2 * ((1 + 2 * e) * (1 / r i) + 1 / (r i - t) + (1 + 2 * f) * (1 / (r i - 1))))
  let v : Fin m → Fin m → Form := fun i j => C (8 * (1 / (r i - r j)))
  have hu (i : Fin m) : lap (W e f * K t (r i)) = u i * W e f := lap_WQ he hf _ _ _
  have hv (i j : Fin m) (hne : i ≠ j) : cross (K t (r i)) (K t (r j)) =
      v i j * K t (r j) + v j i * K t (r i) := cross_K (inj.ne hne) (good i) (good j)
  have hd (i : Fin m) : v i i = 0 := by simp [v]
  rw [H, lap_prod _ _ _ _ (lap_W he hf) hu hv hd]
  apply sum_eq_zero
  intro i _
  have hz : u i + ∑ j, v i j = 0 := by
    simp only [u, v, ← map_sum, ← map_add, ← mul_sum]
    rw [← map_zero (C : ℝ →+* Form)]
    apply congrArg C
    linear_combination 2 * (eq i)
  rw [hz, zero_mul, zero_mul]

theorem harmonic (he : e ≤ 1) (hf : f ≤ 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (best : (system m k (1 + 2 * e) (1 + 2 * f) (by omega) (by omega)).Best t x) :
    lap (H e f t (node k t x)) = 0 := by
  have h : ∀ s, 0 < gaps k t x s := best.pos
  have sm : StrictMono (node k t x) := fun _ _ hh => (sep_scaled ht h hh).1
  apply lap_H he hf (node_good ht h) sm.injective
  intro i
  have h' := equilibrium ht best i
  push_cast at h'
  exact h'

theorem top_nonzero {r : Roots m} (good : Good t r) :
    eval ![0, 0, 1] (H 0 f t r) ≠ 0 := by
  simp only [H, W, K, Q, map_mul, map_add, map_pow, eval_X, eval_C, map_prod]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, pow_zero,
    Matrix.cons_val, one_pow, mul_one, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Matrix.cons_val_one, add_zero, zero_add, prod_inv_distrib, one_mul,
    inv_eq_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (good i).2.2

theorem H_indep {r : Roots m} {q : ℕ} {s : Roots q} (g : Good t r) (g' : Good t s) :
    LinearIndependent ℝ ![H 0 e t r, H 1 f t s] := by
  have nz : H 1 f t s ≠ 0 := by
    have hu := top_nonzero (f := f) g'
    have h : H 0 f t s ≠ 0 := by intro hh; rw [hh, map_zero] at hu; contradiction
    rw [show H 1 f t s = X 0 * H 0 f t s by simp [H, W, mul_assoc]]
    exact mul_ne_zero (X_ne_zero _) h
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hv := congrArg (eval ![0, 0, 1]) hab
  have he : eval ![0, 0, 1] (H 1 f t s) = 0 := by simp [H, W]
  simp only [map_add, smul_eval, he, mul_zero, add_zero, map_zero] at hv
  have az := (mul_eq_zero.mp hv).resolve_right (top_nonzero g)
  rw [az, zero_smul, zero_add] at hab
  exact ⟨az, (smul_eq_zero.mp hab).resolve_right nz⟩
end Niven
end
