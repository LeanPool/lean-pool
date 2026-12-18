/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Interpolate
public import LeanPool.OrdinaryChowla.Lift.Kernel
public import LeanPool.OrdinaryChowla.Lift.PolyStatement

/-! # Exact removal of a rational leading term -/

@[expose] public section

/-! ## Local coordinates on the two ends of a labelled edge -/

section

namespace Chowla.Lift

namespace Poly

variable {α : Type*} {E : Edges α} {X : α → ℝ} {P : Finset ℕ}
  {Y Q h m t : ℝ} {x y : α} {p q : ℕ}

theorem align (hp : Positions E X P Y Q) (he : (p, q) ∈ E x y) (hh : 0 < h) :
    |h * X x / q - h * X y / p| ≤ h / Q := by
  obtain ⟨h1, h2⟩ := hp.labels he
  have hQ := hp.qpos
  have hp0 := hQ.trans_le (hp.band _ h1).1
  have hq0 := hQ.trans_le (hp.band _ h2).1
  have hs : h * X x / q - h * X y / p = h / (p * q : ℝ) * (p * X x - q * X y) := by
    field_simp
  rw [hs, abs_mul, abs_of_pos (by positivity : 0 < h / (p * q : ℝ))]
  have hl : |p * X x - q * X y| ≤ Q := (hp.loc he).trans (by linarith)
  have hmul := mul_le_mul (hp.band _ h1).1 (hp.band _ h2).1 hQ.le hp0.le
  exact (mul_le_mul (div_le_div_of_nonneg_left hh.le (by positivity) hmul) hl
    (abs_nonneg _) (by positivity)).trans (le_of_eq (by field_simp))

theorem two_centers (hp : Positions E X P Y Q) (he : (p, q) ∈ E x y) (hh : 0 < h)
    (hm : |m - h * X x / q| ≤ h / Q) (ht : |t - m| ≤ h / Q) :
    |q * t - h * X x| ≤ 6 * h ∧ |p * t - h * X y| ≤ 6 * h := by
  obtain ⟨h1, h2⟩ := hp.labels he
  have hQ := hp.qpos
  have hdiv := div_pos hh hQ
  have hl := (abs_sub_le t m (h * X x / q)).trans (add_le_add ht hm)
  have hr := (abs_sub_le t (h * X x / q) (h * X y / p)).trans (add_le_add hl (align hp he hh))
  have aux (r : ℕ) (hr : r ∈ P) (u : ℝ) (hle : |t - h * u / r| ≤ 3 * (h / Q)) :
      |r * t - h * u| ≤ 6 * h := by
    have h0 := hQ.trans_le (hp.band _ hr).1
    rw [← mul_div_cancel₀ (h * u) h0.ne', ← mul_sub, abs_mul, abs_of_pos h0]
    exact (mul_le_mul (hp.band _ hr).2 hle (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by field_simp; ring))
  exact ⟨aux q h2 _ (by linarith), aux p h1 _ (by linarith)⟩

end Poly
end Chowla.Lift

end

/-! ## Edge bounds for leading coefficients and local logarithms -/

section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {E : Edges α} {x : α → ℝ} {f g : α → ℝ[X]}
  {P : Finset ℕ} {k b p q i : ℕ} {a l : α} {m t y h Y Q L K T : ℝ}

theorem edge_degree (hf : ∀ r, (f r).natDegree ≤ k) (a l : α) (p q : ℕ) :
    (edge f a l p q).natDegree ≤ k :=
  (natDegree_sub_le _ _).trans (max_le ((dilation_degree _ _).trans (hf a))
    ((dilation_degree _ _).trans (hf l)))

theorem edge_eval (f : α → ℝ[X]) (a l : α) (p q : ℕ) (t : ℝ) :
    (edge f a l p q).eval t = (f a).eval (q * t) - (f l).eval (p * t) := by
  simp [edge]

theorem top_phase (hk : 0 < k) (hf : ∀ r, (f r).natDegree ≤ k)
    (hc : Compatible E x f k 1 Q h L) :
    Phase E (fun r => (f r).coeff k) k (L * (Q / h) ^ k) := by
  intro a l p q he
  obtain ⟨m, _, hm⟩ := hc he
  have h1 := hm k hk le_rfl
  rw [Nat.cast_one, one_mul, Chowla.PrimeTwist.Spectrum.shift_top (edge_degree hf _ _ _ _),
    edge, coeff_sub, comp_C_mul_X_coeff, comp_C_mul_X_coeff,
    mul_comm _ ((q : ℝ) ^ k), mul_comm _ ((p : ℝ) ^ k)] at h1
  exact h1

theorem dilated_logs (hp : Positions E x P Y Q) (he : (p, q) ∈ E a l)
    (hy : 12 ≤ Y) (hh : 0 < h) (ht : |q * t - h * x a| ≤ 6 * h) :
    Real.log (q * t / (h * x a)) - Real.log (p * t / (h * x l)) =
      Real.log (q * x l / (p * x a)) := by
  have ha := hp.xpos a
  have hl := hp.xpos l
  have hq := hp.qpos.trans_le (hp.band _ (hp.labels he).2).1
  have hr := hp.qpos.trans_le (hp.band _ (hp.labels he).1).1
  have ht' : 0 < t := by
    have h1 : 12 ≤ x a := hy.trans (hp.scale a).1
    have h2 := (abs_le.mp ht).1
    have h3 : 0 < q * t := by nlinarith
    exact pos_of_mul_pos_right h3 hq.le
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

/-- If each correction agrees locally with a common multiple of log, its edge
has tiny positive coefficients about any allowed integral center. -/
theorem error_edge (hp : Positions E x P Y Q) (he : (p, q) ∈ E a l)
    (hy : 12 ≤ Y) (hh : 0 < h)
    (hg : ∀ r, (g r).natDegree ≤ k)
    (ha : ∀ t : ℝ, |t - h * x a| ≤ 6 * h → |(g a).eval t - T * Real.log (t / (h * x a))| ≤ K)
    (hl : ∀ t : ℝ, |t - h * x l| ≤ 6 * h → |(g l).eval t - T * Real.log (t / (h * x l))| ≤ K)
    (hm : |m - h * x a / q| ≤ h / Q) (hi : 0 < i) (hik : i ≤ k) :
    |(taylor m (edge g a l p q)).coeff i| ≤ (interpolation k * (2 * K)) * (Q / h) ^ i := by
  let c := T * Real.log (q * x l / (p * x a))
  let r := edge g a l p q - C c
  have hd : r.natDegree ≤ k :=
    (natDegree_sub_le _ _).trans (max_le (edge_degree hg _ _ _ _) (by simp))
  have hr (t : ℝ) (ht : |t - m| ≤ h / Q) : |r.eval t| ≤ 2 * K := by
    obtain ⟨h1, h2⟩ := two_centers hp he hh hm ht
    have hc : c = T * Real.log (q * t / (h * x a)) - T * Real.log (p * t / (h * x l)) := by
      rw [← mul_sub, dilated_logs hp he hy hh h1]
    rw [show r = _ from rfl, eval_sub, eval_C, edge_eval, hc, sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (ha _ h1) (hl _ h2)).trans_eq (two_mul _).symm)
  have hQ := hp.qpos
  have hval := translated_bound hd (div_pos hh hQ) hr hik
  unfold r at hval
  rw [map_sub, taylor_C, coeff_sub, coeff_C, ite_eq_right hi.ne', sub_zero] at hval
  rw [show (Q / h) ^ i = ((h / Q) ^ i)⁻¹ by rw [← inv_pow, inv_div], ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr hval

end Poly
end
end Chowla.Lift

end

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {f g : α → ℝ[X]} {a : α → ℤ} {k b p q i : ℕ}
  {u v : α} {m : ℤ} {S : Finset α}

/-- Monomial of degree `k` with coefficient `z`. -/
def mono (k : ℕ) (z : ℤ) : ℤ[X] := C z * X ^ k

theorem mono_degree (k : ℕ) (z : ℤ) : (mono k z).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (by simp)

@[simp] theorem integer_mono (k : ℕ) (z : ℤ) :
    integerPart (mono k z) = C (z : ℝ) * X ^ k := by
  simp [integerPart, mono]

theorem eval_mono (k : ℕ) (z : ℤ) (t : ℝ) :
    (integerPart (mono k z)).eval t = (z : ℝ) * t ^ k := by simp

theorem integer_comp (R : ℤ[X]) (q : ℕ) :
    integerPart (R.comp (C (q : ℤ) * X)) = (integerPart R).comp (C (q : ℝ) * X) := by
  simp [integerPart, map_comp]

theorem integer_taylor (R : ℤ[X]) (m : ℤ) (i : ℕ) :
    (taylor (m : ℝ) (integerPart R)).coeff i = ((taylor m R).coeff i : ℝ) := by
  have h := coeff_map (p := taylor m R) (Int.castRingHom ℝ) i
  simpa [integerPart, map_taylor] using h

theorem integral_edge (R : α → ℤ[X]) (u v : α) (p q : ℕ) (m : ℤ) (i : ℕ) :
    Near ((taylor (m : ℝ) (edge (fun x => integerPart (R x)) u v p q)).coeff i) 0 := by
  rw [edge, ← integer_comp, ← integer_comp, map_sub, coeff_sub, integer_taylor, integer_taylor]
  exact Near.of_eq ((taylor m ((R u).comp (C (q : ℤ) * X))).coeff i -
    (taylor m ((R v).comp (C (p : ℤ) * X))).coeff i) (by push_cast; rfl)

/-- Lower-degree polynomial after clearing the common denominator. -/
def reduced [DecidableEq α] (S : Finset α) (k b : ℕ)
    (f g : α → ℝ[X]) (a : α → ℤ) (u : α) :=
  if u ∈ S then C (b : ℝ) * (f u - g u) - integerPart (mono k (a u)) else 0

variable [DecidableEq α]

theorem reduced_degree (hf : ∀ u, (f u).natDegree ≤ k + 1)
    (hg : ∀ u, (g u).natDegree ≤ k + 1)
    (ht : ∀ u ∈ S, (b : ℝ) * ((f u).coeff (k + 1) - (g u).coeff (k + 1)) = a u) (u : α) :
    (reduced S (k + 1) b f g a u).natDegree ≤ k := by
  unfold reduced
  split
  · rename_i hu
    rw [integer_mono]
    have hdeg := (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le (b : ℝ) _).trans ((natDegree_sub_le _ _).trans
        (max_le (hf u) (hg u))))
      ((natDegree_C_mul_le (a u : ℝ) (X ^ (k + 1))).trans (by simp)))
    exact natDegree_le_pred hdeg (by simp [ht u hu])
  · simp

theorem reduced_edge (hu : u ∈ S) (hv : v ∈ S) (p q k b : ℕ)
    (f g : α → ℝ[X]) (a : α → ℤ) :
    edge (reduced S k b f g a) u v p q =
      C (b : ℝ) * (edge f u v p q - edge g u v p q) -
        edge (fun r => integerPart (mono k (a r))) u v p q := by
  simp only [edge, reduced, ite_eq_left hu, ite_eq_left hv, sub_comp, C_mul_comp]
  ring

theorem reduced_near {L M : ℝ} (hu : u ∈ S) (hv : v ∈ S) (k b : ℕ) (a : α → ℤ)
    (hf : Near ((taylor (m : ℝ) (edge f u v p q)).coeff i) L)
    (hg : |(taylor (m : ℝ) (edge g u v p q)).coeff i| ≤ M) :
    Near ((taylor (m : ℝ) (edge (reduced S k b f g a) u v p q)).coeff i) (b * (L + M)) := by
  have hr := integral_edge (fun r => mono k (a r)) u v p q m i
  have h := ((hf.sub (Near.of_abs hg)).nat_mul b).sub hr
  rw [reduced_edge hu hv, map_sub, taylor_mul, taylor_C, map_sub, coeff_sub, coeff_C_mul, coeff_sub]
  rwa [add_zero] at h

theorem reduced_eval (hu : u ∈ S) (k b : ℕ) (f g : α → ℝ[X]) (a : α → ℤ) (t : ℝ) :
    (reduced S k b f g a u).eval t =
      b * ((f u).eval t - (g u).eval t) - (a u : ℝ) * t ^ k := by
  simp [reduced, hu]

end Poly
end
end Chowla.Lift
