/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Gets.Erase
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Gets.Supply

/-!
# Finite branch summation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor

variable {K R : Type} [Field K] [Finite R]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g h : Gen K R} {c : ℝ}

open Ctx

open scoped Classical in
lemma zone_bill (C : Tariff K) (r : ℝ) (s : Finset Plane) :
    width (zone r s) + C.c + (insert 0 s).card * C.c ≤ C.unit r s := by
  rw [zone, Width.cloud_rule, Tariff.unit, tariffUnit]
  have h : ((insert 0 s).card : ℝ) ≤ s.card + 1 := by
    exact_mod_cast Finset.card_insert_le ..
  nlinarith [C.c_nonneg]

namespace Gets

open scoped Classical in
lemma k_branches {I : Type} [Finite I] {g : I → Gen K R} (hh : h.In s)
    (p : ∀ i, Gets C r s c (g i) h) {k}
    (q : Gets C r s ((insert 0 s).card * C.c * Real.log (Nat.card I)) k (concat s g)) :
    Gets C r s (c + C.unit r s * Real.log (Nat.card I)) k h := by
  refine (q.k_trans ((k_concat p).k_trans (k_supply hh I))).k_mono ?_
  rw [add_comm, add_assoc, ← add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (zone_bill ..) (Real.log_natCast_nonneg _))

open scoped Classical in
lemma k_fork {I : Type} [Finite I] {g : I → Gen K R} (hh : h.In s)
    (p : ∀ i, Gets C r s c (g i) h) (ht : t ⊆ s) :
    Gets C r s (c + C.unit r s * Real.log (Nat.card I)) (concat t g) h :=
  k_branches hh p (k_trim (fun i => (p i).outIn) ht)

open scoped Classical in
lemma k_sum (hg : g.In s) (hh : h.In s)
    {I : Type} [Fintype I] (T : I → Matrix R g.X K) (he : g.mat = ∑ i, T i)
    (p : ∀ i, Gets C r s c (g.set (T i)) h) :
    Gets C r s (c + C.unit r s * Real.log (Nat.card I)) g h :=
  k_branches hh p (k_merge hg T he)

open scoped Classical in
lemma k_double (k : ℕ) (p : Gets C r s (c + C.unit r s * Real.log k) g h) :
    Gets C r s (c + 2 * C.unit r s * Real.log k) g h :=
  p.k_mono (by nlinarith [Real.log_natCast_nonneg k, C.unit_nonneg r s])

end Gets
end Gen

end OAI.NumberTheory.HeckeWeil.T
