/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200SameDecision
public import LeanPool.ConservedThermalRegister.C200NearCapacity

/-! # Grid Coupling -/

@[expose] public section
noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Patch.Array
open U3 C200.Coding Jump

/-- An infinitary Gibbs expectation over a tuple is the repeated ordered iid
kernel expectation on exactly those coordinates. Neither space is truncated. -/
theorem product_path {X : Type*} (q : X → ℝ≥0∞) (K : ℕ) (x : X) (H : (Fin K → X) → ℝ≥0∞) :
    (∑' z : Fin K → X, (∏ i, q (z i)) * H z) = pathTest (fun _ => q) K x H := by
  classical
    induction K generalizing x with
  | zero =>
    simp only [pathTest, Finset.univ_eq_empty, Finset.prod_empty, one_mul, tsum_fintype,
      Finset.univ_unique, Finset.sum_singleton]
    exact congrArg H (Subsingleton.elim _ _)
  | succ K
    ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (K + 1) => X)).tsum_eq _, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      mul_assoc, ENNReal.tsum_mul_left, pathTest]
    apply tsum_congr; intro y; congr 1; exact ih y (fun ys => H (Fin.cons y ys))

/-- Output vector when all ordered charges are known, including the one and
only shared unknown initial draw. Its first coordinate is never redrawn. -/
def orderedCharges {d k : ℕ} (cmd : G d) (z : Fin (k + 2) → G d) (i : Fin (k + 1)) :=
  cmd + z 0 - z i.succ

/-- A site/independent-samples transpose, not a new draw or a reordered report. -/
def raster (d n : ℕ) : (Fin d → Fin n → ℤ) ≃ (Fin n → Fin d → ℤ)
    where
  toFun x i j := x j i
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual original cyclic report of the certified constructive decoder
is the same signed information as the physical terminal counter. -/
theorem grid_report {d k : ℕ} (cmd : Fin d → Bool) (x : Fin d → Fin (k + 2) → ℤ) :
    exportCharge 0 Fin.succ cmd x = orderedCharges (addr cmd) (U3.Q ∘ (raster _ _ x)) :=
  by
  funext i
  change Q (fun j => bit (cmd j) + (x j 0 - x j i.succ)) = addr cmd + Q _ - Q _
  apply eq_sub_iff_add_eq.mpr
  unfold addr
  rw [← Q_add, ← Q_add]; congr 1; funext j
  change bit (cmd j) + (x j 0 - x j i.succ) + x j i.succ = bit (cmd j) + x j 0
  abel

/-- Exact physical iid law equals the equilibrium spatial-grid law used by
the constructive code, for *any* test of the exported reports. -/
theorem ideal_is_grid {d k : ℕ} (u : ℝ) {T : ℝ} (hT : 0 < T) (cmd : Fin d → Bool)
    (H : (Fin (k + 1) → G d) → ℝ≥0∞) :
    let q := @gibbsProduct (d + 2) u T
    holdReadTest q (fun _ => q) (fun _ => q) k
        (fun x ys => H (specimenReports (addr cmd) x ys)) =
      ∑' x : Fin d → Fin (k + 2) → ℤ,
        thermalGrid (k + 2) d (fun _ => u) (fun _ => T) x *
          H (exportCharge 0 Fin.succ cmd x) :=
  by
  intro q
  let p := integerCharge (thermalSite u T) d
  let F (z : Fin (k + 2) → G d) := H (orderedCharges (addr cmd) z)
  let E := ∑ z : Fin (k + 2) → G d, (∏ i, p (z i)) * F z
  let ν := @rawIntegerMass (thermalSite u T) d
  have full :
    holdReadTest q (fun _ => q) (fun _ => q) k
        (fun x ys => H (specimenReports (addr cmd) x ys)) =
      E :=
    by
    have id :=
      push_iid_path q p specimenCharge (specimen_eval _ (thermalSite_norm u hT)) (k + 2) 0 F
    change (∑' x, q x * ∑' y, q y * pathTest _ k y _) = _
    change (∑' x, q x * ∑' y, q y * pathTest _ k y _) = _ at id
    exact id
  rw [full]
  have fac (x : Fin d → Fin (k + 2) → ℤ) :
    thermalGrid (k + 2) d (fun _ => u) (fun _ => T) x = ∏ i, ν (raster _ _ x i) :=
    Finset.prod_comm
  simp_rw [fac, grid_report]
  change
    E = ∑' x, (fun z : Fin (k + 2) → Fin d → ℤ => (∏ i, ν (z i)) * F (Q ∘ z)) (raster _ _ x)
  let V (z : Fin (k + 2) → Fin d → ℤ) := (∏ i, ν (z i)) * F (Q ∘ z)
  apply Eq.trans (b := ∑' z, V z) _ ((raster d (k + 2)).tsum_eq V).symm
  change E = ∑' z : Fin (k + 2) → Fin d → ℤ, (∏ i, ν (z i)) * F (Q ∘ z)
  rw [product_path ν (k + 2) 0 (fun z => F (Q ∘ z))]
  have ev (J : G d → ℝ≥0∞) : (∑' x, ν x * J (Q x)) = ∑ g, p g * J g := by
    have a := epush_eval ν Q J; rw [tsum_fintype] at a; exact a.symm
  exact (push_iid_path ν p Q ev (k + 2) 0 F).symm

end C200.Physical.Patch.Array
