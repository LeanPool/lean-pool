/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.FiniteSystem

/-!
# Simultaneous sharp intersections and regular nodal sets
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset
open ForgetDB.Harmonics ForgetDB.Harmonics.Signed
open ForgetDB.Harmonics.Angular Cartesian
open ForgetDB.Harmonics.Signed.Gichev
variable {ι : Type} [Finite ι] {d : ι → ℕ} {p q : ι → Form} {f : ι → V}
    {n : ℕ} {s : Finset ι} {i j k : ι}

/-- The differential is nonzero on the tangent plane at every nodal point. -/
def RegularNodal (u : Form) :=
  ∀ z : Sphere, value u z = 0 →
    ∃ (A : Space →L[ℝ] ℝ) (v : Space), Differential u z A ∧ inner ℝ z.val v = 0 ∧ A v ≠ 0

omit [Finite ι] in
lemma nodal (B : Basic d p f) (i : ι) : RegularNodal (p i) := by
  intro z hz
  have h := realized (B.reps i)
  have D := smooth_ambient (B.nice i)
  let r := triple z
  let v : Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![(north r).1, (north r).2.1, (north r).2.2]
  refine ⟨_, v, ⟨_, fun w => (h w).symm, (D z.val).hasFDerivAt⟩, ?_, ?_⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Real.inner_apply]
    change z.val 0 * (north r).1 + z.val 1 * (north r).2.1 + z.val 2 * (north r).2.2 = 0
    simp only [north, r, triple];ring
  intro hc
  have zero : read (f i) r = 0 := (h z).symm.trans hz
  have A : HasDerivAt (fun t : ℝ => r + t • north r) (north r) 0 :=
    by simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const (north r)).const_add r)
  have DR : HasFDerivAt (read (f i)) (fderiv ℝ (read (f i)) r)
      ((fun t : ℝ => r + t • north r) 0) := by
    simpa using ((ContDiff.differentiable (B.nice i) one_ne_zero) r).hasFDerivAt
  have H := DR.comp_hasDerivAt 0 A
  have U : HasDerivAt ((read (f i)) ∘ (fun t : ℝ => r + t • north r)) 0 0 := trace_of D v hc
  exact B.clean i r (sub_eq_zero.mpr (unit_coordinates z)) zero (H.unique U)

/-- Simultaneous sharp intersections, including repeated degrees. -/
theorem simultaneous (d : ι → ℕ) (h : ∀ i, 0 < d i) :
    ∃ p : ι → Form, (∀ i, Harmonic (d i) (p i)) ∧ (∀ i, RegularNodal (p i)) ∧
      (∀ i j, i ≠ j → GoodPair (minimum (d i) (d j)) (p i) (p j)) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        ∀ z, value (p i) z = 0 → value (p j) z = 0 → value (p k) z ≠ 0) ∧
      (∀ n, {i | d i = n}.ncard ≤ 2 * n + 1 → LinearIndepOn ℝ p {i | d i = n}) := by
  obtain ⟨p, f, B, H, L⟩ := for_all d h
  exact ⟨p, fun i => (B.reps i).1, nodal B, fun _ _ he => good_pairs B he, H, L⟩

end SplitRoots.Joint
end
