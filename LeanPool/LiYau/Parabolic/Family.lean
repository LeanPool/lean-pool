/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Expansion

/-! # Smooth families supported in a common compact set -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm.Parabolic
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X}
local notation "P" => ℝ × (X →L[ℝ] ℝ)
variable {f g : (ℝ × X) → ℂ} {p : ℝ × (X →L[ℝ] ℝ)} {r : ℝ}
variable {K : Set (ℝ × X)} {A B : (ℝ × (X →L[ℝ] ℝ)) → (ℝ × X) → ℂ}

/-- Smooth families of test amplitudes with support uniformly contained in the prescribed
compact set. -/
def Family (K : Set (ℝ × X)) (A : P → D → ℂ) :=
  ContDiff ℝ ∞ A.uncurry ∧ ∀ p, tsupport (A p) ⊆ K

theorem Family.slice (a : Family K A) (p : P) : ContDiff ℝ ∞ (A p) :=
  a.1.comp (contDiff_const.prodMk contDiff_id)

theorem Family.mul (a : Family K A) (c : ContDiff ℝ ∞ B.uncurry) :
    Family K (fun p => B p * A p) := by
  refine ⟨c.mul a.1,fun p => Subset.trans ?_ (a.2 p)⟩
  apply closure_mono
  intro z h
  exact right_ne_zero_of_mul h

theorem Family.add (a : Family K A) (b : Family K B) :
    Family K (fun p => A p + B p) := by
  refine ⟨a.1.add b.1,fun p => ?_⟩
  exact (tsupport_add _ _).trans (union_subset (a.2 p) (b.2 p))

theorem Family.sub (a : Family K A) (b : Family K B) :
    Family K (fun p => A p - B p) := by
  refine ⟨a.1.sub b.1,fun p => ?_⟩
  exact (tsupport_sub _ _).trans (union_subset (a.2 p) (b.2 p))

theorem Family.diff (a : Family K A) {V : D → D} (c : ContDiff ℝ ∞ V) :
    Family K (fun p => along V (A p)) := by
  constructor
  · have e : (fun p => along V (A p)).uncurry = fun y : (P) × (D) =>
        fderiv ℝ A.uncurry y (0,V y.2) := by
      funext y
      have l := (a.1.differentiable (by simp) y).hasFDerivAt.comp y.2
        ((hasFDerivAt_const (𝕜 := ℝ) y.1 y.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) y.2))
      exact congrArg (fun m : (D) →L[ℝ] ℂ => m (V y.2)) l.fderiv
    rw [e]
    exact (a.1.fderiv_right (by simp)).clm_apply
      (contDiff_const.prodMk (c.comp contDiff_snd))
  intro p
  apply Subset.trans _ (a.2 p)
  apply closure_minimal _ (isClosed_tsupport _)
  intro z h
  by_contra b
  apply h
  change fderiv ℝ (A p) z (V z) = 0
  rw [(notMem_tsupport_iff_eventuallyEq.mp b).fderiv_eq]
  simp


variable [Fintype ι]

theorem Family.sum {G : ι → (P) → (D) → ℂ} (h : ∀ i, Family K (G i)) :
    Family K (fun p z => ∑ i, G i p z) := by
  refine ⟨ContDiff.sum (fun i _ => (h i).1),?_⟩
  intro p
  apply Subset.trans _ (show (⋃ i, tsupport (G i p)) ⊆ K from iUnion_subset fun i => (h i).2 p)
  apply closure_minimal _ (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
  intro z l
  by_contra v
  exact l (Finset.sum_eq_zero fun i _ =>
    image_eq_zero_of_notMem_tsupport (fun q => v (mem_iUnion.mpr ⟨i,q⟩)))

variable [FiniteDimensional ℝ X]

omit [Fintype ι] in
theorem Family.correction (a : Family K A) (Y : ι → Field J X) (i : ι) :
    Family K (fun p z => (euclideanCorrection Y i z.2 : ℂ) * A p z) :=
  a.mul (B := fun _ z => (euclideanCorrection Y i z.2 : ℂ))
    (Complex.ofRealCLM.contDiff.comp ((euclideanCorrection_smooth Y i).comp
      (contDiff_snd.comp contDiff_snd)))

theorem Family.adjoint (a : Family K A) (Y : ι → Field J X) :
    Family K (fun p => adj Y (A p)) :=
  (a.diff (V := time) contDiff_const).add (Family.sum fun i =>
    let b := a.diff (space_smooth (Y i))
    (b.diff (space_smooth (Y i))).sub (b.correction Y i))

theorem Family.lower (a : Family K A) (Y : ι → Field J X) :
    Family K (fun p => first Y p (A p)) :=
  Family.sum fun i =>
    let b := a.mul (symbol_smooth (Y i))
    let l := space_smooth (Y i)
    ((b.diff l).add ((a.diff l).mul (symbol_smooth (Y i)))).sub (b.correction Y i)

end
end LiYau.VectorForm.Parabolic
