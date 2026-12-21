/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.SmoothDrift

/-! # A sufficient condition at a single limiting operator -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {V : ι → VectorForm.Field 𝓘(ℝ, E) E} {W : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → F} {a s t r : ℝ} {x : E} {u : ℝ → F → ℝ}
local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "S" => 𝓘(ℝ,ℝ)

variable {U : Set E} {A : ι → E → ℝ} {B : ι → F → ℝ}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {y : F}
  {Y : F × ℝ → ι → VectorForm.Field 𝓘(ℝ, E) E}

theorem limit (m : U ∈ 𝓝 x) (c : ∀ i, ContDiff ℝ ∞
      (fun z : (F × ℝ) × E => ((Y z.1 i).val z.2 : E)))
    (b : BracketRank (Y (y,0)) x) (d : ∀ i, ContDiff ℝ ∞ (B i))
    (Φ : F × ℝ → E → F) (e : ContDiff ℝ ∞ Φ.uncurry)
    (j : ∀ z a, 0 < a → Zoom (Y (z,a)) W (Φ (z,a)) a U ∧ Φ (z,a) x = z) :
    InteriorAt W B y := by
  let P := Fin (Module.finrank ℝ (F × ℝ)) → ℝ
  let R : (F × ℝ) ≃L[ℝ] P := (Module.finBasis ℝ (F × ℝ)).equivFun.toContinuousLinearEquiv
  let Z (p : P) := Y (R.symm p)
  let M (p : P) (i : ι) (w : E) := (R.symm p).2 * B i (Φ (R.symm p) w)
  have f : ContDiff ℝ ∞ (fun z : P × E => (R.symm z.1,z.2)) :=
    (R.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have g (i) : ContDiff ℝ ∞ (fun z : P × E => ((Z z.1 i).val z.2 : E)) := (c i).comp f
  have h (i) : ContDiff ℝ ∞ (fun z : P × E => M z.1 i z.2) :=
    (contDiff_snd.comp (R.symm.contDiff.comp contDiff_fst)).mul ((d i).comp (e.comp f))
  have o : ∀ᶠ z in 𝓝 (y,(0:ℝ)), BracketRank (Z (R z)) x :=
    ((R.continuous.prodMk (continuous_const (y:=x))).tendsto _).eventually
      ((open_rank g).mem_nhds (by simpa [Z]))
  obtain ⟨r,p,l⟩ := nhds_basis_closedBall.mem_iff.mp o
  refine interior_at ((isCompact_closedBall _ _).image R.continuous) g
    (x:=x) (by rintro _ ⟨z,k,rfl⟩; exact l k) h m p ?_
  filter_upwards [closedBall_mem_nhds y p] with z hz
  intro a q v
  have i : (z,a) ∈ closedBall (y,0) r := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,sub_zero,abs_of_pos q]
    exact ⟨hz,v⟩
  refine ⟨_,mem_image_of_mem R i,Φ (z,a),?_,(j z a q).2,?_⟩
  · simpa [Z] using (j z a q).1
  simp [M]
end
end LiYau.Varying
