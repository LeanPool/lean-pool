/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ActualSharedExterior

/-! Disjointness of the actual Fourier pockets implies orthogonality of
their full physical fields by unitary Plancherel, including arbitrary
elements of the infinite-dimensional sector, not only constructed packets. -/

@[expose] public section
noncomputable section
namespace U22P
open C182Rank MeasureTheory Set
theorem in_sector_iff {d : ℕ} {Ω : Set (TensorSpace (d + 1) × ℝ)} (hΩ : MeasurableSet Ω) (v :
    capHilbert d) :
    v∈pocketSector d Ω ↔ ∀ᵐ z : capChart d ∂volume, z.ofLp ∉ Ω → chartFourier d v z=0 := by
  let S : Set (capChart d) := WithLp.ofLp ⁻¹' Ωᶜ
  let F := chartFourier d v
  have hS : MeasurableSet S := (WithLp.volume_preserving_ofLp (TensorSpace (d+1))
      ℝ).measurable hΩ.compl
  have he := restrictL2_rep volume S F
  have hz := Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume : Measure (capChart d)).restrict S)
  change restrictL2 volume S F=0 ↔ ∀ᵐ z ∂volume, z∈S → F z=0
  rw [←ae_restrict_iff' hS]
  constructor
  · intro eq; rw [eq] at he; exact he.symm.trans hz
  · intro z; apply Lp.ext; exact he.trans ((show ⇑F =ᵐ[volume.restrict S] (0 : capChart d → ℂ)
      from z).trans hz.symm)

theorem pocketSector_mono {d : ℕ} {Ω Ω' : Set (TensorSpace (d + 1) × ℝ)} (a : MeasurableSet Ω)
    (b : MeasurableSet Ω') (sub : Ω ⊆ Ω') : pocketSector d Ω ≤ pocketSector d Ω' := by
  intro x hx; apply (in_sector_iff b x).mpr
  filter_upwards [(in_sector_iff a x).mp hx] with z h hz
  exact h (fun h' => hz (sub h'))

theorem pockets_orthogonal {d : ℕ} {Ω Ω' : Set (TensorSpace (d + 1) × ℝ)}
    (a : MeasurableSet Ω) (b : MeasurableSet Ω') (disj : Disjoint Ω Ω')
    (f : pocketSector d Ω) (g : pocketSector d Ω') : inner ℂ (f : capHilbert d) (g : capHilbert
        d)=0 := by
  rw [←(chartFourier d).inner_map_map,L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [(in_sector_iff a _).mp f.property,(in_sector_iff b _).mp g.property] with z h k
  by_cases hx : z.ofLp∈Ω
  · rw [k (Set.disjoint_left.mp disj hx),inner_zero_right]; rfl
  · rw [h hx,inner_zero_left]; rfl

theorem restrict_norm_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : Set X) (f : Lp ℂ 2
    μ) :
    ‖restrictL2 μ B f‖≤‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normSq_of_rep _ (restrictL2_rep μ B f),normSq_of_rep f (Filter.EventuallyEq.rfl)]
  exact setIntegral_le_integral
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f))
    (.of_forall (fun _ => sq_nonneg _))

end U22P
