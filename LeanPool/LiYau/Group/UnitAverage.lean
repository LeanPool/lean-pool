/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.UnitShift
public import LeanPool.LiYau.L2Averaging

/-! # Compact averages of left translates preserve local unit energy bounds -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

variable [LocallyCompactSpace X] [μ.Regular]
namespace LeftForm
variable (Z : LeftForm D) (h : D.IsDirichlet)
open scoped CompactlySupported
variable [SigmaFinite μ] (d : h.EnergyDominant) {U C : Set X}
  {ν : Measure X} [IsProbabilityMeasure ν]
open scoped Pointwise
include Z

theorem core_average (u : D.coreSpace) {V : Set X} (o : IsOpen V) (oU : IsOpen U)
    (k : h.coreLift u ∈ h.unitOn d V)
    (i : ∀ᵐ z ∂ν, MapsTo (z⁻¹ * ·) U V) :
    ∃ a ∈ h.unitOn d U, ⇑(D.j a) =ᵐ[μ] fun x => ∫ z, u.val (z⁻¹*x) ∂ν := by
  let T := fun z : X => Z.shift z⁻¹ (h.coreLift u)
  have c : Continuous T := (Z.shift_continuous (h:=h) _).comp continuous_inv
  have e (z) : ‖T z‖ = ‖h.coreLift u‖ := Z.shift_norm (h:=h) _ _
  have j : Integrable T ν := (integrable_const _).mono' c.aestronglyMeasurable
    (Eventually.of_forall fun z => (e z).le)
  refine ⟨∫ z, T z ∂ν,(h.unitOn_convex d U).integral_mem (h.unitOn_closed d U)
    (i.mono fun z hz => Z.unit_shift h d _ u o oU hz k) j,?_⟩
  rw [← D.j.integral_comp_comm j]
  apply bounded_L2_ae (M:=‖h.coreLift u‖) (D.j.integrable_comp j)
  · exact (u.val.continuous.comp (continuous_fst.inv.mul continuous_snd)).measurable
  · exact fun z => Z.shift_rep _ (h.coreLift_ae u)
  intro z
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← e z,h.graph]
  exact le_add_of_nonneg_right (h.nonneg _)

theorem unit_average (a : h.Admissible d f) (b : ∀ x, |f x| ≤ M)
    (o : IsOpen U) (k : IsCompact (closure U)) (l : IsCompact C) (i : ∀ᵐ z ∂ν, z ∈ C) :
    ∀ᵐ x ∂μ.restrict U, h.localGamma d (fun y => ∫ z, f (z⁻¹*y) ∂ν) x ≤ 1 := by
  obtain ⟨V,r,s,_,p⟩ := exists_open_between_and_isCompact_closure (l.inv.mul k)
    isOpen_univ (subset_univ _)
  obtain ⟨y,ψ,c,w,e,_,j,_⟩ := h.cutoff p isOpen_univ (subset_univ _)
  obtain ⟨z,hz,q,_⟩ := h.unit_cutoff d a b c w e r (j.mono subset_closure)
  let u : D.coreSpace := ⟨⟨⟨_,c.mul a.1⟩,w.mul_right⟩,z,q⟩
  have F' : h.coreLift u = z := h.rep_unique (h.coreLift_ae u) q
  have G : ∀ᵐ v ∂ν, MapsTo (v⁻¹ * ·) U V :=
    i.mono fun v hv x hx => s ⟨v⁻¹,inv_mem_inv.mpr hv,x,subset_closure hx,rfl⟩
  obtain ⟨y,t,h'⟩ := Z.core_average h d u r o (by rwa [F']) G
  have A : ∀ᵐ x ∂μ, x ∈ U → D.j y x = ∫ v, f (v⁻¹*x) ∂ν := by
    filter_upwards [h'] with x hx hw
    rw [hx]
    apply integral_congr_ae
    filter_upwards [G] with v hv
    change ψ (v⁻¹*x) * f (v⁻¹*x) = _
    rw [show ψ (v⁻¹*x) = 1 from j (subset_closure (hv hw)),one_mul]
  filter_upwards [h.localGamma_rep d o A,show ∀ᵐ x ∂μ.restrict U, h.formGamma d y x ≤ 1 from t]
    with x hx hy
  rwa [hx]

end LeftForm
end
end LiYau.FormData.IsDirichlet
