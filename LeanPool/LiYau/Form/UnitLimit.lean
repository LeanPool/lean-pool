/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ConvexLimit
public import LeanPool.LiYau.Form.EnergyStructure

/-! # Closedness of the local unit energy constraint -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


variable {U : Set X}

/-- Form-domain functions with energy density at most one almost everywhere on U. -/
def unitOn (U : Set X) : Set F :=
  {u | ∀ᵐ x ∂μ.restrict U, h.formGamma d u x ≤ 1}

theorem unitOn_closed (U : Set X) : IsClosed (h.unitOn d U) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a u m l
  obtain ⟨p,_,q⟩ := h.formGamma_subseq d l
  have t (n) : ∀ᵐ x ∂μ.restrict U, h.formGamma d (a n) x ≤ 1 := m n
  change ∀ᵐ x ∂μ.restrict U, h.formGamma d u x ≤ 1
  filter_upwards [ae_restrict_of_ae q,ae_all_iff.mpr t] with x hx he
  exact le_of_tendsto hx (Eventually.of_forall fun n => he (p n))

theorem unitOn_convex (U : Set X) : Convex ℝ (h.unitOn d U) := by
  intro u hu v hv a b ha hb he
  have t := h.localSlope_linear d (LocalDomain.of_global (D := D) (a := u) EventuallyEq.rfl)
    (LocalDomain.of_global (D := D) (a := v) EventuallyEq.rfl) a b
  have r := h.localGamma_global d
    (rep_add (rep_smul (D := D) (a := u) EventuallyEq.rfl a)
      (rep_smul (D := D) (a := v) EventuallyEq.rfl b))
  have p := h.localGamma_global d (u := u) EventuallyEq.rfl
  have q := h.localGamma_global d (u := v) EventuallyEq.rfl
  change ∀ᵐ x ∂μ.restrict U, h.formGamma d u x ≤ 1 at hu
  change ∀ᵐ x ∂μ.restrict U, h.formGamma d v x ≤ 1 at hv
  change ∀ᵐ x ∂μ.restrict U, h.formGamma d (a • u + b • v) x ≤ 1
  filter_upwards [hu,hv,ae_restrict_of_ae t,ae_restrict_of_ae r,ae_restrict_of_ae p,
    ae_restrict_of_ae q] with x hx hy ht hr hp hq
  unfold localSlope at ht
  rw [hr,hp,hq,abs_of_nonneg ha,abs_of_nonneg hb] at ht
  have j := ht.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) ha)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) hb))
  simpa only [Real.sqrt_one,mul_one,he,Real.sqrt_le_one] using j

theorem unitOn_limit {f : Lp ℝ 2 μ} {a : ℕ → F}
    (l : Tendsto (fun n => D.j (a n)) atTop (𝓝 f))
    (e : ∃ C : ℝ, ∀ᶠ n in atTop, D.energy (a n) (a n) ≤ C)
    (m : ∀ n, a n ∈ h.unitOn d U) :
    ∃ u ∈ h.unitOn d U, D.j u = f := by
  obtain ⟨u,rfl⟩ := h.bounded_energy_closed l e
  exact ⟨u,h.closed_convex_limit (h.unitOn_convex d U) (h.unitOn_closed d U) m l e,rfl⟩

end
end LiYau.FormData.IsDirichlet
