/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PatchEnergy
public import LeanPool.LiYau.Form.Dominated

/-! # Lower semicontinuity of energy on relatively compact patches -/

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

variable {f g χ : X → ℝ} {M Δ : ℝ} {U : Set X}
variable {v : ℕ → X → ℝ} {w : X → ℝ} {B : ℝ}

theorem patch_limit (o : IsOpen U) (hf : ∀ n, D.LocalDomain U (v n)) (p : 0 ≤ M)
    (b : ∀ n, ∀ x ∈ U, |v n x| ≤ M) (l : ∀ x ∈ U, Tendsto (fun n => v n x) atTop (𝓝 (w x)))
    (r : 0 ≤ B) (i : ∀ n, h.patchEnergy d U (v n) ≤ ENNReal.ofReal B)
    {K : Set X} (k : IsCompact K) (j : K ⊆ U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ u : F, (∀ᵐ x ∂μ, x ∈ V → D.j u x = w x) ∧
      h.patchEnergy d V w ≤ ENNReal.ofReal B := by
  obtain ⟨V,oV,m,sub,cV⟩ := exists_open_between_and_isCompact_closure k o j
  obtain ⟨a,ψ,c,s,e,t,y,z⟩ := h.cutoff cV o sub
  choose u hu hE using fun n => h.patch_cutoff d o (hf n) p (b n) r (i n) c s z e t
  have g : MemLp (fun x => M * ψ x) 2 μ := ((Lp.memLp (D.j a)).ae_eq e).const_mul _
  have bound (n : ℕ) : ∀ᵐ x ∂μ, ‖D.j (u n) x‖ ≤ M * ψ x := by
    filter_upwards [hu n] with x hx
    rw [hx,Real.norm_eq_abs,abs_mul,abs_of_nonneg (t x).1,mul_comm]
    by_cases h' : ψ x = 0
    · simp [h']
    exact mul_le_mul_of_nonneg_right (b n x (z (subset_tsupport _ h'))) (t x).1
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n => D.j (u n) x) atTop (𝓝 (ψ x * w x)) := by
    filter_upwards [ae_all_iff.mpr hu] with x hx
    simp only [hx _]
    by_cases h' : ψ x = 0
    · simp [h']
    exact (l x (z (subset_tsupport _ h'))).const_mul _
  obtain ⟨f,e',l'⟩ := dominated_L2 g bound lim
  have b' : ∃ C : ℝ, ∀ᶠ n in atTop, D.energy (u n) (u n) ≤ C := ⟨_,Eventually.of_forall hE⟩
  obtain ⟨a',rfl⟩ := h.bounded_energy_closed l' b'
  have level (n : ℕ) : u n ∈ h.energyLevel d V B := by
    have q : ∀ᵐ x ∂μ, x ∈ V → D.j (u n) x = v n x := by
      filter_upwards [hu n] with x hx hi
      rw [hx,show ψ x = 1 from y (subset_closure hi),one_mul]
    have d1 := h.localGamma_rep d oV q
    change (∫ x in V, h.formGamma d (u n) x ∂μ) ≤ B
    rw [← integral_congr_ae d1]
    exact (h.patch_integral d r (U := V) (f := v n)
      ((lintegral_mono_set (subset_closure.trans sub)).trans (i n))).2
  have a1 := h.closed_convex_limit (h.energyLevel_convex d V B) (h.energyLevel_closed d V r)
    level l' b'
  have a2 : ∀ᵐ x ∂μ, x ∈ V → D.j a' x = w x := by
    filter_upwards [e'] with x hx hi
    rw [hx,show ψ x = 1 from y (subset_closure hi),one_mul]
  refine ⟨V,oV,m,a',a2,?_⟩
  unfold patchEnergy
  have e1 := h.localGamma_rep d oV a2
  erw [lintegral_congr_ae (e1.fun_comp ENNReal.ofReal),h.formGamma_lintegral]
  exact ENNReal.ofReal_le_ofReal a1

end
end LiYau.FormData.IsDirichlet
