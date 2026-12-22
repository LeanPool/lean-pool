/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PatchLimit
public import LeanPool.LiYau.Form.UnitApprox
public import LeanPool.LiYau.Form.Lattice

/-! # Bounded pointwise limits preserve the local unit energy constraint -/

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

theorem admissible_limit (o : IsOpen U) (fin : μ U ≠ ⊤)
    (hf : ∀ n, h.AdmissibleOn d U (v n)) (p : 0 ≤ M)
    (b : ∀ n, ∀ x ∈ U, |v n x| ≤ M) (l : ∀ x ∈ U, Tendsto (fun n => v n x) atTop (𝓝 (w x)))
    (cw : ContinuousOn w U) : h.AdmissibleOn d U w := by
  have i (n : ℕ) : h.patchEnergy d U (v n) ≤ ENNReal.ofReal (μ U).toReal := by
    rw [ENNReal.ofReal_toReal fin]
    refine le_trans (lintegral_mono_ae (g:=fun _ => (1 : ENNReal)) ?_) ?_
    · filter_upwards [(hf n).2.2] with x hx
      exact ENNReal.ofReal_le_one.mpr hx
    · simp
  have R (x : X) (hx : x ∈ U) : ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ u ∈ h.unitOn d V,
      ∀ᵐ y ∂μ, y ∈ V → D.j u y = w y := by
    obtain ⟨V, oV, m, sub, cV⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := x)) o (singleton_subset_iff.mpr hx)
    obtain ⟨a,ψ,c,s,e,t,y_one,z⟩ := h.cutoff cV o sub
    choose u hu hE using fun n =>
      h.patch_cutoff d o (hf n).2.1 p (b n) ENNReal.toReal_nonneg (i n) c s z e t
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
    have mV : V ⊆ U := subset_closure.trans sub
    have r (n) : u n ∈ h.unitOn d V := by
      have j : ∀ᵐ y ∂μ, y ∈ V → D.j (u n) y = v n y := by
        filter_upwards [hu n] with y hy hv
        rw [hy,show ψ y = 1 from y_one (subset_closure hv),one_mul]
      change ∀ᵐ x ∂μ.restrict V, h.formGamma d (u n) x ≤ 1
      filter_upwards [h.localGamma_rep d oV j,ae_restrict_of_ae_restrict_of_subset mV
        (hf n).2.2] with x hx he
      rwa [← hx]
    obtain ⟨a',ha,eq⟩ := h.unitOn_limit d l' b' r
    refine ⟨V,oV,m (mem_singleton x),a',ha,?_⟩
    rw [eq]
    filter_upwards [e'] with y hy hv
    rw [hy,show ψ y = 1 from y_one (subset_closure hv),one_mul]
  refine ⟨cw,?_,?_⟩
  · intro x hx
    obtain ⟨V,oV,m,u,_,e⟩ := R x hx
    exact ⟨V,oV,m,u,e⟩
  apply patch_ae
  intro x hx
  obtain ⟨V,oV,m,u,t,e⟩ := R x hx
  refine ⟨V,oV,m,?_⟩
  change ∀ᵐ y ∂μ.restrict V, h.formGamma d u y ≤ 1 at t
  filter_upwards [h.localGamma_rep d oV e,t] with y hy he
  rwa [hy]

end
end LiYau.FormData.IsDirichlet
