/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.EnergyMass

/-! # Continuous core tests determine regular measures -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

/-- Multiply two continuous core functions and retain their form lift. -/
def coreProd (f g : D.coreSpace) : D.coreSpace :=
  ⟨f.val * g.val,h.coreMul (h.core_bound f).choose_spec g,by
    filter_upwards [h.coreMul_ae (h.core_bound f).choose_spec g,h.coreLift_ae f,h.coreLift_ae g]
      with x hx he hg
    rw [hx,he,hg]
    rfl⟩

omit [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem test_error (ν : Measure X) [ν.Regular] (f g k : C_c(X, ℝ)) {ε : ℝ}
    (b : ∀ x, |g x - f x| < ε) (p : ∀ x, 0 ≤ k x) (j : EqOn k 1 (tsupport f)) :
    |(∫ x, (g*k) x ∂ν) - ∫ x, f x ∂ν| ≤ ε * ∫ x, k x ∂ν := by
  rw [← integral_sub (μ := ν) (f := ⇑(g*k)) (g := ⇑f)
    ((g*k).continuous.integrable_of_hasCompactSupport (g*k).hasCompactSupport)
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport),← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
    ((k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport).const_mul _) ?_
  refine Eventually.of_forall fun x => ?_
  have e : f x * k x = f x := by
    by_cases i : x ∈ tsupport f
    · rw [show k x = 1 from j i,mul_one]
    rw [image_eq_zero_of_notMem_tsupport i,zero_mul]
  change |g x * k x - f x| ≤ ε * k x
  rw [← e,← sub_mul,abs_mul,abs_of_nonneg (p x)]
  exact mul_le_mul_of_nonneg_right (b x).le (p x)

include h in
theorem core_ext {ν ρ : Measure X} [ν.Regular] [ρ.Regular]
    (e : ∀ f : D.coreSpace, (∫ x, f.val x ∂ν) = ∫ x, f.val x ∂ρ) : ν = ρ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  obtain ⟨a,ψ,c,s,r,m,j,_⟩ := h.cutoff f.hasCompactSupport.isCompact isOpen_univ (subset_univ _)
  let k : D.coreSpace := ⟨⟨⟨ψ,c⟩,s⟩,a,r⟩
  have p : ∀ x, 0 ≤ k.val x := fun x => (m x).1
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have l : Tendsto (fun ε : ℝ => ε * ((∫ x, k.val x ∂ν) + ∫ x, k.val x ∂ρ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℝ) (x := 𝓝 0))
      (s := Ioi 0)).mul_const ((∫ x, k.val x ∂ν) + ∫ x, k.val x ∂ρ)
  refine ge_of_tendsto l ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨u,g,cg,sg,rg,b⟩ := h.uniform f f.continuous f.hasCompactSupport ε he
  let G : D.coreSpace := ⟨⟨⟨g,cg⟩,sg⟩,u,rg⟩
  have t : (∫ x, (G.val*k.val) x ∂ν) = ∫ x, (G.val*k.val) x ∂ρ := e (h.coreProd G k)
  rw [mul_add]
  apply (abs_sub_le _ (∫ x, (G.val*k.val) x ∂ν) _).trans
  rw [abs_sub_comm (∫ x, f x ∂ν)]
  apply add_le_add (test_error ν f G.val k.val b p j)
  rw [t]
  exact test_error ρ f G.val k.val b p j

end
end LiYau.FormData.IsDirichlet
