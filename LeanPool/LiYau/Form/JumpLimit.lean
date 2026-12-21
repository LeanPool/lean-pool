/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.JumpTest

/-! # Measurable weights in short-time generator pairings -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable {o : IsOpen U} {s t : ℝ} {u v : Lp ℝ 2 μ}
variable [SigmaFinite μ] (d : h.EnergyDominant)
  {w z : Lp ℝ 2 μ} {M N : ℝ} {a₂ y r : F}

omit [CompleteSpace F] [SigmaFinite μ] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [MetricSpace X] in
theorem weighted_L2_limit {Y : Type*} {l : Filter Y} [l.IsCountablyGenerated]
    {p : Y → Lp ℝ 2 μ} (a : Tendsto p l (𝓝 z)) (i : ∀ᶠ n in l, ∀ᵐ x ∂μ, |p n x| ≤ 1)
    (b : Integrable f μ) :
    Tendsto (fun n => ∫ x, f x * p n x ∂μ) l (𝓝 (∫ x, f x * z x ∂μ)) := by
  by_contra q
  obtain ⟨S,j,k⟩ := not_tendsto_iff_exists_frequently_notMem.mp q
  obtain ⟨r,o,e⟩ := exists_seq_forall_of_frequently (k.and_eventually i)
  obtain ⟨m,_,c⟩ := (tendstoInMeasure_of_tendsto_Lp (a.comp o)).exists_seq_tendsto_ae
  have t : Tendsto (fun n => ∫ x, f x * p (r (m n)) x ∂μ) atTop (𝓝 (∫ x, f x * z x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun _ => b.aestronglyMeasurable.mul (Lp.memLp _).aestronglyMeasurable)
      b.norm ?_ ?_
    · intro n
      filter_upwards [(e (m n)).2] with x hx
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hx
    filter_upwards [c] with x hx
    exact hx.const_mul _
  obtain ⟨n,hn⟩ := (t.eventually j).exists
  exact (e (m n)).1 hn

theorem gamma_operator_test (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M)
    (j : ∀ᵐ x ∂μ, |D.j b x| ≤ 1) (e : ∀ᵐ x ∂μ, D.j a₂ x = (D.j a x) ^ 2)
    (l : D.HasOperator (D.j a) w) :
    D.energy a₂ b = 2*((∫ x, D.j a x * w x * D.j b x ∂μ) - ∫ x, h.formGamma d a x
      * D.j b x ∂μ) := by
  obtain ⟨u,hu⟩ := h.bounded_product a b i j
  obtain ⟨v,hv,he⟩ := l
  have ea := h.injective hv
  subst v
  rw [h.gamma_bounded_test d i j e hu,he,L2.inner_def]
  congr 2
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  change D.j u x * w x = _
  rw [hx]
  ring

theorem jump_pair_limit (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M)
    (j : ∀ᵐ x ∂μ, 0 ≤ z x ∧ z x ≤ 1)
    (e : ∀ᵐ x ∂μ, D.j a₂ x = (D.j a x) ^ 2)
    (l : D.HasOperator (D.j a) w) :
    Tendsto (fun s => D.energy a₂ (h.heatLift z s)) (𝓝[>] 0)
      (𝓝 (2*((∫ x, D.j a x * w x * z x ∂μ) - ∫ x, h.formGamma d a x * z x ∂μ))) := by
  have p := ((h.heat_continuous z).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [h.heat_zero] at p
  have b : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᵐ x ∂μ, |h.heat s z x| ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [h.heat_subMarkov (le_of_lt (show 0 < s from hs)) z j] with x hx
    exact (abs_of_nonneg hx.1).trans_le hx.2
  have r := weighted_L2_limit p b (f := fun x => D.j a x * w x)
    ((Lp.memLp (D.j a)).integrable_mul (Lp.memLp w))
  have g := weighted_L2_limit p b (h.formGamma_integrable d a)
  apply ((r.sub g).const_mul 2).congr'
  filter_upwards [b,self_mem_nhdsWithin] with s hs ht
  have y : ∀ᵐ x ∂μ, |D.j (h.heatLift z s) x| ≤ 1 := by rwa [h.j_heatLift _ ht]
  have eq := h.gamma_operator_test d i y e l
  rw [h.j_heatLift _ ht] at eq
  exact eq.symm

end IsDirichlet
end
end LiYau.FormData
