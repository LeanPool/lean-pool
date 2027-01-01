/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ClassicalOn
public import LeanPool.LiYau.Form.LargeCut

/-! # Localizing a bounded weak Poisson solution to the global generator domain -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {D : FormData μ F}
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] {U V : Set X} {M N r : ℝ} {o : X}
  {f g χ l : X → ℝ} (h : D.IsDirichlet) (d : h.EnergyDominant)

omit [SigmaFinite μ] in
include h in
theorem WeakPoisson.bounded_patch (q : D.WeakPoisson U f g) (j : V.Nonempty)
    (k : IsCompact (closure V)) (i : closure V ⊆ U) (v : IsOpen V)
    (b : 0 ≤ M) (p : ∀ᵐ x ∂μ, x ∈ U → |f x| ≤ M) :
    ∃ (a : F) (w : Lp ℝ 2 μ) (u : X → ℝ), ⇑(D.j a) =ᵐ[μ] u ∧ (∀ x, |u x| ≤ M) ∧
      (∀ᵐ x ∂μ, x ∈ V → u x = f x ∧ w x = g x) ∧
      ∀ φ, D.Test V φ → D.energy a φ = inner ℝ (-w) (D.j φ) := by
  obtain ⟨a,w,e,y,z⟩ := q V v j k i
  obtain ⟨a',t,_⟩ := h.bounded_clip a b
  let u := fun x => max (-M) (min M (D.j a' x))
  have a₁ : ⇑(D.j a') =ᵐ[μ] u := by
    filter_upwards [t] with x hx
    unfold u
    rw [min_eq_right (abs_le.mp hx.1).2,max_eq_right (abs_le.mp hx.1).1]
  have a₂ : ∀ᵐ x ∂μ, x ∈ V → D.j a' x = D.j a x := by
    filter_upwards [t,p,(ae_restrict_iff' v.measurableSet).mp e] with x hx hp he hv
    exact hx.2 (by rw [he hv];exact hp (i (subset_closure hv)))
  refine ⟨a',w,u,a₁,fun x => abs_le.mpr ⟨le_max_left _ _,
    max_le (by linarith) (min_le_left _ _)⟩,?_,?_⟩
  · filter_upwards [a₁,a₂,(ae_restrict_iff' v.measurableSet).mp e,
      (ae_restrict_iff' v.measurableSet).mp y] with x h₁ h₂ he hy hv
    exact ⟨h₁.symm.trans ((h₂ hv).trans (he hv)),hy hv⟩
  intro φ hφ
  rw [energy_congr h.locality v hφ a₂,inner_neg_left,real_inner_comm]
  linarith [z φ hφ]

theorem WeakPoisson.cut (q : D.WeakPoisson U f g) (ho : IsOpen U)
    (hr : 0 < r) (s : h.SpatialCut d o r N χ l) (i : tsupport χ ⊆ U)
    (b : 0 ≤ M) (p : ∀ᵐ x ∂μ, x ∈ U → |f x| ≤ M) :
    ∃ u v : X → ℝ, D.Laplacian u v ∧ (∀ x, |u x| ≤ M) ∧
      (∀ᵐ x ∂μ, x ∈ ball o r → u x = f x ∧ v x = g x) ∧
      (∀ᵐ x ∂μ, x ∉ tsupport χ → v x = 0) := by
  obtain ⟨V,hv,j,k,c⟩ := exists_open_between_and_isCompact_closure s.compact ho i
  have m : ball o r ⊆ V := fun x hx => j (subset_tsupport χ
    (by change χ x ≠ 0; rw [s.one x hx];norm_num))
  obtain ⟨a,w,u,e,t,z,y⟩ := q.bounded_patch h ⟨o,m (mem_ball_self hr)⟩ c k hv b p
  obtain ⟨a',w',e',l',a₁⟩ := s.lap
  have t' : ∀ x, |χ x| ≤ 1 := fun x => by rw [abs_of_nonneg (s.range x).1];exact (s.range x).2
  obtain ⟨A,H⟩ := h.product_lift e' e t' t
  have F := IsDirichlet.mul_mem_L2 ((Lp.memLp (D.j a')).aestronglyMeasurable.congr e')
    (ae_of_all μ t') (Lp.memLp w)
  have G := IsDirichlet.mul_mem_L2 ((Lp.memLp (D.j a)).aestronglyMeasurable.congr e)
    (ae_of_all μ t) (Lp.memLp w')
  have L := (F.add G).add ((h.bilin_mem_L2 d e s.grad).const_mul 2)
  let v := fun x => χ x * w x + u x * l x + 2*h.localBilin d χ u x
  let W := L.toLp _
  have B : ⇑W =ᵐ[μ] fun x => χ x * w x + u x * w' x + 2*h.localBilin d χ u x := L.coeFn_toLp
  refine ⟨_,v,⟨A,W,H,?_,h.operator_product_test d e' e t' t a₁
    (fun φ hφ => y φ ⟨tsupport χ,s.compact,j,hφ⟩) H ?_⟩,?_,?_,?_⟩
  · filter_upwards [B,l'] with x hx he
    unfold v
    rw [hx,he]
  · filter_upwards [B,Lp.coeFn_neg W,Lp.coeFn_neg w',Lp.coeFn_neg w] with x hx hy hi hj
    rw [hy,hi,hj,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,hx]
    ring
  · intro x
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (t' x)).trans (t x)
  · filter_upwards [z,s.flat h d isOpen_ball s.one,h.localBilin_cs d χ u] with x hx he hq hxo
    obtain ⟨h₁,h₂⟩ := hx (m hxo)
    obtain ⟨h₃,h₄⟩ := he hxo
    rw [h₄,sqrt_zero,zero_mul] at hq
    unfold v
    simp [s.one x hxo,h₁,h₂,h₃,abs_nonpos_iff.mp hq]
  have a₀ := s.flat h d (isClosed_tsupport χ).isOpen_compl (u := 0)
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  filter_upwards [a₀,h.localBilin_cs d χ u] with x hx he hi
  obtain ⟨h₃,h₄⟩ := hx hi
  rw [h₄,sqrt_zero,zero_mul] at he
  unfold v
  simp [image_eq_zero_of_notMem_tsupport hi,h₃,abs_nonpos_iff.mp he]

end
end LiYau.FormData
