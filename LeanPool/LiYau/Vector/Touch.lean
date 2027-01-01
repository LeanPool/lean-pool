/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeakMaximum
public import LeanPool.LiYau.Vector.TouchTest

/-! # Weak directional bounds pass to every smooth upper test -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable {α : ι → ℝ} {A χ : X → ℝ} {ψ : ℝ → ℝ} {M : ℝ}
variable [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X] {U : Set X} {r B δ : ℝ} {a : Space μ V}

variable [μ.IsOpenPosMeasure]

theorem touch (D : Adjoint μ (along V α) A)
    (u : U ∈ 𝓝 x) (t : Continuous f) (c : CMDiff ∞ g) (m : IsLocalMax (f - g) x)
    (e : ∀ᵐ z ∂μ, z ∈ U → read μ V none a z = f z)
    (d : ∀ᵐ z ∂μ, z ∈ U → direction μ V α a z ≤ 1) :
    horizontal (along V α) g x ≤ 1 := by
  by_contra! p
  let v := along V α
  obtain ⟨r,hr,l⟩ := exists_between (show 0 < (horizontal v g x - 1)/2 by
    unfold v; linarith)
  have N : ∀ᶠ z in 𝓝 x, z ∈ U ∧ (f-g) z ≤ (f-g) x ∧ 1 + 2*r < horizontal v g z :=
    Eventually.and u (Eventually.and m
      (((horizontal_continuous v c).tendsto x).eventually (lt_mem_nhds (by linarith))))
  obtain ⟨W,o,j,s,k⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=x)) isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr N))
  have J (z) (hz : z ∈ W) : z ∈ U ∧ (f-g) z ≤ (f-g) x ∧ 1 + 2*r < horizontal v g z :=
    interior_subset (s (subset_closure hz))
  obtain ⟨φ,b,K,w,h,y⟩ := bump I isCompact_singleton o j
  obtain ⟨χ,C,H,S,R,Y⟩ := bump I K.isCompact o w
  have P : φ x = 1 := (y x (mem_singleton x)).self_of_nhds
  have Q : x ∈ tsupport φ := subset_tsupport _ (by simp [Function.mem_support,P])
  obtain ⟨B,hB⟩ := k.exists_bound_of_continuousOn D.1.continuousOn
  obtain ⟨L,hL⟩ := k.exists_bound_of_continuousOn (horizontal_continuous v b).continuousOn
  have z : 0 ≤ B := (norm_nonneg _).trans (hB x (subset_closure (w Q)))
  have E : ∀ᶠ δ : ℝ in 𝓝 0, B*δ^2 < r ∧ δ * L < r :=
    (((continuous_const.mul (continuous_id.pow 2)).tendsto (0:ℝ)).eventually
      (gt_mem_nhds (by simpa using hr : B * (0:ℝ)^2 < r))).and
      (((continuous_id.mul continuous_const).tendsto (0:ℝ)).eventually
        (gt_mem_nhds (by simpa using hr : (0:ℝ) * L < r)))
  obtain ⟨δ,pδ,hd,le⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    (E.filter_mono nhdsWithin_le_nhds)).exists
  let G := (g + fun _ => (f-g) x) - (fun _ => δ)*φ
  have F : CMDiff ∞ G := (c.add contMDiff_const).sub (contMDiff_const.mul b)
  obtain ⟨a',i,q⟩ := subtract_test (a:=a) (f:=f) k F α
    (e.mono fun z hz hw => hz (J z hw).1)
  have A' (z) : (f-G) z = (f-g) z - (f-g) x + δ * φ z := by
    simp only [G,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
    ring
  refine no_cap D C H (fun z => (R z).1) S (t.sub F.continuous) i
    (x:=x) (by rw [show χ x = 1 from (Y x Q).self_of_nhds]; exact one_pos)
    (by rw [A',P]; linarith) (δ:=δ) ?_ ?_ z ?_ hd ?_
  · intro z hz
    rw [A']
    nlinarith [(J z hz).2.1,(h z).2]
  · intro z hz h'
    have i : z ∈ tsupport φ := by
      by_contra a
      rw [A',image_eq_zero_of_notMem_tsupport a] at h'
      linarith [(J z hz).2.1]
    rw [horizontal_congr _ (Y z i)]
    change horizontal _ (fun _ => 1) _ = _
    simp [horizontal,mvfderiv_const]
  · intro z hz
    exact (abs_le.mp (show |A z| ≤ B from hB z (subset_closure hz))).1
  filter_upwards [q,d] with z hz hy hw
  rw [hz hw,perturb_diff _ (c.add contMDiff_const) b,shift_diff _ c]
  have i : δ * horizontal v φ z ≤ δ * L := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hL z (subset_closure hw))) pδ.le
  change direction μ V α a z - (horizontal v g z - δ * horizontal v φ z) ≤ _
  linarith [(J z hw).2.2,hy (J z hw).1]

end VectorForm
end
end LiYau
