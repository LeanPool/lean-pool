/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Bump
public import LeanPool.LiYau.Vector.Caloric

/-! # Cutting off a classical caloric solution in space and time -/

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
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}
variable {K : Set X} {r b C h θ : ℝ}

variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem extend_smooth (h : ∀ q ∈ T, Joint I u q.1 q.2) (k : IsCompact T) :
    ∃ (w : ℝ → X → ℝ) (K : Set X), ContMDiff P S ∞ w.uncurry ∧
      IsCompact K ∧ (∀ s, ∀ y ∉ K, w s y = 0) ∧
        ∀ q ∈ T, w.uncurry =ᶠ[𝓝 q] u.uncurry := by
  let U := {z : ℝ × X | ContMDiffAt P S ∞ u.uncurry z}
  have j : T ⊆ interior U := fun z hz => mem_interior_iff_mem_nhds.mpr
    (h z hz)
  obtain ⟨χ,c,b,m,_,n⟩ := bump P k isOpen_interior j
  let w := fun s y => χ (s,y) * u s y
  have a : ∀ q ∈ T, w.uncurry =ᶠ[𝓝 q] u.uncurry := by
    intro q hq
    filter_upwards [n _ hq] with z hz
    change χ z * u z.1 z.2 = _
    rw [show χ z = 1 from hz,one_mul]; rfl
  refine ⟨w,Prod.snd '' tsupport χ,?_,b.image continuous_snd,?_,
    a⟩
  · intro z
    by_cases hz : z ∈ tsupport χ
    · exact (c z).mul (show ContMDiffAt P S ∞ u.uncurry z from interior_subset (m hz))
    apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    change χ y * u y.1 y.2 = 0
    rw [show χ y = 0 from hy,zero_mul]
  · intro s y hy
    have e : (s,y) ∉ tsupport χ := fun v => hy ⟨_,v,rfl⟩
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport e) _

theorem Caloric.extend (h : Caloric V A u D) (k : IsCompact T) (i : T ⊆ D) :
    ∃ (w : ℝ → X → ℝ) (K : Set X), ContMDiff P S ∞ w.uncurry ∧
      IsCompact K ∧ (∀ s, ∀ y ∉ K, w s y = 0) ∧ EqOn w.uncurry u.uncurry T ∧
        ∀ q ∈ T, dt w q.1 q.2 = laplace V A (w q.1) q.2 := by
  obtain ⟨w,K,c,j,z,a⟩ := extend_smooth (u:=u) (I:=I)
    (fun q hq => h.joint (i hq)) k
  refine ⟨w,K,c,j,z,fun _ hz => (a _ hz).self_of_nhds,?_⟩
  · rintro ⟨s,y⟩ hz
    have e := a _ hz
    have t : (fun r => w r y) =ᶠ[𝓝 s] fun r => u r y :=
      ((continuous_id.prodMk continuous_const).tendsto s).eventually e
    have l : w s =ᶠ[𝓝 y] u s :=
      ((continuous_const.prodMk continuous_id).tendsto y).eventually e
    change dt w s y = laplace V A (w s) y
    rw [dt,t.deriv_eq,laplace_congr _ _ l]
    exact (h _ (i hz)).self_of_nhds.2

end VectorForm
end
end LiYau
