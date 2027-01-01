/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ScaledMap
public import LeanPool.LiYau.Varying.Chow

/-! # Local scaled maps with drift -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {V : ι → VectorForm.Field 𝓘(ℝ, E) E} {W : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → F} {a s t r : ℝ} {x : E} {u : ℝ → F → ℝ}
local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "S" => 𝓘(ℝ,ℝ)

variable {U : Set E} {A : ι → E → ℝ} {B : ι → F → ℝ}

/-- A smooth map that sends source fields to uniformly scaled target fields on the given
region. -/
structure Zoom (V : ι → VectorForm.Field 𝓘(ℝ, E) E) (W : ι → VectorForm.Field 𝓘(ℝ, F) F)
    (φ : E → F) (a : ℝ) (U : Set E) : Prop where
  smooth : ContMDiff J L ∞ φ
  region : IsOpen U
  push : ∀ i x, x ∈ U → mfderiv J L φ x ((V i).val x) = a • (W i).val (φ x)

omit [Fintype ι] in
theorem Zoom.first (j : Zoom V W φ a U) (i : ι) (m : x ∈ U) {f : F → ℝ}
    (c : CMDiffAt ∞ f (φ x)) :
    VectorForm.horizontal (V i) (f ∘ φ) x = a * VectorForm.horizontal (W i) f (φ x) := by
  unfold VectorForm.horizontal
  rw [mvfderiv_comp_apply _ (c.mdifferentiableAt (by simp))
    ((j.smooth x).mdifferentiableAt (by simp)),j.push i x m,map_smul,smul_eq_mul]

theorem Zoom.second (j : Zoom V W φ a U) (h : ∀ i y, y ∈ U → A i y = a * B i (φ y)) (m : x ∈ U)
    (c : Joint L u t (φ x)) :
    laplace V A (u t ∘ φ) x = a^2 * laplace W B (u t) (φ x) := by
  simp only [laplace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : VectorForm.horizontal (V i) (u t ∘ φ) =ᶠ[𝓝 x]
      fun y => a * VectorForm.diff (W i) u t (φ y) := by
    filter_upwards [j.region.mem_nhds m,
      ((continuous_const.prodMk j.smooth.continuous).tendsto x).eventually c]
      with y my hy
    exact j.first i my (hy.comp _ (contMDiffAt_const.prodMk contMDiffAt_id))
  have p := (c.diff (W i)).space
  rw [VectorForm.horizontal_congr _ e,h i x m,j.first i m c.space]
  change VectorForm.horizontal (V i) (fun y => a * (VectorForm.diff (W i) u t ∘ φ) y) x - _ = _
  rw [VectorForm.horizontal_scale _ _ (p.comp _ (j.smooth x)),j.first i m p]
  unfold VectorForm.diff
  ring

theorem Zoom.caloric (d : Zoom V W φ a U) {D : Set (ℝ × F)} {T : Set (ℝ × E)}
    (h₁ : ∀ i y, y ∈ U → A i y = a * B i (φ y))
    (k : ∀ q ∈ T, q.2 ∈ U) (c : Caloric W B u D) (j : ∀ q ∈ T, (a ^ 2 * q.1, φ q.2) ∈ D) :
    Caloric V A (fun s => u (a ^ 2 * s) ∘ φ) T := by
  let G : ℝ × E → ℝ × F := fun z => (a ^ 2 * z.1, φ z.2)
  have l : ContMDiff (ModelWithCorners.prod S J) (ModelWithCorners.prod S L) ∞ G :=
    (contMDiff_const.mul contMDiff_fst).prodMk (d.smooth.comp contMDiff_snd)
  intro q i
  filter_upwards [(continuous_snd.tendsto q).eventually (d.region.mem_nhds (k q i)),
    (l.continuous.tendsto q).eventually (c _ (j q i)).eventually_nhds]
    with ⟨s,y⟩ m h
  have b : Joint L u (a^2*s) (φ y) := h.mono fun _ hz => hz.1
  have z : ContMDiffAt (ModelWithCorners.prod S L) S ∞ u.uncurry (G (s,y)) := b.self_of_nhds
  refine ⟨z.comp (s,y) (l (s,y)),?_⟩
  have e := (b.time.comp s ((hasDerivAt_id' s).const_mul (a^2))).deriv
  rw [mul_one,mul_comm,show dt u (a^2*s) (φ y) = _ from h.self_of_nhds.2,
    ← d.second h₁ m b] at e
  exact e

end
end LiYau.Varying
