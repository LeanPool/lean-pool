/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DilationTime
public import LeanPool.LiYau.Vector.DilationSpeed
public import LeanPool.LiYau.Vector.WeightedUniform

/-! # Scaled maps between different systems of vector fields -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {V : ι → Field 𝓘(ℝ, E) E} {W : ι → Field 𝓘(ℝ, F) F}
  {φ : E → F} {a s t r : ℝ} {x : E} {u : ℝ → F → ℝ}
local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "S" => 𝓘(ℝ,ℝ)

/-- A map from a model system into the target that intertwines the fields.
No surjectivity or inverse is required. -/
structure ScaledMap (V : ι → Field 𝓘(ℝ, E) E) (W : ι → Field 𝓘(ℝ, F) F)
    (φ : E → F) (a : ℝ) : Prop where
  smooth : ContMDiff J L ∞ φ
  push : ∀ i x, mfderiv J L φ x ((V i).val x) = a • (W i).val (φ x)

omit [Fintype ι] in
theorem ScaledMap.first (j : ScaledMap V W φ a) (i : ι) {f : F → ℝ}
    (c : CMDiffAt ∞ f (φ x)) :
    horizontal (V i) (f ∘ φ) x = a * horizontal (W i) f (φ x) := by
  unfold horizontal
  rw [mvfderiv_comp_apply _ (c.mdifferentiableAt (by simp))
    ((j.smooth x).mdifferentiableAt (by simp)),j.push,map_smul,smul_eq_mul]

theorem ScaledMap.second (j : ScaledMap V W φ a) (c : Joint L u t (φ x)) :
    laplace V 0 (u t ∘ φ) x = a^2 * laplace W 0 (u t) (φ x) := by
  simp only [laplace,Pi.zero_apply,zero_mul,sub_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : horizontal (V i) (u t ∘ φ) =ᶠ[𝓝 x]
      fun y => a * diff (W i) u t (φ y) := by
    filter_upwards [((continuous_const.prodMk j.smooth.continuous).tendsto x).eventually c]
      with y hy
    exact j.first i (hy.comp _ (contMDiffAt_const.prodMk contMDiffAt_id))
  have p := (c.diff (W i)).space
  rw [horizontal_congr _ e]
  change horizontal (V i) (fun y => a * (diff (W i) u t ∘ φ) y) x = _
  rw [horizontal_scale _ _ (p.comp _ (j.smooth x)),j.first i p]
  unfold diff
  ring

theorem ScaledMap.caloric (d : ScaledMap V W φ a) {D : Set (ℝ × F)} {T : Set (ℝ × E)}
    (c : Caloric W 0 u D) (j : ∀ q ∈ T, (a ^ 2 * q.1, φ q.2) ∈ D) :
    Caloric V 0 (fun s => u (a^2*s) ∘ φ) T := by
  let G : ℝ × E → ℝ × F := fun z => (a^2*z.1,φ z.2)
  have l : ContMDiff (ModelWithCorners.prod S J) (ModelWithCorners.prod S L) ∞ G :=
    (contMDiff_const.mul contMDiff_fst).prodMk (d.smooth.comp contMDiff_snd)
  intro q i
  filter_upwards [(l.continuous.tendsto q).eventually (c _ (j q i)).eventually_nhds]
    with ⟨s,y⟩ h
  have b : Joint L u (a^2*s) (φ y) := h.mono fun _ hz => hz.1
  have z : ContMDiffAt (ModelWithCorners.prod S L) S ∞ u.uncurry (G (s,y)) := b.self_of_nhds
  refine ⟨z.comp (s,y) (l (s,y)),?_⟩
  have e := (b.time.comp s ((hasDerivAt_id' s).const_mul (a^2))).deriv
  rw [mul_one,mul_comm,show dt u (a^2*s) (φ y) = _ from h.self_of_nhds.2,
    ← d.second b] at e
  exact e

end
end LiYau.VectorForm
