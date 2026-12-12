/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeFiniteCoordinateCurry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! # Relative Fréchet differentiability from continuous coordinate insertions -/
@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A closed box in the literal native trap, spring, quartic chart order. -/
def nativeGraphRectangle (lo hi : NativeGraphParams) : Set NativeGraphParams :=
  Icc lo.1 hi.1 ×ˢ (Icc lo.2.1 hi.2.1 ×ˢ Icc lo.2.2 hi.2.2)

private theorem convex_nativeGraphRectangle (lo hi : NativeGraphParams) :
    Convex ℝ (nativeGraphRectangle lo hi) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

private theorem nativeGraphBasis_norm_le (i : Fin 3) :
    ‖nativeGraphBasis i‖ ≤ 1 := by
  fin_cases i <;> norm_num [nativeGraphBasis,Prod.norm_def]

/-- Successive native coordinate segments give a genuine joint relative
Fréchet derivative on the closed physical rectangle. The hypothesis
requires joint operator-norm continuity of the derivative field, not
smoothness restricted to coordinate lines. -/
theorem hasFDerivWithinAt_nativeGraphRectangle {lo hi x : NativeGraphParams}
    {f : NativeGraphParams → F} {A : NativeGraphParams → NativeGraphParams →L[ℝ] F}
    (hx : x ∈ nativeGraphRectangle lo hi)
    (hA : ContinuousWithinAt A (nativeGraphRectangle lo hi) x)
    (haxis : ∀ (i : Fin 3) (z : NativeGraphParams) (q : Set ℝ), Convex ℝ q →
      (∀ t ∈ q, z + t • nativeGraphBasis i ∈ nativeGraphRectangle lo hi) →
      ∀ t ∈ q, HasDerivWithinAt (fun u : ℝ ↦ f (z+u • nativeGraphBasis i))
        (A (z+t • nativeGraphBasis i) (nativeGraphBasis i)) q t) :
    HasFDerivWithinAt f (A x) (nativeGraphRectangle lo hi) x := by
  let s := nativeGraphRectangle lo hi
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.1 hA (ε/3) (by positivity)
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x δ := Metric.ball_mem_nhds x hδ
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hNear] with y hy hys
  let z₁ : NativeGraphParams := (y.1,x.2.1,x.2.2)
  let z₂ : NativeGraphParams := (y.1,y.2.1,x.2.2)
  let d₀ := y.1-x.1
  let d₁ := y.2.1-x.2.1
  let d₂ := y.2.2-x.2.2
  have hz₁ : z₁ ∈ s := ⟨hys.1,hx.2.1,hx.2.2⟩
  have hz₂ : z₂ ∈ s := ⟨hys.1,hys.2.1,hx.2.2⟩
  have hnorm : ‖y-x‖ = max ‖d₀‖ (max ‖d₁‖ ‖d₂‖) := by rfl
  have hd₀ : ‖d₀‖ ≤ ‖y-x‖ := by rw [hnorm]; exact le_max_left _ _
  have hd₁ : ‖d₁‖ ≤ ‖y-x‖ := by rw [hnorm]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hd₂ : ‖d₂‖ ≤ ‖y-x‖ := by rw [hnorm]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hz₁' : z₁ ∈ Metric.ball x δ := by
    rw [Metric.mem_ball,dist_eq_norm]
    have hh : ‖z₁-x‖ = ‖d₀‖ := by
      change max ‖d₀‖ (max ‖x.2.1-x.2.1‖ ‖x.2.2-x.2.2‖) = ‖d₀‖
      simp
    rw [hh]
    exact hd₀.trans_lt (by simpa only [Metric.mem_ball,dist_eq_norm] using hy)
  have hz₂' : z₂ ∈ Metric.ball x δ := by
    rw [Metric.mem_ball,dist_eq_norm]
    have hh : ‖z₂-x‖ = max ‖d₀‖ ‖d₁‖ := by
      change max ‖d₀‖ (max ‖d₁‖ ‖x.2.2-x.2.2‖) = _
      simp
    rw [hh]
    exact (max_le hd₀ hd₁).trans_lt (by simpa only [Metric.mem_ball,dist_eq_norm] using hy)
  have hStep (i : Fin 3) (z : NativeGraphParams) (d : ℝ)
      (hz : z ∈ s ∩ Metric.ball x δ)
      (hw : z+d • nativeGraphBasis i ∈ s ∩ Metric.ball x δ) :
      ‖f (z+d • nativeGraphBasis i)-f z-d • A x (nativeGraphBasis i)‖ ≤ (ε/3)*‖d‖ := by
    let e := nativeGraphBasis i
    let ℓ : ℝ →ᵃ[ℝ] NativeGraphParams := AffineMap.lineMap z (z+e)
    have hℓ (t : ℝ) : ℓ t = z+t • e := by
      rw [show ℓ t = AffineMap.lineMap z (z+e) t by rfl,AffineMap.lineMap_apply_module',
        add_sub_cancel_left,add_comm]
    have hconv : Convex ℝ (s ∩ Metric.ball x δ) :=
      (convex_nativeGraphRectangle lo hi).inter (convex_ball x δ)
    have hp : Convex ℝ (ℓ ⁻¹' (s ∩ Metric.ball x δ)) := hconv.affine_preimage ℓ
    have h0 : (0:ℝ) ∈ ℓ ⁻¹' (s ∩ Metric.ball x δ) := by
      change ℓ 0 ∈ s ∩ Metric.ball x δ
      rw [hℓ,zero_smul,add_zero]
      exact hz
    have h1 : d ∈ ℓ ⁻¹' (s ∩ Metric.ball x δ) := by
      change ℓ d ∈ s ∩ Metric.ball x δ
      rw [hℓ]
      exact hw
    have hseg : uIcc 0 d ⊆ ℓ ⁻¹' (s ∩ Metric.ball x δ) := by
      rw [← segment_eq_uIcc]
      exact hp.segment_subset h0 h1
    have hLine (t : ℝ) (ht : t ∈ uIcc 0 d) : z+t • e ∈ s ∩ Metric.ball x δ := by
      rw [← hℓ]
      exact hseg ht
    let g (t : ℝ) := f (z+t • e)-t • A x e
    have hg (t : ℝ) (ht : t ∈ uIcc 0 d) :
        HasDerivWithinAt g ((A (z+t • e)-A x) e) (uIcc 0 d) t := by
      have h := haxis i z (uIcc 0 d) (convex_uIcc _ _) (fun u hu ↦ (hLine u hu).1) t ht
      simpa only [g,e,sub_apply,id_eq,one_smul] using
        h.fun_sub ((hasDerivWithinAt_id t (uIcc 0 d)).smul_const (A x e))
    have hb (t : ℝ) (ht : t ∈ uIcc 0 d) : ‖(A (z+t • e)-A x) e‖ ≤ ε/3 := by
      have h := hnear (hLine t ht).1 (hLine t ht).2
      rw [dist_eq_norm] at h
      exact ((A (z+t • e)-A x).le_opNorm e).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (nativeGraphBasis_norm_le i)).trans h.le)
    have hm := (convex_uIcc (0:ℝ) d).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg hb left_mem_uIcc right_mem_uIcc
    simpa only [g,zero_smul,add_zero,sub_zero,sub_right_comm] using hm
  have he₀ : x+d₀ • nativeGraphBasis 0 = z₁ := by
    ext <;> simp [z₁,d₀,nativeGraphBasis]
  have he₁ : z₁+d₁ • nativeGraphBasis 1 = z₂ := by
    ext <;> simp [z₁,z₂,d₁,nativeGraphBasis]
  have he₂ : z₂+d₂ • nativeGraphBasis 2 = y := by
    ext <;> simp [z₂,d₂,nativeGraphBasis]
  have h₀ := hStep 0 x d₀ ⟨hx,Metric.mem_ball_self hδ⟩ (he₀ ▸ ⟨hz₁,hz₁'⟩)
  have h₁ := hStep 1 z₁ d₁ ⟨hz₁,hz₁'⟩ (he₁ ▸ ⟨hz₂,hz₂'⟩)
  have h₂ := hStep 2 z₂ d₂ ⟨hz₂,hz₂'⟩ (he₂ ▸ ⟨hys,hy⟩)
  rw [he₀] at h₀
  rw [he₁] at h₁
  rw [he₂] at h₂
  have hAexp : A x (y-x) =
      d₀ • A x (nativeGraphBasis 0) + d₁ • A x (nativeGraphBasis 1) +
        d₂ • A x (nativeGraphBasis 2) := by
    rw [← nativeGraphBasis_expansion (y-x),map_sum,Fin.sum_univ_three]
    simp only [map_smul]
    rfl
  let r₀ := f z₁-f x-d₀ • A x (nativeGraphBasis 0)
  let r₁ := f z₂-f z₁-d₁ • A x (nativeGraphBasis 1)
  let r₂ := f y-f z₂-d₂ • A x (nativeGraphBasis 2)
  have he : f y-f x-A x (y-x) = r₀+r₁+r₂ := by
    rw [hAexp]
    unfold r₀ r₁ r₂
    abel
  rw [he]
  calc
    ‖r₀+r₁+r₂‖ ≤ ‖r₀‖+‖r₁‖+‖r₂‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε/3*‖d₀‖ + ε/3*‖d₁‖ + ε/3*‖d₂‖ := add_le_add (add_le_add h₀ h₁) h₂
    _ ≤ ε/3*‖y-x‖ + ε/3*‖y-x‖ + ε/3*‖y-x‖ := by gcongr
    _ = ε*‖y-x‖ := by ring

end C173.Call47
