/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Balanced.Cost

/-! # Strict midpoint improvement uniformly over every conjugate -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Balanced
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

variable {S : Set X} {f : X → ℝ} {δ : ℝ}

theorem improves (a : UniformConjugation X) (k : IsCompact S) (c : ContinuousOn f S)
    (n : ∀ z ∈ S, 0 ≤ f z)
    (b : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → f z + f z < f x + f (z * x⁻¹ * z))
    (l : ∀ x ∈ Prod.fst '' budget S f δ, ∀ y ∈ Prod.fst '' budget S f δ,
      ∃ z, z * z = x * y ∧ ∀ g : X, g*z*g⁻¹ ∈ S) : Improves (budget S f δ) := by
  intro x r xr y s ys j
  obtain ⟨z,e,h⟩ := l x ⟨(x,r),xr,rfl⟩ y ⟨(y,s),ys,rfl⟩
  have d : x ≠ z := by
    rintro rfl
    exact j (mul_left_cancel e)
  obtain ⟨U,u,o,q⟩ := separate a d
  let L := fun t : X × X => t.2*t.1⁻¹*t.2
  have m : Continuous L := by unfold L;fun_prop
  let T := (S ×ˢ S) ∩ {t : X × X | t.1⁻¹*t.2 ∉ U} ∩
    L ⁻¹' (S ∩ {v | f v ≤ s}) ∩ {t | t.1 ∈ S ∧ f t.1 ≤ r}
  have t : IsCompact T := by
    have w (v : ℝ) : IsClosed (S ∩ {z | f z ≤ v}) :=
      k.isClosed.isClosed_le c continuousOn_const
    exact (((k.prod k).inter_right (o.isClosed_compl.preimage
      (show Continuous (fun t : X × X => t.1⁻¹*t.2) by fun_prop))).inter_right
        ((w s).preimage m)).inter_right ((w r).preimage continuous_fst)
  have g (v : X) : (v*x*v⁻¹,v*z*v⁻¹) ∈ T := by
    refine ⟨⟨⟨⟨(xr.2 v).1,h v⟩,q v⟩,?_⟩,xr.2 v⟩
    have w : y = x⁻¹*z*z := by rw [mul_assoc,e,inv_mul_cancel_left]
    have i : L (v*x*v⁻¹,v*z*v⁻¹) = (v*z)*y*(v*z)⁻¹ := by
      unfold L
      simp only [w]
      group
    rw [mem_preimage,i]
    exact ys.2 _
  obtain ⟨⟨v,w⟩,⟨⟨⟨⟨hv,hw⟩,r₀⟩,h₁⟩,h₂⟩,h₃⟩ := t.exists_isMaxOn ⟨_,g 1⟩
    (c.comp continuous_snd.continuousOn (show MapsTo Prod.snd T S from fun _ j => j.1.1.1.2))
  have p : v ≠ w := fun e => r₀ (by change v⁻¹*w ∈ U;rw [e,inv_mul_cancel];exact mem_of_mem_nhds u)
  have y' : f (w*v⁻¹*w) ≤ s := h₁.2
  have z' : f v ≤ r := h₂.2
  have y₀ : f w + f w < r+s := (b v hv w hw p).trans_le (add_le_add z' y')
  refine ⟨z,f w,⟨⟨n w hw,?_⟩,fun v => ⟨h v,h₃ (g v)⟩⟩,e,y₀⟩
  have r₁ : r ≤ δ := xr.1.2
  have s₁ : s ≤ δ := ys.1.2
  linarith

end Balanced
end
end LiYau
