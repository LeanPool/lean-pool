/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedWord

/-! # Homogeneous order bounds and finite bracket depth -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
variable {V : ι → Field 𝓘(ℝ, κ → ℝ) (κ → ℝ)} {σ : κ → ℕ}

namespace Graded
variable {m : ℕ} {f : (κ → ℝ) → (κ → ℝ)}

omit [Fintype κ] in
theorem Order.vanish [Finite κ] (h : Order σ f m) (j : ∀ i, 0 < σ i)
    (c : Continuous f) (i : κ) (l : σ i < m) (x : Z) : f x i = 0 := by
  let _ := Fintype.ofFinite κ
  let G (a : ℝ) : Z := fun k => a^σ k * x k
  have g : Tendsto G (𝓝[>] 0) (𝓝 0) :=
    coordinate_tendsto (ψ:=Homeomorph.refl Z) j x
  have t : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have r := (t.pow (m-σ i)).mul (((continuous_apply i).comp c).tendsto 0 |>.comp g)
  rw [zero_pow (by omega : m-σ i ≠ 0),zero_mul] at r
  apply tendsto_nhds_unique tendsto_const_nhds (r.congr' _)
  filter_upwards [self_mem_nhdsWithin] with a p
  have b : 0 < a := p
  change a^(m-σ i) * f (G a) i = f x i
  have e : a^σ i * f x i = a^m * f (G a) i := congrFun (h a b x) i
  apply mul_left_cancel₀ (by positivity : a^σ i ≠ 0)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le l.le,e]

omit [Fintype κ] [Fintype ι] in
theorem length_pos (w : Word ι) : 0 < w.length := by
  induction w with
  | leaf => exact Nat.one_pos
  | bracket _ _ i j => exact Nat.add_pos_left i _

omit [Fintype ι] in
theorem vanishing (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (j : ∀ i, 0 < σ i) (w : Word ι) (h : Finset.univ.sup σ < w.length) :
    coordinateWord V w = 0 := by
  ext x i
  exact (order d w).vanish j (smooth V w).continuous i
    ((Finset.le_sup (f:=σ) (Finset.mem_univ _)).trans_lt h) x

end Graded

end
end LiYau.VectorForm
