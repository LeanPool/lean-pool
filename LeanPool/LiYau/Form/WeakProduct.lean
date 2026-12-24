/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BoundedCore

/-! # Weak limits for products with a fixed bounded form element -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

variable {u v w y z : F} {a b s p : ℕ → F} {M N : ℝ}

omit [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [MetricSpace X] in
theorem square_sum_rep (hw : ∀ᵐ x ∂μ, D.j w x = (D.j u x) ^ 2)
    (hy : ∀ᵐ x ∂μ, D.j y x = (D.j v x) ^ 2)
    (hz : ∀ᵐ x ∂μ, D.j z x = D.j u x * D.j v x) :
    ∀ᵐ x ∂μ, D.j (w + (2 : ℝ) • z + y) x = (D.j (u + v) x) ^ 2 := by
  filter_upwards [rep_add (rep_add hw (rep_smul hz 2)) hy,
    rep_add (D := D) (a := u) (b := v) EventuallyEq.rfl EventuallyEq.rfl] with x hx he
  rw [hx,he]
  ring

omit [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [MetricSpace X] in
theorem norm_add_rep (hu : ∀ᵐ x ∂μ, |D.j u x| ≤ M) (hv : ∀ᵐ x ∂μ, |D.j v x| ≤ N) :
    ∀ᵐ x ∂μ, |D.j (u + v) x| ≤ M + N := by
  filter_upwards [hu,hv,rep_add (D := D) (a := u) (b := v) EventuallyEq.rfl EventuallyEq.rfl]
    with x hx he ha
  rw [ha]
  exact (abs_add_le _ _).trans (add_le_add hx he)

include h in
theorem weak_product_limit (hm : 0 < M) (hu : ∀ᵐ x ∂μ, |D.j u x| ≤ M)
    (ha : ∀ n, ∀ᵐ x ∂μ, |D.j (a n) x| ≤ M) (l : Tendsto a atTop (𝓝 u))
    (hv : ∀ᵐ x ∂μ, |D.j v x| ≤ N)
    (hw : ∀ᵐ x ∂μ, D.j w x = (D.j u x) ^ 2)
    (hs : ∀ n, ∀ᵐ x ∂μ, D.j (s n) x = (D.j (a n) x) ^ 2)
    (hz : ∀ᵐ x ∂μ, D.j z x = D.j u x * D.j v x)
    (hp : ∀ n, ∀ᵐ x ∂μ, D.j (p n) x = D.j (a n) x * D.j v x) :
    Tendsto (fun n => D.energy (a n) (p n)) atTop (𝓝 (D.energy u z)) := by
  have b : ∀ᵐ x ∂μ, |D.j v x| ≤ |N|+1 :=
    hv.mono fun _ hx => hx.trans (by linarith [le_abs_self N])
  obtain ⟨q,hq,_⟩ := h.bounded_square v (by positivity) b
  have A := h.weak_square_limit (by positivity) (norm_add_rep hu b)
    (fun n => norm_add_rep (ha n) b) (l.add (tendsto_const_nhds (x := v))) l
    (square_sum_rep hw hq hz) (fun n => square_sum_rep (hs n) hq (hp n))
  have B := h.weak_square_limit hm hu ha l l hw hs
  have C : Tendsto (fun n => D.energy (a n) q) atTop (𝓝 (D.energy u q)) :=
    ((D.energy.flip q).continuous.tendsto _).comp l
  have t := ((A.sub B).sub C).div_const 2
  simp only [map_add,map_smul,smul_eq_mul] at t
  convert t using 2 <;> ring

end
end LiYau.FormData.IsDirichlet
