/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ProductZero

/-! # Cauchy criterion for uniformly bounded products -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


variable {f g : ℕ → D.coreSpace} {M N : ℝ} {u v : F}

include d
theorem product_gap (b : ∀ i x, |(f i).val x| ≤ M) (c : ∀ i x, |(g i).val x| ≤ N)
    (e : ∀ᵐ x ∂μ, Tendsto (fun i => (f i).val x) atTop (𝓝 (D.j u x)))
    (p : Tendsto (fun i => h.coreLift (f i)) atTop (𝓝 u))
    (q : Tendsto (fun i => h.coreLift (g i)) atTop (𝓝 v)) :
    Tendsto (fun i : ℕ × ℕ => h.coreLift (h.coreProd (f i.1 - f i.2) (g i.1))) atTop (𝓝 0) := by
  have a : Tendsto (@Prod.fst ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun n => eventually_atTop.2 ⟨(n,n),fun _ h' => h'.1⟩
  have j : Tendsto (@Prod.snd ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun n => eventually_atTop.2 ⟨(n,n),fun _ h' => h'.2⟩
  refine h.product_zero d (f := fun i : ℕ × ℕ => f i.1 - f i.2) (M := M+M)
    ?_ (fun i => c i.1) ?_ ?_ (q.comp a)
  · intro i x
    exact (abs_sub _ _).trans (add_le_add (b i.1 x) (b i.2 x))
  · filter_upwards [e] with x hx
    have t := (hx.comp a).sub (hx.comp j)
    rw [sub_self] at t
    exact t
  have t := (p.comp a).sub (p.comp j)
  rw [sub_self] at t
  exact t.congr' (Eventually.of_forall fun i => (map_sub h.coreLift (f i.1) (f i.2)).symm)

theorem product_cauchy (b : ∀ i x, |(f i).val x| ≤ M) (c : ∀ i x, |(g i).val x| ≤ N)
    (e : ∀ᵐ x ∂μ, Tendsto (fun i => (f i).val x) atTop (𝓝 (D.j u x)))
    (r : ∀ᵐ x ∂μ, Tendsto (fun i => (g i).val x) atTop (𝓝 (D.j v x)))
    (p : Tendsto (fun i => h.coreLift (f i)) atTop (𝓝 u))
    (q : Tendsto (fun i => h.coreLift (g i)) atTop (𝓝 v)) :
    CauchySeq (fun i => h.coreLift (h.coreProd (f i) (g i))) := by
  have a : Tendsto (@Prod.swap ℕ ℕ) atTop atTop := by
    refine tendsto_atTop.2 fun n => eventually_atTop.2 ⟨n.swap,fun i hi => ?_⟩
    exact ⟨hi.2,hi.1⟩
  have t := ((h.product_gap d b c e p q).sub ((h.product_gap d c b r q p).comp a)).norm
  rw [sub_zero,norm_zero] at t
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  apply t.congr'
  filter_upwards with i
  simp only [Function.comp_apply,Prod.fst_swap,Prod.snd_swap,dist_eq_norm,← map_sub]
  congr 2
  apply Subtype.ext
  change ((f i.1).val - (f i.2).val) * (g i.1).val -
    ((g i.2).val - (g i.1).val) * (f i.2).val =
    (f i.1).val * (g i.1).val - (f i.2).val * (g i.2).val
  rw [sub_mul,sub_mul,mul_comm (g i.2).val,mul_comm (g i.1).val]
  abel

end
end LiYau.FormData.IsDirichlet
