/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Product

/-! # L² estimate for the error in a first variation -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a b : Lp ℝ 2 μ} {f g : X → ℝ}

theorem integral_pair_L2 (e : ⇑a =ᵐ[μ] f) (j : ⇑b =ᵐ[μ] g) :
    Integrable (fun x => f x * g x) μ ∧ ∫ x, f x * g x ∂μ = inner ℝ b a := by
  have t : (fun x => inner ℝ (b x) (a x)) =ᵐ[μ] fun x => f x * g x := by
    filter_upwards [e,j] with x hx he
    change a x * b x = _
    rw [hx,he]
  exact ⟨(L2.integrable_inner b a).congr t,(integral_congr_ae t.symm).trans (L2.inner_def b a).symm⟩

theorem sq_diff_L2 (e : ⇑a =ᵐ[μ] f) (j : ⇑b =ᵐ[μ] g) :
    Integrable (fun x => (f x - g x)^2) μ ∧ ∫ x, (f x - g x)^2 ∂μ = ‖a-b‖^2 := by
  apply sq_L2
  filter_upwards [e,j,Lp.coeFn_sub a b] with x hx he hq
  rw [hq,Pi.sub_apply,hx,he]

theorem variation_estimate {u v w z f g c : X → ℝ} {D : ℝ}
    (bnd : ∀ x, |z x * c x - z x * f x - g x * (v x - u x)| ≤
      D * ((z x - w x) ^ 2 + (v x - u x) ^ 2))
    {U V W Z A B C : Lp ℝ 2 μ}
    (eu : ⇑U =ᵐ[μ] u) (ev : ⇑V =ᵐ[μ] v) (ew : ⇑W =ᵐ[μ] w) (ez : ⇑Z =ᵐ[μ] z)
    (ea : ⇑A =ᵐ[μ] f) (eb : ⇑B =ᵐ[μ] g)
    (ec : ⇑C =ᵐ[μ] c) :
    |(∫ x, z x * c x ∂μ) - (∫ x, w x * f x ∂μ) -
      (inner ℝ A Z + inner ℝ B V - (inner ℝ A W + inner ℝ B U))| ≤
      D*(‖Z-W‖^2+‖V-U‖^2) := by
  obtain ⟨e,_⟩ := integral_pair_L2 ez ec
  obtain ⟨_,q⟩ := integral_pair_L2 ew ea
  obtain ⟨r,r'⟩ := integral_pair_L2 ez ea
  obtain ⟨s,s'⟩ := integral_pair_L2 ev eb
  obtain ⟨t,t'⟩ := integral_pair_L2 eu eb
  obtain ⟨a,a'⟩ := sq_diff_L2 ez ew
  obtain ⟨b,b'⟩ := sq_diff_L2 ev eu
  rw [q,show ∀ x y z w : ℝ, x - y - (z + w - (y + inner ℝ B U)) =
    x - z - (w - inner ℝ B U) by intros; ring,← r',← s',← t',← integral_sub e r,
    ← integral_sub s t]
  erw [← integral_sub (e.sub r) (s.sub t),← a',← b',← integral_add a b,
    ← integral_const_mul]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono ((e.sub r).sub (s.sub t)).abs ((a.add b).const_mul _)
  intro x
  dsimp only [Pi.add_apply,Pi.sub_apply]
  convert bnd x using 2
  ring

end
end LiYau.FormData.IsDirichlet
