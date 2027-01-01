/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KilledEvolution

/-! # The measurable, symmetric, pointwise dominated kernel of the part flow -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] {h : D.IsDirichlet}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable {o : IsOpen U} {s t : ℝ} {u v : Lp ℝ 2 μ}
variable {p : ℝ → X → X → ℝ} {K : h.Kernel p}
namespace Kernel
namespace KilledRows
variable (R : KilledRows h K o)

/-- The killed kernel obtained by pairing two rows at half the elapsed time. -/
def kernel (t : ℝ) (x y : X) :=
  if 0 < t then inner ℝ (R.row (t/2) x) (R.row (t/2) y) else 0

theorem symm (t : ℝ) (x y : X) : R.kernel t x y = R.kernel t y x := by
  unfold kernel
  rw [real_inner_comm]

theorem spatial (t : ℝ) : Measurable (Function.uncurry (R.kernel t)) := by
  change Measurable (fun q : X × X => R.kernel t q.1 q.2)
  by_cases ht : 0 < t
  · have a := R.measurable _ (half_pos ht)
    simp only [kernel,ite_eq_left ht]
    exact ((a.comp_measurable measurable_fst).inner (𝕜 := ℝ)
      (a.comp_measurable measurable_snd)).measurable
  simp only [kernel,ite_eq_right ht]
  exact measurable_const

theorem nonneg (t : ℝ) (x y : X) : 0 ≤ R.kernel t x y := by
  by_cases ht : 0 < t
  · rw [kernel,ite_eq_left ht]
    simpa using inner_L2_mono (R.bounds _ (half_pos ht) x).1 (R.bounds _ (half_pos ht) y).1
  simp [kernel,ht]

theorem dominated (ht : 0 < t) (x y : X) : R.kernel t x y ≤ p t x y := by
  have i := half_pos ht
  obtain ⟨a,b⟩ := R.bounds _ i x
  obtain ⟨c,d⟩ := R.bounds _ i y
  rw [kernel,ite_eq_left ht]
  apply (inner_L2_mono a d).trans
  rw [real_inner_comm]
  apply (inner_L2_mono (c.trans d) b).trans
  rw [K.row_inner i i,add_halves,K.symm _ ht y x]

theorem zero (t : ℝ) {x : X} (hx : x ∉ U) (y : X) : R.kernel t x y = 0 := by
  by_cases ht : 0 < t
  · rw [kernel,ite_eq_left ht,R.outside _ (half_pos ht) x hx,inner_zero_left]
  simp [kernel,ht]

theorem row_ae (ht : 0 < t) (x : X) : ⇑(R.row t x) =ᵐ[μ] R.kernel t x := by
  have a := R.represents _ (half_pos ht) (R.row (t/2) x)
  rw [R.evolves _ (half_pos ht) _ (half_pos ht),add_halves] at a
  exact a.trans (Eventually.of_forall fun _ => (ite_eq_left ht).symm)

theorem represents_kernel (ht : 0 < t) (v : Lp ℝ 2 μ) :
    ⇑(h.killed o t v) =ᵐ[μ] fun x => ∫ y, R.kernel t x y * v y ∂μ := by
  apply (R.represents _ ht v).trans
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [R.row_ae ht x] with y hy
  change R.row t x y * v y = _
  rw [hy]

theorem split (hs : 0 < s) (ht : 0 < t) (x y : X) :
    R.kernel (s+t) x y = inner ℝ (R.row s x) (R.row t y) := by
  rw [kernel,ite_eq_left (add_pos hs ht)]
  rcases lt_trichotomy s t with j | rfl | j
  · have i : 0 < (t-s)/2 := by linarith
    have e := R.evolves _ hs _ i x
    rw [show s + (t-s)/2 = (s+t)/2 by ring] at e
    rw [← e,h.killed_symm o i,R.evolves _ (half_pos (add_pos hs ht)) _ i,
      show (s+t)/2 + (t-s)/2 = t by ring]
  · rw [add_self_div_two]
  have i : 0 < (s-t)/2 := by linarith
  have e := R.evolves _ ht _ i y
  rw [show t + (s-t)/2 = (s+t)/2 by ring] at e
  rw [← e,← h.killed_symm o i,R.evolves _ (half_pos (add_pos hs ht)) _ i,
    show (s+t)/2 + (s-t)/2 = s by ring]

end KilledRows
end Kernel
end IsDirichlet
end
end LiYau.FormData
