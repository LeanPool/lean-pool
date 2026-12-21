/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LargeLine
public import LeanPool.LiYau.Lie.LargeLimit
public import LeanPool.LiYau.Lie.AttainFull

/-! # Realizing a full frame by words of cost proportional to radius -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Large
open Weighted
variable {N : ℕ} (W : Weights (layers V N))
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}

/-- Realizability as a limiting body derivative of a family of words with controlled travel
cost. -/
def Attain (W : Weights (layers V N)) (A : E →L[ℝ] E) :=
  ∃ (F : ℝ → E → X) (J M : ℝ × E → E →L[ℝ] E), Family W F J M ∧ J (0,0) = A ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ × E in 𝓝 (0,0), 0 < z.1 →
      ∃ s ≤ C*z.1⁻¹, Travel V 1 (F z.1 z.2) s

omit [I.Boundaryless] in
theorem Attain.zero : Attain W 0 := by
  refine ⟨_,_,_,Family.one W,rfl,1,one_pos,Eventually.of_forall fun z p => ?_⟩
  exact ⟨0,by positivity,Travel.refl _ _⟩

omit [I.Boundaryless] in
theorem Attain.add {W : Weights (layers V N)} (u : Attain W A) (v : Attain W B) :
    Attain W (A+B) := by
  obtain ⟨F,J,M,h,e,c,q,j⟩ := u
  obtain ⟨G,K,L,k,d,b,p,l⟩ := v
  refine ⟨_,_,_,h.mul k,by rw [k.adj_zero,one_mul,e,d],c+b,by positivity,?_⟩
  filter_upwards [j,l] with z i t a
  obtain ⟨s,w,f⟩ := i a
  obtain ⟨r,y,g⟩ := t a
  exact ⟨_,by rw [add_mul]; exact add_le_add w y,path_product f g⟩

variable (nil : tower V (N + 1) = ⊥)
include nil in
theorem Attain.basic (i : ι) (l : E →L[ℝ] ℝ) :
    Attain W (l.smulRight (W.normalized N 0 (T (V i)))) := by
  obtain ⟨γ,h⟩ := line_exists (V i)
  refine ⟨_,_,_,line_family W nil h l,rfl,1,one_pos,?_⟩
  have m : ∀ᶠ z : ℝ × E in 𝓝 (0,0), |l z.2| < 1 :=
    ((l.continuous.comp continuous_snd).abs.tendsto (0,0)).eventually (gt_mem_nhds (by simp))
  filter_upwards [m] with z a p
  refine ⟨_,?_,h.travel _⟩
  rw [abs_mul,abs_of_pos (inv_pos.mpr p),one_mul]
  exact mul_le_of_le_one_right (by positivity) a.le

omit [I.Boundaryless] in
theorem Attain.full (h : ∀ v : E, ∀ l : E →L[ℝ] ℝ, Attain W (l.smulRight v)) :
    Attain W 1 := by
  have a (s : Finset κ) :
      Attain W (∑ i ∈ s, (W.B.coord i).toContinuousLinearMap.smulRight (W.B i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Attain.zero W
    | @insert i s p k => rw [Finset.sum_insert p];exact (h _ _).add k
  have j : (∑ i, (W.B.coord i).toContinuousLinearMap.smulRight (W.B i)) = 1 := by
    ext v
    simp [Module.Basis.coord_apply]
  rw [← j]
  exact a _

variable {W : Weights (layers V N)}

include nil in
theorem Attain.exp (h : Attain W A) (i : ι) (u : ℝ) :
    Attain W (NormedSpace.exp (u • down W i 0) * A) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  obtain ⟨γ,j⟩ := line_exists (V i)
  obtain ⟨F,J,M,k,e,C,p,l⟩ := h
  let B := fun r => u • down W i r
  let a := fun r => NormedSpace.exp (B r)
  let b := fun r => NormedSpace.exp (-B r)
  have c : Continuous B := (continuous_const (y:=u)).smul (down_continuous W i)
  have q : a 0 * b 0 = 1 := by
    unfold a b
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl (B 0))),
      add_neg_cancel,NormedSpace.exp_zero]
  have y := k.conjugate (γ:=fun r => γ (r⁻¹*u)) a b
    (NormedSpace.exp_continuous.comp c).continuousAt
    (NormedSpace.exp_continuous.comp c.neg).continuousAt q (by
      refine Eventually.of_forall fun r z => ?_
      simpa only [a,b,B,neg_smul] using transport W nil j z u)
  refine ⟨_,_,_,y,by rw [e],C+2*|u|,by positivity,?_⟩
  filter_upwards [l] with z m hr
  have g := j.travel (z.1⁻¹*u)
  obtain ⟨s,r,f⟩ := m hr
  exact ⟨_,by rw [abs_mul,abs_of_pos (inv_pos.mpr hr)];linarith,g.conjugate f⟩

/-- The submodule whose rank-one operators are attainable as limiting body derivatives. -/
def attainable (W : Weights (layers V N)) : Submodule ℝ E where
  carrier := {v | ∀ l : E →L[ℝ] ℝ, Attain W (l.smulRight v)}
  zero_mem' := by
    intro l
    have e : l.smulRight (0:E) = 0 := by ext; simp
    rw [e]
    exact Attain.zero W
  add_mem' := by
    intro x y h k l
    have e : l.smulRight (x+y) = l.smulRight x + l.smulRight y := by ext; simp [smul_add]
    rw [e]
    exact (h l).add (k l)
  smul_mem' := by
    intro c x h l
    have e : l.smulRight (c • x) = (c • l).smulRight x := by ext; simp [smul_smul,mul_comm]
    rw [e]
    exact h _

variable (gen : Generates V)
include nil gen

theorem attainable_full : attainable W = ⊤ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  apply limit_generates W nil gen
  · exact fun i l => Attain.basic W nil i l
  intro i w j
  let B := down W i 0
  have t (r : ℝ) : NormedSpace.exp (r • B) w ∈ attainable W := by
    intro l
    have e : l.smulRight (NormedSpace.exp (r • B) w) =
        NormedSpace.exp (r • B) * l.smulRight w := by
      ext z
      change l z • NormedSpace.exp (r • B) w = NormedSpace.exp (r • B) (l z • w)
      rw [map_smul]
    rw [e]
    exact (j l).exp nil i r
  have d : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • B) w) (B w) 0 := by
    simpa [NormedSpace.exp_zero] using!
      (hasDerivAt_exp_smul_const B (0:ℝ)).clm_apply (hasDerivAt_const _ w)
  apply (attainable W).isClosed_of_finiteDimensional.mem_of_tendsto d.tendsto_slope_zero_right
  exact Eventually.of_forall fun r => (attainable W).smul_mem _ ((attainable W).sub_mem (t _) (t _))

theorem attainable_identity : Attain W 1 := by
  apply Attain.full
  intro v
  exact (show v ∈ attainable W by rw [attainable_full nil gen]; trivial)


end Large
end Horizontal
end
end LiYau
