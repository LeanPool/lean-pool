/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Mixed
public import LeanPool.LiYau.Blow.Reach

/-! # From conjugation invariance to a decomposition of the identity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
open LiYau.Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {L R : E →L[ℝ] E →L[ℝ] E} {t r s : ℝ} {N : ℕ}
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)

/-- An operator predicate closed under addition and containing zero. -/
structure AdditiveClass (P : (E →L[ℝ] E) → Prop) : Prop where
  zero : P 0
  add : ∀ {A B}, P A → P B → P (A+B)

variable {P Q : (E →L[ℝ] E) → Prop}
/-- The submodule of vectors into which every rank-one operator satisfies `P`. -/
def directions (p : AdditiveClass P) : Submodule ℝ E where
  carrier := {v | ∀ l : E →L[ℝ] ℝ, P (l.smulRight v)}
  zero_mem' := by
    intro l
    have e : l.smulRight (0:E) = 0 := by ext; simp
    rw [e]
    exact p.zero
  add_mem' := by
    intro x y h k l
    have e : l.smulRight (x+y) = l.smulRight x + l.smulRight y := by ext; simp [smul_add]
    rw [e]
    exact p.add (h l) (k l)
  smul_mem' := by
    intro c x h l
    have e : l.smulRight (c • x) = (c • l).smulRight x := by ext; simp [smul_smul,mul_comm]
    rw [e]
    exact h _

theorem down_closed (p : AdditiveClass P) (W : Weights (layers L N)) (i : E)
    (h : ∀ A, P A → ∀ t, P (drift W i t 0 * A)) :
    ∀ w ∈ directions p, down W i 0 w ∈ directions p := by
  intro w j
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let B := down W i 0
  have t (r : ℝ) : NormedSpace.exp (r • B) w ∈ directions p := by
    intro l
    have e : l.smulRight (NormedSpace.exp (r • B) w) =
        NormedSpace.exp (r • B) * l.smulRight w := by
      ext z
      change l z • NormedSpace.exp (r • B) w = NormedSpace.exp (r • B) (l z • w)
      rw [map_smul]
    rw [e]
    exact h _ (j l) r
  have d : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • B) w) (B w) 0 := by
    simpa [NormedSpace.exp_zero] using!
      (hasDerivAt_exp_smul_const B (0:ℝ)).clm_apply (hasDerivAt_const _ w)
  apply (directions p).isClosed_of_finiteDimensional.mem_of_tendsto d.tendsto_slope_zero_right
  exact Eventually.of_forall fun r => (directions p).smul_mem _ ((directions p).sub_mem (t _) (t _))

theorem down_add (W : Weights (layers L N)) (x y : E) :
    down W (x+y) 0 = down W x 0 + down W y 0 := by
  unfold down
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add]
  change (W.B.coord i).toContinuousLinearMap.smulRight
    (W.normalized (W.level i-1) 0 (L x (W.B i) + L y (W.B i))) = _
  ext
  simp [smul_add]

theorem decompose (p : AdditiveClass P) (q : AdditiveClass Q)
    (h : directions p ⊔ directions q = ⊤) :
    ∃ A B, Q A ∧ P B ∧ A+B = (1:Op) := by
  let D := Module.finBasis ℝ E
  have a (s : Finset κ) :
      ∃ A B, Q A ∧ P B ∧ A+B = ∑ i ∈ s, (D.coord i).toContinuousLinearMap.smulRight (D i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,0,q.zero,p.zero,by simp⟩
    | @insert i s j k =>
      obtain ⟨A,B,u,v,e⟩ := k
      obtain ⟨x,b,y,c,l⟩ := Submodule.mem_sup.mp
        (show D i ∈ directions p ⊔ directions q by rw [h];trivial)
      let f := (D.coord i).toContinuousLinearMap
      refine ⟨_,_,q.add (c f) u,p.add (b f) v,?_⟩
      rw [Finset.sum_insert j,add_add_add_comm,e,← l]
      congr 1
      ext
      simp [f,smul_add,add_comm]
  have j : (∑ i, (D.coord i).toContinuousLinearMap.smulRight (D i)) = 1 := by
    ext v
    simp [Module.Basis.coord_apply]
  exact j ▸ a Finset.univ

end Blow
end
end LiYau.Horizontal
