/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Refilter
public import LeanPool.OrdinaryChowla.StepDrop.Progression
public import LeanPool.OrdinaryChowla.StepDrop.Sample
public import LeanPool.OrdinaryChowla.Freeze.Native

/-! # Absorbing the terminal lattice constant and freezing the two outer factors -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u
attribute [local instance] Refilter.ring Refilter.alg

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L (s + 1) d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt} {H p : ℝ}

/-- Intermediate trajectory pushed to the original model. -/
abbrev Refilter.middle (B : Refilter D T H p) : PolyGroup D.filtration.realification :=
  push B.E.filtration D.filtration B.φ B.filtered B.Y

/-- Right outer factor with the constant correction appended. -/
abbrev Refilter.last (B : Refilter D T H p) : PolyGroup D.filtration.realification :=
  B.Z * D.filtration.realification.adaptedConstantGroupHom wt B.κ

theorem Refilter.identity (B : Refilter D T H p) :
    B.X * B.middle * B.last = traj D T := by
  unfold Refilter.last
  rw [← mul_assoc]
  exact B.exactness

theorem Refilter.absorb (B : Refilter D T H p) {c : ℕ} (hc : ProductLaw.{u} (s + 1) c)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (hp : 0 ≤ p) (hH : 0 < H) (hD : D.GeometryComplexityLE p) :
    Outer D H ((p + c) ^ c) B.X B.last := by
  have hl := outer_lattice D hD hH B.κ B.lattice
  have hx : Outer D H p B.X (D.filtration.realification.adaptedConstantGroupHom wt B.κ) :=
    ⟨B.outer.1, hl.2⟩
  have hz : Outer D H p 1 B.Z := ⟨hl.1, B.outer.2⟩
  simpa only [mul_one] using hc D w hw hp hH hD hx hz

/-- Fixed translates giving a biased sample with controlled outer factors. -/
structure Prepared (B : Refilter D T H p) (r : ℝ) where
  /-- Bounded element used as the fixed left translate. -/
  a : D.RealGroup
  /-- Rational element used as the fixed right translate. -/
  b : D.RealGroup
  left : Chowla.Freeze.Bounded D a (Real.exp r)
  right : Chowla.Freeze.Rational D b (Real.exp r)
  outer : Outer D H r B.X B.last
  hits : Hit (Chowla.Freeze.sample D T.observable B.middle a b) H r

theorem prepare (s : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (w : Fin d → ℕ),
      (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
      ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ) (B : Refilter D T H p),
      1 ≤ p → T.ComplexityLE p → Real.exp ((p + A) ^ A) ≤ H →
      Real.exp (-p) * H ≤ n → (n : ℝ) ≤ Real.exp p * H →
      Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
      Nonempty (Prepared B ((p + A) ^ A)) := by
  obtain ⟨c, hc, hmul⟩ := product_law.{u} (s + 1)
  obtain ⟨b, hb, hfreeze⟩ := Chowla.Freeze.exists_freezing.{u} (s + 1)
  obtain ⟨A, hA, hcost⟩ := compose c b
  refine ⟨A, hA, ?_⟩
  intro L _ _ d _ _ _ _ D w hw T n p H B hp hT hH hn hn' hB
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  let r := (p + c) ^ c
  have hpr : p ≤ r := growth hc hp'
  have hr := hp'.trans hpr
  have hcost' := hcost p hp'
  have hrb := growth hb hr
  have hpr' := Real.exp_le_exp.mpr (neg_le_neg hpr)
  have ho := B.absorb hmul w hw hp' hH' hT.1
  obtain ⟨m, hm, hm', hz⟩ := ho.2
  have hhi := hn'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpr) hH'.le)
  have hlow := (mul_le_mul_of_nonneg_right hpr' hH'.le).trans hn
  have hF := hfreeze D T B.X B.middle B.last H n r m (hp.trans hpr)
    ((Real.exp_le_exp.mpr hcost').trans hH) hlow hhi (hT.mono hpr) B.identity ho.1 hz hm hm'
    (hpr'.trans hB)
  obtain ⟨a, z, ha, ⟨q, hq, hq', hz'⟩, hh⟩ := freeze_hit D T B.middle
    (hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrb) hH'.le)) hF
  have hex := Real.exp_le_exp.mpr hcost'
  exact ⟨⟨a, z, fun i => (ha i).trans hex, ⟨q, hq, hq'.trans hex, hz'⟩,
    ho.mono D hH' (hrb.trans hcost'), hh.mono hH' hcost'⟩⟩

end Chowla.StepDrop
