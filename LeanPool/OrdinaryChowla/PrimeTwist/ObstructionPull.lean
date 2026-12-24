/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.FrameRates
public import LeanPool.OrdinaryChowla.Bipartition.Symmetric
public import LeanPool.OrdinaryChowla.Subdirect.Pull
public import LeanPool.OrdinaryChowla.Terminal.Incidence

/-!
# Pulling a common form back to the original rational Lie algebra

The automorphism is fixed on one side of the cut. Selecting a side
containing at least half the successful vertices therefore gives a
single horizontal character for all the original blocks selected.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Chowla.PrimeTwist.Spectrum
open Finset

open Chowla.Terminal Chowla.Ladder Chowla.Direct Chowla.Levels
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d k l : ℕ} {G : Geometry s d}
  {F : Chowla.Subdirect.Frame G.L d} {φ : G.L ≃ₗ⁅ℚ⁆ G.L}

theorem pull_vertex (T : Nil G) (m : Fin F.k → ℤ) {a u h : ℕ} {P : ℕ → ℤ}
    {U : ℝ} (ha : 0 < a) (ha' : (a : ℝ) ≤ U)
    (he : ∀ t : ℝ, |t - u| ≤ 100 * (h : ℝ) →
      |(a : ℝ) * (∑ q, (m q : ℝ) * vectorEval (2 * s) (horiz F φ T) t q) -
        rightEval (2 * s) P t| ≤ U) :
    Chowla.Horizontal.Approx (F.pullAlong m φ) T (2 * s) u h U := by
  refine ⟨P, a, ha, ha', ?_⟩
  intro n hn
  obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
  have h₁ : (u : ℝ) ≤ n := by exact_mod_cast hn₁
  have h₂ : (n : ℝ) < u + h := by exact_mod_cast hn₂
  have hd : DegreeLE Chowla.StepDrop.wt (2 * s) T.orbit.log :=
    fun i hi => T.orbit.degreeLE i (lt_of_le_of_lt (by omega) hi)
  have h₃ := Chowla.Subdirect.orbitV_eval F φ T.orbit.log hd (n : ℚ)
  rw [Rat.cast_natCast] at h₃
  have ht := he n (by rw [abs_of_nonneg (sub_nonneg.mpr h₁)]; linarith)
  unfold horiz at ht
  rw [h₃] at ht
  rw [F.pullAlong_real, NilpotentLieFiltration.polynomialOrbitEval_coord]
  simpa only [Int.cast_natCast] using ht

theorem FrameRates.pull {x : ℝ} (hr : FrameRates x l k)
    (hd : (d : ℝ) ≤ log (rate x l)) (hF : F.Bounds G.model.basis (log (rate x l)))
    (hφ : ∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j)
      ≤ log (rate x k))
    (m : Fin F.k → ℤ) (hm : ∀ t, |(m t : ℝ)| ≤ rate x (k + 1)) (o : Bool) (j : Fin d) :
    rationalLogHeight (F.pullAlong m (if o then φ else .refl) (G.model.basis j))
      ≤ log (rate x (obstructionIndex k)) := by
  have hp := hr.nonneg.trans hr.compare
  have h₀ := frame_increase hF hr.nonneg hr.compare
  have ha : ∀ i j, rationalLogHeight (G.model.basis.repr
      ((if o then φ else .refl) (G.model.basis i)) j) ≤ (log (rate x (k + 1)) + 2) ^ 8 := by
    cases o
    · exact Chowla.Subdirect.refl_bound _ hp
    intro i j
    exact (hφ i j).trans (hr.inverse.trans
      (by linarith [Chowla.Subdirect.poly_ge hp (by decide : 1 ≤ 8)]))
  have hb : ∀ t, |(m t : ℝ)| ≤ exp ((log (rate x (k + 1)) + 2) ^ 106) := by
    intro t
    refine (hm t).trans ?_
    rw [← log_le_iff_le_exp (rate_pos ..)]
    exact le_trans (by linarith : log (rate x (k + 1)) ≤ log (rate x (k + 1)) + 2)
      (Chowla.Subdirect.poly_ge hp (by decide))
  exact (F.pullAlong_bound m _ hp (hd.trans hr.compare) h₀ ha le_rfl hb j).trans hr.form

universe u

variable {ι : Type u} [Fintype ι] {D : Scene} {E : Chowla.Lift.Edges ι}
  {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G}

theorem obstruction_of_symmetric
    (hr : FrameRates D.x l k) (hd : (d : ℝ) ≤ log (rate D.x l))
    (hF : F.Bounds G.model.basis (log (rate D.x l)))
    (hg : SceneGeometry.{u, 0} D F.k (2 * s) k)
    (hs : Chowla.Terminal.Symmetric D G z f T E F k) :
    Obstructed D G z T (2 * s) (obstructionIndex k) := by
  obtain ⟨φ, hφ, _, b, hb, hb', σ, E', _, hgraph, he⟩ := hs
  obtain ⟨S, a, m, hS, ha, ha', hm, hm', hE⟩ :=
    hg (Fintype.card_fin F.k) hgraph hb hb' (hr.bracket hF) he
  obtain ⟨o, V, hV, hcard, hside⟩ := cut_choice S σ
  let ψ : G.L ≃ₗ⁅ℚ⁆ G.L := if o then φ else .refl
  refine ⟨F.pullAlong m ψ, F.pullAlong_ne m ψ hm, F.pullAlong_horizontal m ψ,
    hr.pull hd hF hφ m hm' o, V, ?_, ?_⟩
  · have h₁ : (S.card : ℝ) ≤ 2 * V.card := by exact_mod_cast hcard
    refine hS.trans ((mul_le_mul_of_nonneg_left h₁ (rate_pos ..).le).trans ?_)
    rw [← mul_assoc, mul_comm _ 2]
    exact mul_le_mul_of_nonneg_right hr.cut (Nat.cast_nonneg _)
  · intro i hi
    obtain ⟨P, hP⟩ := hE i (hV hi)
    rw [hside i hi] at hP
    exact (pull_vertex (φ := ψ) (T i) m ha ha' hP).mono hr.bound

end Chowla.PrimeTwist.Spectrum
