/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Star.Spec
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Star.Growth.Step
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Star.Base.Euclidean
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.PriceGeometry.Assembly

/-! # Main star theorem -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Modular Growth

private theorem growAxes (s : Finset ℕ) :
    ∃ (P : Type) (_ : MetricSpace P) (o : P) (e : Grove → P),
      Rich P ∧ Flats P o ∧ ∀ x y, dist (e x) (e y) ^ 2 = ∑ i ∈ s, dist (x i) (y i) ^ 2 := by
  let := OAI.NumberTheory.RankCircuits.Geo.geometry
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨ℝ,inferInstance,0,fun _ => 0,?_, flats_inner, by simp⟩
    intro E _ _ _
    exact euclidean _
  | @insert i s hi ih =>
    obtain ⟨P,_,o,e,rich,fl,de⟩ := ih
    refine ⟨Duo P Tripod,inferInstance,duo o 0,fun x => duo (e x) (x i),
      rich.step fl, fl.mul flats_tripod, fun x y => ?_⟩
    rw [duo_sq, de, Finset.sum_insert hi, add_comm]

private lemma step {x y : scene.Site} {r} (h : Scene.Step x y r) :
    r ^ 2 = dist x.1 y.1 ^ 2 + sqGap x.2 y.2 := by
  cases h with
  | apt a u v =>
    change _ = dist u.fst v.fst ^ 2 + sqGap (a.y u.snd) (a.y v.snd)
    rw [(isFlat_apt a).gap, duo_dist u]

/-- Modular prices exact on every scene panel. -/
theorem prices : scene.ModularPrices := by
  intro t
  let s := t.biUnion (fun x => (x.2 : Grove).support)
  have hs (x : t) : On ↑s x.val.2 :=
    (on_support _).mono fun i hi => Finset.mem_biUnion.mpr ⟨_,x.property,hi⟩
  obtain ⟨P,_,-,e,rich,-,de⟩ := growAxes s
  obtain ⟨p,hp⟩ := rich ℝ
  let q := p.pull (fun x : t => duo (e x.val.2) x.val.1)
  refine ⟨_, q.distances, fun x y r h => (sq_eq_sq₀ (q.d_nonneg ..) h.nonneg).mp ?_⟩
  unfold q
  rw [MPrice.pull_d,hp,duo_sq,de,step h,sqGap_eq (hs x) (hs y),add_comm]

theorem star_done : Goal := prices

end OAI.NumberTheory.EllipticRank.Star
