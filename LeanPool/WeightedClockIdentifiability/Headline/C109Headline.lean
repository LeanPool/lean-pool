/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109ExteriorGapWitness
public import LeanPool.WeightedClockIdentifiability.Headline.C109ExteriorBranchWitness
public import LeanPool.WeightedClockIdentifiability.Headline.C109WeightedReadout

/-! C109 v0.4 Theorem 1. On each fixed exterior topology and at each
fixed positive readout-weight vector, the printed finite table
identifies the entire positive response and the native cycle affinity. -/

@[expose] public section

open C109CycleReduction C109IsolatedIncidence C109ControlledOrigin
open C109PhysicalReadout C109WeightedReadout C109PositiveLocus
open CXS6106n.PhysicalTransferExpressions CXS6106n.PositiveGenericSet
open CXS6106n.RationalCertificateClearing CXS6106n.SparseDeterminants

namespace C109Headline

noncomputable section

variable {n N : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {src dst : E → Fin (N + 1)}

/-- Each guard has a nonzero ambient witness at the fixed graph. Different
guards may be witnessed by different positive cores. -/
theorem factor_witnesses (p : Layout (n := n) src dst)
    (hc : CXS6106n.ConnectedEdgeResponse.ConnectedToSensor src dst) :
    ∀ g, ∃ z : E × Bool → ℝ, MvPolynomial.eval z (C109GenericChart.factor p g) ≠ 0
  | .inl g => C109ExteriorGapWitness.witness p hc g
  | .inr g => C109ExteriorBranchWitness.witness p hc g

/-- The native rate-space guard for any fixed positive weights. -/
def originalPolynomial (p : Layout (n := n) src dst) (W : Fin (N + 1) → ℝ) :
    Polynomial (E × Bool) := scaledPolynomial src dst W (polynomial p)

/-- An algebraic-open subset of the positive original rate orthant. -/
def originalGood (p : Layout (n := n) src dst) (W : Fin (N + 1) → ℝ) :
    Set (E × Bool → ℝ) :=
  {z | (∀ q, 0 < z q) ∧ MvPolynomial.eval z (originalPolynomial p W) ≠ 0}

theorem good_original_rates (p : Layout (n := n) src dst)
    (hc : CXS6106n.ConnectedEdgeResponse.ConnectedToSensor src dst)
    (W : Fin (N + 1) → ℝ) (hW : ∀ i, 0 < W i) :
    IsOpen (originalGood p W) ∧ (originalGood p W).Nonempty ∧
      {z | ∀ q, 0 < z q} ⊆ closure (originalGood p W) := by
  have h := nonempty_open_dense p (factor_witnesses p hc)
  obtain ⟨x,hxpos,hx⟩ := h.2.1
  let y := fun q ↦ x q * weights src dst W q
  have hY : ∀ q, 0 < y q := fun q ↦ mul_pos (hxpos q) (weight_pos src dst W hW q)
  have hcoord : (fun q ↦ y q / weights src dst W q) = x := by
    funext q
    exact mul_div_cancel_right₀ (x q) (ne_of_gt (weight_pos src dst W hW q))
  have hpoly : MvPolynomial.eval y (originalPolynomial p W) ≠ 0 := by
    rw [originalPolynomial,scaledPolynomial_eval,hcoord]
    exact hx
  have hneq : originalPolynomial p W ≠ 0 := by
    intro hz
    exact hpoly (by rw [hz,map_zero])
  have hOpen : IsOpen ({z : E × Bool → ℝ | ∀ q, 0 < z q} : Set (E × Bool → ℝ)) := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun q ↦ isOpen_lt continuous_const (continuous_apply q)
  refine ⟨hOpen.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const),
    ⟨y, hY, hpoly⟩, ?_⟩
  intro z hz
  have hz' : ∀ q, 0 < z q := hz
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨r,hr,hn⟩ := nonzero_has_nonzero_eval_in_box (originalPolynomial p W) hneq
    (fun q ↦ Set.Ioo (z q) (z q + ε)) (fun q ↦ Set.Ioo_infinite (by linarith))
  refine ⟨r,⟨fun q ↦ (hz' q).trans (hr q).1,hn⟩,?_⟩
  apply (dist_pi_lt_iff he).mpr
  intro q
  rw [Real.dist_eq, abs_of_nonpos (by linarith [(hr q).1])]
  linarith [(hr q).2]

/-- Enumerate each unordered pair only once in the observation protocol. -/
def Before (a b : Control n) : Prop :=
  Fintype.equivFin (Control n) a < Fintype.equivFin (Control n) b

private theorem pair_symmetric (a b : Control n) (t : ℝ) :
    pairIncrement a b t = pairIncrement b a t := by
  funext i
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp [pairIncrement,ha,hb]

private theorem pair_order (a b : Control n) (hne : a ≠ b) : Before a b ∨ Before b a :=
  lt_or_gt_of_ne (fun h ↦ hne ((Fintype.equivFin (Control n)).injective h))

variable {N' : ℕ} {E' : Type*} [Fintype E']

/-- Theorem 1's exact table, with increment one or two corresponding to
multipliers two and three. Each unordered pair appears once. -/
def SameTable (x : Model n N E) (y : Model n N' E')
    (W : Fin (N + 1) → ℝ) (V : Fin (N' + 1) → ℝ) : Prop :=
  C109WeightedReadout.observe x W 0 = C109WeightedReadout.observe y V 0 ∧
  (∀ i d, d = 1 ∨ d = 2 →
    C109WeightedReadout.observe x W (singletonIncrement i d) =
      C109WeightedReadout.observe y V (singletonIncrement i d)) ∧
  ∀ i k, Before i k → ∀ d, d = 1 ∨ d = 2 →
    C109WeightedReadout.observe x W (pairIncrement i k d) =
      C109WeightedReadout.observe y V (pairIncrement i k d)

/-- The full response and oriented log affinity are identified on the
original-rate algebraic-open locus. The competitor need only be a positive
finite physical model with the prescribed labeled controls. -/
theorem identify (x : Model n N E) (y : Model n N' E')
    (W : Fin (N + 1) → ℝ) (V : Fin (N' + 1) → ℝ) (hW : ∀ i, 0 < W i) (hV : ∀ i, 0 < V i)
    (hx : rateAssignment x.f x.r ∈ originalGood x.layout W)
    (hobs : SameTable x y W V) :
    (∀ d, (∀ i, 0 < 1 + d i) →
      C109WeightedReadout.observe x W d = C109WeightedReadout.observe y V d) ∧
      Real.log (affinityRatio x) = Real.log (affinityRatio y) := by
  apply weighted_identification x y W V hW hV hx.2 hobs.1 hobs.2.1
  intro i k hne d hd
  rcases pair_order i k hne with ho | ho
  · exact hobs.2.2 i k ho d hd
  · rw [pair_symmetric i k d]
    exact hobs.2.2 k i ho d hd

/-- Construct the reference generator on the specified fixed topology. -/
def reference (p : Layout (n := n) src dst)
    (hc : CXS6106n.ConnectedEdgeResponse.ConnectedToSensor src dst)
    (f r : E → ℝ) (R : ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hR : 0 < R) :
    Model n N E :=
  ⟨src,dst,p,f,r,R,hf,hr,hR,hc⟩

universe u

omit [DecidableEq E] in
/-- Fixed-table generic identification for every cycle length n+3 and
prescribed connected exterior. The locus is independent of the competitor's
dimension, topology, rates, gain and weights. -/
theorem theorem1 (p : Layout (n := n) src dst)
    (hc : CXS6106n.ConnectedEdgeResponse.ConnectedToSensor src dst)
    (W : Fin (N + 1) → ℝ) (hW : ∀ i, 0 < W i) :
    ∃ G : Polynomial (E × Bool),
      let S : Set (E × Bool → ℝ) := {z | (∀ q, 0 < z q) ∧ MvPolynomial.eval z G ≠ 0}
      IsOpen S ∧ S.Nonempty ∧ {z | ∀ q, 0 < z q} ⊆ closure S ∧
      ∀ (f r : E → ℝ) (R : ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hR : 0 < R),
        rateAssignment f r ∈ S →
        ∀ {M : ℕ} {F : Type u} [Fintype F] [DecidableEq F]
          (y : Model n M F) (V : Fin (M + 1) → ℝ), (∀ i, 0 < V i) →
          let x := reference p hc f r R hf hr hR
          SameTable x y W V →
          (∀ d, (∀ i, 0 < 1 + d i) →
            C109WeightedReadout.observe x W d = C109WeightedReadout.observe y V d) ∧
            Real.log (affinityRatio x) = Real.log (affinityRatio y) := by
  classical
  refine ⟨originalPolynomial p W, (good_original_rates p hc W hW).1,
    (good_original_rates p hc W hW).2.1,
    (good_original_rates p hc W hW).2.2, ?_⟩
  intro f r R hf hr hR hx M F _ _ y V hV
  dsimp only
  intro hobs
  exact identify (reference p hc f r R hf hr hR) y W V hW hV hx hobs

end

end C109Headline

end
