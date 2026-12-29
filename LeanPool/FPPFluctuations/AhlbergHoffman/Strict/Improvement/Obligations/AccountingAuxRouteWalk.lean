/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeInterpolationAux

/-!
# Road pieces as lattice walks

Source: Part V, Lemma 7.2. The competing walk of its proof follows pieces of grid roads. This
module turns the piece of a parametrized walk between two integer occurrence indices into a lattice
walk and computes
its cost and excess.

* `walkExcess_append`, `walkExcess_copy`: the excess of a concatenation is the sum of the excesses.
* `roadWalk p a b`: the walk along the occurrences `a ≤ k ≤ b` of `p`; `walkExcess_roadWalk` says
that its excess is the
  forward excess of `p` between the coordinates `a` and `b`; `mem_support_roadWalk` says that its
  vertices are the
  vertices of `p` at the occurrences between `a` and `b`.
* `twoPiece`: two consecutive road pieces, from `X` forward to a common vertex and then from `Y`
forward.
* `restrictedPassage_excess_le`: the box excess is at most the excess of any walk in the box.
* `signedExcess_eq_sub`, `signedExcess_add`: the signed excess is a difference of a potential.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.AccountingAux

namespace RouteProof

/-! ### Cost and excess of walks -/

theorem walkCost_copy (ω : Config) {u v u' v' : ℤ × ℤ} (γ : grid.Walk u v) (hu : u = u') (hv : v =
  v') :
    walkCost ω (γ.copy hu hv) = walkCost ω γ := by
  subst hu hv
  rfl

theorem walkCost_append (ω : Config) {u v w : ℤ × ℤ} (γ : grid.Walk u v) (γ' : grid.Walk v w) :
    walkCost ω (γ.append γ') = walkCost ω γ + walkCost ω γ' := by
  simp [walkCost, SimpleGraph.Walk.darts_append]

theorem walkExcess_copy (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {u v u' v' : ℤ × ℤ} (γ :
  grid.Walk u v)
    (hu : u = u') (hv : v = v') : walkExcess h n ω (γ.copy hu hv) = walkExcess h n ω γ := by
  subst hu hv
  rfl

theorem walkExcess_append (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {u v w : ℤ × ℤ} (γ : grid.Walk
  u v)
    (γ' : grid.Walk v w) :
    walkExcess h n ω (γ.append γ') = walkExcess h n ω γ + walkExcess h n ω γ' := by
  unfold walkExcess
  rw [walkCost_append]
  have e : toPlane w - toPlane u = (toPlane v - toPlane u) + (toPlane w - toPlane v) := by abel
  rw [e, map_add, NNReal.coe_add]
  ring

/-- The box excess is at most the excess of every walk all of whose bonds lie in the box. -/
theorem restrictedPassage_excess_le (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (E : Set Edge)
    {u v : ℤ × ℤ} (γ : grid.Walk u v) (hγ : ∀ d ∈ γ.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E) :
    (restrictedPassage ω E u v).toReal - tilt n * h (toPlane v - toPlane u) ≤ walkExcess h n ω γ :=
      by
  have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top (restrictedPassage_le_walkCost (ω := ω) γ hγ)
  rw [ENNReal.coe_toReal] at h1
  unfold walkExcess
  linarith only [h1]

/-! ### The signed excess is a difference of a potential -/

theorem walkPoint_int' (p : ParametrizedWalk) (k : ℤ) : walkPoint p (k : ℝ) = toPlane (p.val.1 k) :=
  by
  simp [walkPoint]

/-- The primitive of the occurrence weights. -/
noncomputable def occPrimitive (ω : Config) (p : ParametrizedWalk) : ℤ → ℝ :=
  Roads.integerPrimitive fun k => (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)

/-- The potential of which the signed excess is the increment. -/
noncomputable def excessPotential (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
  (u : ℝ) : ℝ :=
  Roads.interpolateSequence (occPrimitive ω p) u - tilt n * h (walkPoint p u)

theorem forwardExcess_eq_sub (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) {a b
  : ℝ}
    (hab : a ≤ b) :
    forwardExcess h n ω p a b = excessPotential h n ω p b - excessPotential h n ω p a := by
  unfold forwardExcess excessPotential occPrimitive
  rw [GaugeInterpolationAux.fractionalOccurrenceCost_eq_sub ω p hab, map_sub]
  ring

/-- The signed excess is the increment of the potential, in either order. -/
theorem signedExcess_eq_sub (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (a b :
  ℝ) :
    signedExcess h n ω p a b = excessPotential h n ω p b - excessPotential h n ω p a := by
  unfold signedExcess
  split_ifs with hab
  · exact forwardExcess_eq_sub h n ω p hab
  · rw [forwardExcess_eq_sub h n ω p (not_le.1 hab).le]
    ring

theorem signedExcess_add (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (a b c :
  ℝ) :
    signedExcess h n ω p a b + signedExcess h n ω p b c = signedExcess h n ω p a c := by
  rw [signedExcess_eq_sub, signedExcess_eq_sub, signedExcess_eq_sub]
  ring

theorem signedExcess_of_le (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) {a b :
  ℝ}
    (hab : a ≤ b) : signedExcess h n ω p a b = forwardExcess h n ω p a b := by
  simp [signedExcess, hab]

theorem signedExcess_swap (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (a b :
  ℝ) :
    signedExcess h n ω p a b = -signedExcess h n ω p b a := by
  rw [signedExcess_eq_sub, signedExcess_eq_sub]
  ring

/-! ### The walk along a road between two occurrences -/

theorem interpolateSequence_intCast (f : ℤ → ℝ) (k : ℤ) : Roads.interpolateSequence f (k : ℝ) =
  f k := by
  simp [Roads.interpolateSequence]

/-- The cost of `m` steps along `p` from the occurrence `a` is the increment of the primitive. -/
theorem walkCost_occWalk (ω : Config) (p : ParametrizedWalk) (a : ℤ) (m : ℕ) :
    (walkCost ω (occWalk p a m) : ℝ) = occPrimitive ω p (a + m) - occPrimitive ω p a := by
  induction m with
  | zero =>
    simp [occWalk, walkCost]
  | succ m ih =>
    have e1 : occWalk p a (m + 1) = ((occWalk p a m).concat (p.property.1 (a + (m : ℤ)))).copy rfl
        (congrArg p.val.1 (by push_cast; ring)) := rfl
    rw [e1, walkCost_copy]
    have e2 : walkCost ω ((occWalk p a m).concat (p.property.1 (a + (m : ℤ)))) =
        walkCost ω (occWalk p a m) +
          (ω ⟨s(p.val.1 (a + m), p.val.1 (a + m + 1)), p.property.1 (a + m)⟩) := by
      simp [walkCost, SimpleGraph.Walk.concat]
    rw [e2, NNReal.coe_add, ih]
    have e3 : occPrimitive ω p (a + ((m + 1 : ℕ) : ℤ)) = occPrimitive ω p (a + m) +
        (ω ⟨s(p.val.1 (a + m), p.val.1 (a + m + 1)), p.property.1 (a + m)⟩ : ℝ) := by
      have : a + ((m + 1 : ℕ) : ℤ) = a + m + 1 := by push_cast; ring
      rw [this]
      exact Roads.integerPrimitive_add_one _ _
    rw [e3]
    ring

/-- The vertices of `m` steps along `p` from `a` are the vertices of `p` at the occurrences `a, …, a
+ m`.
-/
theorem mem_support_occWalk (p : ParametrizedWalk) (a : ℤ) (m : ℕ) {v : ℤ × ℤ}
    (hv : v ∈ (occWalk p a m).support) : ∃ k : ℤ, a ≤ k ∧ k ≤ a + m ∧ v = p.val.1 k := by
  induction m with
  | zero =>
    simp only [occWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hv
    exact ⟨a, le_rfl, by simp, hv⟩
  | succ m ih =>
    have e1 : occWalk p a (m + 1) = ((occWalk p a m).concat (p.property.1 (a + (m : ℤ)))).copy rfl
        (congrArg p.val.1 (by push_cast; ring)) := rfl
    rw [e1, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_concat, List.mem_append,
      List.mem_singleton] at hv
    rcases hv with hv | hv
    · obtain ⟨k, h1, h2, h3⟩ := ih hv
      exact ⟨k, h1, by push_cast; omega, h3⟩
    · exact ⟨a + m + 1, by omega, by push_cast; omega, hv⟩

/-- The forward walk along `p` between the occurrences `a ≤ b`. -/
noncomputable def roadWalk (p : ParametrizedWalk) (a b : ℤ) (hab : a ≤ b) : grid.Walk (p.val.1 a)
  (p.val.1 b) :=
  (occWalk p a (b - a).toNat).copy rfl (congrArg p.val.1 (by omega))

theorem mem_support_roadWalk (p : ParametrizedWalk) {a b : ℤ} (hab : a ≤ b) {v : ℤ × ℤ}
    (hv : v ∈ (roadWalk p a b hab).support) : ∃ k : ℤ, a ≤ k ∧ k ≤ b ∧ v = p.val.1 k := by
  unfold roadWalk at hv
  rw [SimpleGraph.Walk.support_copy] at hv
  obtain ⟨k, h1, h2, h3⟩ := mem_support_occWalk p a _ hv
  exact ⟨k, h1, by omega, h3⟩

theorem walkExcess_roadWalk (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) {a b :
  ℤ}
    (hab : a ≤ b) :
    walkExcess h n ω (roadWalk p a b hab) = forwardExcess h n ω p (a : ℝ) (b : ℝ) := by
  have hcast : a + (((b - a).toNat : ℕ) : ℤ) = b := by omega
  have hc := walkCost_occWalk ω p a (b - a).toNat
  have hc2 : occPrimitive ω p (a + (((b - a).toNat : ℕ) : ℤ)) = occPrimitive ω p b := by rw [hcast]
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  rw [forwardExcess_eq_sub h n ω p hab']
  unfold walkExcess excessPotential roadWalk
  rw [walkCost_copy, hc, hc2, interpolateSequence_intCast, interpolateSequence_intCast,
    walkPoint_int', walkPoint_int',
    map_sub]
  ring

/-- Two consecutive road pieces: forward along `X` from `k₀` to `k₁`, then forward along `Y` from
`m₀` to `m₁`, where
`X` at `k₁` and `Y` at `m₀` are the same vertex. All vertices of the pieces lie in `V`. -/
theorem twoPiece (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (X Y : ParametrizedWalk) {k₀ k₁ m₀ m₁ :
ℤ}
    (hk : k₀ ≤ k₁) (hm : m₀ ≤ m₁) (hXY : X.val.1 k₁ = Y.val.1 m₀) (V : Set (ℤ × ℤ))
    (hX : ∀ k : ℤ, k₀ ≤ k → k ≤ k₁ → X.val.1 k ∈ V) (hY : ∀ k : ℤ, m₀ ≤ k → k ≤ m₁ →
        Y.val.1 k ∈ V) :
    ∃ γ : grid.Walk (X.val.1 k₀) (Y.val.1 m₁), (∀ d ∈ γ.darts, d.fst ∈ V ∧ d.snd ∈ V) ∧
      walkExcess h n ω γ = forwardExcess h n ω X (k₀ : ℝ) (k₁ : ℝ) + forwardExcess h n ω Y (m₀ : ℝ)
      (m₁ : ℝ) := by
  refine ⟨(roadWalk X k₀ k₁ hk).append ((roadWalk Y m₀ m₁ hm).copy hXY.symm rfl), ?_, ?_⟩
  · intro d hd
    rw [SimpleGraph.Walk.darts_append, List.mem_append, SimpleGraph.Walk.darts_copy] at hd
    rcases hd with hd | hd
    · obtain ⟨k, h1, h2, h3⟩ := mem_support_roadWalk X hk
        (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts _ hd)
      obtain ⟨k', h1', h2', h3'⟩ := mem_support_roadWalk X hk
        (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts _ hd)
      exact ⟨h3 ▸ hX k h1 h2, h3' ▸ hX k' h1' h2'⟩
    · obtain ⟨k, h1, h2, h3⟩ := mem_support_roadWalk Y hm
        (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts _ hd)
      obtain ⟨k', h1', h2', h3'⟩ := mem_support_roadWalk Y hm
        (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts _ hd)
      exact ⟨h3 ▸ hY k h1 h2, h3' ▸ hY k' h1' h2'⟩
  · rw [walkExcess_append, walkExcess_copy, walkExcess_roadWalk, walkExcess_roadWalk]

end RouteProof

end AhlbergHoffman.Strict.Improvement.AccountingAux
