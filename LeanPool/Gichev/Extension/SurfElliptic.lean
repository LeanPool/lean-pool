/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfNormal

/-!
# The gcd bound for germs with a common elliptic principal part
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real InnerProductSpace
open scoped ContDiff

variable {u v p q : Plane} {k l : ℕ} {L K : Operator} {D : ℤ} {M : Symbol}

/-- The smooth-germ assertion with *one* positive definite frozen operator. -/
theorem common_principal_gcd (hk : 0 < k) (hl : 0 < l)
    (su : Smooth u) (sv : Smooth v) (hu : RayLimits u k p) (hv : RayLimits v l q)
    (np : p ≠ 0) (nq : q ≠ 0) (pos : M.Positive)
    (ap : ∀ z, M.apply p z = 0) (aq : ∀ z, M.apply q z = 0)
    (hd : LocalDegree (couple u v) D) : D.natAbs ≤ Nat.gcd k l := by
  obtain ⟨a, b, c, ha, hc, m⟩ := cholesky pos
  let T := triangular a b c
  have sp : ContDiff ℝ ∞ p := by
    obtain ⟨_, _, _, _, div, rfl⟩ := germ_division su hu
    exact div.slice 0
  have sq : ContDiff ℝ ∞ q := by
    obtain ⟨_, _, _, _, div, rfl⟩ := germ_division sv hv
    exact div.slice 0
  have ts : Function.Surjective T := triangular_surj ha hc b
  exact harmonic_limits_gcd hk hl (su.linear T) (sv.linear T) (hu.linear T) (hv.linear T)
    (nonzero_linear np ts) (nonzero_linear nq ts) (normalized_harmonic sp ap m)
    (normalized_harmonic sq aq m) (triangular_index ha hc b (pair_cont su sv) hd)

/-- Proportionality only at the centre, allowing either sign.
Lower-order terms and variations of the two symbols are independent. -/
def Operator.Common (L K : Operator) : Prop :=
  ∃ M : Symbol, M.Positive ∧ ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧
    L.symbol 0 = M.scale α ∧ K.symbol 0 = M.scale β

lemma Symbol.scale_apply (M : Symbol) (r : ℝ) (p : Plane) (z : ℂ) :
    (M.scale r).apply p z = r * M.apply p z := by
  unfold scale apply
  ring

lemma principal_eq {α : ℝ} (n : α ≠ 0) (m : L.symbol 0 = M.scale α)
    (s : Smooth u) (a : L.Regular) (sol : L.Solves u) (h : RayLimits u k p) :
    ∀ z, M.apply p z = 0 := by
  intro z
  have e := (freeze a s sol h).2 z
  rw [m, Symbol.scale_apply] at e
  exact (mul_eq_zero.mp e).resolve_left n

/-- Scalar linear elliptic pair. The conclusion concerns the winding in
the original coordinates, including when the symbol has a mixed term. -/
theorem elliptic_gcd (hk : 0 < k) (hl : 0 < l) (su : Smooth u) (sv : Smooth v)
    (hu : HasOrder u k) (hv : HasOrder v l)
    (a : L.Regular) (b : K.Regular) (common : L.Common K)
    (sol : L.Solves u) (sol' : K.Solves v)
    (hd : LocalDegree (couple u v) D) : D.natAbs ≤ Nat.gcd k l := by
  obtain ⟨p, hp, np⟩ := hu
  obtain ⟨q, hq, nq⟩ := hv
  obtain ⟨M, hm, x, y, hx, hy, e, f⟩ := common
  exact common_principal_gcd hk hl su sv hp hq np nq hm
    (principal_eq hx e su a sol hp) (principal_eq hy f sv b sol' hq) hd

theorem elliptic_index (hk : 0 < k) (hl : 0 < l) (su : Smooth u) (sv : Smooth v)
    (hu : HasOrder u k) (hv : HasOrder v l)
    (a : L.Regular) (b : K.Regular) (common : L.Common K)
    (sol : L.Solves u) (sol' : K.Solves v)
    (iso : Isolated (couple u v)) :
    u 0 = 0 ∧ v 0 = 0 ∧ ∃! D : ℤ,
      LocalDegree (couple u v) D ∧ D.natAbs ≤ Nat.gcd k l := by
  obtain ⟨D, d, uniq⟩ := degree_exists (pair_cont su sv) iso
  exact ⟨hu.choose_spec.1.zero hk, hv.choose_spec.1.zero hl, D,
    ⟨d, elliptic_gcd hk hl su sv hu hv a b common sol sol' d⟩,
    fun j hj => uniq j hj.1⟩

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
