/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import LeanPool.Gichev.Three.Minima

/-!
# The transverse lower bound from tangent lines
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open Finset Filter Topology
/-- The map `A` is the derivative at `z` of an ambient extension of `f` from the sphere. -/
def Differential (f : Form) (z : Sphere) (A : Space →L[ℝ] ℝ) :=
  ∃ F : Space → ℝ, (∀ a : Sphere, F a.val = value f a) ∧ HasFDerivAt F A z.val
/-- The two differentials have no common nonzero vector in the tangent plane at `z`. -/
def TransverseAt (f g : Form) (z : Sphere) :=
  ∃ A B, Differential f z A ∧ Differential g z B ∧
    ∀ v, inner ℝ z.val v = 0 → A v = 0 → B v = 0 → v = 0

variable {f g : Form} {z : Sphere} {n : ℕ}

lemma flip_trans (h : TransverseAt f g z) : TransverseAt g f z := by
  obtain ⟨A, B, a, b, h⟩ := h
  exact ⟨B, A, b, a, fun v hv h1 h2 => h v hv h2 h1⟩

lemma tangent_vector {A : Space →L[ℝ] ℝ} (a : Differential f z A)
    {L : Submodule ℝ Space} (h : L ∈ nodalLines f z) :
    ∃ v, v ≠ 0 ∧ inner ℝ z.val v = 0 ∧ A v = 0 ∧ L = ℝ ∙ v := by
  obtain ⟨F, e, d⟩ := a
  obtain ⟨γ, v, hγ, hv, hD, H, rfl⟩ := h
  have K : HasDerivAt (fun t => ‖(γ t).val‖^2) 0 0 := by
    refine (hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    have ht := (γ t).property
    rw [Metric.mem_sphere, dist_zero_right] at ht
    simp only [ht, one_pow]
  have hz : inner ℝ z.val v = 0 := by
    have D := hD.norm_sq.unique K
    rw [hγ] at D;linarith
  rw [←hγ] at d
  have hd := d.comp_hasDerivAt 0 hD
  have h0 : HasDerivAt (F ∘ fun t => (γ t).val) 0 0 := by
    refine (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [H] with t ht
    exact (e _).trans ht.2
  exact ⟨v, hv, hz, hd.unique h0, rfl⟩

lemma one_line (h : TransverseAt f g z) :
    Nat.card (nodalLines f z) ≤ 1 := by
  obtain ⟨A, B, a, b, H⟩ := h
  have sub : (nodalLines f z).Subsingleton := by
    intro L hL M hM
    obtain ⟨v, nv, hv, av, rfl⟩ := tangent_vector a hL
    obtain ⟨w, nw, hw, aw, rfl⟩ := tangent_vector a hM
    have bv : B v ≠ 0 := fun x => nv (H v hv av x)
    have bw : B w ≠ 0 := fun x => nw (H w hw aw x)
    have e : B w • v = B v • w := by
      apply sub_eq_zero.mp
      apply H
      · simp [inner_sub_right, inner_smul_right, hv, hw]
      · simp [av, aw]
      · simp [mul_comm]
    rw [←Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr bw) v, e,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr bv)]
  rw [Nat.card_coe_set_eq]
  exact (Set.ncard_le_one sub.finite).mpr sub

theorem transverse_lower (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] (H : ∀ z : SphereZero f g, TransverseAt f g z.val) :
    2 * n ≤ Nat.card (SphereZero f g) := by
  classical
  let : Fintype (SphereZero f g) := Fintype.ofFinite _
  rcases gichev_intrinsic hn hf hg with hi|⟨_, _, hb⟩
  · exact False.elim (hi.false)
  rw [finsum_eq_sum_of_fintype] at hb
  have b (z : SphereZero f g) : Nat.card (nodalLines f z.val) * Nat.card (nodalLines g z.val) ≤ 1 :=
    (Nat.mul_le_mul (one_line (H z)) (one_line (flip_trans (H z)))).trans (by decide)
  simpa [Nat.card_eq_fintype_card] using hb.trans (sum_le_sum (fun z _ => b z))
end ForgetDB.Harmonics.Signed.Gichev
