/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.SmoothMin

/-!
# Coordinate descriptions of transversality on the sphere
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open ForgetDB.Harmonics ForgetDB.Harmonics.Signed ForgetDB.Harmonics.Signed.Gichev
open Finset
/-- Evaluate a function of three real coordinates on a vector in Euclidean space. -/
def ambient (f : V) (x : Space) := f (x 0) (x 1) (x 2)

lemma witnessed {n : ℕ} {f : V} (h : SplitRoots.Represents n f) :
    ∃ p : Form, Harmonic n p ∧ ∀ z : Sphere, value p z = ambient f z.val := by
  obtain ⟨p, hp, H⟩ := h
  refine ⟨p, hp, fun z => ?_⟩
  have E : EuclideanSpace.equiv (Fin 3) ℝ z.val = ![z.val 0, z.val 1, z.val 2] := by
    funext i;fin_cases i <;> rfl
  rw [value, E]
  exact H _ _ _ (Angular.Cartesian.unit_coordinates z)

lemma trace_of {f : V} {z : Space} (df : Differentiable ℝ (ambient f))
    (v : Space) (h : fderiv ℝ (ambient f) z v = 0) :
    HasDerivAt (Trace f (z 0) (z 1) (z 2) (v 0) (v 1) (v 2)) 0 0 := by
  have A : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)
  have D : HasFDerivAt (ambient f) (fderiv ℝ (ambient f) z)
      ((fun t : ℝ => z + t • v) 0) := by simpa using (df z).hasFDerivAt
  have E := D.comp_hasDerivAt 0 A
  rw [h] at E
  exact E

lemma tr_at {f g : V} {p q : Form} (df : Differentiable ℝ (ambient f))
    (dg : Differentiable ℝ (ambient g)) (a : ∀ z : Sphere, value p z = ambient f z.val)
    (b : ∀ z : Sphere, value q z = ambient g z.val)
    (z : Sphere) (h : Regular f g (z.val 0) (z.val 1) (z.val 2)) :
    TransverseAt p q z := by
  refine ⟨_, _, ⟨_, fun w => (a w).symm, (df z.val).hasFDerivAt⟩,
    ⟨_, fun w => (b w).symm, (dg z.val).hasFDerivAt⟩, ?_⟩
  intro v hv A B
  have H : z.val 0 * v 0 + z.val 1 * v 1 + z.val 2 * v 2 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hv
    simpa only [Real.inner_apply] using hv
  obtain ⟨x, y, t⟩ := h _ _ _ H (trace_of df v A) (trace_of dg v B)
  ext i;fin_cases i
  · exact x
  · exact y
  exact t

@[fun_prop] lemma eval_smooth (p : Polynomial ℝ) {t : Space → ℝ} (h : Differentiable ℝ t) :
    Differentiable ℝ (fun x => p.eval (t x)) := p.differentiable.comp h
@[fun_prop] lemma coordinate_smooth (i : Fin 3) :
    Differentiable ℝ (fun x : Space => x i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiable

lemma smooth_F (n : ℕ) (e c : ℝ) : Differentiable ℝ (ambient (F n e c)) := by
  unfold ambient F deform twist quad;fun_prop

/-- The Cartesian coordinates of a sphere point as an ordered triple. -/
def triple (z : Sphere) := (z.val 0, z.val 1, z.val 2)
lemma triple_inj : Function.Injective triple := by
  intro z w e
  simp only [triple, Prod.mk.injEq] at e
  apply Subtype.ext;ext i;fin_cases i
  · exact e.1
  · exact e.2.1
  exact e.2.2
lemma triples {x y t : ℝ} (h : Unit3 x y t) : ∃ z, triple z = (x, y, t) := by
  let s : Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, t]
  have hs : s ∈ Metric.sphere (0 : Space) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have eq : ‖s‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three];exact h
    nlinarith [norm_nonneg s]
  exact ⟨⟨s, hs⟩, rfl⟩

lemma sites {p q : Form} {f g : V} (a : ∀ z : Sphere, value p z = ambient f z.val)
    (b : ∀ z : Sphere, value q z = ambient g z.val) {S : Finset (ℝ × ℝ × ℝ)}
    (H : ∀ w, w ∈ S ↔ PairSet f g w) :
    Finite (SphereZero p q) ∧ Nat.card (SphereZero p q) = S.card := by
  let e (z : SphereZero p q) : S := ⟨triple z.val, (H _).mpr ⟨Angular.Cartesian.unit_coordinates _,
     (a _).symm.trans z.property.1, (b _).symm.trans z.property.2⟩⟩
  have he : Function.Bijective e := by
    constructor
    · exact fun _ _ h => Subtype.ext (triple_inj (congrArg Subtype.val h))
    rintro ⟨⟨x, y, t⟩, hz⟩
    obtain ⟨hu, hf, hg⟩ := (H _).mp hz
    obtain ⟨z, ht⟩ := triples hu
    have group : PairSet f g (triple z) := by rw [ht];exact ⟨hu, hf, hg⟩
    exact ⟨⟨z, (a _).trans group.2.1, (b _).trans group.2.2⟩, Subtype.ext ht⟩
  exact ⟨Finite.of_injective _ he.1, (Nat.card_congr (Equiv.ofBijective e he)).trans
    (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])⟩
end SplitRoots
