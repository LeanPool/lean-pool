/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.RealPair

/-!
# Choosing an additional harmonic outside the exceptional set
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset
open ForgetDB.Harmonics ForgetDB.Harmonics.Signed
open ForgetDB.Harmonics.Angular Cartesian
open ForgetDB.Harmonics.Signed.Gichev
variable {ι : Type} [Finite ι] {d : ι → ℕ} {p q : ι → Form} {f : ι → V}
    {n : ℕ} {s : Finset ι} {i j k : ι}

lemma exceptional_set (B : Basic d p f) :
    ∃ Z : Finset Sphere, ∀ i j, i ≠ j → ∀ z, value (p i) z = 0 →
      value (p j) z = 0 → z ∈ Z := by
  classical
  let pairs := {w : ι × ι // w.1 ≠ w.2}
  let roots (w : pairs) := SphereZero (p w.val.1) (p w.val.2)
  have : ∀ w, Finite (roots w) := fun w => (good_pairs B w.property).1
  let points : (Σ w : pairs, roots w) → Sphere := fun w => w.2.val
  exact ⟨(Set.finite_range points).toFinset, fun i j ne z a b =>
    (Set.Finite.mem_toFinset (Set.finite_range points)).mpr ⟨⟨⟨(i, j), ne⟩, ⟨z, a, b⟩⟩, rfl⟩⟩

lemma can_miss (hn : 0 < n) (z : Sphere) : ∃ q, Harmonic n q ∧ q ∉ atPoint z := by
  obtain ⟨q, hq, h⟩ := avoid_site n hn (triple z) (unit_coordinates z)
  refine ⟨q, hq, fun a => h ?_⟩
  have H := (vanish_iff z q).mp a
  rw [term] at H
  exact H

lemma move_one (B : Basic d p f) (hi : 0 < d i) (A : Set Form)
    (hf : A.Finite) (hs : A.ncard < 2 * d i + 1) (Z : Finset Sphere) :
    ∃ q g, Basic d q g ∧ (∀ j, j ≠ i → q j = p j) ∧ q i ∉ Submodule.span ℝ A ∧
      ∀ z ∈ Z, value (q i) z ≠ 0 := by
  classical
  let T := insert (Submodule.span ℝ A) (Z.image atPoint)
  have ok : ∀ M ∈ T, ∃ r, Harmonic (d i) r ∧ r ∉ M := by
    intro M h
    rcases mem_insert.mp h with rfl|e
    · exact enough _ A hf hs
    obtain ⟨z, _, rfl⟩ := mem_image.mp e
    exact can_miss hi z
  obtain ⟨r, hr, avoid⟩ := direction (d i) T ok
  let v : ι → Form := fun j => if j = i then r else 0
  have hv : ∀ j, Harmonic (d j) (v j) := by
    intro j
    by_cases h : j = i
    · subst j; simpa [v] using hr
    rw [show v j = 0 by simp [v, h]]
    exact ⟨MvPolynomial.isHomogeneous_zero .., by simp⟩
  have Ha : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ M ∈ T, blend p v t i ∉ M := by
    refine (eventually_all_finset T).mpr fun M hM => ?_
    have a : v i ∉ M := by simpa [v] using avoid M hM
    exact misses (Or.inr a)
  obtain ⟨e, Hb, Hm⟩ := ((shift B hv).and Ha).exists
  refine ⟨_, _, Hb, ?_, Hm _ (mem_insert_self ..), ?_⟩
  · intro j hj; simp [blend, v, hj]
  intro z hz h
  exact Hm _ (mem_insert_of_mem (mem_image_of_mem atPoint hz)) ((vanish_iff ..).mpr h)

end SplitRoots.Joint
end
