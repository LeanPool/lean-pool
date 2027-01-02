/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Simultaneous

/-!
# Realizing pairwise minima in a family of spherical harmonics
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

lemma span_at_full {a : Set ι} (h : a.ncard = 2 * n + 1)
    (H : ∀ i ∈ a, Harmonic n (p i)) (L : LinearIndepOn ℝ p a) :
    ∀ q, Harmonic n q → q ∈ Submodule.span ℝ (p '' a) := by
  classical
  let : Fintype a := (Set.toFinite a).fintype
  let W := Submodule.span ℝ (Set.range (basisForm (n:=n)))
  let : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have incl (q : Form) (hq : Harmonic n q) : q ∈ W := by
    obtain ⟨v, rfl⟩ := basis_span hq
    exact W.sum_mem fun j _ => W.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  have sub : Submodule.span ℝ (p '' a) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact incl _ (H i hi)
  have eq : Submodule.span ℝ (p '' a) = W := by
    refine Submodule.eq_of_le_of_finrank_le sub ?_
    unfold W
    rw [Set.image_eq_range, finrank_span_eq_card L.linearIndependent, Set.fintypeCard_eq_ncard,
      h, finrank_span_eq_card (ortho_independent n)]
    simp [Index, mul_comm]
  rw [eq]
  exact incl

theorem full_list (d : ι → ℕ) (h : ∀ i, 0 < d i) :
    ∃ p : ι → Form, (∀ i, Harmonic (d i) (p i)) ∧ (∀ i, RegularNodal (p i)) ∧
      (∀ i j, i ≠ j → GoodPair (minimum (d i) (d j)) (p i) (p j)) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        ∀ z, value (p i) z = 0 → value (p j) z = 0 → value (p k) z ≠ 0) ∧
      (∀ n, {i | d i = n}.ncard ≤ 2 * n + 1 → LinearIndepOn ℝ p {i | d i = n}) ∧
      (∀ n, {i | d i = n}.ncard = 2 * n + 1 →
        ∀ q, Harmonic n q → q ∈ Submodule.span ℝ (p '' {i | d i = n})) := by
  obtain ⟨p, f, B, H, L⟩ := for_all d h
  refine ⟨p, fun i => (B.reps i).1, nodal B, fun _ _ he => good_pairs B he, H, L, ?_⟩
  intro n hn
  apply span_at_full hn _ (L n hn.le)
  intro i hi
  rw [←show d i = n from hi]
  exact (B.reps i).1

end SplitRoots.Joint
end
