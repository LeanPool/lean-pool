/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.JointStart

/-!
# A harmonic direction avoiding finitely many constraints
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset
open ForgetDB.Harmonics ForgetDB.Harmonics.Signed
open ForgetDB.Harmonics.Angular Cartesian

variable {n : ℕ} {u v : Form} {A : Submodule ℝ Form}

lemma line_harmonic (hu : Harmonic n u) (hv : Harmonic n v) (t : ℝ) :
    Harmonic n (u + t • v) := by
  rw [MvPolynomial.smul_eq_C_mul]
  refine ⟨hu.1.add (hv.1.C_mul _), ?_⟩
  have a : lap u = 0 := hu.2
  have b : lap v = 0 := hv.2
  change lap _ = 0
  rw [lap_add, lap_linear, a, b, mul_zero, add_zero]

lemma misses (h : u ∉ A ∨ v ∉ A) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u + t • v ∉ A := by
  by_cases ex : ∃ t : ℝ, t ≠ 0 ∧ u + t • v ∈ A
  case neg =>
    exact (show ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 from self_mem_nhdsWithin).mono
      fun t ht hp => ex ⟨t, ht, hp⟩
  obtain ⟨a, ha, hm⟩ := ex
  have away : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ a :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_ne ha.symm
  filter_upwards [away] with t ht he
  have hv : v ∈ A := by
    have H := A.smul_mem (t - a)⁻¹ (A.sub_mem he hm)
    rw [add_sub_add_left_eq_sub, ←sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr ht)] at H
    exact H
  have hu : u ∈ A := by simpa using A.sub_mem hm (A.smul_mem a hv)
  exact h.elim (fun ne => ne hu) (fun ne => ne hv)

lemma direction (n : ℕ) (S : Finset (Submodule ℝ Form))
    (ok : ∀ A ∈ S, ∃ p, Harmonic n p ∧ p ∉ A) :
    ∃ p, Harmonic n p ∧ ∀ A ∈ S, p ∉ A := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, ⟨MvPolynomial.isHomogeneous_zero .., by simp⟩, by simp⟩
  | @insert A S _ ih =>
    obtain ⟨u, hu, heu⟩ := ih (fun B hB => ok B (mem_insert_of_mem hB))
    obtain ⟨v, hv, hev⟩ := ok A (mem_insert_self ..)
    have H : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ B ∈ insert A S, u + t • v ∉ B := by
      refine (eventually_all_finset _).mpr fun B hB => misses ?_
      rcases mem_insert.mp hB with rfl|hB
      · exact Or.inr hev
      exact Or.inl (heu B hB)
    obtain ⟨t, ht⟩ := H.exists
    exact ⟨_, line_harmonic hu hv t, ht⟩

end SplitRoots.Joint
end
