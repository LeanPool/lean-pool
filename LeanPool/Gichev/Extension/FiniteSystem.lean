/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Adjoin

/-!
# Simultaneous perturbation of finitely many systems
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

theorem finite_system (d : ι → ℕ) (h : ∀ i, 0 < d i) (s : Finset ι) :
    ∃ p f, Basic d p f ∧ NoTriple p s ∧ Free d p s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p, f, G⟩ := starting d
    refine ⟨_, _, G, ?_, ?_⟩
    · simp [NoTriple]
    intro n _
    simp [block]
  | @insert i s hi ih =>
    obtain ⟨p, f, B, H, L⟩ := ih
    obtain ⟨Z, hZ⟩ := exceptional_set B
    obtain ⟨A, hf, hs, eq⟩ := to_avoid d p hi
    obtain ⟨q, g, G, e, avoid, regular⟩ := move_one B (h i) A hf hs Z
    refine ⟨q, g, G, add_clean hi H e ?_, add_free hi L e ?_⟩
    · exact fun j k ne z a b => regular z (hZ j k ne z a b)
    intro hn
    rw [←eq hn];exact avoid

theorem for_all (d : ι → ℕ) (h : ∀ i, 0 < d i) :
    ∃ p f, Basic d p f ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        ∀ z, value (p i) z = 0 → value (p j) z = 0 → value (p k) z ≠ 0) ∧
    (∀ n, {i | d i = n}.ncard ≤ 2 * n + 1 → LinearIndepOn ℝ p {i | d i = n}) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨p, f, G, H, L⟩ := finite_system d h univ
  refine ⟨p, f, G, fun i j k => H i (mem_univ _) j (mem_univ _) k (mem_univ _), ?_⟩
  intro n hn
  simpa only [block, mem_univ, true_and] using L n hn

end SplitRoots.Joint
end
