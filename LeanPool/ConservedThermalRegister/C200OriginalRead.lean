/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CertifiedInner

/-! # Hard decisions use only exported global charges and recover all unflagged blocks -/

@[expose] public section

namespace C200.Coding
open C200.Entropy.Pulse C200.Physical U3 Finset Real
open scoped ENNReal
noncomputable section

/-- Inclusive-start contiguous window embedding. -/
def segment (d a L : ℕ) (h : a + L ≤ d) : Fin L ↪ Fin d
    where
  toFun i := ⟨a + i.val, by omega⟩
  inj' i j e := by apply Fin.ext; have := congrArg Fin.val e; dsimp at this; omega

/-- Observable bundle computed from the exported cyclic charge in each read
using only the original public binary address and the chosen segment. -/
def exportWindow {k d : ℕ} (a L : ℕ) (h : a + L ≤ d) (y : Fin (k + 1) → G d) : Bundle L k :=
  fun j => addr (fun i => (C200.Entropy.Pulse.addressEquiv d).symm (y j) (segment d a L h i))

/-- Exact signed command-plus-thermal shift on the full experiment. -/
def exportCharge {R k d : ℕ} (blank : Fin R) (read : Fin (k + 1) → Fin R) (cmd : Fin d → Bool)
    (x : Fin d → Fin R → ℤ) := fun j => Q (fun i => bit (cmd i) + (x i blank - x i (read j)))

/-- Raw local certificate input, never observed by the hard decoder. -/
def windowNoise {R k d : ℕ} (a L : ℕ) (h : a + L ≤ d) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (x : Fin d → Fin R → ℤ) : Bundle L k := fun j =>
  Q (fun i => x (segment d a L h i) blank - x (segment d a L h i) (read j))

/-- The exceptional original global rotor event defined without any assumed
distribution on boundary carries or emitted blocks. -/
def escaped {R d : ℕ} (x : Fin d → Fin R → ℤ) : Prop :=
  ∃ (m : ℕ) (e : Fin m ↪ Fin d) (cmd : Fin d → Bool) (l r : Fin R),
    let c := (normalize m (commandDigits e cmd l r x) (0, 0)).2
    (d : ℝ) ^ 2 < |(c.1 : ℝ)| ∨ (d : ℝ) ^ 2 < |(c.2 : ℝ)|

/-- The actual hard index on the observed contiguous part of the K global
exports recovers an unflagged word whenever the one common carry exception is absent. -/
theorem observed_good {R k d m : ℕ} (a L : ℕ) (fit : a + L ≤ d) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (cmd : Fin d → Bool) (x : Fin d → Fin R → ℤ)
    (nos : ¬escaped x) (c : Fin m → G L) (A : Side L k → Finset (G L)) (i : Fin m)
    (sent : addr (cmd ∘ segment d a L fit) = c i) :
    let H := vectorWindow k (d ^ 2) (weightAt L L) (weightAt L (L - 1))
    ¬rawBad c A H i (windowNoise a L fit blank read x) →
      hardIndex c A H (exportWindow a L fit (exportCharge blank read cmd x)) = some i :=
  by
  intro H good
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le fit
  let d := a + L + b
  let hi := segment d (a + L) b (le_refl d)
  let v := windowNoise a L fit blank read x
  let carr := fun j : Fin (k + 1) =>
    (normalize b (fun i => bit (cmd (hi i)) + (x (hi i) blank - x (hi i) (read j))) (0, 0)).2
  let h := fun j => residual L L (carr j)
  have phys : exportWindow a L fit (exportCharge blank read cmd x) = diagonal (c i) + v + h :=
    by rw [← sent]; exact observed_block_form a L b k R blank read cmd x
  have shift : h ∈ H := by
    apply bounded_native_shift; intro j
    have eq :
      commandDigits hi cmd blank (read j) x = fun i =>
        bit (cmd (hi i)) + (x (hi i) blank - x (hi i) (read j)) :=
      by funext i; unfold commandDigits; abel
    have bounds : ¬((d : ℝ) ^ 2 < |((carr j).1 : ℝ)| ∨ (d : ℝ) ^ 2 < |((carr j).2 : ℝ)|) := by
      intro z; apply nos; refine ⟨b, hi, cmd, blank, read j, ?_⟩; rwa [eq]
    push Not at bounds
    have e1 := abs_le.mp bounds.1
    have e2 := abs_le.mp bounds.2
    rw [Finset.mem_Icc, Finset.mem_Icc]
    exact_mod_cast And.intro e1 e2
  rw [phys]
  have g := not_or.mp good
  exact
    hardIndex_good _ _ _ _ _
      (unique_accept c A H shift i (by simpa using g.1) (fun z ne hit => g.2 ⟨z, ne, hit⟩))

end
end C200.Coding
