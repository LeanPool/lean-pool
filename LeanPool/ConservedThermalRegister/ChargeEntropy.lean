/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.NativeSpectrum

/-! # Shannon entropy of the original C200 finite group, not of an auxiliary law -/

@[expose] public section

namespace C200.Entropy.Pulse
open Polynomial C200.Entropy

/-- Reversible coordinate map between exposed words and their full binary digit vectors. -/
def bitEquiv : (n : ℕ) → Word n ≃ (Fin n → Bool)
  | 0 => { toFun := fun _ i => i.elim0, invFun := fun _ => (),
           left_inv := fun w => by cases w; rfl, right_inv := fun _ => Subsingleton.elim _ _ }
  | n + 1 => ((Equiv.refl Bool).prodCongr (bitEquiv n)).trans (Fin.consEquiv (fun _ => Bool))

theorem bitEquiv_apply {n : ℕ} (w : Word n) (j : Fin n) : bitEquiv n w j = bitAt w j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rcases w with ⟨b, w⟩
    refine Fin.cases rfl (fun i => ?_) j
    exact ih w i

private theorem wordSum_vec (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    wordSum n (fun w => f (bitEquiv n w)) = ∑ b, f b := by
  induction n with
  | zero =>
    simp only [wordSum, bitEquiv, Finset.univ_unique, Finset.sum_singleton]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, wordSum]
    change wordSum n (fun w => f (Fin.cons false (bitEquiv n w))) +
      wordSum n (fun w => f (Fin.cons true (bitEquiv n w))) = _
    rw [ih (fun b => f (Fin.cons false b)), ih (fun b => f (Fin.cons true b))]
    simp [Fin.consEquiv, add_comm]

private theorem csum_vec (n : ℕ) (f : (Fin n → Bool) → ℂ) :
    csum n (fun w => f (bitEquiv n w)) = ∑ b, f b := by
  induction n with
  | zero =>
    simp only [csum, bitEquiv, Finset.univ_unique, Finset.sum_singleton]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, csum]
    change csum n (fun w => f (Fin.cons false (bitEquiv n w))) +
      csum n (fun w => f (Fin.cons true (bitEquiv n w))) = _
    rw [ih (fun b => f (Fin.cons false b)), ih (fun b => f (Fin.cons true b))]
    simp [Fin.consEquiv, add_comm]

/-- Reverse the exposure direction and then take the genuine dyadic address. -/
noncomputable def reverseAddr (n : ℕ) : (Fin n → Bool) ≃ U3.G n :=
  (Fin.revPerm.arrowCongr (Equiv.refl Bool)).trans (addressEquiv n)

private theorem reverse_word_eq {n : ℕ} (w : Word n) :
    reverseAddr n (bitEquiv n w) = U3.Q (nativeBits w) := by
  change U3.Q _ = _
  congr 1; funext j; exact congrArg U3.bit (bitEquiv_apply w j.rev)

private theorem mass_sum_eq {n : ℕ} (f : U3.G n → ℝ) :
    wordSum n (fun w => f (U3.Q (nativeBits w))) = ∑ g, f g := by
  have h := wordSum_vec n (fun v => f (reverseAddr n v))
  simpa only [reverse_word_eq, Equiv.sum_comp] using h

private theorem c_mass_sum_eq {n : ℕ} (f : U3.G n → ℂ) :
    csum n (fun w => f (U3.Q (nativeBits w))) = ∑ g, f g := by
  have h := csum_vec n (fun v => f (reverseAddr n v))
  simpa only [reverse_word_eq, Equiv.sum_comp] using h

/-- The squared native Fourier means of all translates are controlled by nine times the
actual finite dyadic charge law's relative entropy to uniform (natural logarithms). -/
theorem native_entropy_budget {n : ℕ} (P : U3.G n → ℝ) (nonneg : ∀ g, 0 ≤ P g) (norm : ∑ g, P g = 1)
    (p : Polynomial ℤ) (one : p.coeff 0 = 1) :
    ∑ i : Fin n, ‖∑ g, (P g : ℂ) * groupChar (X ^ i.rev.val * p).coeff g‖ ^ 2 ≤
      9 * (n * Real.log 2 + ∑ g, P g * Real.log (P g)) := by
  let W : Word n → ℝ := fun w => P (U3.Q (nativeBits (n := n) w))
  have hw : wordSum n W = 1 := (mass_sum_eq P).trans norm
  have b := translated_character_entropy_budget W (fun w => nonneg _) hw (fun _ => 1) (by simp)
    (pulseMatrix p) (fun i j => (pulseMatrix_norm p i j).le)
  have he (i : Fin n) : csum n (fun w => (W w : ℂ) * pulseObs (fun _ => 1) (pulseMatrix p) w i) =
                         ∑ g, (P g : ℂ) * groupChar (X ^ i.rev.val * p).coeff g := by
    let f : U3.G n → ℂ := fun g => (P g : ℂ) * groupChar (n := n) (X ^ i.rev.val * p).coeff g
    trans csum n (fun w => f (U3.Q (nativeBits (n := n) w)))
    · apply congrArg (csum n); funext w; dsimp [f, W]
      exact congrArg (fun z : ℂ => (P (U3.Q (nativeBits (n := n) w)) : ℂ) * z)
        (native_char_observable p one w i).symm
    · exact c_mass_sum_eq (n := n) f
  simp_rw [he] at b
  simpa only [W, mass_sum_eq (fun g => P g * Real.log (P g))] using b

end C200.Entropy.Pulse
