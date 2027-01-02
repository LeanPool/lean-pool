/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.ELKFormula

/-!
# Regularizing a functional while preserving positivity
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division
variable {n k m : ℕ} {f g h p : Form} {a b : ℝ}
variable {F G : Form} {P : Type} [Finite P] (D : Chart P n f g)
/-- A small change of functional preserves a whole positive test space.
The perturbation direction has nondegenerate pairing. -/
theorem regularize (B : Lift n (top n) f g) (K : ProductData B h F G)
    (M : Interpolation D) (L U : Dual ℝ (SpaceA n)) (hu : Function.Injective (form K U))
    (hs : ∀ i, sgn (L (M.B 0 (D.center i))) = assigned (D.moment i) (D.degree i))
    (hp : ∀ x, x ≠ 0 → 0 < L (M.square 0 x)) :
    ∃ V : Dual ℝ (SpaceA n), Function.Injective (form K V) ∧
      (∀ i, sgn (V (M.B 0 (D.center i))) = assigned (D.moment i) (D.degree i)) ∧
      ∀ x, x ≠ 0 → 0 < V (M.square 0 x) := by
  let := Fintype.ofFinite P
  let Q (t : ℝ) (x : Test n) := L (M.square 0 x) + t * U (M.square 0 x)
  have hc : Continuous (fun z : ℝ × Test n => Q z.1 z.2) := by
    have hc' : Continuous (fun z : ℝ × Test n => M.square 0 z.2) :=
      M.continuous_Q.comp (continuous_const.prodMk continuous_snd)
    exact (L.continuous_of_finiteDimensional.comp hc').add
      (continuous_fst.mul (U.continuous_of_finiteDimensional.comp hc'))
  have hsc (t c : ℝ) (x : Test n) : Q t (c • x) = c ^ 2 * Q t x := by
    have hq : M.square 0 (c • x) = c ^ 2 • M.square 0 x := by
      rw [Interpolation.square, map_smul, smul_eq_C_mul, mul_pow, ← map_pow,
        ← smul_eq_C_mul, map_smul]
      rfl
    simp only [Q, hq, map_smul, smul_eq_mul]
    ring
  have he := stable_positive 0 Q hc hsc (by simpa [Q] using hp)
  have hw : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i,
      sgn ((L + t • U) (M.B 0 (D.center i))) = assigned (D.moment i) (D.degree i) := by
    apply eventually_all.mpr
    intro i
    let x := M.B 0 (D.center i)
    have h0 : L x ≠ 0 := by
      apply mt (fun (h0 : L x = 0) => show sgn (L x) = 0 by simp [h0, sgn])
      exact (hs i).trans_ne (assigned_ne _ _)
    have hi := sgn_locally (a:=(0 : ℝ)) (f:=fun t => L x + t * U x)
      (by fun_prop) (by simpa using h0)
    filter_upwards [hi] with t ht
    exact ht.trans (by simpa [x] using hs i)
  obtain ⟨t, ht, ht', ht''⟩ := ((generic_form K L U hu).and
    ((hw.and he).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨L + t • U, ht, ht', ht''⟩

end ForgetDB.Harmonics.Signed.Gichev.ELK
