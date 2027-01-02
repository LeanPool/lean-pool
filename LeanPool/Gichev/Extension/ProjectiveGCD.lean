/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.ProjectiveLifts

/-!
# The gcd bound and equality at a single projective point
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Projective
open Filter Topology
open scoped ContDiff
variable {n : ℕ} {f g : Form}

open Angular.Cartesian
open Angular (Coeff)

/-- Gcd of the two nodal line counts at a representative of a projective zero. -/
def weight (p : Zeros f g) : ℕ :=
  Nat.gcd (Nat.card (nodalLines f (representative p).val))
    (Nat.card (nodalLines g (representative p).val))

lemma well_defined (hf : Harmonic n f) (hg : Harmonic n g) (hn : Even n)
    (p : Zeros f g) (z : Sphere) (hz : z ∈ p.val) :
    Nat.gcd (Nat.card (nodalLines f z)) (Nat.card (nodalLines g z)) = weight p := by
  rw [← rep_point p] at hz
  rcases hz with h|h
  · rw [h]; rfl
  · rw [h, same_lines hf hn, same_lines hg hn]; rfl

theorem projective_gcd (hn : 0 < n) (he : Even n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (Zeros f g)] : n ≤ ∑ᶠ p : Zeros f g, weight p := by
  classical
  let e := twoLifts hf hg he
  let : Fintype (Zeros f g) := Fintype.ofFinite _
  let : Fintype (SphereZero f g) := Fintype.ofEquiv _ e
  have H := sphere_gcd hn hf hg
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e] at H
  have a (b : Zeros f g × Bool) : Nat.gcd (Nat.card (nodalLines f (e b).val))
      (Nat.card (nodalLines g (e b).val)) = weight b.1 := by
    apply well_defined hf hg he
    rw [← projected hf hg he b]
    exact Or.inl rfl
  simp_rw [a] at H
  rw [Fintype.sum_prod_type] at H
  simp only [Fintype.univ_bool, Finset.sum_const, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_singleton, Nat.reduceAdd,
    Nat.nsmul_eq_mul] at H
  rw [← Finset.mul_sum] at H
  rw [finsum_eq_sum_of_fintype]
  omega

theorem one_iff (hn : 0 < n) (he : Even n) (hf : Harmonic n f) (hg : Harmonic n g) :
    Nat.card (Zeros f g) = 1 ↔
      ∃ (p : Sphere) (a b : Coeff), Angular.det a b ≠ 0 ∧
        Law.inFrame frames p f = solid n a ∧ Law.inFrame frames p g = solid n b := by
  rw [← two_zeros_iff hn hf hg, twice hf hg he]
  omega

end ForgetDB.Harmonics.Signed.Gichev.Projective
end
