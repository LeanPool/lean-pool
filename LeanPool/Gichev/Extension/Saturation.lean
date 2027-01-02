/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.Rigidity

/-!
# Signs of local indices in the equality case
-/

@[expose] public section

/- Corollary 3.7. Every choice of chart, divided differences and isolating discs
   covered by the signed count works. The premise is the intrinsic equality. -/
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open Finset Angular.Cartesian
variable {n : ℕ} {f g : Form} {P : Type} [Fintype P]

theorem signed_saturation (a : P → ℤ) (w : P → ℝ) (q : P → ℤ)
    (hp : ∀ i, 0 < q i) (ha : ∀ i, |a i| ≤ q i)
    (hc : ∑ i, q i ≤ count w a) :
    ∀ i, |a i| = q i ∧ 0 < w i * a i := by
  rw [count_eq] at hc
  have h (i : P) : assigned (w i) (a i) * a i ≤ q i := by
    rw [assigned_weight]
    split <;> have := ha i <;> have := abs_nonneg (a i) <;> omega
  intro i
  have he : assigned (w i) (a i) * a i = q i := by
    by_contra e
    exact (not_lt_of_ge hc) (sum_lt_sum (fun j _ => h j) ⟨i, mem_univ _, lt_of_le_of_ne (h i) e⟩)
  rw [assigned_weight] at he
  split at he
  · have := hp i
    have := abs_nonneg (a i)
    omega
  · rename_i h
    exact ⟨by omega, lt_of_not_ge h⟩

omit [Fintype P] in
theorem equality_signs (enumeration : Fintype P)
    (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (hi : NoRealInfinity f g) (D : Chart P n f g)
    (he : (∑ᶠ z : SphereZero f g,
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) = 2 * n) :
    ∀ i, |D.degree i| = (Nat.gcd (orderAt (D.center i) f) (orderAt (D.center i) g) : ℤ)
      ∧ 0 < D.moment i * D.degree i := by
  let := enumeration
  let e := D.liftEquiv hf.1 hg.1 hi
  let : Fintype (SphereZero f g) := Fintype.ofEquiv _ e
  obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
  let k := fun i => Nat.gcd (orderAt (D.center i) f) (orderAt (D.center i) g)
  let L := fun z : SphereZero f g =>
    Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))
  have lift (i : P) (j : Bool) : L (e (i, j)) = k i := by
    let z := e (i, j)
    change L z = _
    dsimp only [L]
    rw [(line_count hf hfn z.property.1).2, (line_count hg hgn z.property.2).2,
        (branches_order hf hfn z.property.1).2, (branches_order hg hgn z.property.2).2,
        local_eq hf hfn (hi z), local_eq hg hgn (hi z)]
    change Nat.gcd (orderAt (pointOf (liftPoint (D.center i) j)) f)
      (orderAt (pointOf (liftPoint (D.center i) j)) g) = _
    rw [pointOf_lift]
  have hs := lift_sum e (fun i => (k i : ℤ)) (fun z => (L z : ℤ))
    (fun i j => by rw [lift])
  rw [finsum_eq_sum_of_fintype] at he
  change (∑ z, L z) = 2 * n at he
  have hs' : ∑ z, (L z : ℤ) = 2 * (n : ℤ) := by exact_mod_cast he
  have lo := (signed_bound hn hf hg hi D).1
  refine signed_saturation D.degree D.moment (fun i => (k i : ℤ)) ?_
    (fun i => degree_gcd D i hf hg hfn hgn) (by omega)
  intro i
  rw [←lift i true]
  let z := e (i, true)
  change 0 < (L z : ℤ)
  dsimp only [L]
  rw [(line_count hf hfn z.property.1).2, (branches_order hf hfn z.property.1).2]
  exact_mod_cast Nat.gcd_pos_of_pos_left _ (order_range hf hfn z.property.1).1

end ForgetDB.Harmonics.Signed.Gichev
end
