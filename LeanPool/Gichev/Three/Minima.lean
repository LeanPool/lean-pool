/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Extrema
public import LeanPool.Gichev.Three.Equal
public import LeanPool.Gichev.Three.Antipodal
public import LeanPool.Gichev.Arcs.Rigidity

/-!
# Bounds on distinct common points
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open Finset
variable {n : ℕ} {f g : Form}

/-- Cardinality here counts distinct points. This bound works for
singular systems too, and the sectoral harmonics attain it. -/
theorem equal_points (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] : 2 ≤ Nat.card (SphereZero f g) := by
  classical
  let : Fintype (SphereZero f g) := Fintype.ofFinite _
  obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
  have H := sphere_gcd hn hf hg
  rw [finsum_eq_sum_of_fintype] at H
  have B (z : SphereZero f g) :
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) ≤ n := by
    rw [(line_count hf hfn z.property.1).2, (branches_order hf hfn z.property.1).2]
    have hb := order_range hf hfn z.property.1
    exact (Nat.le_of_dvd hb.1 (Nat.gcd_dvd_left _ _)).trans hb.2
  have he := H.trans (Finset.sum_le_sum (fun z _ => B z))
  rw [sum_const, card_univ, smul_eq_mul] at he
  rw [Nat.card_eq_fintype_card]
  exact Nat.le_of_mul_le_mul_right he hn
end ForgetDB.Harmonics.Signed.Gichev

namespace SplitRoots
theorem unequal_minima {n m : ℕ} (h : n ≠ m) :
    (Odd n → Odd m → ∀ f g, Represents n f → Represents m g →
      ∃ x y t, Unit3 x y t ∧ f x y t = 0 ∧ g x y t = 0 ∧
        f (-x) (-y) (-t) = 0 ∧ g (-x) (-y) (-t) = 0) ∧
    ∃ f g, Represents n f ∧ Represents m g ∧ exactPair f g (Odd n ∧ Odd m) :=
  ⟨fun a b _ _ => must_meet a b, realize_unequal h⟩
end SplitRoots
