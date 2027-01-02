/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.Rigidity

/-!
# The common zero theorem with gcd and product weights
-/

@[expose] public section

/-! A single statement of the strengthened Gichev bound.
The theorem supplies the finiteness and positivity facts needed to compare
the two weights. The infinite case is explicit. No transversality is assumed.
-/
namespace ForgetDB.Harmonics.Signed.Gichev

/-- Count tangent lines of smooth regular zero arcs through a point. -/
private theorem valid_count {n : ℕ} {f : Form} {z : Sphere} (hf : Harmonic n f)
    (hne : f ≠ 0) (hz : value f z = 0) :
    (nodalLines f z).Finite ∧ 0 < Nat.card (nodalLines f z) ∧ Nat.card (nodalLines f z) ≤ n := by
  refine ⟨(line_count hf hne hz).1, ?_⟩
  rw [(line_count hf hne hz).2, (branches_order hf hne hz).2]
  exact order_range hf hne hz

/-- Gichev's product bound and the stronger gcd bound, with all side conditions
on the point and branch counts included in the conclusion. -/
theorem gichev_complete {n : ℕ} {f g : Form} (hn : 0 < n)
    (hf : Harmonic n f) (hg : Harmonic n g) :
    Infinite (SphereZero f g) ∨
    (Finite (SphereZero f g) ∧
     (∀ z : SphereZero f g,
       ((nodalLines f z.val).Finite ∧ 0 < Nat.card (nodalLines f z.val) ∧
           Nat.card (nodalLines f z.val) ≤ n) ∧
       ((nodalLines g z.val).Finite ∧ 0 < Nat.card (nodalLines g z.val) ∧
           Nat.card (nodalLines g z.val) ≤ n)) ∧
     (2 * n ≤ ∑ᶠ z : SphereZero f g, Nat.gcd
       (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) ∧
     ((∑ᶠ z : SphereZero f g, Nat.gcd
       (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) ≤
       ∑ᶠ z : SphereZero f g, Nat.card (nodalLines f z.val) * Nat.card (nodalLines g z.val)) ∧
     (2 * n ≤ ∑ᶠ z : SphereZero f g,
       Nat.card (nodalLines f z.val) * Nat.card (nodalLines g z.val))) := by
  classical
  rcases finite_or_infinite (SphereZero f g) with h | h
  · let : Fintype (SphereZero f g) := Fintype.ofFinite _
    obtain ⟨hnf, hng, _⟩ := harmonic_coprime hf hg hn
    have H := sphere_gcd hn hf hg
    refine Or.inr ⟨h, fun z => ⟨valid_count hf hnf z.property.1,
      valid_count hg hng z.property.2⟩, H, ?_⟩
    suffices hle : (∑ᶠ z : SphereZero f g, Nat.gcd
        (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) ≤
        ∑ᶠ z : SphereZero f g, Nat.card (nodalLines f z.val) * Nat.card (nodalLines g z.val) from
      ⟨hle, H.trans hle⟩
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    apply Finset.sum_le_sum
    intro z _
    have hk := (valid_count hf hnf z.property.1).2.1
    have hl := (valid_count hg hng z.property.2).2.1
    exact (Nat.le_of_dvd hk (Nat.gcd_dvd_left _ _)).trans (Nat.le_mul_of_pos_right _ hl)
  · exact Or.inl h

end ForgetDB.Harmonics.Signed.Gichev
