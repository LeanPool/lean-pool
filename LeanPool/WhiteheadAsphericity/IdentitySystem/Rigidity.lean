/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Colored

/-! From the boundary lemma to the one exceptional corner used in cap surgery. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams

variable {G : Type*} [Group G] {m : ℕ} {D V : Type}

private theorem return_exists [Finite D] (f : Equiv.Perm D) (d : D) :
    ∃ n : ℕ, (f ^ (n + 1)) d = d := by
  by_contra hn
  have hlt : ∀ a b : ℕ, a < b → (f ^ a) d ≠ (f ^ b) d := by
    intro a b hab he
    have hb : b = a + (b - a - 1 + 1) := by omega
    rw [hb, pow_add, Equiv.Perm.mul_apply] at he
    exact hn ⟨b - a - 1, ((f ^ a).injective he).symm⟩
  apply (Infinite.not_finite (α := ℕ))
  apply Finite.of_injective (fun n : ℕ => (f ^ n) d)
  intro a b he
  exact le_antisymm (le_of_not_gt (fun h => hlt b a h he.symm))
    (le_of_not_gt (fun h => hlt a b h he))

private theorem orbit_pow (f : Equiv.Perm D) (d : D) (n : ℕ) :
    orbit f d ((f ^ n) d) := by
  induction n with
  | zero => exact (orbit f).refl d
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (orbit f).trans' ih (Relation.EqvGen.rel _ _ rfl)

/-- Telescope along a segment whose steps avoid the exceptional dart. -/
theorem Ribbon.walk_avoiding (r : Ribbon G m D) (u : D → G) (q : D)
    (hu : ∀ d, d ≠ q → r.coeff (r.θ d) = u d * (u (r.face d))⁻¹)
    (d : D) (n : ℕ) (havoid : ∀ k : ℕ, k < n → (r.face ^ k) d ≠ q) :
    r.walk d n = u d * (u ((r.face ^ n) d))⁻¹ := by
  induction n generalizing d with
  | zero => simp [walk]
  | succ n ih =>
    have hd : d ≠ q := havoid 0 (Nat.zero_lt_succ n)
    have ht (k : ℕ) (hk : k < n) : (r.face ^ k) (r.face d) ≠ q := by
      simpa only [pow_succ, Equiv.Perm.mul_apply] using havoid (k+1) (by omega)
    rw [walk, ih _ ht, hu d hd, pow_succ, Equiv.Perm.mul_apply, mul_assoc,
      inv_mul_cancel_left]

/-- All corner equations except one imply the last. The exceptional face
starts at the partner of the exceptional corner, not at the corner itself. -/
theorem ClosedDiagram.corner_rigidity [Finite D] [Finite V] {rows : Fin m → Row G m}
    (C : ClosedDiagram rows D V) (hb : Boundary rows)
    (hc : C.ribbon.Connected) (hp : C.ribbon.Planar) (u : D → G) (p : D)
    (hu : ∀ d, d ≠ p → C.ribbon.coeff d =
      u (C.ribbon.θ d) * (u (C.ribbon.σ d))⁻¹) :
    C.ribbon.coeff p = u (C.ribbon.θ p) * (u (C.ribbon.σ p))⁻¹ := by
  classical
  let := Fintype.ofFinite D
  let := Fintype.ofFinite V
  let r := C.ribbon
  let q := r.θ p
  have hq : r.θ q = p := r.involutive p
  have hstep : ∀ d, d ≠ q → r.coeff (r.θ d) = u d * (u (r.face d))⁻¹ := by
    intro d hd
    have hne : r.θ d ≠ p := fun h => hd (r.θ.injective (h.trans hq.symm))
    exact (hu _ hne).trans (by change u (r.θ (r.θ d)) * _ = _; rw [r.involutive]; rfl)
  have hface : r.TrivialAt q := by
    apply hb D V C hc hp q
    intro d hout n hn
    have ha (k : ℕ) (_ : k < n) : (r.face ^ k) d ≠ q := by
      intro he
      have h := orbit_pow r.face d k
      rw [he] at h
      exact hout ((orbit r.face).symm' h)
    change (r.face ^ n) d = d at hn
    change r.walk d n = 1
    rw [r.walk_avoiding u q hstep d n ha, hn, mul_inv_cancel]
  have hret := return_exists r.face q
  let n := Nat.find hret
  have hn : (r.face ^ (n+1)) q = q := Nat.find_spec hret
  have ha (k : ℕ) (hk : k < n) : (r.face ^ k) (r.face q) ≠ q := by
    simpa only [pow_succ, Equiv.Perm.mul_apply] using Nat.find_min hret hk
  have h := hface _ hn
  rw [pow_succ, Equiv.Perm.mul_apply] at hn
  rw [Ribbon.walk, r.walk_avoiding u q hstep _ n ha, hn, hq] at h
  have he : r.face q = r.σ p := by rw [Ribbon.face, Equiv.Perm.mul_apply, hq]
  rw [he] at h
  simpa only [mul_inv_rev, inv_inv] using (eq_inv_iff_mul_eq_one.mpr h)

end IdentitySystem.Diagrams
