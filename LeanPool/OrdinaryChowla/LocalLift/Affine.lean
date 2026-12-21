/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Orbit
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Extending a rational factor without a prime-sized denominator

Only the cosets of the residual kernel trajectory need agree. An affine
map on natural indices with positive or zero integral coefficients is
enough. Its coefficients can even be chosen below the original period.
-/

@[expose] public section
noncomputable section

namespace Chowla.LocalLift

theorem affine_inv {p q : ℕ} (hp : Nat.Prime p) (hq : 0 < q)
    (hqp : q < p) (b : ℕ) :
    ∃ a < q, ∃ c < q, ∀ i : ℕ, a * (b + p * i) + c ≡ i [MOD q] := by
  have hc : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr
    (fun h => hqp.not_ge (Nat.le_of_dvd hq h))
  have : NeZero q := ⟨hq.ne'⟩
  let u := (p : ZMod q)⁻¹
  let v := -(u * b)
  refine ⟨u.val, u.val_lt, v.val, v.val_lt, fun i => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hu : u * p = 1 := (mul_comm ..).trans (ZMod.coe_mul_inv_eq_one p hc)
  rw [mul_add, ← mul_assoc, hu, one_mul]
  unfold v
  ring

namespace Orbit
open Transport (Action)

variable {G J X : Type*} [Group G] [Group J]

/-- Readout of a polynomial trajectory against a right lattice. We
only need functoriality of integer reindexing, and that equality of
cosets is preserved by left multiplication at the same index. -/
structure Affine (D : Orbit G J X) (L : Action G) where
  /-- Group endomorphism implementing affine reindexing of the orbit. -/
  reindex : ℕ → ℕ → J →* J
  read : ∀ a c h n, D.read (reindex a c h) n = D.read h (a * n + c)
  kernel : ∀ a c h, D.π h = 1 → D.π (reindex a c h) = 1
  proj : ∀ (p : ℕ) (b : Fin p) h, D.π (reindex p b h) = L p b (D.π h)
  left : ∀ u h k n, D.read h n = D.read k n → D.read (u * h) n = D.read (u * k) n

namespace Affine
variable {D : Orbit G J X} {L : Action G} (s : Affine D L) {p : ℕ} (b : Fin p)

/-- Reindex an orbit along the residue class of `b` modulo `p`. -/
def line : J →* J := s.reindex p b

@[simp] lemma read_line (u : J) (i : ℕ) :
    D.read (s.line b u) i = D.read u (b.val + p * i) := by
  rw [line, s.read, add_comm]

@[simp] lemma proj_line (u : J) : D.π (s.line b u) = L p b (D.π u) := s.proj p b u

/-- The smooth extension is the inverse affine substitution. The
projected identity follows from injectivity of the base restriction. -/
theorem smooth {a : J} {A : G} {bound : J → Prop}
    (ha : D.π a = L p b A) (hinj : Function.Injective (L p b))
    (back : ∃ a', s.line b a' = a ∧ bound a') :
    ∃ a', D.π a' = A ∧ s.line b a' = a ∧ bound a' := by
  obtain ⟨a', ha', hb⟩ := back
  exact ⟨a', hinj (by rw [← s.proj_line, ha', ha]), ha', hb⟩

/-- The right factor is first divided by the restriction of a rational
global lift. The affine inverse is used only on this kernel residual. -/
theorem rational {r : J} {R : G} {bound : J → Prop}
    (hp : Nat.Prime p) (hr : D.π r = L p b R)
    (r₀ : J) (hr₀ : D.π r₀ = R)
    (u : J) (hu : (s.line b r₀)⁻¹ * r = u)
    {q : ℕ} (hq : 0 < q) (hqp : q < p)
    (period : ∀ n m, n ≡ m [MOD q] → D.read u n = D.read u m)
    (hb : ∀ a < q, ∀ c < q, bound (r₀ * s.reindex a c u)) :
    ∃ r', D.π r' = R ∧ (∀ i, D.read (s.line b r') i = D.read r i) ∧ bound r' := by
  obtain ⟨a, ha, c, hc, hac⟩ := affine_inv hp hq hqp b.val
  have hker : D.π u = 1 := by
    rw [← hu, map_mul, map_inv, s.proj_line, hr₀, hr, inv_mul_cancel]
  refine ⟨r₀ * s.reindex a c u, ?_, ?_, hb a ha c hc⟩
  · rw [map_mul, hr₀, s.kernel _ _ _ hker, mul_one]
  intro i
  rw [map_mul]
  have hu' : s.line b r₀ * u = r := by rw [← hu, mul_inv_cancel_left]
  refine Eq.trans ?_ (congrArg (fun h => D.read h i) hu')
  apply s.left
  rw [s.read_line, s.read]
  exact period _ _ (hac i)

end Affine
end Orbit
end Chowla.LocalLift
