/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LayerProduct

/-! A sequence of central-coordinate tests. Each test that detects
one of the small generators contributes a factor of two to growth
in the projected group. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset
open scoped Pointwise

variable {W H : Type} [Group W] [Group H] [DecidableEq W] [DecidableEq H]
  {π : W →* H} {F : ℕ → Subgroup W} {S T X D : Finset W} {r n : ℕ}

open Classical in
/-- The condition that a letter first enters the subgroup chain at the next level. -/
def Active (F : ℕ → Subgroup W) (T : Finset W) (i : ℕ) :=
  ∃ x ∈ T, x ∈ F (i + 1) ∧ x ∉ F i

open Classical in
/-- The number of active levels before the specified index. -/
def count (F : ℕ → Subgroup W) (T : Finset W) : ℕ → ℕ
  | 0 => 0
  | i + 1 => count F T i + if Active F T i then 1 else 0

open Classical in
/-- The successive layer maps together with the associated expansion estimates. -/
def Chain (π : W →* H) (F : ℕ → Subgroup W) (S : Finset W) (r m : ℕ) : Prop :=
  ∀ i < r, ∃ (Q : Type) (_ : CommGroup Q) (_ : DecidableEq Q) (f : W → Q),
    Layer π (F (i + 1)) (F i) f ∧
    ∀ Z, Short S (F (i + 1)) m Z → Clear (Z.image f)

open Classical in
omit [DecidableEq W] in
theorem single_mass {U : Subgroup W} (h : U ≤ π.ker) (sub : (X : Set W) ⊆ U)
    (ne : X.Nonempty) : mass π X = 1 := by
  have eq : X.image π = {1} := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_singleton.mpr (h (sub hx))
    intro hz
    obtain ⟨x, hx⟩ := ne
    exact mem_image.mpr ⟨x, hx, (MonoidHom.mem_ker.mp (h (sub hx))).trans (mem_singleton.mp
        hz).symm⟩
  rw [mass, eq, card_singleton]

open Classical in
theorem start {U : Subgroup W} (h : U ≤ π.ker) : Expands π S U n 1 1 := by
  intro X Y a b
  rw [mul_one]
  rcases X.eq_empty_or_nonempty with ex|nx
  · simp [ex, mass]
  rcases Y.eq_empty_or_nonempty with ey|ny
  · simp [ey, mass]
  rw [single_mass h a.inside nx, single_mass h b.inside ny,
    single_mass h (a.mul b).inside (nx.mul ny)]
  simp

open Classical in
theorem Chain.build (h : Chain π F S r (4 ^ r * n)) (low : F 0 ≤ π.ker)
    (one : 1 ∈ T) (sub : T ⊆ S) (sym : ∀ a ∈ S, a⁻¹ ∈ S) (np : 1 ≤ n) (le : r ≤ n) :
    ∃ D, D.Nonempty ∧ Short T (F r) r D ∧ Expands π S (F r) n (4 ^ (count F T r)) D := by
  have u := sub one
  induction r generalizing n with
  | zero =>
    rw [count, pow_zero]
    exact ⟨1, ⟨1, mem_one.mpr rfl⟩, Short.one _ _, start low⟩
  | succ i ih =>
    obtain ⟨Q, inst, dec, f, p, q⟩ := h i (by omega)
    rw [pow_succ, mul_assoc] at h
    obtain ⟨D, ne, hd, e⟩ := ih (n := 4 * n) (fun j hj => h j (by omega)) (by omega) (by omega)
    let E := T.filter (fun x => x ∈ F (i + 1))
    have first : 1 ∈ E := mem_filter.mpr ⟨one, (F (i + 1)).one_mem⟩
    have l : Short T (F (i + 1)) 1 E :=
      ⟨fun _ hx => (mem_filter.mp hx).2, by rw [pow_one]; exact filter_subset _ _⟩
    have m : Short S (F (i + 1)) n E :=
      (show Short S (F (i + 1)) 1 E from ⟨l.inside, l.cost.trans (pow_subset_pow_left sub)⟩).mono
          u np
    have t : Short S (F i) n D :=
      (show Short S (F i) i D from ⟨hd.inside, hd.cost.trans (pow_subset_pow_left sub)⟩).mono u
        (by omega)
    have good (Z) (hz : Short S (F (i + 1)) (4 * n) Z) : Clear (Z.image f) := by
      apply q
      apply hz.mono u
      rw [pow_succ, mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have sh := l.mul (hd.sub p.down)
    rw [Nat.add_comm 1 i] at sh
    refine ⟨E * D, (show E.Nonempty from ⟨1, first⟩).mul ne, sh,?_⟩
    rw [count]
    split
    · rename_i act
      obtain ⟨x, hx, hf, hg⟩ := act
      have z : (E.image f).Nontrivial := by
        refine ⟨f x, mem_image_of_mem _ (mem_filter.mpr ⟨hx, hf⟩), f 1, mem_image_of_mem _ first,?_⟩
        rw [(p.ker (F _).one_mem).mpr (F _).one_mem]
        exact (p.ker hf).not.mpr hg
      rw [pow_succ']
      exact p.product u sym m t ⟨1, first⟩ ne (by positivity)
        (le_refl 2) (fun _ => z) good e
    simpa only [one_pow, one_mul, Nat.add_zero] using
      p.product u sym m t ⟨1, first⟩ ne (by positivity) (show 1 ≤ 2 by decide)
        (fun h => by omega) good e

open Classical in
theorem Chain.double (h : Chain π F S r (4 ^ r * n)) (low : F 0 ≤ π.ker)
    (one : 1 ∈ T) (sub : T ⊆ S) (sym : ∀ a ∈ S, a⁻¹ ∈ S) (np : 1 ≤ n) (le : r ≤ n)
    (a : Short S (F r) n X) :
    2 ^ count F T r * mass π X ≤ mass π (X * T ^ r * X) := by
  obtain ⟨D, _, t, e⟩ := h.build low one sub sym np le
  have b := e X X a a
  apply le_trans _ (mass_mono π (mul_subset_mul
    (mul_subset_mul (Subset.refl _) t.cost) (Subset.refl _)))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow, ← pow_mul, Nat.mul_comm (count _ _ _), pow_mul, sq (mass π X), ← mul_assoc]
  exact b

end BGT.Layers
