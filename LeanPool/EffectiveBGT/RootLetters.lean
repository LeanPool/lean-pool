/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootSlice
public import LeanPool.EffectiveBGT.RelativeConjugates

/-! The active alphabet consists of all conjugates of all current
ratios. Only the indexing set is thinned, never the conjugators. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset Gap
open scoped Pointwise

variable {ι G : Type} [Fintype ι] [DecidableEq ι] {σ : G → Perm ι}
    {X Y : Finset G} {T : Finset (Perm ι)} {s t : Perm ι}

/-- The pairwise ratios of the permutations associated to the selected letters. -/
def ratios (σ : G → Perm ι) (X : Finset G) :=
  (X ×ˢ X).image fun p => (σ p.1)⁻¹ * σ p.2

theorem mem_ratios : s ∈ ratios σ X ↔ ∃ x ∈ X, ∃ y ∈ X, (σ x)⁻¹ * σ y = s := by
  simp only [ratios, mem_image, Prod.exists, mem_product]
  aesop

theorem ratios_alpha (σ : G → Perm ι) (ne : X.Nonempty) : Alphabet (ratios σ X) := by
  obtain ⟨x, hx⟩ := ne
  refine ⟨mem_ratios.mpr ⟨x, hx, x, hx, inv_mul_cancel _⟩,?_⟩
  intro s hs
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_ratios.mp hs
  exact mem_ratios.mpr ⟨z, hz, y, hy, by group⟩

theorem ratios_mono (σ : G → Perm ι) (sub : Y ⊆ X) : ratios σ Y ⊆ ratios σ X := by
  intro s hs
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_ratios.mp hs
  exact mem_ratios.mpr ⟨y, sub hy, z, sub hz, rfl⟩

/-- The set of ratio permutations enlarged by conjugation by the test alphabet. -/
def letters (σ : G → Perm ι) (X : Finset G) (T : Finset (Perm ι)) :=
  spin T (ratios σ X) 1

theorem mem_letters (h : Alphabet T) :
    s ∈ letters σ X T ↔ ∃ t ∈ T, ∃ z ∈ ratios σ X, t⁻¹ * z * t = s := by
  rw [letters, mem_spin, pow_one]
  constructor
  · rintro ⟨t, ht, z, hz, rfl⟩
    exact ⟨_, h.inv _ ht, z, hz, by group⟩
  rintro ⟨t, ht, z, hz, rfl⟩
  exact ⟨_, h.inv _ ht, z, hz, by group⟩

theorem letters_alpha (σ : G → Perm ι) (ne : X.Nonempty) (h : Alphabet T) :
    Alphabet (letters σ X T) := spin_alpha h (ratios_alpha _ ne) _

theorem letters_base (σ : G → Perm ι) (X : Finset G) (h : Alphabet T) :
    ratios σ X ⊆ letters σ X T := spin_base h

theorem letters_mono (σ : G → Perm ι) (sub : Y ⊆ X) (T : Finset (Perm ι)) :
    letters σ Y T ⊆ letters σ X T := by
  intro s hs
  obtain ⟨t, ht, z, hz, rfl⟩ := mem_spin.mp hs
  exact mem_spin.mpr ⟨t, ht, z, ratios_mono σ sub hz, rfl⟩

theorem letters_one (σ : G → Perm ι) (X : Finset G) :
    letters σ X {1} = ratios σ X := by
  ext s
  simp [letters, mem_spin]

theorem letters_power (σ : G → Perm ι) (X : Finset G) (T : Finset (Perm ι)) (n : ℕ) :
    letters σ X (T ^ n) = spin T (ratios σ X) n := by
  unfold letters spin
  rw [pow_one]

theorem dense_ne {n : ℕ} (ne : X.Nonempty) (le : X.card ≤ n * Y.card) : Y.Nonempty :=
  card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (card_pos.mpr ne) le))

variable {a b τ W δ : ℝ} {D : ℕ} {f : ι → ℝ} {Q P : Matrix ι ι ℝ}

/-- The displacement and quadratic bounds for every letter in the finite set. -/
structure Tight (f : ι → ℝ) (Q : Matrix ι ι ℝ) (a τ : ℝ) (H : Finset (Perm ι)) : Prop where
  bound : ∀ s ∈ H, a * len (jump f s) ≤ 1
  turn_bd : ∀ s ∈ H, τ * a ^ 2 * turn Q s / 32 ≤ 1

theorem Cut.conjugate (c : Cut Q P D τ W) (bp : 1 ≤ b) (ab : b ≤ a) (wp : 0 ≤ W)
    (dp : 0 ≤ δ) (budget : 3 * δ + 5 * (W / b) ≤ (D : ℝ)⁻¹)
    (norm : len f ≤ 2) (ta : Alphabet T) (act : Tight f Q a τ (letters σ X T))
    (base : Tight f Q b τ T) {x y : Perm ι} (hx : x ∈ ratios σ X) (hy : y ∈ ratios σ X)
    (hs : x⁻¹ * y ∈ ratios σ X) (ht : t ∈ T) (col : Together P f (δ / a) x y) :
    a ^ 2 * form Q (jump f (t⁻¹ * (x⁻¹ * y) * t)) ≤ 4 * (D : ℝ)⁻¹ := by
  have b0 : 0 < b := by linarith
  have a0 := b0.trans_le ab
  have sub := letters_base σ X ta
  have hr := (mem_letters ta).mpr ⟨t, ht, x⁻¹ * y, hs, rfl⟩
  have cc (z) (hz : z ∈ ratios σ X) := c.comm a0 (act.turn_bd z (sub hz))
  have p := col.conjugate c.idp c.st (cc _ hx) (cc _ hy) (cc _ hs)
    (c.comm b0 (base.turn_bd _ ht)) (by positivity) (by positivity)
  apply c.quiet a0 (act.bound _ hr)
  apply projected_bound bp ab wp dp budget (act.bound _ (sub hs)) (base.bound _ ht)
    (act.bound _ hr)
  linarith only [p, mul_le_mul_of_nonneg_left norm (show 0 ≤ δ / a by positivity)]

theorem Cut.refine (c : Cut Q P D τ W) (bp : 1 ≤ b) (ab : b ≤ a) (wp : 0 ≤ W)
    {l m : ℕ} (mp : 0 < m) (rk : D ^ 2 + 1 ≤ l) (prec : (m : ℝ)⁻¹ = δ / a)
    (dp : 0 ≤ δ) (budget : 3 * δ + 5 * (W / b) ≤ (D : ℝ)⁻¹)
    (norm : len f ≤ 2) (ne : X.Nonempty) (ta : Alphabet T) (act : Tight f Q a τ (letters σ X T))
    (base : Tight f Q b τ T) :
    ∃ Y ⊆ X, X.card ≤ (2 * (m * l) + 1) ^ (l * l) * Y.card ∧
      ∀ s ∈ letters σ Y T, a ^ 2 * form Q (jump f s) ≤ 4 * (D : ℝ)⁻¹ := by
  classical
  obtain ⟨β, inst, col, count, ok⟩ := color c.idp c.st f ((Nat.add_le_add_right c.rank 1).trans
      rk) mp
  rw [prec] at ok
  obtain ⟨z, hz⟩ := ne
  let anchor := fun x => (σ z)⁻¹ * σ x
  have inc (x) (hx : x ∈ X) : anchor x ∈ ratios σ X := mem_ratios.mpr ⟨z, hz, x, hx, rfl⟩
  obtain ⟨Y, sub, sz, same⟩ := large_fiber X ⟨z, hz⟩ (fun x => col (anchor x))
  refine ⟨Y, sub, sz.trans (Nat.mul_le_mul_right _ count),?_⟩
  intro s hs
  obtain ⟨t, ht, u, hu, rfl⟩ := (mem_letters ta).mp hs
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_ratios.mp hu
  have eq : (anchor x)⁻¹ * anchor y = (σ x)⁻¹ * σ y := by unfold anchor; group
  rw [← eq]
  exact c.conjugate bp ab wp dp budget norm ta act base (inc x (sub hx)) (inc y (sub hy))
    (mem_ratios.mpr ⟨x, sub hx, y, sub hy, eq.symm⟩) ht (ok _ _ (same x hx y hy))

end BGT.Root
