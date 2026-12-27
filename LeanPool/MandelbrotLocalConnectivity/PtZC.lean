/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZB

/-! # The disks of the next bushes, with their accesses and the inverse branches between them

Package B5 of `notes-review/PartB-blueprint.md`, part 2 of `Bus.Rnds` (MLC/BuH.lean) without
`Link`. Bush `i` of level `N + 1`, `p = n N`, `m = n (N+1) = p q`; the next bushes in it have the
indices `kap p i j`, `j` mod `q`, and `F = f^p` takes the
bush `j` to the bush `j + 1`.

* `IsDsk`: `D` is the bush `i` with the lifts of its rays; the access `0` has the angle `2^(i-1)
  t` (`ang_zero`), and the return map takes the access `j` to the access `j + 1`;
* `exists_disks`: **`D j`, `ρ j`, `G' j` with `PStep` and `semi'`**. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Fl MLC.CanonProof
open MLC.Nc (Chain)
open MLC.Btt (Rb)

noncomputable section
namespace MLC.Pt

/--
`D` is the bush `i` of the bushes of period `m`, in normal form, with the lifts of the rays at its
cusp as accesses; `σ` = its filled cover
-/
def IsDsk {K : ℝ} (c : ℂ) (p m m' i : ℕ) (y : ℂ) (t : ℝ) (q : ℕ) [NeZero q] (σ : ℂ → ℂ)
    (D : Bus.Dsk K) : Prop :=
  ∃ X' E hX PX h P h₀ P₀ u v a ι e,
    ∃ (B : Bush K c p m m' i (cu c m y i) q X' σ E hX PX h P h₀ P₀ u v a ι e) (κ :
      ZMod q → ℝ → ℂ) (o : _) (s : _),
      (∀ j, RayG c σ (ang t p m i j) (κ j)) ∧ D = B.dsk κ o s

variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

lemma exists_isDsk (C : Chain c (N + 2) n t t' ρ y) {q : ℕ} [NeZero q]
    (hq : n (N + 1) = n N * q) {K : ℝ} {i : ℕ}
    (hB :
      ∃ X' σ E hX PX h P h₀ P₀ u v a ι e,
        Bush K c (n N) (n (N + 1)) (n (N + 2)) i (cu c (n (N + 1)) (y (N + 1)) i) q X' σ E
          hX PX h P h₀ P₀ u v a ι e) :
    ∃ σ,
      ∃ D : Bus.Dsk K,
        IsDsk c (n N) (n (N + 1)) (n (N + 2)) i (y (N + 1)) (t (N + 1)) q σ D :=
  by
  obtain ⟨X', σ, E, hX, PX, h, P, h₀, P₀, u, v, a, ι, e, B⟩ := hB
  choose κ hκ using exists_rayG C B
  exact
    ⟨σ, _, X', E, hX, PX, h, P, h₀, P₀, u, v, a, ι, e, B, κ, fun j => ray_out C B (hκ j),
      ray_step C hq B hκ, hκ, rfl⟩

/-- **the step between two disks** -/
theorem IsDsk.pstep (C : Chain c (N + 2) n t t' ρ y) {q : ℕ} [NeZero q]
    (hq : n (N + 1) = n N * q) {K : ℝ} {i i₂ k : ℕ} {σ₁ σ₂ : ℂ → ℂ} {D₁ D₂ : Bus.Dsk K}
    (hB :
      ∀ i,
        1 ≤ i →
          i ≤ n N →
            ∃ X' σ E hX PX h P h₀ P₀ u v a ι e,
              Bush K c (n N) (n (N + 1)) (n (N + 2)) i (cu c (n (N + 1)) (y (N + 1)) i) q X'
                σ E hX PX h P h₀ P₀ u v a ι e)
    (H₁ : IsDsk c (n N) (n (N + 1)) (n (N + 2)) i (y (N + 1)) (t (N + 1)) q σ₁ D₁)
    (H₂ : IsDsk c (n N) (n (N + 1)) (n (N + 2)) i₂ (y (N + 1)) (t (N + 1)) q σ₂ D₂)
    (h1 : 1 ≤ i) (hi : i ≤ n N) (hk : 1 ≤ k) (h2 : 1 ≤ i₂) (hi₂ : i₂ ≤ n N)
    (e : (i + k) % n N = i₂ % n N) :
    ∃ G, Bus.PStep D₂ D₁ G ∧ ∀ w, ‖w‖ < 1 → (f c)^[k] (σ₁ (D₁.p (G w))) = σ₂ (D₂.p w) :=
  by
  obtain ⟨X₁, E₁, hX₁, PX₁, h₁, P₁, g₁, R₁, u₁, v₁, a₁, ι₁, e₁, B₁, κ₁, o₁, s₁, r₁, rfl⟩ :=
    H₁
  obtain ⟨X₂, E₂, hX₂, PX₂, h₂, P₂, g₂, R₂, u₂, v₂, a₂, ι₂, e₂, B₂, κ₂, o₂, s₂, r₂, rfl⟩ :=
    H₂
  obtain ⟨G, T⟩ := exists_tr C hq B₁ B₂ hB h1 hi hk h2 hi₂ e
  exact ⟨G, T.pstep C hq B₁ B₂ e r₁ r₂ o₁ s₁ o₂ s₂, T.semi⟩

/--
**the disks of the next bushes in the bush `i`**, with the steps between them. `N` = the level of
the bush `i` minus one; `q₂` = the number of petals of the next bushes
-/
theorem exists_disks (C : Chain c (N + 3) n t t' ρ y) {q q₂ : ℕ} [NeZero q] [NeZero q₂]
    (hq : n (N + 1) = n N * q) (hq₂ : n (N + 2) = n (N + 1) * q₂) {K : ℝ}
    (hB :
      ∀ i,
        1 ≤ i →
          i ≤ n (N + 1) →
            ∃ X' σ E hX PX h P h₀ P₀ u v a ι e,
              Bush K c (n (N + 1)) (n (N + 2)) (n (N + 3)) i
                (cu c (n (N + 2)) (y (N + 2)) i) q₂ X' σ E hX PX h P h₀ P₀ u v a ι e)
    {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n N) :
    ∃ (D : ZMod q → Bus.Dsk K) (σ G' : ZMod q → ℂ → ℂ),
      (∀ j,
          IsDsk c (n (N + 1)) (n (N + 2)) (n (N + 3)) (kap (n N) i j) (y (N + 2))
            (t (N + 2)) q₂ (σ j) (D j)) ∧
        ∀ j,
          Bus.PStep (D (j + 1)) (D j) (G' j) ∧
            ∀ w,
              ‖w‖ < 1 →
                (f c)^[n N] (σ j ((D j).p (G' j w))) = σ (j + 1) ((D (j + 1)).p w) :=
  by
  have hp : 0 < n N :=
    p_pos
      (pred' (pred' C (by omega) : Chain c (N + 2) n t t' ρ y) (by omega) :
        Chain c (N + 1) n t t' ρ y)
  have k1 : ∀ j : ZMod q, 1 ≤ kap (n N) i j := fun j => h1.trans (Nat.le_add_right _ _)
  have k2 : ∀ j : ZMod q, kap (n N) i j ≤ n (N + 1) := fun j =>
    by
    have h3 : j.val + 1 ≤ q := j.val_lt
    calc
      kap (n N) i j ≤ n N + n N * j.val := Nat.add_le_add_right hi _
      _ = n N * (j.val + 1) := by ring
      _ ≤ n (N + 1) := hq ▸ Nat.mul_le_mul_left _ h3
  choose σ D hD using fun j : ZMod q => exists_isDsk (N := N + 1) C hq₂ (hB _ (k1 j) (k2 j))
  choose G' hG using fun j : ZMod q =>
    IsDsk.pstep (N := N + 1) C hq₂ hB (hD j) (hD (j + 1)) (k1 j) (k2 j) (k := n N) hp (k1 _)
      (k2 _) (by have := kap_succ (p := n N) (i := i) j; rw [← hq] at this; exact this.symm)
  exact ⟨D, σ, G', hD, hG⟩

end MLC.Pt
