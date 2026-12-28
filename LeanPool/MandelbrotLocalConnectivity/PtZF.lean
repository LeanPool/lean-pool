/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZC

/-! # `Link`, with the end condition

`Bush.link`, `exists_disks_link` and `exists_parts` of MLC/PtZD.lean with one more conclusion:
near the lower end of the annulus around the hole `Y j`, `ξ` is near the end `hX` of the strip,
the one next to the bush. It is `Hol.lower` for
the lift `J = hX I - ξ`. Used for `turn_rays` (MLC/PtZE.lean) and for `syn`. -/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Fl MLC.CanonProof
open MLC.Delay (Om)
open MLC.Rg (Bsh)
open MLC.Nc (Chain)
open MLC.PBw (Lit)

noncomputable section
namespace MLC.Pt

variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- **`Link` for a bush and the next bush `j` in it** -/
theorem Bush.link_low (C : Chain c (N + 2) n t t' ρ y) {q q₂ : ℕ} [NeZero q] [NeZero q₂]
    {K K₂ : ℝ} {i m₃ : ℕ} {α y₂ : ℂ} {s : ℝ} {X' : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ}
    {PX : ℂ → ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ u : ℂ → ℂ} {v a : ℂ}
    {ι e : ℂ → ℂ}
    (B : Bush K c (n N) (n (N + 1)) (n (N + 2)) i α q X' σ E hX PX h P h₀ P₀ u v a ι e)
    (j : ZMod q) {σ₂ : ℂ → ℂ} {D : Bus.Dsk K₂}
    (H : IsDsk c (n (N + 1)) (n (N + 2)) m₃ (kap (n N) i j) y₂ s q₂ σ₂ D) :
    ∃ ξ,
      Bus.Link σ (P j) (h j) D σ₂ ξ ∧
        ∀ ε > 0, ∃ δ > 0, ∀ w ∈ S (h j), w.im < δ → D.hX - ε < (ξ w).im :=
  by
  obtain ⟨X₂, E₂, hX₂, PX₂, h₂, P₂, g₂, R₂, u₂, v₂, a₂, ι₂, e₂, B₂, κ₂, o₂, s₂, -, rfl⟩ := H
  have F := B.fill
  have F₂ := B₂.fill
  have hb := B.wd.bd
  have A :=
    FunnelFacts.AC_of (hb.inner j) hb.holes.isOpen
      ⟨⟨_, (hb.af_in hER j).maps (Funnel.mid_mem (hb.af_in hER j).h_pos)⟩,
        hb.holes.preconn hER⟩
  obtain ⟨O, o1, o2, o3, o4⟩ := F.near
  obtain ⟨J, b, hJ, hP⟩ :=
    Wd.lift_near A F₂.ac (bsh_off C _) (F.holo.mono sdiff_subset) B.off o1
      (inter_subset_left.trans o2) o4 (F.holo.mono o3) (fun z hz => F.imm z (o3 hz))
      (B.img j)
  refine
    ⟨fun z => hX₂ * I - J z,
      ⟨(differentiableOn_const _).sub hJ.hol.diff, fun z hz =>
        Bus.flip_mem (hJ.hol.maps _ hz), fun z hz => ?_, fun z hz => ?_⟩,
      fun ε ε0 => ?_⟩
  · simp only [hJ.hol.period z hz]; ring
  · change σ (P j z) = σ₂ (E₂ (hX₂ * I - (hX₂ * I - J z)))
    rw [sub_sub_cancel, F₂.e_lift _ (hJ.hol.maps _ hz), hP z hz]
  · obtain ⟨d, d0, hd⟩ := hJ.hol.lower (ε / 2) (half_pos ε0)
    refine ⟨d, d0, fun w hw h => ?_⟩
    have h1 := hd w hw h
    have h2 : ((hX₂ : ℂ) * I - J w).im = hX₂ - (J w).im := by simp
    change hX₂ - ε < ((hX₂ : ℂ) * I - J w).im
    rw [h2]; linarith

/--
**the disks of the next bushes, with the steps between them and the links to the disk of the bush
`i`**: part 2 of `Bus.Rnds`
-/
theorem exists_disks_link_low (C : Chain c (N + 3) n t t' ρ y) {q q₂ : ℕ} [NeZero q]
    [NeZero q₂] (hq : n (N + 1) = n N * q) (hq₂ : n (N + 2) = n (N + 1) * q₂) {K K₁ : ℝ}
    (hB :
      ∀ i,
        1 ≤ i →
          i ≤ n (N + 1) →
            ∃ X' σ E hX PX h P h₀ P₀ u v a ι e,
              Bush K c (n (N + 1)) (n (N + 2)) (n (N + 3)) i
                (cu c (n (N + 2)) (y (N + 2)) i) q₂ X' σ E hX PX h P h₀ P₀ u v a ι e)
    {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n N) {α : ℂ} {X' : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ}
    {PX : ℂ → ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ u : ℂ → ℂ} {v a : ℂ}
    {ι e : ℂ → ℂ}
    (B : Bush K₁ c (n N) (n (N + 1)) (n (N + 2)) i α q X' σ E hX PX h P h₀ P₀ u v a ι e) :
    ∃ (D : ZMod q → Bus.Dsk K) (σ' G' ξ : ZMod q → ℂ → ℂ),
      (∀ j,
          IsDsk c (n (N + 1)) (n (N + 2)) (n (N + 3)) (kap (n N) i j) (y (N + 2))
            (t (N + 2)) q₂ (σ' j) (D j)) ∧
        (∀ j, Bus.PStep (D (j + 1)) (D j) (G' j)) ∧
          (∀ j w,
              ‖w‖ < 1 →
                (f c)^[n N] (σ' j ((D j).p (G' j w))) = σ' (j + 1) ((D (j + 1)).p w)) ∧
            ∀ j,
              Bus.Link σ (P j) (h j) (D j) (σ' j) (ξ j) ∧
                ∀ ε > 0, ∃ δ > 0, ∀ w ∈ S (h j), w.im < δ → (D j).hX - ε < (ξ j w).im :=
  by
  obtain ⟨D, σ', G', h2, h3⟩ := exists_disks C hq hq₂ hB h1 hi
  choose ξ hξ using fun j => B.link_low (pred' C (by omega)) j (h2 j)
  exact ⟨D, σ', G', ξ, h2, fun j => (h3 j).1, fun j => (h3 j).2, hξ⟩

end MLC.Pt
