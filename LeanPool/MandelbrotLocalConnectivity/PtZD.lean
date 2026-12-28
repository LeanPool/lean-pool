/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZC
public import LeanPool.MandelbrotLocalConnectivity.WdA

/-! # `Link`: the annulus around a hole of a bush is over the outer annulus of the next bush

Package B5 of `notes-review/PartB-blueprint.md`, the field `link` of `Bus.Rnds` (MLC/BuH.lean).

`σ` = the filled cover of the bush `i`. Near the hole `Y j` it is injective, and it maps the disk
without the holes to `{G < 1}` without the bushes of the next level. So (`Wd.lift_near`) `σ ∘ P j`
lifts to the annular cover at the next
bush, with degree one: `J (z + 1) = J z + 1`. This is also the cover of the outer annulus in the
disk of the next bush (`Filled.e_lift`), and `ξ = hX I - J`.

* `Bush.link`: **`Link` for a bush and the next bush in it**;
* `exists_disks_link`: `D`, `ρ`, `G'`, `ξ` with `PStep`, `semi'` and `Link`. -/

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
theorem Bush.link (C : Chain c (N + 2) n t t' ρ y) {q q₂ : ℕ} [NeZero q] [NeZero q₂]
    {K K₂ : ℝ} {i m₃ : ℕ} {α y₂ : ℂ} {s : ℝ} {X' : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ}
    {PX : ℂ → ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ u : ℂ → ℂ} {v a : ℂ}
    {ι e : ℂ → ℂ}
    (B : Bush K c (n N) (n (N + 1)) (n (N + 2)) i α q X' σ E hX PX h P h₀ P₀ u v a ι e)
    (j : ZMod q) {σ₂ : ℂ → ℂ} {D : Bus.Dsk K₂}
    (H : IsDsk c (n (N + 1)) (n (N + 2)) m₃ (kap (n N) i j) y₂ s q₂ σ₂ D) :
    ∃ ξ, Bus.Link σ (P j) (h j) D σ₂ ξ :=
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
    ⟨fun z => hX₂ * I - J z, (differentiableOn_const _).sub hJ.hol.diff, fun z hz =>
      Bus.flip_mem (hJ.hol.maps _ hz), fun z hz => ?_, fun z hz => ?_⟩
  · simp only [hJ.hol.period z hz]; ring
  · change σ (P j z) = σ₂ (E₂ (hX₂ * I - (hX₂ * I - J z)))
    rw [sub_sub_cancel, F₂.e_lift _ (hJ.hol.maps _ hz), hP z hz]

/-- the number of the next bushes in a disk of the next level is bounded -/
lemma IsDsk.q_eq {K : ℝ} {p m m' i q : ℕ} {y : ℂ} {t : ℝ} [NeZero q] {σ : ℂ → ℂ}
    {D : Bus.Dsk K} (h : IsDsk c p m m' i y t q σ D) : D.q = q ∧ D.r = q :=
  by
  obtain ⟨X', E, hX, PX, h, P, h₀, P₀, u, v, a, ι, e, B, κ, o, s, -, rfl⟩ := h
  exact ⟨rfl, rfl⟩

end MLC.Pt
