/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RzI
public import LeanPool.MandelbrotLocalConnectivity.BvG

/-! # The disks, with `Tw.Good`

`exists_tw'` = `exists_tw_good` (RzI) in the form of `Tw.Good` (BvG). -/

public section

open Set Filter Topology Metric Complex
open MLC.Funnel MLC.Pt MLC.Rd MLC.PBw MLC.Re

noncomputable section
namespace MLC.Bus
variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {Kf : ℕ → Set ℂ} {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} (F : Fam K b c n t t' ρ y)
include F

/--
**one choice of the disks of all bushes**, with the rings of the holes, the maps of the accesses,
and all rings around the bushes in their own disks
-/
theorem exists_tw' (L : Lvs c n t t' ρ y y' Kf) (A : Rz.Acc n t t' pr τ e x a) :
    ∃ θ : ℝ,
      0 < θ ∧
        ∃ C : ℝ,
          ∀ (φ Θ : ℕ → ℕ → ℂ → ℂ),
            (∀ N i, Annul.Ext (Bs c n N i) (φ N i) (Θ N i)) →
              ∃ W : Tw K θ C c n y pr a φ,
                W.Good ∧
                  ∀ N,
                    ∀ i ∈ Icc 1 (n N),
                      D (Bs c n N i) (Px (φ N i)) θ ⊆
                        D (Bs c n N i) (W.PX N i) (1 / (4 * K)) :=
  by
  obtain ⟨θ, θ0, C, h⟩ := exists_tw_good F L A
  refine ⟨θ, θ0, C, fun φ Θ X => ?_⟩
  obtain ⟨W, G, lo⟩ := h φ Θ X
  refine ⟨W, ⟨fun N lam hl z hz => ?_, G.g⟩, lo⟩
  have := G.t N _ (Rz.ptl_mem (F.pos (N + 1)) lam) z hz
  rw [Tw.On, F.ptl_ptl hl.1] at this
  exact this

omit F in
/-- the ring of the hole `κ` -/
lemma Tw.Good.hole (F : Fam K b c n t t' ρ y) {θ C : ℝ} {φ : ℕ → ℕ → ℂ → ℂ}
    {W : Tw K θ C c n y pr a φ} (G : W.Good) (N : ℕ) {κ : ℕ} (h : κ ∈ Icc 1 (n (N + 1))) :
    ∀ z ∈ S θ, W.OnR N κ (W.T N κ z) := fun z hz =>
  by
  have h1 := Nat.le_of_dvd (F.pos (N + 2)) (F.dvd (N + 1))
  have := G.t N κ ⟨h.1, h.2.trans h1⟩ z hz
  rwa [show Rz.ptl (n (N + 1)) κ = κ by have := h.1; have := h.2; rw [Rz.ptl,
          Nat.mod_eq_of_lt (by omega)]; omega] at
    this

end MLC.Bus
