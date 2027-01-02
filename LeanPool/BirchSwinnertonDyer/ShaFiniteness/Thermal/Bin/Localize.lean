/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Thermal.Bin.Select

/-!
## Localization to one bin

Bisect the score band without losing budget: split at an optimizer
(game value adds exactly; values after the probes and values of the
auxiliary game are superadditive). Keep infinitely many probe registers
through this finite process. We won't need a product decomposition by all
bins: continue with one normalized bin for each small step size.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter

private lemma bisect {s : Set ℝ} (hs : s.Nonempty) (step : ∀ x ∈ s, x / 2 ∈ s)
    (e : ℝ) (he : 0 < e) : ∃ x ∈ s, x ≤ e := by
  by_contra! h
  have lb : e ∈ lowerBounds s := fun x hx => (h x hx).le
  have pos := he.trans_le (le_csInf hs (fun _ hx => lb hx))
  obtain ⟨x,hx,hlt⟩ := exists_lt_of_csInf_lt hs (show sInf s < sInf s * 2 by linarith)
  linarith [csInf_le (show BddBelow s from ⟨_,lb⟩) (step x hx)]

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  (D : Input p ι L)

/-- The laws of a normalized thermal bin with parameter `t`, flag families `X` and `Y`, segment `I`
and box depths `j`. -/
structure BinLaws (t : ℝ) (X Y : Lab p ι L) (I : Seg L) (j : ℕ → ℕ) : Prop where
  pos : 0 < t
  covers : Y.Covers X
  inc : StrictMono j
  supp (n) : X.Supported (D.box (j n))
  left (n) : I.fst ∈ D.box (j n)
  right (n) : I.snd ∈ D.box (j n)
  band : X.game.Band I (-(t^4)) 0
  norm : I.d X.game.a = 1
  pays (n) : X.Pays Y (D.reg (j n)) t I

/-- A normalized thermal bin with an infinite supply of probes. -/
structure Bin where
  /-- The positive real parameter of the bin. -/
  t : ℝ
  /-- The first capped family of flags of the bin. -/
  X : Lab p ι L
  /-- The second family of flags, which covers `X`. -/
  Y : Lab p ι L
  /-- The segment of the lattice chosen for the bin. -/
  I : Seg L
  /-- The strictly increasing sequence of box depths supporting `X`. -/
  j : ℕ → ℕ
  laws : BinLaws D t X Y I j

namespace Bin
variable {D} (b : Bin D)

lemma pos : 0 < b.t := b.laws.pos
lemma covers : b.Y.Covers b.X := b.laws.covers
lemma inc : StrictMono b.j := b.laws.inc
lemma supp (n) : b.X.Supported (D.box (b.j n)) := b.laws.supp n
lemma left (n) : b.I.fst ∈ D.box (b.j n) := b.laws.left n
lemma right (n) : b.I.snd ∈ D.box (b.j n) := b.laws.right n
lemma band : b.X.game.Band b.I (-(b.t^4)) 0 := b.laws.band
lemma norm : b.I.d b.X.game.a = 1 := b.laws.norm
lemma pays (n) : b.X.Pays b.Y (D.reg (b.j n)) b.t b.I := b.laws.pays n

end Bin

variable [Nonempty ι]

lemma Input.exists_bin (hN : p.P ^ 95 ≤ log (N ι)) (t : ℝ) (ht : 0 < t)
    (ht' : t ≤ min D.eta (δ p)) :
    ∃ b : Bin D, b.t = t := by
  obtain ⟨k,X,Y,hx,hy,hp⟩ := D.select hN t ht ht'
  let good (I : Seg L) := ∃ᶠ j in atTop, X.Pays Y (D.reg j) t I
  let widths : Set ℝ := {w | ∃ (I : Seg L) (z : ℝ), I.fst ∈ D.box k ∧ I.snd ∈ D.box k ∧
                              good I ∧ X.game.Band I (z-w) z}
  have init : widths.Nonempty := by
    obtain ⟨z,hz⟩ := X.exists_band ⊤
    exact ⟨z - -z, ⊤, z, (D.box k).bot_mem, (D.box k).top_mem,
      ((eventually_ge_atTop k).mono (fun _ => hp _)).frequently, by rwa [sub_sub_cancel]⟩
  have step (w) : w ∈ widths → w/2 ∈ widths := by
    rintro ⟨I,z,l,r,g,b⟩
    obtain ⟨x,xm,o⟩ := X.optimal hx l r (z-w/2)
    have hsplit : good (I.left o.mem) ∨ good (I.right o.mem) :=
      frequently_or_distrib.mp (g.mono (fun _ h => h.split o))
    rcases hsplit with h|h
    · exact ⟨I.left o.mem, z, l,xm,h,b.left o⟩
    · refine ⟨I.right o.mem, z-w/2,xm,r,h,?_⟩
      rw [show z-w/2-w/2 = z-w by ring]
      exact b.right o
  obtain ⟨w,⟨I,z,l,r,g,b⟩,hw⟩ := bisect init step (t^4) (pow_pos ht _)
  obtain ⟨j,hj,ok⟩ := extraction_of_frequently_atTop (g.and_eventually (eventually_ge_atTop k))
  have apos : 0 < I.d X.game.a := by
    by_contra! h
    exact (ok 0).1.pos.not_ge (X.game.value_le _ h (b.upper.trans
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h)))
  let c := (exp (z / ρ p) * I.d X.game.a)⁻¹
  have cp : 0 < c := by unfold c; positivity
  have re := X.rebase z cp
  refine ⟨⟨t, X.move z c, Y.move z c, I, j, ht, hy.move .., hj, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact fun n => (hx.move z c).mono (D.box_mono (ok n).2)
  · exact fun n => D.box_mono (ok n).2 l
  · exact fun n => D.box_mono (ok n).2 r
  · exact (b.rebase re).widen (by linarith) (by linarith)
  · rw [re.a, mul_assoc, inv_mul_cancel₀ (by positivity : exp (z / ρ p) * I.d X.game.a ≠ 0)]
  · exact fun n => (ok n).1.move z cp

open Topology

/-- Ultrafiltered sequence of bins at the origin. -/
structure Frame where
  logN : log (N ι) ≤ p.P^105
  /-- The ultrafilter on bins, along which `t` tends to zero. -/
  ultra : Ultrafilter (Bin D)
  lim : Tendsto Bin.t (ultra : Filter (Bin D)) (𝓝 0)

lemma Input.frame (hN : log (N ι) ∈ Set.Icc (p.P ^ 95) (p.P ^ 105)) :
    Nonempty (Frame D) := by
  let f := comap (Bin.t : Bin D → ℝ) (𝓝 0)
  have : f.NeBot := by
    refine comap_neBot_iff.mpr (fun s hs => ?_)
    have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ s ∧ 0 < t ∧ t ≤ min D.eta (δ p) :=
      Eventually.and (mem_nhdsWithin_of_mem_nhds hs)
        (Ioc_mem_nhdsGT (lt_min D.eta_pos (δ_pos p)))
    obtain ⟨t,ht,h₁,h₂⟩ := near.exists
    obtain ⟨b,e⟩ := D.exists_bin hN.1 t h₁ h₂
    exact ⟨b,e.symm ▸ ht⟩
  exact ⟨⟨hN.2, Ultrafilter.of f, tendsto_iff_comap.mpr (Ultrafilter.of_le _)⟩⟩

end OAI.NumberTheory.ShaFiniteness.Thermal
