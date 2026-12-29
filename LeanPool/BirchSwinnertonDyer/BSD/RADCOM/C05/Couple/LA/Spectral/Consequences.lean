/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.Response
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Theory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.DetBlock
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.LA.Density
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Diag
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.SlotBasic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.PairsBasic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.QMat.Cast
import Mathlib.Analysis.Matrix.Spectrum
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.LA.Spectral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.LA.Atom
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Proof

/-! # Consequences of `AtomAPI` -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology

namespace Density

variable {k : Kinds} {p : Pairs} {pool : Set ℕ}

variable {ι : Type} [Fintype ι]

open scoped Classical in
theorem diagonal (hp : p.Valid k pool) (b : ℕ) (X : QMat (Fin b) (Fin b))
    (t : Fin b → ℚ) (hr : X.EntriesIn qRat) (hu : IsUnit X) (ht : ∀ i, 0 < t i) :
    ∃ S, (p.run k 0 b).Same S ∧ Test b S ∧
      X.cov.pull (p.proj false b) +
        ((HMat.diag fun i => t i).pull X⁻¹).pull (p.proj true b) = S.width := by
  let M := X.adj * p.proj false b
  let N := X⁻¹ * p.proj true b
  have hM : M.Graded (fun _ => qRat) (fun _ => false) k :=
    QMat.Graded.mul ⟨by intros; rfl, hr.adj⟩ (hp.graded_proj _ _ _)
  have hN : N.Graded (fun _ => qRat) (fun _ => true) k :=
    QMat.Graded.mul ⟨by intros; rfl, hr.inv⟩ (hp.graded_proj _ _ _)
  let a (i : Fin b) : AtomPair k :=
    ⟨QMat.unitRow i * M, QMat.unitRow i * N,
      (QMat.Graded.unitRow _).mul hM, (QMat.Graded.unitRow _).mul hN⟩
  let S := ∑ i, (a i).slot (t i)
  have hMN : M.adj * N = p.pairing b := by
    unfold M N Pairs.pairing
    rw [QMat.adj_mul, QMat.adj_adj, QMat.mul_assoc,
      ← QMat.mul_assoc X, QMat.mul_inv hu, QMat.one_mul]
  have he : S.pair = p.form b := by
    apply HMat.ext
    simp only [S, Slot.pair_sum, AtomPair.slot_pair, HMat.mat_sum,
      AtomPair.mat_pair, a, Finset.sum_add_distrib, cross, Pairs.mat_form]
    rw [← hMN, QMat.adj_mul M.adj N, QMat.adj_adj M]
  refine ⟨S, ?_, ⟨a, t, ht, rfl⟩, ?_⟩
  · refine Slot.Same.of_fits (hp.run_independent b) ?_ ((hp.run_pair b).trans he.symm) ?_
    · rw [hp.run_shape b]
      apply QMat.RowLE.trans _ S.pairing.rowLE
      rw [he]
      exact ⟨_, (hp.form_mul_form (le_refl b)).symm⟩
    · rw [Pairs.run_fin]
      simp only [S, Slot.size_sum, AtomPair.slot_size]
  · have hM' : X.cov.pull (p.proj false b) = ∑ i : Fin b, (QMat.unitRow i * M).sq := by
      rw [← QMat.sq_adj, ← QMat.sq_mul]
      simpa only [HMat.diag_one, HMat.one_pull, Pi.one_apply, one_smul] using
        diag_pull 1 M
    dsimp only [S]
    rw [hM', ← HMat.pull_mul, diag_pull, ← Finset.sum_add_distrib, Slot.width_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AtomPair.slot_width _ (ht i), AtomPair.width, Rat.cast_smul_eq_qsmul]

open scoped Classical in
theorem thick (hp : p.Valid k pool) (b : ℕ) :
    Thick (p.run k 0 b) (Test b) := by
  intro L hL
  have hs := hL.shape
  rw [hp.run_shape] at hs
  obtain ⟨A, ha, har, hae⟩ := exists_leg hp b false L.shape hs
  obtain ⟨B, hb, hbr, hbe⟩ := exists_leg hp b true L.shape hs
  let f := fun w : HMat (Fin b) × HMat (Fin b) =>
    w.1.pull (p.proj false b) + w.2.pull (p.proj true b)
  have hf : Continuous f :=
    ((HMat.pullL _).continuous.comp continuous_fst).add
      ((HMat.pullL _).continuous.comp continuous_snd)
  have he : f (A,B) = L.width := by
    dsimp [f]; rw [hae, hbe, ← Shape.I_add, L.shape.part_add_part]
  rw [← he]
  refine closure_mono ?_ (mem_closure_image hf.continuousAt (closure_pairs ha har hb hbr))
  rintro _ ⟨w, ⟨X, t, hr, hu, ht, rfl⟩, rfl⟩
  exact diagonal hp b X t hr hu ht

end Density

namespace Density

variable {k : Kinds}

open scoped Classical in
theorem atom_pred (a : AtomPair k) (t : ℚ) (ht : 0 < t)
    (hi : (a.slot t).Independent) (c : ℝ) :
    pred c (a.slot t) = max ((t : ℝ) - c^2) 0 / t := by
  have hi1 := hi.congr (a.same t 1)
  have hr : (a.width 1).mat.rank = 2 := by
    rw [← a.slot_width one_pos]
    exact hi1.dim.trans (a.slot_size _)
  have he := (a.same 1 t).shape.relDelta ((a.slot t).width + c • (a.slot t).pair)
  change (a.slot 1).width.relDelta _ =
    (a.slot 1).width.relDelta (a.slot t).width * pred c (a.slot t) at he
  rw [a.area hi1 ht, a.slot_width one_pos, a.slot_width ht, a.slot_pair, atom_delta a hr] at he
  rw [he, mul_div_cancel_left₀ _ (by positivity)]

end Density

open Density

open scoped Classical in
public instance volumeDensity : VolumeDensity := by
  constructor
  intro k p pool hp b _ u _ R hR T hT l ad v resp h κ hκ diag S hS
  subst T
  change Tendsto _ _ (𝓝 (pred (Real.sqrt κ) S))
  apply extend (thick hp b) (by rw [hR, Slot.pair_bare]) hS resp h
  rintro _ hm ⟨a, t, ht, rfl⟩
  have hi := (hp.run_independent b).congr hm
  specialize diag a (hm.trans (.sum fun i _ => (a i).same _ _)) t ht
  rwa [pred_sum _ _ _ hi, Finset.prod_congr rfl (g := fun i => max ((t i : ℝ) - κ) 0 / t i)
    (fun i hi' => by rw [atom_pred _ _ (ht i) (hi.of_mem hi'), Real.sq_sqrt hκ])]

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
