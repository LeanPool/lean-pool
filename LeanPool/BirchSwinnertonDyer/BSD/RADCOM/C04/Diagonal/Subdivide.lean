/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Series
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.OneBand
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.DepthBasic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Saturation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.OneBand.Consequences

/-!
# Subdivide to finish three-point estimate

Packet cuts on a whole band are exactly the intersection of the
preimages from subbands. We apply the quota bound to the finer bands
and sum, then let the mesh of depth steps shrink.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Filter Sheet OAI.NumberTheory.HeckeWeil.AR Topology

variable {W : Coh} [W.Zonal]

section Excess
variable {A : W.C.Ob}
variable {ι : Type} {B : ι → W.C.Ob} {f : ι → W.C.Arr} {Y : ι → W.G.Cut}

omit [W.Zonal] in
theorem joint_len (hf : ∀ i, f i :ₒ A ⟶ B i)
    (s : Finset ι) (X : W.G.Cut) (hx : X ≤ (W.η.ob A).full)
    (hm : ∀ i ∈ s, (W.η.arr (f i)).map X ≤ Y i) :
    ∃ U ≤ X, (∀ i ∈ s, U ≤ (W.η.arr (f i)).ker) ∧
      len X ≤ len U + ∑ i ∈ s, len (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X, le_rfl, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨U,hu,hk,hl⟩ := ih (fun i hi => hm _ (Finset.mem_insert_of_mem hi))
    let g := W.η.arr (f i)
    refine ⟨U ⊓ g.ker, inf_le_left.trans hu, fun j hj => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_right
      · exact inf_le_left.trans (hk j hj)
    rw [Finset.sum_insert hi]
    have hn := len_mono ((g.map_mono hu).trans (hm _ (Finset.mem_insert_self ..)))
    have hu' : U ≤ g.src.full := by simpa [g,(hf i).src] using hu.trans hx
    linarith only [hn, hl, g.len_map_add hu']

end Excess

theorem Upper.sum {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℝ} {c : ι → ℝ}
    (h : ∀ i, Upper (f i) highFilter (c i)) :
    Upper (fun n => ∑ i ∈ s, f i n) highFilter (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Upper.of_tendsto tendsto_const_nhds
  | @insert i s hi ih => simpa [hi] using (h i).add ih

namespace Series
variable {E : Curve} {K : Box → Kite W E} {Ps : GoodSet} {a : ℝ}
  (h : Series K Ps a) (B : Box)
include h

end Series

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
