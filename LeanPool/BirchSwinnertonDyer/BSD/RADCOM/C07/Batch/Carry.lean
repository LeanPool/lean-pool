/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Tasks
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Frame
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.HJetAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Reflected
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.ConeFold
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.TotalTensor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Red
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.HJetProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Assemble
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.FrameProof

/-!
# Fusion and vertical naturality laws

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}

open Arr

namespace Active

variable {a : Ask}

private theorem fire_union {S} (hs : k.Active L S) (hd : Compatible D)
    (h : k.Active L (S ∪ D)) (sep : Separate S D) (ha : a.t ∈ S) (i s) :
    k.fire L (S ∪ D) a i s = k.fire L S a i s * (k.engine.gext D).full := by
  by_cases hl : a.t.w.Legal L.B a.e a.l
  · rw [k.fire_live _ _ ⟨Finset.mem_union_left _ ha,hl⟩, k.fire_live _ _ ⟨ha,hl⟩,
      hs.cone_union hd h sep ha,
      hs.plus_union hd h sep (Draw.yProbe_mem ha i s),
      hs.plus_union hd h sep (Draw.zProbe_mem ha i),
      Cut.sup_mul_cut, Cut.sup_mul_cut]
  · rw [k.fire_dead _ _ (fun l => hl l.legal), k.fire_dead _ _ (fun l => hl l.legal)]
    change (W.η.ob (L.slot * k.ext _)).full = _
    rw [k.ext_union hs.compat hd sep, ← mul_assoc, W.η.ob_mulT, Ob.full_mul]
    rfl

private theorem hit (h : k.Active L D) (ha : a.t ∈ D) (i s) :
    k.engine.hit L D a i s = k.fire L D a i s := by
  have eq : {a.t} ∪ D.erase a.t = D := by simp [ha]
  have u := fire_union (h.one ha) (h.compat.erase a.t) (eq.symm ▸ h)
    (h.compat.sep_erase ha) (a := a) (Finset.mem_singleton_self _) i s
  rw [eq] at u
  exact u.symm

end Active

instance fusionLaw : FusionLaw where
  get _ := ⟨fun h => Active.hit h⟩

namespace Active

variable {L' : Arena T W P} {t : Draw} {e e' l g : ℝ}

theorem gen_carry
    (h : k.Active L D) (h' : k.Active L' D) (ht : t ∈ D)
    (hs : t.Shift L.B L'.B e e' l g)
    {U U' : W.G.Ob} (b : Backdrop U D) (b' : Backdrop U' D)
    {f f' : W.G.Arr}
    (on : f :ₒ L.gslot * U ⟶ L'.gslot * U')
    (packet : ∀ z d, f.map (L.packet t z d * U.full) ≤ L'.packet t z d * U'.full)
    (clk : ∀ a ≤ L'.B,
      f.map (L.clk (a.box (a.h + g)) * U.full) ≤ L'.clk a * U'.full)
    (on' : f' :ₒ W.η.ob (L.raised t) * U ⟶ W.η.ob (L'.raised t) * U')
    (square : ∀ a ∈ T.H t.rise,
      f' ⊚ W.η.arr (L.marker t a) * U.id = W.η.arr (L'.marker t a) * U'.id ⊚ f)
    (i s) :
    (f * (W.η.ob (k.ext D)).id).map (k.fire L D ⟨t,e,l⟩ i s * U.full) ≤
      k.fire L' D ⟨t,e',l⟩ i s * U'.full := by
  rw [k.fire_live _ _ ⟨ht,hs.left⟩, k.fire_live _ _ ⟨ht,hs.right⟩]
  simp only [Cut.sup_mul_cut, Arr.map_sup]
  refine sup_le_sup (sup_le_sup ?_
    (h.plus_carry h' (Draw.yProbe_mem ht i s) b b' on on' square))
    (h.plus_carry h' (Draw.zProbe_mem ht i) b b' on on' square)
  have p := (h.cone_fold (a := ⟨t,e,l⟩) ht).behind (b (k.ext_tint h.compat))
  have q := (h'.cone_fold (a := ⟨t,e',l⟩) ht).behind (b' (k.ext_tint h'.compat))
  exact p.carry q hs on packet clk

variable {p : Nat.Primes} {d : ℝ}

omit [T.Laws] [T.Levels] [W.Scaled] [W.TorComplete] in
theorem one_full (k : Kit T W P) (L : Arena T W P) (t) :
    L.gslot * k.engine.gx t = k.ghost L {t} := (W.η.ob_mulT ..).symm

end Active

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
