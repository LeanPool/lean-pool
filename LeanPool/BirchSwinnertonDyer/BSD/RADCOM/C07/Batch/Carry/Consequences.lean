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
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Reflected
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.ConeFold
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.TotalTensor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Red
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Carry
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.HJetProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Assemble
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Display
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.FrameProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Display.Consequences

/-! # Consequences of `DisplayLaw` -/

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

variable {L' : Arena T W P} {t : Draw} {e e' l g : ℝ}

variable {p : Nat.Primes} {d : ℝ}

private theorem spec_carry (hp : p ∈ P) (hd : 0 ≤ d)
    (h : k.Active L D) (h' : k.Active L' D) (ht : t ∈ D)
    (hs : t.Shift L.B L'.B e e' l g)
    {f f' : W.C.Arr}
    (on : f :ₒ (W.place p).red d L.slot ⟶ (W.place p).red d L'.slot)
    (packet : ∀ z b,
      f.map ((W.place p).spec d L.slot (L.packet t z b)) ≤
        (W.place p).spec d L'.slot (L'.packet t z b))
    (clk : ∀ b ≤ L'.B,
      f.map ((W.place p).redArr d (L.res (b.box (b.h + g)))).ker ≤
        ((W.place p).redArr d (L'.res b)).ker)
    (on' : f' :ₒ (W.place p).red d (L.raised t) ⟶ (W.place p).red d (L'.raised t))
    (square : ∀ a ∈ T.H t.rise,
      f' ⊚ (W.place p).redArr d (L.marker t a) =
      (W.place p).redArr d (L'.marker t a) ⊚ f)
    (i s) :
    (f * (k.ext D).id).map
        ((W.place p).spec d (k.host L D) (k.fire L D ⟨t,e,l⟩ i s)) ≤
      (W.place p).spec d (k.host L' D) (k.fire L' D ⟨t,e',l⟩ i s) := by
  rw [(DisplayLaw.get k).spec h ⟨ht,hs.left⟩ hp hd,
    (DisplayLaw.get k).spec h' ⟨ht,hs.right⟩ hp hd, map_sup, map_sup]
  refine sup_le_sup (sup_le_sup ?_
    (h.plusAt_carry h' (Draw.yProbe_mem ht i s) on on' square))
    (h.plusAt_carry h' (Draw.zProbe_mem ht i) on on' square)
  have F := h.net_fold_local (a := ⟨t,e,l⟩) ht hp hd
  have F' := h'.net_fold_local (a := ⟨t,e',l⟩) ht hp hd
  have tape := ((W.place p).killed_red hd L.slot).mul_redArr_eq
    ((W.place p).killed_red hd L'.slot) on (litSeat T W D).id
  rw [(W.place p).redArr_id] at tape
  rw [ext, Ob.id_mul, ← mul_assoc, ← tape, coneAt, coneAt, map_mul_id _ le_rfl]
  · exact mul_le_mul' (F.carry F' hs on packet clk) le_rfl
  · rw [src_mul, on.src, Ob.src_id]; exact F.le

end Active

private theorem natural (k : Kit T W P) : k.Natural where
  le h e l i s := by
    rw [Active.one_full]
    exact Active.fire_le (Engine.active_one h) _ i s
  illegal h he i s := by
    rw [Active.one_full]
    exact k.fire_dead _ _ (fun hl => he hl.legal) i s
  carries_more h h' hs b b' hf packet clk hg sq i s :=
    Active.gen_carry (Engine.active_one h) (Engine.active_one h')
      (Finset.mem_singleton_self _) hs (backdrop_singleton b) (backdrop_singleton b')
      hf packet clk hg sq i s
  carries {L L' t e e' l g f f'} h h' hs hf packet clk hg sq i s := by
    have v := Active.gen_carry (Engine.active_one h) (Engine.active_one h')
      (Finset.mem_singleton_self _) hs .one .one (f := f) (f' := f')
    simp only [mul_one, Ob.id_one, Ob.full_one] at v
    exact v hf packet clk hg sq i s
  spec_carries {p d} hp hd {L L' t e e' l g f f'} h h' hs hf packet clk hg sq i s :=
    Active.spec_carry hp hd (Engine.active_one h) (Engine.active_one h')
      (Finset.mem_singleton_self _) hs hf packet clk hg sq i s

instance naturalLaw : NaturalLaw where
  get := natural

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
