/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.PEC.Plot
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.PEC
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.JointTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerAPI
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Extend
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.Place
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Diag.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.SplitDP
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.DetBlock
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Wall.WallPD
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Spec.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.RectBasic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.MarkerProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Assemble
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.Joint.Theory

/-!
# Plots for vertical marker systems: nets

In a fixed setup (valid marker system, axes and pairing), the
slot pencils and diagonal nets underlying the generic and local plots.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.VMark.Paint
open Sheet Pen HMat Cones

-- Throughout a fixed setup.

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
  {h : Color} {v : VMark T h W P} {y z : Finset ℕ} {c K : ℝ}
variable {m : Pairing (h.curve T.E).dyadic} {p : Nat.Primes} {d w : ℝ}
  {B U J : Box} {A A' C C' D : HMat ℕ}

/-- Standing hypotheses on a vertical marker system: validity, good primes, room for the axes and a
valid signed pairing. -/
structure Setup (v : VMark T h W P) (y z : Finset ℕ) (c K : ℝ)
    (m : Pairing (h.curve T.E).dyadic) : Prop where
  valid : v.Valid y c K
  good : ∀ p ∈ P, T.E.Good p
  room : Room h y z
  pairs : m.Valid y z
  signed : m.Signed

section
variable (v y z p d w B U)

/-- The generic pencil of the slot of `v` on the `z` axes. -/
abbrev F := (v.slot z B w).gen
/-- The slot pencil reduced at the place `p` with duration `d`. -/
abbrev G := (v.slot z B w).red (W.place p) d
/-- The generic restriction map of `v` from box `B` to box `U`. -/
abbrev γ := v.gres z B U w
/-- The reduction of the restriction map at the place `p` with duration `d`. -/
abbrev ρ (D) := (W.place p).redArr d (v.res z B U w D)

/-- The grid on split diagonal widths formed from the loom nets. -/
def grid := splitDP y z fun A C => (v.loom A C).net B w
/-- The grid on split diagonal widths formed from the local loom nets at `p` with duration `d`. -/
def area := splitDP y z fun A C => (v.loom A C).locNet B w p d

end

-- As in Trials.volume_product
private theorem volume {s : Finset ℕ} (ha : A.DP s) :
    (A.restr s).det = ∏ i ∈ s, A.diagonal i := by
  rw [ha.diag.restr_eq, det_diag]
  exact (Finset.prod_congr rfl fun i _ => abs_of_pos (ha.pos i.property)).trans
    (Finset.prod_attach ..)

namespace Setup

variable (h₀ : Setup v y z c K m)
include h₀

omit [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] in
theorem dis : Disjoint y z := h₀.room.disjoint

omit [W.TorComplete] in
theorem joint : v.JointLaw y z :=
  h₀.valid.jointLaw h₀.dis

omit [W.TorComplete] in
theorem pd (B w) : (v.slot z B w).PD (y ∪ z) := h₀.joint.slot_pd B w

omit [W.TorComplete] in
theorem mem {D : HMat ℕ} (hd : D.DP (y ∪ z)) (B w) : D ∈ (v.slot z B w).dom :=
  (h₀.pd B w).mem hd.toPD

omit [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] in
theorem mem_left (ha : A.DP y) (B w) : A ∈ (v.vertical B w).dom :=
  h₀.valid.pd.mem ha.toPD

omit [W.TorComplete] [W.RRegular P] h₀ in
theorem mem_right (hc : C.DP z) : C ∈ (W.marker T z).dom :=
  (W.marker_pd T z).mem hc.toPD

omit [T.Laws] [T.Levels] [T.Bridge] in
theorem loom (ha : A.DP y) (hc : C.DP z) : (v.loom A C).Law P (.diag y z A C) m :=
  LoomTheory.law _ _ h₀.valid.full h₀.good (fun _ => h₀.room.color) ha hc h₀.pairs h₀.signed

omit [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] in
theorem mult (ha : A.DP y) (hc : C.DP z) :
    (v.loom A C).mult = (c * ∏ i ∈ y, A.diagonal i) * ∏ i ∈ z, C.diagonal i := by
  change (W.rf (v.q.X A)).ρ * W.r (W.horiz T.E C) = _
  rw [W.rho_rf, h₀.valid.full.wall.rk ha.wallPD.valid, ha.pd.restr.detP_eq, volume ha,
    W.r_horiz _ hc.toPD, volume hc]

omit [W.TorComplete] in
theorem rf (ha : A.DP y) (hc : C.DP z) :
    W.rf ((v.joint z).obj (A+C)) = (v.q.rf A).right (W.horiz T.E C) := by
  have eq : ((W.nmarker T z).obj C).widen = W.horiz T.E C :=
    Narrow.widen_ob (W.neutral_horiz T.E hc.toPD)
  rw [h₀.joint.joint_product.obj (h₀.valid.pd.mem ha.toPD) (Setup.mem_right (T := T) (W := W) hc),
    W.rf_star, h₀.valid.obj ha, eq]

omit [W.TorComplete] in
theorem obj (ha : A.DP y) (hc : C.DP z) (B w) :
    (v.slot z B w).obj (A+C) = (v.loom A C).obj B w :=
  congrArg (fun f : W.C.RF => f.S B w) (h₀.rf ha hc)

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
theorem bun (B w D) : W.Bundle ((v.slot z B w).obj D) := W.bundle_vertex (.slot ..) _

omit [W.TorComplete] in
theorem bundle_loom (ha : A.DP y) (hc : C.DP z) (B w) :
    W.Bundle ((v.loom A C).obj B w) :=
  h₀.obj ha hc B w ▸ Setup.bun B w _

omit [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] in
theorem diagonal_left (hc : C.DP z) {i} (hi : i ∈ y) :
    (A+C).diagonal i = A.diagonal i := by
  rw [diagonal_add, hc.on.diagonal_eq_zero (Finset.disjoint_left.mp h₀.dis hi), add_zero]

omit [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] in
theorem diagonal_right (ha : A.DP y) {i} (hi : i ∈ z) :
    (A+C).diagonal i = C.diagonal i := by
  rw [diagonal_add, ha.on.diagonal_eq_zero (Finset.disjoint_left.mp h₀.dis.symm hi), zero_add]

omit [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] in
theorem grid_add (ha : A.DP y) (hc : C.DP z) :
    grid v y z w B (A+C) = (v.loom A C).net B w :=
  splitDP_add _ h₀.dis ha hc

omit [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] in
theorem area_add (ha : A.DP y) (hc : C.DP z) :
    area v y z p d w B (A+C) = (v.loom A C).locNet B w p d :=
  splitDP_add _ h₀.dis ha hc

omit [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] in
theorem shape_add (ha : A.DP y) (hc : C.DP z) :
    shape y z (A+C) = .diag y z A C :=
  splitDP_add (Shape.diag y z) h₀.dis ha hc

omit [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] in
private theorem mult_add (ha : A.DP y) (hc : C.DP z) :
    c * ∏ i ∈ y ∪ z, (A+C).diagonal i = (v.loom A C).mult := by
  rw [h₀.mult ha hc, mul_assoc, Finset.prod_union h₀.dis,
    Finset.prod_congr rfl (fun i hi => h₀.diagonal_left (A := A) hc hi),
    Finset.prod_congr rfl (fun i hi => h₀.diagonal_right (C := C) ha hi)]

omit [T.Laws] [T.Levels] [T.Bridge] in
theorem grid_law (hD : D.DP (y ∪ z)) (B) :
    (grid v y z w B D).Law B (shape y z D) OAI.NumberTheory.HeckeWeil.AR.len
      (c * ∏ i ∈ y ∪ z, D.diagonal i) m := by
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  rw [h₀.grid_add ha hc, h₀.shape_add ha hc, h₀.mult_add ha hc]
  exact (h₀.loom ha hc).generic B w

omit [T.Laws] [T.Levels] [T.Bridge] in
theorem area_law (hp : p ∈ P) (hd : 0 ≤ d) (hD : D.DP (y ∪ z)) (B) :
    (area v y z p d w B D).Law B (shape y z D) W.charge
      (d * c * ∏ i ∈ y ∪ z, D.diagonal i) m := by
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  rw [h₀.area_add ha hc, h₀.shape_add ha hc, mul_assoc, h₀.mult_add ha hc]
  exact (h₀.loom ha hc).loc B w hp hd

omit [W.TorComplete] in
theorem grid_hi (hD : D.DP (y ∪ z)) (B) :
    (grid v y z w B D).hi = ((F v z w B).obj D).full := by
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  rw [h₀.grid_add ha hc, F, gen_obj, h₀.obj ha hc]
  rfl

omit [W.TorComplete] in
theorem area_hi (hD : D.DP (y ∪ z)) (B) :
    (area v y z p d w B D).hi = ((G v z p d w B).obj D).full := by
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  rw [h₀.area_add ha hc, G, red_obj, h₀.obj ha hc]
  rfl

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
theorem res_on (B U w D) :
    v.res z B U w D :ₒ (v.slot z B w).obj D ⟶ (v.slot z U w).obj D :=
  (W.isRF _).valid.res B U w

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
theorem res_epi (hU : U ≤ B) (w D) :
    (v.res z B U w D).Epi :=
  (W.isRF _).epi_res hU w

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
theorem res_comp (hJ : J ≤ U) (hU : U ≤ B) (w D) :
    v.res z U J w D ⊚ v.res z B U w D = v.res z B J w D :=
  (W.isRF _).res_comp hU hJ w

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
private theorem mid :
    (v.res z B U w D).tgt = (v.res z U J w D).src :=
  (Setup.res_on B U w D).tgt.trans (Setup.res_on U J w D).src.symm

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
theorem res_hom (B U w) : (v.slot z B w).Hom (v.slot z U w) (v.res z B U w) := by
  refine ⟨fun _ => Setup.res_on B U w _, ?_⟩
  intro D E a hD hE ha
  have on := (v.joint z).map_on D E a
  exact ((W.rack P).isHom_raw_of_on on).res B U w

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
theorem γ_hom (B U w) : (F v z w B).Hom (F v z w U) (γ v z w B U) :=
  (Setup.res_hom B U w).gen

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
theorem ρ_hom (B U) : (G v z p d w B).Hom (G v z p d w U) (ρ v z p d w B U) :=
  (Setup.res_hom ..).red ..

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
theorem γ_epi (hU : U ≤ B) (D) : (γ v z w B U D).Epi := (W.isRF _).epi_eta_res hU w

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
theorem ρ_epi (hU : U ≤ B) (D) : (ρ v z p d w B U D).Epi :=
  (W.place p).epi_redArr _ (Setup.res_epi hU w D)

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
theorem γ_comp (hJ : J ≤ U) (hU : U ≤ B) (D) :
    γ v z w U J D ⊚ γ v z w B U D = γ v z w B J D := by
  unfold γ gres
  rw [← W.η.arr_compT Setup.mid, Setup.res_comp hJ hU]

omit [T.Laws] [T.Levels] [W.TorComplete] h₀ in
theorem ρ_comp (hJ : J ≤ U) (hU : U ≤ B) (D) :
    ρ v z p d w U J D ⊚ ρ v z p d w B U D = ρ v z p d w B J D := by
  unfold ρ
  rw [← (W.place p).redArr_comp _ Setup.mid, Setup.res_comp hJ hU]

omit [W.TorComplete] in
theorem res_add (ha : A.DP y) (hc : C.DP z) :
    v.res z B U w (A+C) = (v.q.rf A).res B U w * (W.horiz T.E C).id := by
  rw [res, h₀.rf ha hc]
  rfl

omit [W.TorComplete] in
theorem grid_box (hD : D.DP (y ∪ z)) :
    (grid v y z w B D).box U = (γ v z w B U D).ker := by
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  rw [h₀.grid_add ha hc, γ, gres, h₀.res_add ha hc, W.η.arr_mulT, W.η.arr_idT, Arr.ker_mul_id]
  rfl

omit [W.TorComplete] in
theorem spec_box (hD : D.DP (y ∪ z)) :
    (W.place p).spec d ((v.slot z B w).obj D) ((grid v y z w B D).box U) =
      (area v y z p d w B D).box U := by
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  rw [h₀.grid_add ha hc, h₀.obj ha hc, h₀.area_add ha hc]
  rfl

omit [W.TorComplete] in
theorem area_box (hd : 0 ≤ d) (hD : D.DP (y ∪ z)) (hU : U ≤ B) :
    (area v y z p d w B D).box U = (ρ v z p d w B U D).ker := by
  have e := ((Setup.bun U w D).dom_bot (W.place p)).spec_comap_of_epi hd
    (Setup.bun B w D) (Setup.res_on B U w D) (Setup.ρ_epi (v := v) (z := z) hU D)
  rw [(W.place p).spec_bot hd (Setup.bun ..), Arr.comap_bot, Arr.comap_bot] at e
  rw [← h₀.spec_box hD, h₀.grid_box hD]
  exact e

omit [W.TorComplete] in
theorem spec_packet (hD : D.DP (y ∪ z)) (i g b) :
    (W.place p).spec d ((v.slot z B w).obj D) ((grid v y z w B D).packet i g b) =
      (area v y z p d w B D).packet i g b := by
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  rw [h₀.grid_add ha hc, h₀.obj ha hc, h₀.area_add ha hc]
  cases i <;> rfl

theorem packet_dom (hD : D.DP (y ∪ z)) {i} (hi : i ∈ y.disjSum z) (g b) :
    (W.place p).Dom ((v.slot z B w).obj D) ((grid v y z w B D).packet i g b) := by
  refine (W.extended p).dom ⟨Setup.bun B w D, ?_⟩
  change _ ≤ ((F v z w B).obj D).full
  rw [← h₀.grid_hi hD]
  exact (((h₀.grid_law hD B).fan hi).mem g b).2

theorem spec_carry (hd : 0 ≤ d) {D' : HMat ℕ} (hD : D.DP (y ∪ z)) (hD' : D'.DP (y ∪ z))
    {f} (on : f :ₒ (v.slot z B w).obj D ⟶ (v.slot z U w).obj D')
    {i g b} (hi : i ∈ y.disjSum z)
    (h : (W.η.arr f).map ((grid v y z w B D).packet i g b) ≤
      (grid v y z w U D').packet i g b) :
    ((W.place p).redArr d f).map ((area v y z p d w B D).packet i g b) ≤
      (area v y z p d w U D').packet i g b := by
  rw [← h₀.spec_packet hD, ← h₀.spec_packet hD']
  exact (h₀.packet_dom hD hi g b).map_spec hd (h₀.packet_dom hD' hi g b) on h

end Setup
end OAI.NumberTheory.BSD.RADCOM.VMark.Paint
