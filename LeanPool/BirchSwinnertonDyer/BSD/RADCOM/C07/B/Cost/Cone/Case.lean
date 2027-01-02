/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.Cost.Cone.Simplex
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.TotalTensor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Cross
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.BoxBasic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.Cost.RetroTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.Cost.Cone.Strip
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Theory

import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.Cost.Cone.Horizontal
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.NetBasic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Ops.Tensor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Cost
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.BundleLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.CoreProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.HJetProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Provider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Assemble
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.Cost.Mean.Theorem
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.Retrofit.Engine
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Theory.Consequences

/-!
# Configuration and comparison test for cone cost

We package all parameters and hypotheses of the estimate.
Write Y for the charged cone test and X for the cheaper test
on an enlarged vertical slot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones.CostProof

open Sheet

/-- The parameters and hypotheses of the cone cost estimate, comparing a charged test with a cheaper
one on an enlarged vertical slot. -/
structure Case (W : Coh) [W.Coords] (Ps : GoodSet) [W.RRegular Ps]
    (E : Curve) (ι : Type) where
  /-- The finite set of axes of the charged test. -/
  y : Finset ℕ
  /-- The real constant `c` in the fullness hypothesis on `q`. -/
  c : ℝ
  /-- The real constant `K` in the fullness hypothesis on `q`. -/
  K : ℝ
  /-- The packet system used in the estimate. -/
  q : PacketRF W Ps E
  /-- The restriction family assigned to each width. -/
  G : HMat ℕ → W.C.RF
  /-- The finite set of indices `I` of the configuration. -/
  I : Finset ℕ
  /-- The finite set of indices `z` of the configuration. -/
  z : Finset ℕ
  /-- The index map `j` of the configuration. -/
  j : ℕ → ℕ
  /-- The box of the configuration. -/
  B : Box
  /-- The width matrix `A` of the configuration. -/
  A : HMat ℕ
  /-- The width matrix `A'` of the configuration. -/
  A' : HMat ℕ
  /-- The width matrix `C` of the configuration. -/
  C : HMat ℕ
  /-- The real constant `L` of the configuration. -/
  L : ℝ
  /-- The real constant `T` of the configuration. -/
  T : ℝ
  /-- The natural number `N` of the configuration. -/
  N : ℕ
  /-- The object `M` of `W.C` in the configuration. -/
  M : W.C.Ob
  /-- The finite set of indices in `ι` used. -/
  s : Finset ι
  /-- The dyadic value attached to each index and natural number. -/
  τ : ι → ℕ → E.dyadic
  /-- The cut attached to each index in `ι`. -/
  U : ι → W.G.Cut
  /-- The real constant `F` of the configuration. -/
  F : ℝ
  good : ∀ p ∈ Ps, E.Good p
  full : q.Full y c K
  retro : q.Retrofit y K G
  p : CostParams y I z j B A A' C L T N
  neutral : W.Neutral M
  cuts : ∀ a ∈ s, W.Reg M (U a)
  nn : 0 ≤ F
  fee : ∀ t ∈ Set.Icc 0 T, W.Fee (W.horiz E C * M)
    ((q.loom E .E A C).horizontalTest z (W.η.ob M) s τ U t) (F * W.r (W.horiz E C * M))

namespace Case

variable {W : Coh} [W.Coords] {Ps : GoodSet} [W.RRegular Ps] {E : Curve} {ι : Type}
  (k : Case W Ps E ι)

/-- The mass of the box `k.B`. -/
abbrev w := k.B.mass
/-- The restriction-family object at width `k.A`, box `k.B` and mass `k.w`. -/
abbrev V := (k.G k.A).S k.B k.w
/-- The restriction-family object at the enlarged width `k.A'`. -/
abbrev V' := (k.G k.A').S k.B k.w
/-- The horizontal object at width `k.C`. -/
abbrev Z := W.horiz E k.C
/-- The tensor product of the horizontal object and the spectator `k.M`. -/
abbrev H := k.Z * k.M
/-- The generic object of the packet system at width `k.A`. -/
abbrev Vg := k.q.gS k.A k.B k.w
/-- The generic object of the packet system at width `k.A'`. -/
abbrev Vg' := k.q.gS k.A' k.B k.w
/-- The generic image of the horizontal object. -/
abbrev Zg := W.η.ob k.Z
/-- The generic image of the spectator. -/
abbrev Mg := W.η.ob k.M
/-- The tensor product of the generic horizontal object and spectator. -/
abbrev Hg := k.Zg * k.Mg

/-- The loom of the packet system for widths `k.A` and `k.C`. -/
abbrev loom : Loom W E.dyadic := k.q.loom E .E k.A k.C
/-- The offset pairing of the case with label shift `τ`. -/
abbrev pair (τ : ℕ → E.dyadic) := Pairing.offset k.I k.j τ
/-- The diagonal shape on the axes `y`, `z` with widths `A`, `C`. -/
abbrev shape := Shape.diag k.y k.z k.A k.C
/-- The net of the loom at the box and mass of the case. -/
abbrev net := k.loom.net k.B k.w
/-- The generic image of the loom object. -/
abbrev ambient := W.η.ob (k.loom.obj k.B k.w)
/-- The cone cut of the net for the constant test with level `t` and slope `k.L`. -/
abbrev cone (τ : ℕ → E.dyadic) (t : ℝ) :=
  k.net.cone k.B (k.pair τ) (.const k.I t k.L)

/-- The interval of ages from `0` to the height of the box. -/
abbrev Ages := Set.Icc 0 k.B.h
/-- The box on the full band with height `u`. -/
abbrev box (u : ℝ) := k.B.band.box u
/-- The kernel of the generic restriction map from `k.B` to the prefix box at age `u`. -/
abbrev pre (u : ℝ) :=
  (W.η.arr ((k.q.rf k.A').res k.B (k.box u) k.w)).ker

/-- Horizontal simplex test with spectator. -/
abbrev test := k.Zg.horizontalTest (W.hdy E .E k.C) k.z k.Mg k.s k.τ k.U

/-- Comparison test on V' × H. -/
def X (t : ℝ) :=
  meets (k.Vg' * k.Hg).full fun u : k.Ages =>
    k.Vg'.cross k.Hg (k.pre u) (k.test (t - k.L * u))

/-- Target test on V × H. -/
def Y (t : ℝ) :=
  fmeet (k.ambient * k.Mg).full k.s fun a =>
    k.ambient.cross k.Mg (k.cone (k.τ a) t) (k.U a)

theorem etaV : W.η.ob k.V = k.Vg := k.retro.eta k.p.dp _ _
theorem etaV' : W.η.ob k.V' = k.Vg' := k.retro.eta k.p.enlarged _ _
theorem etaH : W.η.ob k.H = k.Hg := W.η.ob_mulT _ _
theorem ambient_eq : k.ambient = k.Vg * k.Zg := W.η.ob_mulT _ _

theorem box_le {u} (hu : u ∈ k.Ages) : k.box u ≤ k.B :=
  Box.band_box_le hu.2

theorem etaX : W.η.ob (k.V' * k.H) = k.Vg' * k.Hg := by
  rw [W.η.ob_mulT, k.etaV', k.etaH]

theorem etaY : W.η.ob (k.V * k.H) = k.ambient * k.Mg := by
  rw [W.η.ob_mulT, k.etaV, k.etaH, k.ambient_eq, mul_assoc]

theorem ub {a} (ha : a ∈ k.s) : k.U a ≤ k.Mg.full := (k.cuts a ha).le

theorem bundleV : W.Bundle k.V := (k.retro.rf k.p.dp).bundle_S ..
theorem bundleV' : W.Bundle k.V' := (k.retro.rf k.p.enlarged).bundle_S ..

theorem neutralH : W.Neutral k.H :=
  (W.neutral_horiz E k.p.horiz.toPD).mul k.neutral

theorem L_nn : 0 ≤ k.L := (Real.exp_pos _).le.trans k.p.slope

theorem pre_bound (u) : k.pre u ≤ k.Vg'.full := by
  have h := W.η.arr_on ((k.retro.rf k.p.enlarged).valid.res k.B (k.box u) k.w)
  rw [pre, Vg', ← k.retro.res k.p.enlarged, ← k.retro.eta k.p.enlarged, ← h.src]
  exact Arr.ker_le_full _

theorem pre_anti : Antitone fun u : k.Ages => k.pre u := by
  intro u v h
  have le : k.box u ≤ k.box v := Box.box_le_box le_rfl h
  have rf := k.retro.rf k.p.enlarged
  dsimp only [pre]
  rw [← k.retro.res k.p.enlarged, ← k.retro.res k.p.enlarged,
    ← rf.res_comp (k.box_le v.property) le, W.η.arr_compT]
  · exact Arr.ker_le_ker_comp _ _
  · rw [(rf.valid.res ..).tgt, (rf.valid.res ..).src]

theorem test_bound (t) : k.test t ≤ k.Hg.full := Ob.horizontalTest_bound ..

theorem X_bound (t) : k.X t ≤ (k.Vg' * k.Hg).full := meets_le_self ..

theorem test_anti : Antitone k.test := Ob.horizontalTest_antitone ..

theorem X_anti : Antitone k.X :=
  fun _ _ le => meets_mono le_rfl fun _ =>
    Ob.cross_mono _ _ le_rfl (k.test_anti (sub_le_sub_right le _))

section
theorem test_nonpos {t} (ht : t ≤ 0) : k.test t = k.Hg.full := by
  obtain ⟨i,hi⟩ := k.p.nonempty
  exact Ob.horizontalTest_nonpos _ ht ⟨_,k.p.bij.mapsTo hi⟩
    (fun _ hj => ((W.fam_hdy E k.p.horiz (Finset.Subset.refl _) k.p.axes).fan hj).zero)
    (fun _ ha => k.ub ha)

theorem X_nonpos {t} (ht : t ≤ 0) : k.X t = (k.Vg' * k.Hg).full := by
  refine le_antisymm (k.X_bound t) (le_meets le_rfl fun u => ?_)
  rw [k.test_nonpos (sub_nonpos.mpr (ht.trans (mul_nonneg k.L_nn u.property.1))),
    Ob.cross_full_right (k.pre_bound _)]

theorem test_fee {t} (ht : t ≤ k.T) : W.Fee k.H (k.test t) (k.F * W.r k.H) := by
  rcases le_total 0 t with h|h
  · exact k.fee t ⟨h,ht⟩
  rw [k.test_nonpos h, ← k.etaH]
  exact fee_full k.neutralH.bundle (mul_nonneg k.nn (W.r_nonneg _))

end

/-- Frequency-height scale. -/
def R := k.B.nuLo * k.B.h / k.B.ell

theorem R_nn : 0 ≤ k.R :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le k.B.h_nonneg) k.B.ell_pos.le

/-- The constant `(k.K + 2) * k.R + k.F`. -/
def J := (k.K + 2) * k.R + k.F

theorem X_fee
  [W.TorComplete]
    {t} (ht : t ≤ k.T) : W.Fee (k.V' * k.H) (k.X t) (k.J * W.r (k.V' * k.H)) := by
  rw [X, J, ← k.etaV', ← k.etaH]
  refine stair k.bundleV' k.neutralH.bundle k.pre_anti ?_
    (mul_nonneg (add_nonneg k.full.K_nonneg (by norm_num)) k.R_nn) k.nn ?_ ?_
  · exact fun _ _ le => k.test_anti (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr le) k.L_nn) _)
  · intro u
    have eq : (k.K+2) * k.R * W.r k.V' =
        W.r k.V' * ((k.K+2) * k.B.nuLo * (k.B.h / k.B.ell)) := by unfold R; ring
    rw [eq]
    exact k.retro.pre k.full.K_nonneg k.p.enlarged k.B u.property
  · exact fun u => k.test_fee ((sub_le_self _ (mul_nonneg k.L_nn u.property.1)).trans ht)

theorem d_nonneg : 0 ≤ W.d k.V' :=
  let h := k.retro.rf k.p.enlarged
  h.d_S_nonneg (h.maxEval.eval_epi le_rfl)

theorem X_qdeg_nonneg
    (x) (hx : W.Reg (k.V' * k.H) x) : 0 ≤ W.qdeg (k.V' * k.H) x :=
  let h := (k.retro.rf k.p.enlarged).right k.neutralH
  h.qdeg_S_nonneg (h.maxEval.eval_epi (B := k.B) le_rfl) hx

theorem pair_valid (τ) : (k.pair τ).Valid k.y k.z :=
  ⟨k.p.left, fun _ hi => k.p.bij.mapsTo hi, k.p.bij.injOn⟩

theorem Y_bound (t) : k.Y t ≤ (k.ambient * k.Mg).full := fmeet_le_self ..

variable [W.TorComplete]

theorem law (τ) : k.net.Law k.B k.shape OAI.NumberTheory.HeckeWeil.AR.len k.loom.mult (k.pair τ) :=
  (LoomTheory.law E .E k.full k.good k.p.axes k.p.dp k.p.horiz (k.pair_valid τ)
    (fun _ _ => SignedTag.plus _)).generic k.B k.w

theorem cone_bound (τ t) : k.cone τ t ≤ k.ambient.full :=
  ((k.law τ).cone_mem le_rfl (Finset.Subset.refl _)).2

theorem Y_anti : Antitone k.Y :=
  fun _ _ le => fmeet_mono le_rfl fun _ _ =>
    Ob.cross_mono _ _ ((k.law _).cone_const_antitone _ le) le_rfl

theorem Y_nonpos {t} (ht : t ≤ 0) : k.Y t = (k.ambient * k.Mg).full := by
  refine le_antisymm (k.Y_bound t) (le_fmeet le_rfl fun a ha => ?_)
  have : k.cone (k.τ a) t = k.ambient.full := (k.law _).cone_const_nonpos _ ht k.p.nonempty
  rw [this, Ob.cross_full_left _ (k.ub ha)]

end Case
end OAI.NumberTheory.BSD.RADCOM.Cones.CostProof
