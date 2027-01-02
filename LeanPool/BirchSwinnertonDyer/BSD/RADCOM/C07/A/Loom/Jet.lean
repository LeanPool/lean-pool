/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.JetWeft
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Shape
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Shorten
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.HJetAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.UnaryAPI
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Diag.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.CoreProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.HJetProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.ShortenProof

/-!
# Unary horizontal thread API

Positive rational width. The tagged version is also useful.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Sheet Coh

variable {W : Coh} [W.Coords] {Ps : GoodSet}

/-- The unary weft on `W.unary t c` with its jet packets relabelled by `tag`. -/
def taggedJet (s : CombStage W Ps) (E : Curve) (t c : ℝ)
    (tag : E.dyadic → E.dyadic) : Weft s E.dyadic where
  obj := W.unary t c
  pkt g := (jetWeft s E t c).pkt (tag g)

theorem stage_hdy (s : CombStage W Ps) (E : Curve) (good : ∀ p ∈ Ps, E.Good p)
    {a : Color} {t : Finset ℕ} {A : HMat ℕ} (h : A.DP t) (axes : ∀ i ∈ t, color i = a) :
    IsFanFam ⊥ (s.hi (W.horiz E A)) t A.diagonal
      (fun i g x => s.sp (W.horiz E A) (W.hdy E a A i g x)) := by
  cases s with
  | gen => exact W.fam_hdy E h (Finset.Subset.refl _) axes
  | loc p d hp hd => exact W.fam_hdyAt E (good p hp) hd h (Finset.Subset.refl _) axes

variable (E : Curve) (good : ∀ p ∈ Ps, E.Good p) {c : ℝ}
include good

theorem jetWeft_zero_good (s : CombStage W Ps) (rc : RatReal c) (hc : 0 < c) :
    (jetWeft s E 0 c).Good c := by
  refine ⟨W.bundle_unary .., ?_⟩
  obtain ⟨q,rfl⟩ := rc
  have hq := Rat.cast_pos.mp hc
  have hcolor : color 0 = .E := rfl
  have hh := (stage_hdy s E good (a := .E) ((HMat.DP.diagId {0}).rat_smul hq)
    (by simp)).fan (i := 0) (by simp)
  unfold hdy at hh
  rw [W.horiz_axis E 0 hq] at hh
  simp_rw [W.hjet_axis E hcolor hq, Nat.cast_zero] at hh
  rw [HMat.diagonal_rat_smul,HMat.diagonal_diagId,ite_eq_left (by simp),mul_one] at hh
  exact hh

theorem jetWeft_iso (s : CombStage W Ps) (rc : RatReal c) (hc : 0 < c)
    (t : ℝ) {tag} (ht : SignedTag tag) :
    ∃ f, (jetWeft s E 0 c).IsIso (taggedJet s E t c tag) f := by
  obtain ⟨u,z,hz,hu⟩ : ∃ u, ∃ z : ℤ, (z = 1 ∨ z = -1) ∧ ∀ g, u + z • g = tag g := by
    obtain ⟨u,h|h⟩ := ht
    · exact ⟨u,1,.inl rfl,fun g => by rw [one_smul,h,add_comm]⟩
    · exact ⟨u,-1,.inr rfl,fun g => by rw [neg_smul,one_smul,h,add_comm]⟩
  obtain ⟨f,on',iso,m⟩ := W.jet_signed E 0 t u rc hc hz
  have i := s.F.iso_arrT iso
  refine ⟨s.F.arr f, s.F.arr_on on',i,?_⟩
  intro g x
  change (s.F.arr f).map (s.sp (W.unary 0 c) (W.jet E 0 c g x)) = _
  have b := jetWeft_zero_good E good (CombStage.gen (W := W)) rc hc
  have bx : W.Host (W.unary 0 c) (W.jet E 0 c g x) := ⟨b.bundle,(b.fan.mem g x).2⟩
  rw [s.map_sp bx (W.bundle_unary t c) on' i.mono, m, hu]
  rfl

theorem taggedJet_good (s : CombStage W Ps) (rc : RatReal c) (hc : 0 < c)
    (t : ℝ) {tag} (ht : SignedTag tag) :
    (taggedJet s E t c tag).Good c := by
  obtain ⟨_,i⟩ := jetWeft_iso E good s rc hc t ht
  exact (jetWeft_zero_good E good s rc hc).of_iso i (W.bundle_unary ..)

theorem jetWeft_good (s : CombStage W Ps) (rc : RatReal c) (hc : 0 < c) (t : ℝ) :
    (jetWeft s E t c).Good c :=
  taggedJet_good E good s rc hc t .id

theorem jetWeft_shorten (s : CombStage W Ps) (t : ℝ) {d : ℝ}
    (rc : RatReal c) (rd : RatReal d) (hd : 0 ≤ d) (hlt : d < c)
    (g : E.dyadic) :
    ∃ f, (jetWeft s E t c).Shortens (jetWeft s E t (c-d)) g d f := by
  cases s with
  | gen =>
    obtain ⟨f,h⟩ := W.jet_shorten E t g rc rd hd hlt
    exact ⟨f,h.on,h.mono,h.im,h.same,h.other⟩
  | loc p u hp hu =>
    obtain ⟨f,h⟩ := W.spec_jet_shorten E t g rc rd hd hlt (good p hp) hu
    exact ⟨f,h.on,h.mono,h.im,h.same,h.other⟩

end OAI.NumberTheory.BSD.RADCOM.Cones
