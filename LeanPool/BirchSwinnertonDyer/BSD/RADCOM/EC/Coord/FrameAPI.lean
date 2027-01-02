/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.BandFrame
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.Frames
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Det
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.Frames -- access our choice of frame
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.WidthBasic

/-! # Global width frames API

Choice of well-conditioned coordinates on width spaces.
Axes are ℕ; widths scale by D² eventually along divFilter.
The data always has enforced unit and unary cases, for use in
strict shape identities.
-/

public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open AG Filter

namespace Curve

variable (E : Curve) (A : HMat ℕ)

theorem frame_zero (D : ℕ) : E.frame 0 D = ⟨1, Frame.one _⟩ := by
  rw [frame, ite_eq_left rfl]

theorem frame_axis (i : ℕ) {w : ℝ} (hw : 0 < w) (D : ℕ) :
    E.frame (w • (QMat.unitRow i).sq) D =
      ⟨usize w D, E.axisFrame i (usize w D)⟩ := by
  let B := w • (QMat.unitRow i).sq
  have e : B.diagonal i = w := by
    simp [B, QMat.sq_unitRow, HMat.diagonal_diagId]
  have nz : B ≠ 0 := by
    intro hz
    apply hw.ne
    calc
      0 = B.diagonal i := by simp [hz]
      _ = w := e
  have h : ∃ j, test B j := ⟨i, by rw [test, e]; exact ⟨hw,rfl⟩⟩
  have unique : ∀ j, test B j → j = i := by
    intro j hj
    by_contra hne
    exact hj.1.ne (by simp [B, QMat.sq_unitRow, HMat.diagonal_diagId, hne])
  change E.frame B D = _
  rw [frame, ite_eq_right nz, dite_eq_left h, unique _ h.choose_spec, e]

variable {A}

/-- Choice property away from dimension ≤ 1. -/
theorem frame_other {s : Finset ℕ} (ha : A.Width s) (hp : A.PosDefOn s)
    (hz : A ≠ 0) (hne : ∀ i (w : ℝ), 0 < w → A ≠ w • (QMat.unitRow i).sq)
    (h : ∃ f, E.FramesOK A s f) :
    E.FramesOK A s (E.frame A) := by
  have ht : ¬∃ i, test A i := by
    rintro ⟨i,hw,he⟩
    exact hne i _ hw he
  rw [frame, ite_eq_right hz, dite_eq_right ht]
  have hf : ∃ f, E.fit A f := by
    obtain ⟨f,hf⟩ := h
    refine ⟨f, ?_⟩
    intro t ha' hp'
    have he : t = s := by
      ext i
      exact ⟨fun hi => by
               by_contra hn
               exact (hp'.diagonal_pos hi).ne' (ha.on.diagonal_eq_zero hn),
             fun hi => by
               by_contra hn
               exact (hp.diagonal_pos hi).ne' (ha'.on.diagonal_eq_zero hn)⟩
    rwa [he]
  exact Classical.epsilon_spec hf s ha hp

end Curve

/-- The chosen width frames satisfy the required conditions and have rank `det * D^(2 * card s)`
eventually. -/
class FrameAPI : Prop where
  ok (E : Curve) {A : HMat ℕ} {s : Finset ℕ}
      (h : A.Width s) (hp : A.PosDefOn s) : E.FramesOK A s (E.frame A)
  rank (E : Curve) {A : HMat ℕ} {s : Finset ℕ}
      (h : A.Width s) (hp : A.PosDefOn s) :
    ∀ᶠ D in divFilter, ((E.frame A D).frame.proj.rank : ℝ) =
      (A.restr s).det * D ^ (2 * s.card)

namespace Curve

variable (E : Curve) {A : HMat ℕ} {s : Finset ℕ}
variable (h : A.Width s) (hp : A.PosDefOn s)

include h hp

end Curve
end OAI.NumberTheory.BSD.RADCOM
