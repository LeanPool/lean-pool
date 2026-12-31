/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.NativeWindow

/-! # FiniteAperture for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest Stage1Native.SharedAction LeanDirac

/-- The interior that can remain unaffected after `n` local C19 steps. -/
def interior (R : ℤ) (n : ℕ) (x : CubicSite) : Prop :=
  ∀ a : Fin 3, |x a| + (n : ℤ) ≤ R

private theorem c19_coord_abs_le_one (a : Fin 3) (d : C19Neighbor) :
    |c19Coord a d| ≤ 1 := by
  fin_cases a <;> fin_cases d <;> norm_num [c19Coord]

private theorem interior_mono {R : ℤ} {n : ℕ} {x : CubicSite}
    (h : interior R (n + 1) x) : interior R n x := by
  intro a
  have ha := h a
  dsimp [interior] at ha
  omega

private theorem interior_neighbor {R : ℤ} {n : ℕ} {x : CubicSite}
    (h : interior R (n + 1) x) (d : C19Neighbor) :
    interior R n (infiniteC19Neighbor x d) := by
  intro a
  have ha := h a
  have hb := c19_coord_abs_le_one a d
  have hc := abs_add_le (x a) (c19Coord a d)
  dsimp [interior, infiniteC19Neighbor] at ha ⊢
  omega

/-- If two fields agree on the site and its halo, their native stiffness
agrees there. This is the infinite-lattice analogue of the finite-site cone
in LeanStressEnergyDerivation; that theorem assumes a finite site type. -/
private theorem stiffness_agree {R : ℤ} {n : ℕ}
    {f g : ScalarField}
    (h : ∀ x, interior R n x → f x = g x)
    {x : CubicSite} (hx : interior R (n + 1) x) :
    stiffness f x = stiffness g x := by
  have hc : f x = g x := h x (interior_mono hx)
  have hneighbor (d : C19Neighbor) :
      infiniteGeometry.neighbor x d = infiniteC19Neighbor x d := by
    funext a
    fin_cases a <;> fin_cases d <;> rfl
  have hn (d : C19Neighbor) :
      f (infiniteGeometry.neighbor x d) = g (infiniteGeometry.neighbor x d) :=
    by rw [hneighbor d]; exact h _ (interior_neighbor hx d)
  simp [stiffness, difference19, Stage1Native.scalarC19Laplacian,
    hc, hn]

/-- Exact synchronous two-layer evolution of the free transverse tangent. -/
def runPair (dt : ℝ) (old now : ScalarField) :
    ℕ → ScalarField × ScalarField
  | 0 => (old, now)
  | n + 1 =>
      let p := runPair dt old now n
      (p.2, fun x => transverseStep dt p.1 p.2 x)

/-- Equality on a finite initial aperture propagates into its shrinking
interior. No site is updated in place and no external boundary force enters. -/
theorem finite_aperture_domain (dt : ℝ) (R : ℤ)
    (old now old' now' : ScalarField)
    (hOld : ∀ x, interior R 0 x → old x = old' x)
    (hNow : ∀ x, interior R 0 x → now x = now' x)
    (n : ℕ) (x : CubicSite) (hx : interior R n x) :
    (runPair dt old now n).1 x = (runPair dt old' now' n).1 x ∧
    (runPair dt old now n).2 x = (runPair dt old' now' n).2 x := by
  have hAll : ∀ n x, interior R n x →
      (runPair dt old now n).1 x = (runPair dt old' now' n).1 x ∧
      (runPair dt old now n).2 x = (runPair dt old' now' n).2 x := by
    intro k
    induction k with
    | zero =>
        intro y hy
        exact ⟨hOld y hy, hNow y hy⟩
    | succ k ih =>
        intro y hy
        have hcenter := ih y (interior_mono hy)
        have hstep : transverseStep dt (runPair dt old now k).1
            (runPair dt old now k).2 y =
            transverseStep dt (runPair dt old' now' k).1
              (runPair dt old' now' k).2 y := by
          unfold transverseStep
          rw [hcenter.1, hcenter.2]
          rw [stiffness_agree (fun z hz => (ih z hz).2) hy]
        simpa only [runPair] using And.intro hcenter.2 hstep
  exact hAll n x hx

/-- Restrict a scalar lattice field to a finite transverse aperture. -/
noncomputable def apertureField (R : ℤ) (f : ScalarField) : ScalarField :=
  by classical exact fun x => if interior R 0 x then f x else 0

private theorem aperture_agree (R : ℤ) (f : ScalarField) (x : CubicSite)
    (h : interior R 0 x) : apertureField R f x = f x := by
  simp [apertureField, h]

theorem native_packet_pair (dt : ℝ) (F : Spectrum)
    (hs : StableStep dt) (n : ℕ) :
    runPair dt (packetAt dt F 0) (packetAt dt F 1) n =
      (packetAt dt F n, packetAt dt F (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [runPair, ih, Nat.add_assoc]
      congr 1
      funext x
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (packet_recurrence dt F hs n x).symm

/-- Evaluate the finite-aperture packet from its spectral data. -/
noncomputable def aperturePacketAt (dt : ℝ) (F : Spectrum)
    (R : ℤ) (n : ℕ) : ScalarField :=
  (runPair dt (apertureField R (packetAt dt F 0))
    (apertureField R (packetAt dt F 1)) n).1

theorem finite_aperture_matches_packet (dt : ℝ) (F : Spectrum)
    (hs : StableStep dt) (R : ℤ) (n : ℕ) (x : CubicSite)
    (hx : interior R n x) :
    aperturePacketAt dt F R n x = packetAt dt F n x := by
  unfold aperturePacketAt
  have h := (finite_aperture_domain dt R
    (apertureField R (packetAt dt F 0))
    (apertureField R (packetAt dt F 1))
    (packetAt dt F 0) (packetAt dt F 1)
    (fun y hy => aperture_agree R _ y hy)
    (fun y hy => aperture_agree R _ y hy) n x hx).1
  rw [h, native_packet_pair dt F hs n]

/-- A genuinely spatially truncated preparation obeys the same central
finite-tick error as the ideal ring packet while the C19 cone fits inside the
aperture. The annular spectrum itself is still a hypothesis. -/
theorem finite_aperture_transverse_ring_window
    {dt r q radialWidth axialWidth : ℝ}
    (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (hr : 0 ≤ r) (hradial : 0 ≤ radialWidth) (haxial : 0 ≤ axialWidth)
    (F : Spectrum)
    (hsupport : HasTransverseRingSupport F r q radialWidth axialWidth)
    (R : ℤ) (N n : ℕ) (hn : n ≤ N) (x : CubicSite)
    (hx : interior R n x) :
    ‖aperturePacketAt dt F R n x - referenceBeam dt q F n x‖ ≤
      (N : ℝ) *
        (3 * dt * r * C19Airy.velocityBudget dt r +
          dt * (6 / 19 : ℝ) * (radialWidth + axialWidth ^ 2)) *
        spectralMass F := by
  rw [finite_aperture_matches_packet dt F
    (step_stable_small dt hdt hsmall) R n x hx]
  exact native_transverse_ring_window hdt hsmall hr hradial haxial
    F hsupport N n hn x

/-- In particular the central site retains the conditional ring profile
through the entire declared tick window whenever the aperture reaches at
least that many C19 bonds in every coordinate. -/
theorem central_aperture_transverse_ring_window
    {dt r q radialWidth axialWidth : ℝ}
    (hdt : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (hr : 0 ≤ r) (hradial : 0 ≤ radialWidth) (haxial : 0 ≤ axialWidth)
    (F : Spectrum)
    (hsupport : HasTransverseRingSupport F r q radialWidth axialWidth)
    (R : ℤ) (N n : ℕ) (hn : n ≤ N) (hR : (N : ℤ) ≤ R) :
    ‖aperturePacketAt dt F R n 0 - referenceBeam dt q F n 0‖ ≤
      (N : ℝ) *
        (3 * dt * r * C19Airy.velocityBudget dt r +
          dt * (6 / 19 : ℝ) * (radialWidth + axialWidth ^ 2)) *
        spectralMass F := by
  apply finite_aperture_transverse_ring_window hdt hsmall hr hradial
    haxial F hsupport R N n hn 0
  intro a
  have hcast : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
  simpa [interior] using le_trans hcast hR

end C19Bessel
