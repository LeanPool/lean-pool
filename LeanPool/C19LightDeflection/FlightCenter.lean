/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19LightDeflection.Flight

/-! # FlightCenter -/

@[expose] public section

/-! The source-off centroid is exactly on axis. The symmetry is of the
whole moving aperture and the launch, without an angular assumption. -/
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (r : Run) {b : ℤ}

theorem armFlip (b : ℤ) (i : CubicSite) : arm b (mirror b i) = -arm b i :=
  mirrorArm b i

theorem litReflection (sym : reflected b r.A = r.A) (n : ℕ) :
    lit r 0 n = viewed b (lit r 0 n) := by
  simpa only [lit,sym] using packetMirror r.a r.e r.A r.c (b:=b) (s:=0) (Or.inr rfl) n

theorem blankReflection (b : ℤ) (n : ℕ) : blank r 0 n = viewed b (blank r 0 n) := by
  simpa [blank,reflected] using packetMirror r.a r.e ∅ r.c (b:=b) (s:=0) (Or.inr rfl) n

/-- A reflection-invariant bond readout has zero transverse moment on the enlarged aperture. -/
theorem reflectedApertureZero (R : Patch) (t : ℤ) (J : Bond)
    (refl : ∀ i d, J i d = J (mirror b i) (flipDir d)) :
    plane (R ∪ reflected b R) t (offset b) J = 0 := by
  let D := R ∪ reflected b R
  change plane D t (offset b) J = 0
  have symD : reflected b D = D := by
    simp [D,reflected,Finset.image_union,Finset.image_image,Function.comp_def,twice,
      Finset.union_comm]
  apply eq_zero_of_neg_eq
  conv_lhs => arg 1; arg 1; rw [← symD]
  rw [plane,plane,reflected,Finset.sum_image (Function.Involutive.injective (twice b)).injOn,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  rw [← mirroredNeighbor,sameDepth,sameDepth,offset,offset,
    ← mirroredNeighbor,mirrorArm,mirrorArm,← refl i d]
  split <;> ring

theorem momentZero (sym : reflected b r.A = r.A) (t : ℤ) (N : ℕ) :
    scan r t (offset b) 0 N = 0 := by
  have refl (i d) : transfer r 0 N i d = transfer r 0 N (mirror b i) (flipDir d) := by
    unfold transfer
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg₂ (· - ·) (currentMirror (litReflection r sym) n k i d)
      (currentMirror (blankReflection r b) n k i d)
  exact (complete r t _ _ _ Finset.subset_union_left).trans
    (reflectedApertureZero (reach r.A (N + 1)) t _ refl)

/-- Conditions for convergent crossing energy, moment and positive reference transmission. -/
structure Passage (r : Run) (b t : ℤ) : Prop where
  energy : ∃ B, Tail (scan r t mass) B
  first : ∃ B, Tail (scan r t (offset b)) B
  positive : 0 < collected (scan r t mass) 0

/-- The transverse crossing moment divided by transmitted work. -/
def center (b t : ℤ) (s : ℝ) :=
  collected (scan r t (offset b)) s / collected (scan r t mass) s

/-- The derivative of the normalized transverse center at zero source strength. -/
def shift (b t : ℤ) :=
  sensitivitySum (scan r t (offset b)) / collected (scan r t mass) 0

theorem wholePlane {t : ℤ} (sym : reflected b r.A = r.A) (h : Passage r b t) :
    (∀ᶠ s : ℝ in 𝓝 0, 0 < collected (scan r t mass) s ∧
      Tendsto (fun N => scan r t (offset b) s N / scan r t mass s N) atTop (𝓝 (center r b t s))) ∧
    center r b t 0 = 0 ∧ HasDerivAt (center r b t) (shift r b t) 0 := by
  obtain ⟨B,hB⟩ := h.energy
  obtain ⟨C,hC⟩ := h.first
  have u := collect hB (scanStart r t mass) (smoothScan r t mass)
  have v := collect hC (scanStart r t (offset b)) (smoothScan r t (offset b))
  have z : collected (scan r t (offset b)) 0 = 0 := by
    simp [collected,sample,momentZero r sym]
  refine ⟨?_,by rw [center,z,zero_div],?_⟩
  · filter_upwards [u.1,v.1,u.2.1.continuousAt.tendsto.eventually_const_lt h.positive]
      with s hu hv pos
    exact ⟨pos,hv.div hu (ne_of_gt pos)⟩
  · have p := h.positive
    convert v.2.1.div u.2.1 p.ne' using 1 <;> try rfl
    rw [z,zero_mul,sub_zero,shift]
    field_simp

end LightDeflection.Dynamic.Flyby
