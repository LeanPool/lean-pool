/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Cutoff
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Planar.StripCrossing
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Tactic.Ring

/-! The Monge inequality for arrivals and the resulting lower interval of labels. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem labels_layeredTime_ne_top {L : ℕ} (hL : 2 ≤ L) (i : ℤ)
    (ω : Config 1) (y w : ℤ) : layeredTime L i (i + 1) ω y w ≠ ⊤ := by
  rw [layeredTime_succ (by omega)]
  have he : (i + 1) * (L : ℤ) = i * L + L := by rw [add_mul, one_mul]
  have hw : i * (L : ℤ) + 2 ≤ (i + 1) * L := by omega
  apply (stripTime_lt_top hw ω ?_ ?_).ne
  · change i * (L : ℤ) ≤ i * L ∧ i * (L : ℤ) ≤ (i + 1) * L
    exact ⟨le_rfl, by omega⟩
  · change i * (L : ℤ) ≤ (i + 1) * L ∧ (i + 1) * (L : ℤ) ≤ (i + 1) * L
    exact ⟨by omega, le_rfl⟩

private theorem labels_kernel_eq {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (i : ℤ) (ω : Config 1) (y w : ℤ) :
    layerKernel μ t L i ω y w =
      (((layeredTime L i (i + 1) ω y w).toReal -
        kernelPrice μ t (vtx L (w - y)) : ℝ) : EReal) := by
  rw [layerKernel, ← EReal.coe_ennreal_toReal (labels_layeredTime_ne_top hL i ω y w),
    EReal.coe_sub]

private theorem labels_kernel_monge {L : ℕ} (hL : 2 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (i : ℤ) (ω : Config 1) {a b y z : ℤ} (hab : a ≤ b) (hyz : y ≤ z) :
    layerKernel μ t L i ω a y + layerKernel μ t L i ω b z ≤
      layerKernel μ t L i ω a z + layerKernel μ t L i ω b y := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [add_comm]
  rcases hyz.eq_or_lt with rfl | hyz
  · exact le_rfl
  have ht :
      layeredTime L i (i + 1) ω a y + layeredTime L i (i + 1) ω b z ≤
        layeredTime L i (i + 1) ω a z + layeredTime L i (i + 1) ω b y := by
    simp only [layeredTime_succ (show 1 ≤ L by omega), cutSite]
    exact stripTime_add_stripTime_le_of_lt _ _ ω hab hyz
  have hfin (x w : ℤ) := labels_layeredTime_ne_top hL i ω x w
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin a z, hfin b y⟩) ht
  rw [ENNReal.toReal_add (hfin a y) (hfin b z),
    ENNReal.toReal_add (hfin a z) (hfin b y)] at hr
  have hp : kernelPrice μ t (vtx L (y - a)) + kernelPrice μ t (vtx L (z - b)) =
      kernelPrice μ t (vtx L (z - a)) + kernelPrice μ t (vtx L (y - b)) := by
    simp only [kernelPrice, vtx, Int.cast_sub]
    ring
  simp only [labels_kernel_eq hL, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith only [hr, hp]

private theorem labels_iInf_add (f : ℤ → EReal) (a : EReal)
    (hf : (⨅ x, f x) ≠ ⊥) : (⨅ x, f x) + a = ⨅ x, f x + a := by
  cases a with
  | bot => simp only [EReal.add_bot, iInf_const]
  | coe r =>
    apply le_antisymm (le_iInf fun i => add_le_add_left (iInf_le f i) _) _
    apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot r))
      (.inl (EReal.coe_ne_top r))).mp
    exact le_iInf fun i => EReal.sub_le_of_le_add (iInf_le (fun j => f j + (r : EReal)) i)
  | top =>
    rw [EReal.add_top_of_ne_bot hf]
    exact le_antisymm (le_iInf fun i =>
      (EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot hf (iInf_le f i))).ge) le_top

private theorem labels_arrival_zero_monge (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (hsp : ∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, y < y') (ω : Config 1)
    {a b : ℤ} (hab : a ≤ b) :
    arrival μ t L pr .A ω 0 a + arrival μ t L pr .B ω 0 b ≤
      arrival μ t L pr .A ω 0 b + arrival μ t L pr .B ω 0 a := by
  have hne (J : Cls) (x : ℤ) : arrival μ t L pr J ω 0 x ≠ ⊥ := by
    simp only [arrival]
    split
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  by_cases hb : b ∈ pr.grp .A
  · have ha : a ∉ pr.grp .B := fun ha => (hsp b hb a ha).not_ge hab
    have ht : arrival μ t L pr .B ω 0 a = ⊤ := by simp [arrival, ha]
    rw [ht, EReal.add_top_of_ne_bot (hne .A b)]
    exact le_top
  · have ht : arrival μ t L pr .A ω 0 b = ⊤ := by simp [arrival, hb]
    rw [ht, add_comm (⊤ : EReal), EReal.add_top_of_ne_bot (hne .B a)]
    exact le_top

/-- (CG-LABELS) Monotone labels (pl:3372): b:monge and composition from ordered sets. -/
theorem arrival_add_arrival_le (μ : PtNorm 1) (t : ℝ) (L : ℕ) (hL : 2 ≤ L) (pr : LayerProblem)
    (hsp : ∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, y < y') (ω : Config 1) (i : ℕ) (_hi : 1 ≤ i)
    (hfin : ∀ (J : Cls) (y : ℤ), arrival μ t L pr J ω i y ≠ ⊥ ∧ arrival μ t L pr J ω i y ≠ ⊤)
    (y y' : ℤ) (hyy' : y ≤ y') :
    arrival μ t L pr .A ω i y + arrival μ t L pr .B ω i y' ≤
      arrival μ t L pr .A ω i y' + arrival μ t L pr .B ω i y := by
  suffices ∀ i : ℕ, (∀ J x, arrival μ t L pr J ω i x ≠ ⊥) →
      ∀ y y' : ℤ, y ≤ y' →
        arrival μ t L pr .A ω i y + arrival μ t L pr .B ω i y' ≤
          arrival μ t L pr .A ω i y' + arrival μ t L pr .B ω i y by
    exact this i (fun J x => (hfin J x).1) y y' hyy'
  intro j
  induction j with
  | zero => exact fun _ _ _ h => labels_arrival_zero_monge μ t L pr hsp ω h
  | succ j ih =>
    intro hbot w w' hww'
    have hprev (J : Cls) (x : ℤ) : arrival μ t L pr J ω j x ≠ ⊥ := by
      intro hx
      have hh := iInf_le (fun z => arrival μ t L pr J ω j z + layerKernel μ t L j ω z 0) x
      rw [hx, EReal.bot_add] at hh
      exact hbot J 0 (le_bot_iff.mp hh)
    let A := arrival μ t L pr .A ω j
    let B := arrival μ t L pr .B ω j
    let K := layerKernel μ t L j ω
    have hA (v : ℤ) : (⨅ z, A z + K z v) ≠ ⊥ := hbot .A v
    have hB (v : ℤ) : (⨅ z, B z + K z v) ≠ ⊥ := hbot .B v
    change (⨅ x, A x + K x w) + (⨅ x, B x + K x w') ≤
      (⨅ x, A x + K x w') + (⨅ x, B x + K x w)
    rw [labels_iInf_add _ _ (hA w')]
    refine le_iInf fun a => ?_
    rw [add_comm (A a + K a w'), labels_iInf_add _ _ (hB w)]
    refine le_iInf fun b => ?_
    rw [add_comm (B b + K b w)]
    by_cases hab : a ≤ b
    · calc
        _ ≤ (A a + K a w) + (B b + K b w') :=
          add_le_add (iInf_le (fun x => A x + K x w) a) (iInf_le (fun x => B x + K x w') b)
        _ = (A a + B b) + (K a w + K b w') := add_add_add_comm ..
        _ ≤ (A a + B b) + (K a w' + K b w) :=
          add_le_add_right (labels_kernel_monge hL μ t j ω hab hww') _
        _ = _ := (add_add_add_comm ..).symm
    · calc
        _ ≤ (A b + K b w) + (B a + K a w') :=
          add_le_add (iInf_le (fun x => A x + K x w) b) (iInf_le (fun x => B x + K x w') a)
        _ = (A b + B a) + (K a w' + K b w) := by ac_rfl
        _ ≤ (A a + B b) + (K a w' + K b w) :=
          add_le_add_left (ih hprev b a (le_of_not_ge hab)) _
        _ = _ := (add_add_add_comm ..).symm

/-- (CG-LABELS) For `i ≥ 1` the labels one are exactly the heights below the cutoff. -/
theorem labelOne_iff_le_cutoff (μ : PtNorm 1) (t : ℝ) (L : ℕ) (hL : 2 ≤ L) (pr : LayerProblem)
    (hsp : ∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, y < y') (ω : Config 1) (i : ℕ) (hi : 1 ≤ i)
    (hfin : ∀ (J : Cls) (y : ℤ), arrival μ t L pr J ω i y ≠ ⊥ ∧ arrival μ t L pr J ω i y ≠ ⊤)
    (b : ℝ) (y : ℤ) :
    LabelOne μ t L pr ω i b y ↔ ((y : ℝ) : EReal) ≤ cutoff μ t L pr ω i b := by
  have hi0 : i ≠ 0 := by omega
  have hdown (u v : ℤ) (huv : u ≤ v) (hv : LabelOne μ t L pr ω i b v) :
      LabelOne μ t L pr ω i b u := by
    have hm := arrival_add_arrival_le μ t L hL pr hsp ω i hi hfin u v huv
    have hvlt := (hv.resolve_left fun h => hi0 h.1).2
    refine Or.inr ⟨hi0, ?_⟩
    have hreal (J : Cls) (z : ℤ) :=
      EReal.coe_toReal (hfin J z).2 (hfin J z).1
    rw [← hreal .A u, ← hreal .B v, ← hreal .A v, ← hreal .B u,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
    rw [← hreal .A v, ← hreal .B v, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hvlt
    rw [← hreal .A u, ← hreal .B u, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith only [hm, hvlt]
  rw [cutoff, ite_eq_right hi0]
  constructor
  · intro hy
    exact le_sSup ⟨y, hy, rfl⟩
  · intro hy
    by_contra hn
    have hbnd : (sSup {z : EReal | ∃ w : ℤ, LabelOne μ t L pr ω i b w ∧
        z = ((w : ℝ) : EReal)}) ≤ ((↑(y - 1) : ℝ) : EReal) := by
      apply sSup_le
      rintro _ ⟨w, hw, rfl⟩
      have hwy : w ≤ y - 1 := by
        by_contra! h
        exact hn (hdown y w (by omega) hw)
      exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast hwy)
    have hbad : y ≤ y - 1 := by exact_mod_cast EReal.coe_le_coe_iff.mp (hy.trans hbnd)
    omega

end FPPCurvature
