/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellSmoothTransfer
public import LeanPool.TwoHarmonicPrice.AtomicCellMonodromy
public import LeanPool.TwoHarmonicPrice.PositiveCellBVP

/-! # The actual free-flow/pulse monodromy and the twisted boundary inverse -/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped Topology

namespace C201.AppendixB.SmoothCell
open C201.TiltedCell C201.SpikeTransfer

/-- Pairs the complex response and momentum coordinates of a cell state. -/
abbrev Pair :=
  ℂ × ℂ
/-- The continuous real-linear endomorphisms of the response and momentum pair. -/
abbrev PairOp :=
  Pair →L[ℝ] Pair

/-- Projects a cell state onto its response and momentum coordinates. -/
def pair : State →L[ℝ] Pair :=
  fCoord.prod pCoord

/-- Embeds a response and momentum pair with zero phase coordinate. -/
def liftPair : Pair →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod 0)

/-- Seeds the phase coordinate at one with zero response and momentum. -/
def phaseSeed : State :=
  (0, 0, 1)

@[simp]
theorem pair_apply (v : State) : pair v = (v.1, v.2.1) :=
  rfl
@[simp]
theorem liftPair_apply (x : Pair) : liftPair x = (x.1, x.2, 0) :=
  rfl

/-- Subtracts the phase multiplier from the transfer compressed to response and momentum. -/
def mismatch (z : ℂ) (Q : Op) : PairOp :=
  pair.comp (Q.comp liftPair) - (z • ContinuousLinearMap.id ℝ Pair)

/-- Applies the atomic shear followed by free evolution across one cell. -/
def atomMap (n : ℕ) (m L u : ℝ) : Op :=
  (NormedSpace.exp (L • cellA m (Cell.drift m L u) 0 n)).comp (shear cellJ L)

private theorem drift_div {m L u : ℝ} (hm : m ≠ 0) : Cell.drift m L u / m = 2 * u / L := by
  unfold Cell.drift
  field_simp

private theorem freePair_solves (n : ℕ) {m L u : ℝ} (hm : 0 < m) (v : State) :
    GlobalIVP.Solves (fun _ ↦ (Cell.atomicFreeOperator m L u).restrictScalars ℝ) (fun _ ↦ 0) L
      (pair v) (fun t ↦ pair (freeOrbit (cellA m (Cell.drift m L u) 0 n) v t)) := by
  refine ⟨by simp, ?_⟩
  intro t _
  have hd :=
    pair.hasFDerivAt.comp_hasDerivAt t
      (freeOrbit_hasDerivAt (cellA m (Cell.drift m L u) 0 n) v t)
  simpa [Function.comp_def, drift_div hm.ne', neg_mul] using hd.hasDerivWithinAt

theorem atom_mismatch_isUnit (n : ℕ) {m L u : ℝ} (hm : 0 < m) (hL : 0 < L) (hu : 0 ≤ u) :
    IsUnit (mismatch (Cell.phase n L) (atomMap n m L u)) := by
  let M := mismatch (Cell.phase n L) (atomMap n m L u)
  have hker (x : Pair) (hx : M x = 0) : x = 0 := by
    let v := shear cellJ L (liftPair x)
    let U := fun t ↦ pair (freeOrbit (cellA m (Cell.drift m L u) 0 n) v t)
    have h0 : U 0 = Cell.atomicKick L x := by simp [U, v]
    have hL' : U L = Cell.phase n L • x := by
      apply sub_eq_zero.mp
      exact hx
    have htw : Cell.atomicKick L (U L) = Cell.phase n L • U 0 := by rw [h0, hL', map_smul]
    have hz := Cell.atomic_return_kernel_zero n hm hL hu (freePair_solves n hm v) htw
    have hf := congrArg Prod.fst hz
    have hp := congrArg Prod.snd hz
    have hfst : x.1 = 0 := by simpa [U, v] using hf
    exact Prod.ext hfst (by simpa [U, v, hfst] using hp)
  have hi : Injective M := by
    intro x y h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  exact
    ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hi, (LinearMap.injective_iff_surjective (f := M.toLinearMap)).mp hi⟩

/-- The actual free-limit state at the atom reads back to the explicit source response. -/
theorem atom_boundary_readback (n : ℕ) {m L u : ℝ} (hm : 0 < m) (hL : 0 < L) (hu : 0 ≤ u)
    {x : Pair} (ht : pair (atomMap n m L u (liftPair x + phaseSeed)) = Cell.phase n L • x) :
    x.1 = Cell.atomicResponse n m L u := by
  let k := Cell.phase n L
  let v := shear cellJ L (liftPair x + phaseSeed)
  let U := fun t ↦ pair (freeOrbit (cellA m (Cell.drift m L u) 0 n) v t)
  let F := fun t : ℝ ↦ (U t).1
  let P := fun t : ℝ ↦ (m : ℂ)⁻¹ * (U t).2
  let Fm := fun t : ℝ ↦ k⁻¹ * F (t + L)
  let Pm := fun t : ℝ ↦ k⁻¹ * P (t + L)
  have hk : k ≠ 0 := Complex.exp_ne_zero _
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hU :
    GlobalIVP.Solves (fun _ ↦ (Cell.atomicFreeOperator m L u).restrictScalars ℝ) (fun _ ↦ 0) L
      (pair v) U :=
    freePair_solves n hm v
  have hF : ∀ t ∈ Icc 0 L, HasDerivWithinAt F (P t) (Icc 0 L) t := by
    intro t ht'
    have hd :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t (hU.2 t ht')
    simpa [F, P, Function.comp_def, Cell.atomicFreeOperator_apply] using hd
  have hP : ∀ t ∈ Icc 0 L, HasDerivWithinAt P (-((2 * u / L : ℝ) : ℂ) * P t) (Icc 0 L) t := by
    intro t ht'
    have hd :=
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t
            (hU.2 t ht')).const_mul
        (m : ℂ)⁻¹
    convert! hd using 1
    simp [P, Cell.atomicFreeOperator_apply]
    ring
  have hmaps : MapsTo (fun t : ℝ ↦ t + L) (Icc (-L) 0) (Icc 0 L) := by
    intro t ht'
    constructor <;> linarith [ht'.1, ht'.2]
  have hFm : ∀ t ∈ Icc (-L) 0, HasDerivWithinAt Fm (Pm t) (Icc (-L) 0) t := by
    intro t ht'
    have hd :=
      ((hF (t + L) (hmaps ht')).scomp t (((hasDerivAt_id t).add_const L).hasDerivWithinAt)
            hmaps).const_mul
        k⁻¹
    simpa only [Fm, Pm, Function.comp_def, id_eq, one_smul] using hd
  have hPm :
    ∀ t ∈ Icc (-L) 0, HasDerivWithinAt Pm (-((2 * u / L : ℝ) : ℂ) * Pm t) (Icc (-L) 0) t := by
    intro t ht'
    have hd :=
      ((hP (t + L) (hmaps ht')).scomp t (((hasDerivAt_id t).add_const L).hasDerivWithinAt)
            hmaps).const_mul
        k⁻¹
    convert! hd using 1
    simp only [Pm, one_smul]
    ring
  have hv : U 0 = (x.1, x.2 + (L : ℂ) * (x.1 - 1)) := by simp [U, v, phaseSeed]
  have he : U L = k • x := ht
  have hf0 : F 0 = x.1 := by change (U 0).1 = x.1; rw [hv]
  have hfe : F L = k * x.1 := congrArg Prod.fst he
  have hpe : (U L).2 = k * x.2 := congrArg Prod.snd he
  have hFm0 : Fm 0 = x.1 := by simp [Fm, hfe, hk]
  have hFmL : Fm (-L) = k⁻¹ * x.1 := by simp [Fm, hf0]
  have hJ : -((m : ℂ) * P 0 - (m : ℂ) * Pm 0) + (L : ℂ) * x.1 = L := by
    dsimp [Pm, P]
    rw [zero_add, hpe, show (U 0).2 = _ from congrArg Prod.snd hv]
    field_simp [hmC, hk]
    ring
  exact Cell.arbitrary_atomic_response n hm hL hu hF hP hFm hPm hf0 hFm0 hfe hFmL hJ

/-- Ordinary inverse continuity applies to the actual two-coordinate twist
mismatch, in its operator norm. -/
theorem native_boundary_pairs_tendsto {kappa : ℂ} {Q : ℕ → Op} {A : Op}
    (hQ : Tendsto Q atTop (𝓝 A)) (hA : IsUnit (mismatch kappa A)) {x : ℕ → Pair}
    (hx : ∀ k, pair (Q k (liftPair (x k) + phaseSeed)) = kappa • x k) :
    let xstar := Ring.inverse (mismatch kappa A) (-(pair (A phaseSeed)))
    Tendsto x atTop (𝓝 xstar) ∧ pair (A (liftPair xstar + phaseSeed)) = kappa • xstar := by
  let M := fun k ↦ mismatch kappa (Q k)
  let Mstar := mismatch kappa A
  let y := fun k ↦ -(pair (Q k phaseSeed))
  let ystar := -(pair (A phaseSeed))
  have hd : Continuous (fun T : Op ↦ mismatch kappa T) := by unfold mismatch; fun_prop
  have hM : Tendsto M atTop (𝓝 Mstar) := (hd.tendsto A).comp hQ
  have hc : Continuous (fun T : Op ↦ -(pair (T phaseSeed))) := by fun_prop
  have hy : Tendsto y atTop (𝓝 ystar) := (hc.tendsto A).comp hQ
  have hm (k : ℕ) : M k (x k) = y k := by
    change pair (Q k (liftPair (x k))) - kappa • x k = -(pair (Q k phaseSeed))
    have hh := hx k
    simp only [map_add] at hh
    rw [← hh]
    abel
  obtain ⟨U, hU⟩ := hA
  have hI : Tendsto (fun k ↦ Ring.inverse (M k)) atTop (𝓝 (Ring.inverse Mstar)) := by
    have h := NormedRing.inverse_continuousAt U
    rw [hU] at h
    exact h.tendsto.comp hM
  have he : ∀ᶠ k in atTop, IsUnit (M k) :=
    hM.eventually (Units.isOpen.mem_nhds (show IsUnit Mstar from ⟨U, hU⟩))
  have hcorrect : (fun k ↦ Ring.inverse (M k) (y k)) =ᶠ[atTop] x := by
    filter_upwards [he] with k hk
    rw [← hm k]
    exact congrArg (fun T : PairOp ↦ T (x k)) (Ring.inverse_mul_cancel (M k) hk)
  refine ⟨?_, ?_⟩
  · apply (Filter.Tendsto.congr' hcorrect)
    have happ : Continuous (fun v : PairOp × Pair ↦ v.1 v.2) := by fun_prop
    exact (happ.tendsto _).comp (hI.prodMk_nhds hy)
  · let xstar := Ring.inverse Mstar ystar
    have hsolve : Mstar xstar = ystar :=
      congrArg (fun T : PairOp ↦ T ystar) (Ring.mul_inverse_cancel Mstar ⟨U, hU⟩)
    change pair (A (liftPair xstar)) - kappa • xstar = -(pair (A phaseSeed)) at hsolve
    change pair (A (liftPair xstar + phaseSeed)) = kappa • xstar
    simp only [map_add]
    rw [sub_eq_iff_eq_add.mp hsolve]
    abel

end C201.AppendixB.SmoothCell
