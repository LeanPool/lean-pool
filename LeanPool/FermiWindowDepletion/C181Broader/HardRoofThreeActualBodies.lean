/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.HardRoofMeshWitness
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ThreeFiniteProfiles
import all LeanPool.FermiWindowDepletion.C181Broader.HardRoofDirectionAdd
import all LeanPool.FermiWindowDepletion.C181Broader.HardRoofMeshWitness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Hard Roof Three Actual Bodies -/

public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Pointwise Topology
namespace C181Broader

/-- Literal joint hard-roof witness: the SAME three numbers are both the
fixed-body physical-plane aperture actions and twice the limiting convex
roof volumes. No choice of a weighted pressure/profile is an input. -/
theorem hardRoof_three_actual_bodies {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (a0 : (0 : PhysicalSpace d) ∈ interior A)
    (F : Fin 3 → Set (PhysicalSpace d)) (hF : ∀ i, IsCompact (F i))
    (cF : ∀ i, Convex ℝ (F i)) (f0 : ∀ i, (0 : PhysicalSpace d) ∈ interior (F i))
    (sumF : F 2 = F 0 + F 1) :
    ∃ (J : Fin 3 → ℝ) (act : Fin 3 → ℝ → ℝ)
      (K : Fin 3 → Set ((Fin d → ℝ) × ℝ)),
      (∀ i, 0 < J i ∧ (∀ R ≥ (1 : ℝ), IsEq10SpatialAction (eq10PlaneInside (F i) (R • A)) 0 (act i
        R)) ∧
        Tendsto (fun R : ℝ => act i R / R^(d + 1)) atTop (𝓝 (J i)) ∧
        IsCompact (K i) ∧ (K i).Nonempty ∧ Convex ℝ (K i) ∧
        Prod.fst '' K i = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' F i ∧
        (volume (K i)).toReal = J i / 2) ∧ K 0 + K 1 ⊆ K 2 := by
  classical
  choose act T S J hS hJ hact hT hPlane hTlim using fun i =>
    fixedBody_printed_plane_hard_limit hd A (F i) hA (hF i) cA (cF i) a0 (f0 i)
  choose D hD hDprof using fun i => small_hard_mesh_has_profile hd A (F i) hA (hF i) cA (cF i)
    (f0 i)
  let D' (i : Fin 3) := min (S i) (D i)
  let γ := Finset.univ.inf' Finset.univ_nonempty D'
  have γpos : 0 < γ := (Finset.lt_inf'_iff _).2 fun i _ => lt_min (hS i) (hD i)
  have γb i : γ ≤ D' i := Finset.inf'_le D' (Finset.mem_univ i)
  let s (n : ℕ) := (γ / 2) * (1 / ((n : ℝ) + 1))
  have hs (n : ℕ) : 0 < s n := mul_pos (half_pos γpos) (by positivity)
  have small (n : ℕ) (i : Fin 3) : s n < D' i := by
    have r : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    have h := mul_le_mul_of_nonneg_left r (half_pos γpos).le
    have hsBound : s n ≤ γ / 2 := by simpa only [s, mul_one] using h
    exact hsBound.trans_lt ((half_lt_self γpos).trans_le (γb i))
  have s0 : Tendsto s atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, Eventually.of_forall hs⟩
    simpa only [s, mul_zero] using
      (tendsto_const_nhds (x:=γ / 2)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let P (i : Fin 3) := e '' F i
  let E (n : ℕ) := (interior ((fun x : PhysicalSpace d => fun j =>
      ((s n / (2 * Real.pi) * x.ofLp j : ℝ) : UnitAddCircle)) '' A))ᶜ
  have pcompact i : IsCompact (P i) := (hF i).image (PiLp.homeomorph 2 (fun _ : Fin d =>
    ℝ)).continuous
  have pconv i : Convex ℝ (P i) := (cF i).linear_image e.toLinearMap
  have pint i : (interior (P i)).Nonempty := by
    have interiorImage :
        (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) '' interior (F i) = interior (P i) :=
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).image_interior (F i)
    refine ⟨0, ?_⟩
    rw [← interiorImage]
    exact ⟨0, f0 i, rfl⟩
  have psum : P 2 = P 0 + P 1 := by
    change e '' F 2 = e '' F 0 + e '' F 1
    rw [sumF]
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (e.map_add _ _).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, add_mem_add hx hy, e.map_add _ _⟩
  have prof (n : ℕ) (i : Fin 3) : IsProfiledHardMesh A (F i) (s n) (T i (s n)) := by
    have sa := (small n i).trans_le (min_le_left _ _)
    have sd := (small n i).trans_le (min_le_right _ _)
    have torus := (hT i (s n) (hs n) sa).2
    simpa only [one_smul] using hDprof i (s n) (hs n) sd 1 zero_lt_one (by norm_num)
      _ (by simpa only [one_smul] using torus)
  have read (n : ℕ) (i : Fin 3) : (E n).Nonempty ∧ HardPositive (P i) (E n) ∧
      ∃ (C : ℝ) (g : (Fin d → ℝ) → ℝ), Integrable g volume ∧ (∀ x, g x ∈ Icc 0 C) ∧
        (∀ x ∉ interior (P i), g x=0) ∧ (∀ x ∈ interior (P i), HardDir (P i) (E n) x (g x)) ∧
        2 * (∫ x, g x) / (s n)^(d + 1) = T i (s n) := prof n i
  choose u g gi gb off gd mass using fun n i => (read n i).2.2
  have Ec n : IsCompact (E n) := (isOpen_interior.isClosed_compl).isCompact
  have conc n i := hardRoof_concave (pconv i) (Ec n) (read n i).1 (read n i).2.1 (g n i) (gd n i)
  have addition n p (hp : p ∈ interior (P 0)) q (hq : q ∈ interior (P 1)) :
      g n 0 p + g n 1 q ≤ g n 2 (p + q) := by
    have hi : p + q ∈ interior (P 2) := by
      rw [psum]
      exact subset_interior_add (add_mem_add hp hq)
    have pos := (read n 2).2.1
    have dz := gd n 2 _ hi
    have pos' : HardPositive (P 0 + P 1) (E n) := by rw [← psum]; exact pos
    have dz' : HardDir (P 0 + P 1) (E n) (p + q) (g n 2 (p + q)) := by rw [← psum]; exact dz
    exact hardRoof_direction_add (Ec n) (read n 0).1 (read n 0).2.1 (read n 1).2.1 pos' hp hq
      (gd n 0 p hp) (gd n 1 q hq) dz'
  have pressure i : Tendsto (fun n => 2 * (∫ x in P i, g n i x) / (s n)^(d + 1)) atTop (𝓝 (J i))
    := by
    apply ((hTlim i).comp s0).congr
    intro n
    have equal : (∫ x in P i, g n i x) = ∫ x, g n i x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => off n i x fun hi => hx
        (interior_subset hi))
    rw [equal]
    exact (mass n i).symm
  obtain ⟨K, _, _, geometry, plus⟩ := eq10_three_profiles_to_actual_roofs s hs P pconv pcompact
    pint
    psum
    g u gb gi conc addition J pressure
  refine ⟨J, act, K, fun i => ?_, plus⟩
  obtain ⟨kc, kn, kconv, pj, vol, _⟩ := geometry i
  exact ⟨hJ i, hact i, hPlane i, kc, kn, kconv, pj, vol⟩

end C181Broader
