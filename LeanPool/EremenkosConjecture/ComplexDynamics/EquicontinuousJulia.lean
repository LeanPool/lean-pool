/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.ComplexDynamics.Bungee
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-! # Equicontinuous Julia -/

@[expose] public section

open Set Filter Function
open scoped Topology Uniformity OnePoint

namespace ComplexDynamics

/-- An escaping subsequence and nearby points eventually trapped in a compact
set rule out equicontinuity at the given point. -/
theorem not_equicontinuousAt_of_escape_subsequence_of_closure_trappedSet
    {f : ℂ → ℂ} {B : Set ℂ} (hB : IsCompact B) {z : ℂ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz : Tendsto (fun n => ‖(f^[φ n]) z‖) atTop atTop)
    (hacc : z ∈ closure (trappedSet f B)) :
    ¬ EquicontinuousAt (fun n (w : ℂ) => ((f^[n]) w : OnePoint ℂ)) z := by
  intro heq
  let S : Set RiemannSphere := (fun w : ℂ => (w : RiemannSphere)) '' B
  have hS : IsClosed S := (hB.image OnePoint.continuous_coe).isClosed
  have hnot : (∞ : RiemannSphere) ∉ S := OnePoint.infty_notMem_image_coe
  have hsep : Sᶜ ∈ 𝓝 (∞ : RiemannSphere) := hS.isOpen_compl.mem_nhds hnot
  let V : Set (RiemannSphere × RiemannSphere) :=
    {p | p.1 = (∞ : RiemannSphere) → p.2 ∈ Sᶜ}
  have hV : V ∈ 𝓤 RiemannSphere := (mem_nhds_uniformity_iff_right).mp hsep
  obtain ⟨W, hW, hWW⟩ := comp_mem_uniformity_sets hV
  have hnear : {q : RiemannSphere | ((∞ : RiemannSphere), q) ∈ W} ∈
      𝓝 (∞ : RiemannSphere) := mem_nhds_left _ hW
  have hnear_z : ∀ᶠ w in 𝓝 z, ∀ n : ℕ,
      (((f^[n]) z : RiemannSphere), ((f^[n]) w : RiemannSphere)) ∈ W :=
    heq W hW
  let T := trappedSet f B
  have hNe : NeBot (𝓝[T] z) := mem_closure_iff_nhdsWithin_neBot.mp hacc
  have hT : ∀ᶠ w in 𝓝[T] z, w ∈ T := self_mem_nhdsWithin
  have hW : ∀ᶠ w in 𝓝[T] z, ∀ n : ℕ,
      (((f^[n]) z : RiemannSphere), ((f^[n]) w : RiemannSphere)) ∈ W :=
    hnear_z.filter_mono inf_le_left
  let := hNe
  obtain ⟨w, hwT, hwW⟩ := (hT.and hW).exists
  have hinfty : Tendsto (fun n => ((f^[φ n]) z : RiemannSphere))
      atTop (𝓝 (∞ : RiemannSphere)) :=
    tendsto_coe_sphere_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hz)
  have hzw : ∀ᶠ n in atTop,
      ((∞ : RiemannSphere), ((f^[φ n]) z : RiemannSphere)) ∈ W :=
    hinfty.eventually hnear
  have hws : ∀ᶠ n in atTop, ((f^[φ n]) w : RiemannSphere) ∈ S :=
    (hφ.tendsto_atTop.eventually hwT).mono fun n hn => ⟨_, hn, rfl⟩
  obtain ⟨n, hnW, hnS⟩ := (hzw.and hws).exists
  have hp : ((∞ : RiemannSphere), ((f^[φ n]) w : RiemannSphere)) ∈ SetRel.comp W W :=
    ⟨((f^[φ n]) z : RiemannSphere), hnW, hwW (φ n)⟩
  exact (hWW hp) rfl hnS

end ComplexDynamics
