/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Slicing a parameter-preserving smooth chart

Source: the joint inverse-chart construction in G09A3, step 4, expanding §2.4,
proof of `lem:dulac` in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
-/

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff

namespace Hilbert16

/-- A parameter-preserving joint smooth chart on a product restricts to actual fiber
charts whose inverse remains jointly smooth on the full open image.

Proof: the target of the joint chart is exactly the union of its fiber images. Its
inverse preserves parameters by the right inverse identity. Use the state projection
of that inverse for every fiber chart. Slicing preserves smoothness and continuity,
and the inverse identities descend by projecting those of the joint chart. The total
family outside the parameter domain is filled with the identity chart; this choice
does not affect the smoothness assertion on the stated target.
-/
theorem graphStraighteningFiberChart {m : ℕ}
    (V : Set (Fin m → ℝ)) (B : Set (ℝ × ℝ)) (hB : IsOpen B)
    (K : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ))
    (e : OpenPartialHomeomorph ((Fin m → ℝ) × (ℝ × ℝ)) ((Fin m → ℝ) × (ℝ × ℝ)))
    (hsource : e.source = V ×ˢ B) (he : ∀ q, e q = (q.1, K q.1 q.2))
    (hforward : ContDiffOn ℝ ∞ e e.source)
    (hinverse : ContDiffOn ℝ ∞ e.symm e.target) :
    ∃ H : (Fin m → ℝ) → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      let T := {q : (Fin m → ℝ) × (ℝ × ℝ) | q.1 ∈ V ∧ q.2 ∈ K q.1 '' B}
      IsOpen T ∧
      (∀ p ∈ V, (H p).source = B ∧ (H p).target = K p '' B ∧
        ∀ z : ℝ × ℝ, H p z = K p z) ∧
      ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (H q.1).symm q.2) T := by
  classical
  let T := {q : (Fin m → ℝ) × (ℝ × ℝ) | q.1 ∈ V ∧ q.2 ∈ K q.1 '' B}
  have htarget : e.target = T := by
    rw [← e.image_source_eq_target, hsource]
    ext ⟨p, y⟩
    constructor
    · rintro ⟨⟨q, z⟩, ⟨hq, hz⟩, hqz⟩
      rw [he] at hqz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqz
      exact ⟨hq, z, hz, rfl⟩
    · change p ∈ V ∧ y ∈ K p '' B → _
      rintro ⟨hp, z, hz, rfl⟩
      exact ⟨(p, z), ⟨hp, hz⟩, he (p, z)⟩
  have hT : IsOpen T := htarget ▸ e.open_target
  have hpreserve (q : (Fin m → ℝ) × (ℝ × ℝ)) (hq : q ∈ T) :
      (e.symm q).1 = q.1 := by
    have hright := e.right_inv (htarget.symm ▸ hq)
    simpa only [he] using congrArg Prod.fst hright
  let fiber (p : Fin m → ℝ) (hp : p ∈ V) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
    { toFun := K p
      invFun := fun y ↦ (e.symm (p, y)).2
      source := B
      target := K p '' B
      map_source' := fun {z} hz ↦ ⟨z, hz, rfl⟩
      map_target' := fun {y} hy ↦ by
        have hmem := e.map_target (htarget.symm ▸ (show (p, y) ∈ T from ⟨hp, hy⟩))
        rw [hsource] at hmem
        exact hmem.2
      left_inv' := fun {z} hz ↦ by
        have hinv := e.left_inv (hsource.symm ▸ (show (p, z) ∈ V ×ˢ B from ⟨hp, hz⟩))
        simpa only [he] using congrArg Prod.snd hinv
      right_inv' := fun {y} hy ↦ by
        have hinv := e.right_inv (htarget.symm ▸ (show (p, y) ∈ T from ⟨hp, hy⟩))
        have hfst := hpreserve (p, y) ⟨hp, hy⟩
        simpa only [he, hfst] using congrArg Prod.snd hinv
      continuousOn_toFun := by
        have hc := hforward.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (show MapsTo (fun z : ℝ × ℝ ↦ (p, z)) B e.source from
            fun z hz ↦ hsource.symm ▸ ⟨hp, hz⟩)
        simpa only [Function.comp_def, he, id_eq] using hc.snd
      continuousOn_invFun := hinverse.continuousOn.snd.comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy ↦ htarget.symm ▸ (show (p, y) ∈ T from ⟨hp, hy⟩))
      open_source := hB
      open_target := by
        have hopen := hT.preimage (continuous_const.prodMk continuous_id :
          Continuous (fun y : ℝ × ℝ ↦ (p, y)))
        have heq : (fun y : ℝ × ℝ ↦ (p, y)) ⁻¹' T = K p '' B := by
          ext y
          change (p ∈ V ∧ y ∈ K p '' B) ↔ y ∈ K p '' B
          exact and_iff_right hp
        exact heq ▸ hopen }
  let H (p : Fin m → ℝ) := if hp : p ∈ V then fiber p hp else OpenPartialHomeomorph.refl _
  refine ⟨H, hT, ?_, ?_⟩
  · intro p hp
    simp only [H, dite_eq_left hp]
    exact ⟨rfl, rfl, fun _ ↦ rfl⟩
  · have hi : ContDiffOn ℝ ∞ (fun q ↦ (e.symm q).2) T := htarget ▸ hinverse.snd
    apply hi.congr
    intro q hq
    dsimp only [H]
    rw [dite_eq_left hq.1]
    rfl

end Hilbert16
