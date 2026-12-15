/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTreeBasic
public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTransfersAux

/-!
# Interpolating separating functions on a bridge tree

A real function defined on the seed extends continuously across each bridge while
taking prescribed values on two closed sets. The function on the seed may be arbitrary.
On an open subspace, continuity on the seed and on every restricted bridge gives
continuity throughout the subspace by the final topology.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology
open TopologyByExample.BiconnectedBridge

namespace TopologyByExample.BiconnectedBridgeTree

variable {B : Type} [TopologicalSpace B]
private abbrev T (B : Type) := BiconnectedBridgeTree B

private def endValues (a : ℕ → ℝ) (r : ℝ) (z : Space) : ℝ := by
  classical
  exact if z = neg then r else a (Function.invFun topPt z)

@[simp] private theorem endValues_neg (a : ℕ → ℝ) (r : ℝ) : endValues a r neg = r := by
  simp [endValues]

@[simp] private theorem endValues_topPt (a : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    endValues a r (topPt n) = a n := by
  simp [endValues, topPt_ne_neg, Function.leftInverse_invFun topPt_injective n]

/-- A label at a vertex in the chosen subspace respects both prescribed values. -/
private def Good (D F₀ F₁ : Set (T B)) (x : T B) (v : ℝ) : Prop :=
  x ∈ D → (x ∈ F₀ → v = 0) ∧ (x ∈ F₁ → v = 1)

private theorem extendBridge (D F₀ F₁ : Set (T B)) (h₀ : IsClosed F₀) (h₁ : IsClosed F₁)
    (hd : ∀ x ∈ D, x ∈ F₀ → x ∉ F₁)
    (a : ℕ → ℝ) (ha : ∀ n, Good D F₀ F₁ (apex n) (a n))
    (w : T B) (r : ℝ) (hr : Good D F₀ F₁ w r) :
    ∃ g : Space → ℝ, ContinuousOn g (copy w ⁻¹' D) ∧ g neg = r ∧
      (∀ n, g (topPt n) = a n) ∧ ∀ u, Good D F₀ F₁ (copy w u) (g u) := by
  classical
  let V := copy w ⁻¹' D
  let j : V → T B := copy w ∘ Subtype.val
  have hj : Continuous j := (continuous_copy w).comp continuous_subtype_val
  let P : Set V := Subtype.val ⁻¹' insert neg (range topPt)
  have hP : ∀ s ⊆ P, IsClosed s := by
    intro s hs
    have hc := isClosed_of_subset_ports (s := Subtype.val '' s) (image_subset_iff.mpr hs)
    have he : (Subtype.val : V → Space) ⁻¹' (Subtype.val '' s) = s :=
      Set.preimage_image_eq _ Subtype.val_injective
    rw [← he]
    exact hc.preimage continuous_subtype_val
  let K₀ := j ⁻¹' F₀
  let K₁ := j ⁻¹' F₁
  have hc₀ : IsClosed K₀ := h₀.preimage hj
  have hc₁ : IsClosed K₁ := h₁.preimage hj
  let b : V → ℝ := fun z ↦ if z ∈ K₁ then 1 else 0
  have hb₀ : EqOn b 0 K₀ := fun z hz ↦ ite_eq_right (hd _ z.property hz)
  have hb₁ : EqOn b 1 K₁ := fun _ hz ↦ ite_eq_left hz
  have hbc : ContinuousOn b (K₀ ∪ K₁) :=
    (continuousOn_const.congr hb₀).union_of_isClosed (continuousOn_const.congr hb₁) hc₀ hc₁
  have hbound (z : V) (hz : z ∈ P) : Good D F₀ F₁ (j z) (endValues a r z) := by
    obtain ⟨z, hD⟩ := z
    change z ∈ insert neg (range topPt) at hz
    rcases hz with h | ⟨n, rfl⟩
    · obtain rfl : z = neg := h
      simpa [j] using hr
    · simpa [j] using ha n
  obtain ⟨v, hvP, hvK⟩ := exists_extension_on_ports P (K₀ ∪ K₁) hP (hc₀.union hc₁)
    (endValues a r ∘ Subtype.val) b hbc (by
      rintro z ⟨hp, hk⟩
      rcases hk with hz | hz
      · exact ((hbound z hp z.property).1 hz).trans (hb₀ hz).symm
      · exact ((hbound z hp z.property).2 hz).trans (hb₁ hz).symm)
  let g : Space → ℝ := fun z ↦ if hz : z ∈ V then v ⟨z, hz⟩ else endValues a r z
  have hgv (z : V) : g z = v z := dite_eq_left z.property
  have hgp (z : Space) (hp : z ∈ insert neg (range topPt)) : g z = endValues a r z := by
    by_cases hz : z ∈ V
    · exact (hgv ⟨z, hz⟩).trans (hvP (x := ⟨z, hz⟩) hp)
    · exact dite_eq_right hz
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr ?_,
    (hgp neg (Or.inl rfl)).trans (endValues_neg ..),
    fun n ↦ (hgp _ (Or.inr (mem_range_self n))).trans (endValues_topPt ..), ?_⟩
  · exact v.continuous.congr fun z ↦ (hgv z).symm
  · intro z hz
    let u : V := ⟨z, hz⟩
    exact ⟨fun h ↦ (hgv u).trans ((hvK (Or.inl h)).trans (hb₀ h)),
      fun h ↦ (hgv u).trans ((hvK (Or.inr h)).trans (hb₁ h))⟩

/-- Extend compatible seed values across each attachment. On each bridge the extension
is continuous on the inverse image of the chosen set. -/
theorem interpolateOn (D F₀ F₁ : Set (BiconnectedBridgeTree B))
    (h₀ : IsClosed F₀) (h₁ : IsClosed F₁) (hd : ∀ x ∈ D, x ∈ F₀ → x ∉ F₁)
    (seed : B → ℝ) (hs₀ : EqOn seed 0 (base ⁻¹' (D ∩ F₀)))
    (hs₁ : EqOn seed 1 (base ⁻¹' (D ∩ F₁))) :
    ∃ f : BiconnectedBridgeTree B → ℝ, f ∘ base = seed ∧
      (∀ w, ContinuousOn (f ∘ copy w) (copy w ⁻¹' D)) ∧
      EqOn f 0 (D ∩ F₀) ∧ EqOn f 1 (D ∩ F₁) := by
  classical
  let G := Good D F₀ F₁
  let a : ℕ → ℝ := fun n ↦ if apex n ∈ F₁ then 1 else 0
  have ha (n : ℕ) : G (apex n) (a n) :=
    fun hD ↦ ⟨fun h ↦ ite_eq_right (hd _ hD h), fun h ↦ ite_eq_left h⟩
  choose g hcont hneg htop hgood using fun (w : T B) (r : {r : ℝ // G w r}) ↦
    extendBridge D F₀ F₁ h₀ h₁ hd a ha w r r.property
  let val (x : T B) : {r : ℝ // G x r} := BiconnectedBridgeTree.rec
    (motive := fun y ↦ {r : ℝ // G y r}) (fun n ↦ ⟨a n, ha n⟩)
    (fun b ↦ ⟨seed b, fun hD ↦ ⟨fun h ↦ hs₀ ⟨hD, h⟩, fun h ↦ hs₁ ⟨hD, h⟩⟩⟩)
    (fun w p t ↦ ⟨g w t p, by simpa using hgood w t p.val⟩) x
  let f : T B → ℝ := fun x ↦ (val x).val
  refine ⟨f, rfl, fun w ↦ ?_, fun x hx ↦ ((val x).property hx.1).1 hx.2,
    fun x hx ↦ ((val x).property hx.1).2 hx.2⟩
  refine (hcont w (val w)).congr fun z _ ↦ ?_
  rcases bridge_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
  · simpa [Function.comp_def] using (hneg w (val w)).symm
  · rw [Function.comp_apply, copy_topPt]
    exact (htop w (val w) n).symm
  · rw [Function.comp_apply, copy_ord]

/-- Interpolate two closed sets on every bridge, retaining the given seed function.
When the seed function is continuous the final topology gives continuity on the tree. -/
theorem interpolate (F₀ F₁ : Set (BiconnectedBridgeTree B))
    (h₀ : IsClosed F₀) (h₁ : IsClosed F₁) (hd : Disjoint F₀ F₁)
    (seed : B → ℝ) (hs₀ : EqOn seed 0 (base ⁻¹' F₀)) (hs₁ : EqOn seed 1 (base ⁻¹' F₁)) :
    ∃ f : BiconnectedBridgeTree B → ℝ, f ∘ base = seed ∧
      (∀ w, Continuous (f ∘ copy w)) ∧ EqOn f 0 F₀ ∧ EqOn f 1 F₁ := by
  simpa using interpolateOn univ F₀ F₁ h₀ h₁ (fun _ _ h ↦ Set.disjoint_left.mp hd h)
    seed (by simpa using hs₀) (by simpa using hs₁)

end TopologyByExample.BiconnectedBridgeTree
