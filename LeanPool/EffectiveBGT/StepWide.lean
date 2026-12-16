/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.StepTrees
public import LeanPool.EffectiveBGT.QuasipolyBox

/-! A box with sides at least one, in which the same generators
satisfy all the required tree relations. In a genuine group this
controls the class of the quotient of the generated subgroup. -/

@[expose] public noncomputable section
namespace BGT.Root
open Finset Global.Window Subgroup

variable {G : Type} {L : Local G} {P : Finset G} {r s : ℕ} {c : ℝ}

open Classical in
/-- The progression closure data with separate rank and step bounds. -/
def StepWide (L : Local G) (P : Finset G) (r s : ℕ) (c : ℝ) : Prop :=
  ∃ (Q : Type) (D : L.QuotientData Q) (B : Finset Q),
    D.quotient.Normal B r s c ∧
    (∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B) ∧
    ∃ (u : Fin r → Q) (N : Fin r → ℝ),
      D.quotient.Box u N B ∧ (∀ i, 1 ≤ N i) ∧
      ∀ w, Local.Tree (s + 1) w →
        D.quotient.Product (w.map (D.quotient.readLetter u)) D.quotient.e

open Classical in
theorem StepWide.normal (W : StepWide L P r s c) : CosetNormal L P r s c := by
  obtain ⟨Q, D, B, n, m, _⟩ := W
  exact ⟨Q, D, B, n, m⟩

open Classical in
theorem StepWide.series [Group G] (w : StepWide (Global.total G) P r s c) (U : Subgroup G)
    (eq : Subgroup.closure (P : Set G) = U) :
    ∃ (I : Subgroup U) (_ : I.Normal), Finite I ∧ (I.map U.subtype : Set G) ⊆ P ∧
      upperCentralSeries (U ⧸ I) s = ⊤ ∧
      ∃ g : Fin r → (U ⧸ I), Subgroup.closure (Set.range g) = ⊤ := by
  obtain ⟨Q, D, B, _, mem, u, N, box, wide, trees⟩ := w
  have fit : Local.Fits N [] := fun i => by simpa using zero_le_one.trans (wide i)
  obtain ⟨z, p⟩ := box.1 _ fit
  have unit : D.quotient.e ∈ B := (p.nil _) ▸ (box.2 z).mpr ⟨_, fit, p⟩
  have sub : (kernel D : Set G) ⊆ P := fun x hx =>
    (mem x).mpr ⟨D.inW hx, by rw [kernel_pi D hx]; exact unit⟩
  have le : kernel D ≤ U := fun _ hx => eq.le (Subgroup.subset_closure (sub hx))
  let I := (kernel D).subgroupOf U
  have norm : U ≤ Subgroup.normalizer (kernel D) := by
    apply le_trans eq.ge
    exact (Subgroup.closure_le _).mpr (fun x hx => normalizes D ((mem x).mp hx).1)
  let : I.Normal := normal_subgroupOf_of_le_normalizer norm
  let f := QuotientGroup.mk' I
  have kill : (kernel D).subgroupOf U ≤ f.ker := (QuotientGroup.ker_mk' I).ge
  obtain ⟨g, lift⟩ := generators eq mem box wide f
  have gen := quotient_generated eq mem box le kill lift QuotientGroup.mk_surjective
  have cls : upperCentralSeries (U ⧸ I) s = ⊤ := by
    apply Layers.series_tree gen
    intro W tree
    exact same D f le kill (word D f le kill lift W (trees W tree))
      ⟨1, D.symW.1, D.identity, map_one f⟩
  refine ⟨I, inferInstance,?_,?_, cls, g, gen⟩
  · exact Finite.of_injective (fun i : I => (⟨i.val.val, i.property⟩ : ↥D.H))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥D.H => z.val) h)))
  rintro _ ⟨x, hx, rfl⟩
  exact sub hx

end BGT.Root
