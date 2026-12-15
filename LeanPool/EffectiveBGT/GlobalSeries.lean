/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.TotalGroup
public import Mathlib.GroupTheory.Nilpotent

/-! # Global series in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Global
open Subgroup
variable {M G Q : Type} [Group M] [Group G] {r : ℕ}

open Classical in
theorem comm_mem {N : Subgroup M} [N.Normal] {x y : M} :
    x * y * x⁻¹ * y⁻¹ ∈ N ↔ (QuotientGroup.mk' N) x * (QuotientGroup.mk' N) y =
      (QuotientGroup.mk' N) y * (QuotientGroup.mk' N) x := by
  rw [← QuotientGroup.eq_one_iff]
  change (QuotientGroup.mk' N) _ = 1 ↔ _
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

open Classical in
theorem central_step {g : Fin r → M} (gen : Subgroup.closure (Set.range g) = ⊤)
    {x : M} {n : ℕ} (comm : ∀ i, x * g i * x⁻¹ * (g i)⁻¹ ∈ upperCentralSeries M n) :
    x ∈ upperCentralSeries M (n + 1) := by
  let f := QuotientGroup.mk' (upperCentralSeries M n)
  have h : Subgroup.closure (Set.range g) ≤ (centralizer {f x}).comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact mem_centralizer_singleton_iff.mpr (comm_mem.mp (comm i)).symm
  rw [gen] at h
  apply mem_upperCentralSeries_succ_iff.mpr
  intro y
  exact comm_mem.mpr (mem_centralizer_singleton_iff.mp (mem_comap.mp (h (mem_top y)))).symm

namespace Window
variable {D : (total G).QuotientData Q} {U : Subgroup G} {f : U →* M}
variable {g : Fin r → M} {u : Fin r → Q} {N : Fin r → ℝ} {C : ℝ}

open Classical in
theorem eval_mem (H : Subgroup M) (w : Local.Word r)
    (h : ∀ a ∈ w, g a.1 ∈ H) : eval g w ∈ H := by
  apply H.list_prod_mem
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  unfold signed
  split
  · exact h a ha
  exact H.inv_mem (h a ha)

open Classical in
theorem tail_comm (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
    (lift : ∀ i, Represents D f (u i) (g i)) (tri : D.quotient.Triangular u N C)
    (i j : Fin r) (lt : i < j) (H : Subgroup M) (tail : ∀ k, j < k → g k ∈ H) :
    g i * g j * (g i)⁻¹ * (g j)⁻¹ ∈ H := by
  obtain ⟨T, box, z, hz, p⟩ := tri i j lt false false
  obtain ⟨w, fit, b⟩ := (box.2 z).mp hz
  have eq := same D f sub kill (word D f sub kill lift _ p) (word D f sub kill lift w b)
  have h : eval g w ∈ H := by
    apply eval_mem
    intro a ha
    apply tail
    by_contra ng
    have d := fit a.1
    simp only [ite_eq_right ng] at d
    have m : a ∈ w.filter (fun t => t.1 == a.1) := List.mem_filter.mpr ⟨ha, by simp⟩
    exact not_lt_of_ge d (Nat.cast_pos.mpr (List.length_pos_of_mem m))
  rw [← eq] at h
  simpa [eval, signed, Local.bracket, Local.reverseSigns, mul_assoc] using h

open Classical in
/-- Each final segment lies in the corresponding term of the upper central series. -/
theorem series (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
    (lift : ∀ i, Represents D f (u i) (g i)) (tri : D.quotient.Triangular u N C)
    (gen : Subgroup.closure (Set.range g) = ⊤) : upperCentralSeries M r = ⊤ := by
  have inc (n : ℕ) (i : Fin r) (le : r ≤ i.val + n) : g i ∈ upperCentralSeries M n := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      apply central_step gen
      intro j
      rcases lt_trichotomy i j with lt | eq | gt
      · exact tail_comm sub kill lift tri i j lt _ (fun k hk => ih k (by omega))
      · subst j; simp
      exact comm_mem.mpr (comm_mem.mp
        (tail_comm sub kill lift tri j i gt _ (fun k hk => ih k (by omega)))).symm
  apply top_unique
  rw [← gen]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  exact inc r i (by omega)

open Classical in
theorem quotient_generated {P : Finset G} {B : Set Q} (eq : Subgroup.closure (P : Set G) = U)
    (mem : ∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B) (box : D.quotient.Box u N B)
    (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
    (lift : ∀ i, Represents D f (u i) (g i)) (onto : Function.Surjective f) :
    Subgroup.closure (Set.range g) = ⊤ := by
  let H := Subgroup.closure (Set.range g)
  have all : U ≤ (H.comap f).map U.subtype := by
    apply le_trans eq.ge
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨wx, bx⟩ := (mem x).mp hx
    obtain ⟨w, _, prod⟩ := (box.2 _).mp bx
    obtain ⟨b, e⟩ := transfer D f sub kill (word D f sub kill lift w prod) wx rfl
    refine ⟨⟨x, b⟩, mem_comap.mpr ?_, rfl⟩
    rw [e]
    exact eval_mem H w (fun a _ => Subgroup.subset_closure ⟨a.1, rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := onto x
  obtain ⟨z, hz, ez⟩ := all y.property
  have e : z = y := Subtype.ext ez
  exact e ▸ mem_comap.mp hz

open Classical in
theorem generators {P : Finset G} {B : Set Q} (eq : Subgroup.closure (P : Set G) = U)
    (mem : ∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B) (box : D.quotient.Box u N B)
    (wide : ∀ i, 1 ≤ N i) (f : U →* M) :
    ∃ g : Fin r → M, ∀ i, Represents D f (u i) (g i) := by
  have rep (i : Fin r) : ∃ y : U, y.val ∈ D.W ∧ D.π y.val = u i := by
    have fit : Local.Fits N [(i, true)] := by
      intro k
      exact (Nat.cast_le.mpr (List.length_filter_le _ _)).trans (by simpa using wide k)
    obtain ⟨z, p⟩ := box.1 _ fit
    have bz := (box.2 z).mpr ⟨_, fit, p⟩
    have ez : z = u i := p.single _
    obtain ⟨x, hx, ex⟩ := D.onto z
    have h : x ∈ P := (mem x).mpr ⟨hx, ex.symm ▸ bz⟩
    exact ⟨⟨x, eq.le (Subgroup.subset_closure h)⟩, hx, ex.trans ez⟩
  choose v hv ev using rep
  exact ⟨fun i => f (v i), fun i => ⟨v i, hv i, ev i, rfl⟩⟩

open Classical in
theorem structure_of_box {P : Finset G} {B : Set Q} (eq : Subgroup.closure (P : Set G) = U)
    (mem : ∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B) (box : D.quotient.Box u N B)
    (wide : ∀ i, 1 ≤ N i) (tri : D.quotient.Triangular u N C) :
    ∃ (I : Subgroup U) (_ : I.Normal), Finite I ∧ (I.map U.subtype : Set G) ⊆ P ∧
      upperCentralSeries (U ⧸ I) r = ⊤ ∧
      ∃ g : Fin r → (U ⧸ I), Subgroup.closure (Set.range g) = ⊤ := by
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
  have : I.Normal := normal_subgroupOf_of_le_normalizer norm
  let f := QuotientGroup.mk' I
  have kill : (kernel D).subgroupOf U ≤ f.ker := (QuotientGroup.ker_mk' I).ge
  obtain ⟨g, lift⟩ := generators eq mem box wide f
  have gen := quotient_generated eq mem box le kill lift QuotientGroup.mk_surjective
  refine ⟨I, inferInstance,?_,?_, series le kill lift tri gen, g, gen⟩
  · exact Finite.of_injective (fun i : I => (⟨i.val.val, i.property⟩ : ↥D.H))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥D.H => z.val) h)))
  rintro _ ⟨x, hx, rfl⟩
  exact sub hx

end Window

open Classical in
/-- The kernel of conjugation on the finite subgroup has finite index.
Its intersection with the finite subgroup is central. -/
theorem virtually (I : Subgroup G) [I.Normal] [Finite I]
    (nil : Group.IsNilpotent (G ⧸ I)) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H := by
  let f : G →* MulAut I := MulAut.conjNormal
  let H := f.ker
  let q := (QuotientGroup.mk' I).comp H.subtype
  refine ⟨H, Subgroup.finiteIndex_ker f, isNilpotent_of_ker_le_center q ?_⟩
  intro x hx
  have b : x.val ∈ I := (QuotientGroup.eq_one_iff _).mp hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  have e : f y.val = 1 := y.property
  have c := MulAut.conjNormal_apply y.val (⟨x.val, b⟩ : I)
  change ((f y.val) (⟨x.val, b⟩ : I)).val = y.val * x.val * y.val⁻¹ at c
  rw [e] at c
  exact Subtype.ext (mul_inv_eq_iff_eq_mul.mp c.symm)

end BGT.Global
