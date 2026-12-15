/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarExtreme
public import LeanPool.OpaqueSets.PlanarWindow

/-! Common straight-segment refinement by every contact disk. It preserves
each projection exactly and the sum of lengths. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets MeasureTheory Set
open scoped ENNReal BigOperators

/-- Every piece is entirely inside or entirely outside each named disk.
Boundary points may belong to either part. -/
theorem common_disk_refinement (F : List Seg) (C : List (Space 2)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ G : List Seg, totalLen G = totalLen F ∧
      (∀ θ, unionProj G θ = unionProj F θ) ∧
      ∀ c ∈ C, ∀ s ∈ G, s.toSet ⊆ Metric.closedBall c r ∨
        ∀ q ∈ s.toSet, r ≤ dist q c := by
  induction C with
  | nil => exact ⟨F, rfl, fun _ => rfl, by simp⟩
  | cons c C ih =>
    obtain ⟨G, hl, hp, hside⟩ := ih
    rcases he : splitListDisk c r G with ⟨A, B⟩
    have h := splitListDisk_spec c hr G
    rw [he] at h
    have ht := h.1 (fun _ => 1)
    simp only [sumWeight_one] at ht
    refine ⟨A ++ B, (totalLen_append ..).trans (ht.trans hl),
      fun θ => (unionProj_append ..).trans ((h.2.1 θ).trans (hp θ)),?_⟩
    intro d hd s hs
    rcases List.mem_cons.mp hd with heq | hd
    · subst d
      rcases List.mem_append.mp hs with hs|hs
      · exact Or.inl (fun q hq => Metric.mem_closedBall.mpr ((h.2.2.1 s hs).2 q hq))
      · exact Or.inr (closed_outside_segment s c r (h.2.2.2 s hs).2)
    · obtain ⟨p, hp', hsub⟩ : ∃ p ∈ G, s.toSet ⊆ p.toSet := by
        rcases List.mem_append.mp hs with hs|hs
        · exact (h.2.2.1 s hs).1
        · exact (h.2.2.2 s hs).1
      rcases hside d hd p hp' with h | h
      · exact Or.inl (hsub.trans h)
      · exact Or.inr (fun q hq => h q (hsub hq))

/-- A Boolean filter and its complement partition length and every
projection of a finite segment family. -/
theorem segment_filter_partition (F : List Seg) (P : Seg → Bool) :
    totalLen (F.filter P) + totalLen (F.filter fun s => !(P s)) = totalLen F ∧
    ∀ θ, unionProj (F.filter P) θ ∪ unionProj (F.filter fun s => !(P s)) θ = unionProj F θ := by
  induction F with
  | nil => simp [totalLen, unionProj_nil]
  | cons s F ih =>
    constructor
    · cases h : P s <;> simp [h, totalLen] at ih ⊢ <;> linarith [ih.1]
    · intro θ
      cases h : P s <;> simp [h, unionProj_cons, ← ih.2
        θ, Set.union_assoc, Set.union_left_comm, Set.union_comm]

/-- Two mutually exclusive filters can be simultaneously taken out of the
list, with an explicit remainder and exact conservation of both quantities. -/
theorem split_two_predicates (F : List Seg) (P Q : Seg → Bool)
    (hdis : ∀ s ∈ F, P s = true → Q s = false) :
    ∃ R : List Seg,
      totalLen (R ++ (F.filter P ++ F.filter Q)) = totalLen F ∧
      ∀ θ, unionProj (R ++ (F.filter P ++ F.filter Q)) θ = unionProj F θ := by
  let G := F.filter (fun s => !(P s))
  have hQ : G.filter Q = F.filter Q := by
    dsimp [G]
    rw [List.filter_filter]
    apply List.filter_congr
    intro s hs
    cases h : P s <;> simp [h, hdis s hs]
  let R := G.filter (fun s => !(Q s))
  have H := segment_filter_partition F P
  have H' := segment_filter_partition G Q
  rw [hQ] at H'
  refine ⟨R,?_,?_⟩
  · rw [totalLen_append, totalLen_append]
    have hlen : totalLen (F.filter P) + totalLen G = totalLen F := H.1
    dsimp only [R]
    linarith [hlen, H'.1]
  · intro θ
    rw [unionProj_append, unionProj_append, ← H.2 θ]
    change _ = unionProj (F.filter P) θ ∪ unionProj G θ
    rw [← H'.2 θ]
    dsimp only [R]
    ext v
    simp only [Set.mem_union]
    tauto

end OpaqueSets
