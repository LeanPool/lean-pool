/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Lattice
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates

/-! Oblique chart walks embedded in the square lattice by subdividing each rotated edge. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph AhlbergHoffman.Planar

/-- Rotation and scaling for the charts with slope parameter `k = ±1`. -/
@[expose] def corRotate (k : ℤ) (x : Vertex 1) : ℤ × ℤ :=
  (corColumn k x, x.2 0 - k * x.1)

theorem corRotate_injective {k : ℤ} (hk : k = 1 ∨ k = -1) :
    Function.Injective (corRotate k) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  rcases hk with rfl | rfl <;>
    simp only [corRotate, corColumn, one_mul, neg_mul, sub_neg_eq_add] at h₁ h₂ <;>
    exact corVertex_ext (by omega) (by omega)

theorem corRotate_corVtx {k : ℤ} (hk : k = 1 ∨ k = -1) (l j : ℤ) :
    corRotate k (corVtx k l j) = (l, 2 * j - k * l) := by
  apply Prod.ext (corColumn_corVtx k l j)
  rcases hk with rfl | rfl <;>
    simp only [corRotate, corVtx_height, corVtx_fst, one_mul, neg_mul, sub_neg_eq_add] <;> omega

theorem corRotate_even {k : ℤ} (hk : k = 1 ∨ k = -1) (x : Vertex 1) :
    Even ((corRotate k x).1 + (corRotate k x).2) := by
  rcases hk with rfl | rfl
  · refine ⟨x.2 0, ?_⟩
    simp only [corRotate, corColumn, one_mul]
    omega
  · refine ⟨x.1, ?_⟩
    simp only [corRotate, corColumn, neg_mul, one_mul, sub_neg_eq_add]
    omega

theorem mem_range_corRotate_iff {k : ℤ} (hk : k = 1 ∨ k = -1) (z : ℤ × ℤ) :
    z ∈ Set.range (corRotate k) ↔ Even (z.1 + z.2) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact corRotate_even hk x
  · rintro ⟨m, hm⟩
    rcases hk with rfl | rfl
    · refine ⟨corVtx 1 z.1 m, Prod.ext ?_ ?_⟩
      · exact corColumn_corVtx 1 z.1 m
      · rw [corRotate_corVtx (Or.inl rfl)]
        simp only [one_mul]
        omega
    · refine ⟨corVtx (-1) z.1 (m - z.1), Prod.ext ?_ ?_⟩
      · exact corColumn_corVtx (-1) z.1 (m - z.1)
      · rw [corRotate_corVtx (Or.inr rfl)]
        simp only [neg_mul, one_mul, sub_neg_eq_add]
        omega

theorem corRotate_adj {k : ℤ} (hk : k = 1 ∨ k = -1) {u v : Vertex 1}
    (h : (latticeGraph 1).Adj u v) :
    |(corRotate k v).1 - (corRotate k u).1| = 1 ∧
      |(corRotate k v).2 - (corRotate k u).2| = 1 := by
  rcases cor_adj_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hf := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h₁
    rcases hk with rfl | rfl <;>
      simp only [corRotate, corColumn, one_mul, neg_mul, sub_neg_eq_add] <;>
      constructor <;> apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr <;> omega
  · have hh := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h₂
    rcases hk with rfl | rfl <;>
      simp only [corRotate, corColumn, one_mul, neg_mul, sub_neg_eq_add] <;>
      constructor <;> apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr <;> omega

private def corRotateMidpoint (a b : ℤ × ℤ) : ℤ × ℤ :=
  (max a.1 b.1, if a.1 < b.1 then a.2 else b.2)

private theorem corRotateMidpoint_adj {a b : ℤ × ℤ}
    (h₁ : |b.1 - a.1| = 1) (h₂ : |b.2 - a.2| = 1) :
    squareLattice.Adj a (corRotateMidpoint a b) ∧ squareLattice.Adj (corRotateMidpoint a b) b := by
  have hc := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h₁
  have hh := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h₂
  simp only [squareLattice_adj_iff, corRotateMidpoint]
  split_ifs with h
  · rw [max_eq_right h.le]
    omega
  · rw [max_eq_left (le_of_not_gt h)]
    omega

/-- Replace each rotated diagonal edge by a horizontal and a vertical grid edge, with the
corner in the larger column at the height of the endpoint in the smaller column. -/
def corSubdivide {k : ℤ} (hk : k = 1 ∨ k = -1) {u v : Vertex 1} :
    (latticeGraph 1).Walk u v → squareLattice.Walk (corRotate k u) (corRotate k v)
  | .nil => .nil
  | .cons h p =>
    let hd := corRotate_adj hk h
    let hm := corRotateMidpoint_adj hd.1 hd.2
    .cons hm.1 (.cons hm.2 (corSubdivide hk p))

private theorem corRotateMidpoint_eq {a b : ℤ × ℤ} (h : |b.1 - a.1| = 1) :
    corRotateMidpoint a b = (a.1 + 1, a.2) ∨ corRotateMidpoint a b = (b.1 + 1, b.2) := by
  have hc := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h
  unfold corRotateMidpoint
  split_ifs with hab
  · rw [max_eq_right hab.le]
    exact Or.inl (Prod.ext (by omega) rfl)
  · rw [max_eq_left (le_of_not_gt hab)]
    exact Or.inr (Prod.ext (by omega) rfl)

theorem corSubdivide_support_columns {k a b : ℤ} (hk : k = 1 ∨ k = -1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : ∀ x ∈ p.support, corInStrip k a b x)
    {z : ℤ × ℤ} (hz : z ∈ (corSubdivide hk p).support) : a ≤ z.1 ∧ z.1 ≤ b := by
  induction p with
  | nil =>
    rw [corSubdivide, Walk.mem_support_nil_iff] at hz
    subst z
    exact hp _ (Walk.start_mem_support _)
  | @cons u w v h p ih =>
    rw [corSubdivide, Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons] at hz
    have hu := hp u (Walk.start_mem_support _)
    have htail x (hx : x ∈ p.support) := hp x (by
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ hx)
    rcases hz with rfl | rfl | hz
    · exact hu
    · have hw := htail w (Walk.start_mem_support _)
      exact ⟨hu.1.trans (le_max_left _ _), max_le hu.2 hw.2⟩
    · exact ih htail hz

private theorem corSubdivide_support_cases {k : ℤ} (hk : k = 1 ∨ k = -1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {z : ℤ × ℤ} (hz : z ∈ (corSubdivide hk p).support) :
    ∃ x ∈ p.support, z = corRotate k x ∨ z = ((corRotate k x).1 + 1, (corRotate k x).2) := by
  induction p with
  | nil =>
    rw [corSubdivide, Walk.mem_support_nil_iff] at hz
    exact ⟨_, Walk.start_mem_support _, Or.inl hz⟩
  | @cons u w v h p ih =>
    rw [corSubdivide, Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact ⟨u, Walk.start_mem_support _, Or.inl rfl⟩
    · rcases corRotateMidpoint_eq (corRotate_adj hk h).1 with hm | hm
      · exact ⟨u, Walk.start_mem_support _, Or.inr hm⟩
      · exact ⟨w, by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support,
          Or.inr hm⟩
    · obtain ⟨x, hx, he⟩ := ih hz
      exact ⟨x, by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hx, he⟩

theorem corSubdivide_exists_rotate_of_even {k : ℤ} (hk : k = 1 ∨ k = -1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {z : ℤ × ℤ} (hz : z ∈ (corSubdivide hk p).support)
    (he : Even (z.1 + z.2)) : ∃ x ∈ p.support, z = corRotate k x := by
  obtain ⟨x, hx, rfl | rfl⟩ := corSubdivide_support_cases hk p hz
  · exact ⟨x, hx, rfl⟩
  · obtain ⟨n, hn⟩ := he
    obtain ⟨m, hm⟩ := corRotate_even hk x
    change (corRotate k x).1 + 1 + (corRotate k x).2 = n + n at hn
    omega

theorem corSubdivide_exists_shift_of_not_even {k : ℤ} (hk : k = 1 ∨ k = -1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {z : ℤ × ℤ} (hz : z ∈ (corSubdivide hk p).support)
    (he : ¬ Even (z.1 + z.2)) :
    ∃ x ∈ p.support, z = ((corRotate k x).1 + 1, (corRotate k x).2) := by
  obtain ⟨x, hx, rfl | rfl⟩ := corSubdivide_support_cases hk p hz
  · exact (he (corRotate_even hk x)).elim
  · exact ⟨x, hx, rfl⟩

end FPPCurvature
