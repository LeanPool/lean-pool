/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop37.Averages
public import LeanPool.PlanarHalvingLines.Prop37.SegmentEnd

/-! # Nested cells in the resampling argument -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop37
namespace Eq37

open Finset Process HorizInfo

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
theorem ccell_zero (t : ℝ) : ccell 0 t = 0 := by
  unfold ccell
  split_ifs with ht
  · have : Covariance.dcell 0 t = 0 := by
      unfold Covariance.dcell
      rw [pow_zero, one_mul, Int.floor_eq_iff]
      exact ⟨by exact_mod_cast ht.1, by simpa using ht.2⟩
    rw [this]; rfl
  · rfl

open Classical in
theorem dcell_succ_div (j : ℕ) (t : ℝ) : Covariance.dcell (j + 1) t / 2 = Covariance.dcell j t := by
  unfold Covariance.dcell
  exact (Rectangles.floor_half t j).symm

open Classical in
theorem dcell_nonneg {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : 0 ≤ Covariance.dcell j t := by
  unfold Covariance.dcell
  exact Int.floor_nonneg.2 (by positivity)

open Classical in
theorem ccell_parent (j : ℕ) (t : ℝ) : ccell (j + 1) t / 2 = ccell j t := by
  unfold ccell
  split_ifs with ht
  · have h1 := dcell_succ_div j t
    have h0 := dcell_nonneg ht.1 (j + 1)
    rw [← h1]
    omega
  · rfl

open Classical in
theorem dyadic_Xn (π : Proc N Φ C) (l : ℕ) (g : Φ) : MutualInfo.DyadicCells (Xn π l g) :=
  ⟨fun _ => ccell_zero _, fun k _ => ccell_parent k _⟩

open Classical in
theorem ccell_eq {t : ℝ} (ht : 0 ≤ t ∧ t < 1) (j : ℕ) : ccell j t =
    (Covariance.dcell j t).toNat := by
  unfold ccell; rw [ite_eq_left ht]

section Upd

variable (π : Proc N Φ C) (l : ℕ) (s : Fin π.nR)

open Classical in
theorem stepRec_updS {m : ℕ} (hm : m ≠ l) : (updS π l s).stepRec m = π.stepRec m := by
  have e : (updS π l s).θ m = π.θ m := by
    funext h'
    simp [updS, hm]
  have e1 : (updS π l s).stepRec m =
      ({ π with θ := fun _ => (updS π l s).θ m } : Proc N Φ C).stepRec m := rfl
  have e2 : π.stepRec m = ({ π with θ := fun _ => π.θ m } : Proc N Φ C).stepRec m := rfl
  rw [e1, e2, e]

open Classical in
theorem RecF_updS : ∀ m, m ≤ l → (updS π l s).RecF m = π.RecF m
  | 0, _ => rfl
  | m + 1, hm => by
    funext p c
    rw [Proc.RecF_succ, Proc.RecF_succ, RecF_updS m (by omega), stepRec_updS π l s (by omega)]
    rfl

open Classical in
omit [DecidableEq C] in
theorem θ_updS (h : C × List (SegRec N)) :
    (updS π l s).θ l h = ((π.θ l h).1, (π.θ l h).2.1, s) := by
  simp [updS]

open Classical in
theorem sameShift_updS : SameShift l (updS π l s) π :=
  ⟨rfl, rfl, RecF_updS π l s l le_rfl, fun h => by rw [θ_updS], fun h => by rw [θ_updS]⟩

end Upd

section Same

open Classical in
theorem sameShift_mk {l : ℕ} {π₁ π₂ : Proc N Φ C} (h : SameShift l π₁ π₂) :
    ∃ (I : Input N Φ C) (P : Params)
      (θ₁ θ₂ : ℕ → C × List (SegRec N) → Fin (2 ^ P.J) × Fin (2 ^ P.J) × Fin P.nR),
      π₁ = ⟨I, P, θ₁⟩ ∧ π₂ = ⟨I, P, θ₂⟩ ∧
      (⟨I, P, θ₁⟩ : Proc N Φ C).RecF l = (⟨I, P, θ₂⟩ : Proc N Φ C).RecF l ∧
      ∀ h, (θ₁ l h).1 = (θ₂ l h).1 ∧ (θ₁ l h).2.1 = (θ₂ l h).2.1 := by
  have hI := h.input
  have hP := h.params
  have hR := h.recs
  have hx := h.shx
  have hy := h.shy
  rcases π₁ with ⟨I₁, P₁, θ₁⟩
  rcases π₂ with ⟨I₂, P₂, θ₂⟩
  dsimp only at hI hP hx hy
  subst hI; subst hP
  exact ⟨I₁, P₁, θ₁, θ₂, rfl, rfl, hR, fun h => ⟨Fin.ext (hx h), Fin.ext (hy h)⟩⟩

variable {l : ℕ} {π₁ π₂ : Proc N Φ C} (hS : SameShift l π₁ π₂)
include hS

open Classical in
theorem ss_hist : π₁.hist l = π₂.hist l := by
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, hR, -⟩ := sameShift_mk hS
  funext g
  unfold Proc.hist Proc.histW
  rw [hR]

open Classical in
theorem ss_μ : π₁.μ = π₂.μ := by
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, -, -⟩ := sameShift_mk hS
  rfl

open Classical in
theorem ss_selected : π₁.selected l = π₂.selected l := by
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, -, -⟩ := sameShift_mk hS
  rfl

open Classical in
theorem ss_vOf : π₁.vOf l = π₂.vOf l := by
  have hh := ss_hist hS
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, -, -⟩ := sameShift_mk hS
  funext g
  unfold Proc.vOf
  rw [hh]
  rfl

open Classical in
theorem ss_Qc : Qc π₁ l = Qc π₂ l := by
  have hh := ss_hist hS
  have hv := ss_vOf hS
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, -, hsh⟩ := sameShift_mk hS
  funext g j g'
  unfold Qc
  rw [hh, hv]
  have hX : ∀ h, (Proc.mk I P θ₁).rootX l h = (Proc.mk I P θ₂).rootX l h := by
    intro h
    change hx0 h - frac P.J (θ₁ l h).1 (P.tail l 0) * hρ h = hx0 h - frac P.J (θ₂ l h).1
        (P.tail l 0) * hρ h
    rw [(hsh h).1]
  have hY : ∀ h c v, (Proc.mk I P θ₁).rootY l h c v = (Proc.mk I P θ₂).rootY l h c v := by
    intro h c v
    change (v : ℝ) * (Proc.mk I P θ₁).sh (hρ h) c - frac P.J (θ₁ l h).2.1 (P.tail l 1) *
        (Proc.mk I P θ₁).sh (hρ h) c =
      (v : ℝ) * (Proc.mk I P θ₂).sh (hρ h) c - frac P.J (θ₂ l h).2.1 (P.tail l 1) *
          (Proc.mk I P θ₂).sh (hρ h) c
    rw [(hsh h).2]
    rfl
  unfold Proc.cellAt
  rw [hX, hY]
  rfl

open Classical in
theorem ss_atom : π₁.atom l = π₂.atom l := by
  have hh := ss_hist hS
  have hv := ss_vOf hS
  obtain ⟨I, P, θ₁, θ₂, rfl, rfl, hR, -⟩ := sameShift_mk hS
  funext g
  unfold Proc.atom Proc.atomW
  rw [hh, hv, hR]
  rfl

open Classical in
theorem ss_sameV : sameV π₁ l = sameV π₂ l := by
  funext g j
  unfold sameV
  rw [ss_atom hS, ss_Qc hS]

end Same

section Atom

variable {π : Proc N Φ C}

open Classical in
theorem mem_atom' {l : ℕ} {g g' : Φ} : g' ∈ π.atom l g ↔
    (π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧ π.vOf l g' = π.vOf l g) ∧
      π.selected l g' := by
  rw [π.mem_atom l g g']
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(π.obs32_eq l g' g).1 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(π.obs32_eq l g' g).2 h1, h2⟩

open Classical in
theorem atom_eq_of_mem {l : ℕ} {g g' : Φ} (h : g' ∈ π.atom l g) : π.atom l g' = π.atom l g := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := mem_atom'.1 h
  ext x
  rw [mem_atom', mem_atom', h1, h2, h3]

open Classical in
theorem Qc_eq_of_mem {l : ℕ} {g g' : Φ} (h : g' ∈ π.atom l g) : Qc π l g' = Qc π l g := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := mem_atom'.1 h
  funext j x
  unfold Qc
  rw [h1, h2, h3]

open Classical in
theorem hist_of_mem {l : ℕ} {g g' : Φ} (h : g' ∈ π.atom l g) : π.hist l g' = π.hist l g :=
  (mem_atom'.1 h).1.1

open Classical in
theorem sel_of_mem {l : ℕ} {g g' : Φ} (h : g' ∈ π.atom l g) : π.selected l g' :=
  (mem_atom'.1 h).2

open Classical in
omit [Fintype Φ] in
theorem sum_sub_fiber {L : Finset (Fin N)} {A : Finset Φ} (P : Φ → Fin N)
    (hA : ∀ g ∈ A, P g ∈ L) (R : Fin N → Prop) (f : Φ → ℝ) :
    ∑ q ∈ (univ : Finset {q // q ∈ L}).filter (fun q => R q.val),
        ∑ g ∈ A.filter (fun g => P g = q.val), f g =
      ∑ g ∈ A.filter (fun g => R (P g)), f g := by
  rw [Finset.sum_filter]
  rw [Finset.sum_coe_sort L (fun p => if R p then ∑ g ∈ A.filter (fun g => P g = p), f g else 0)]
  have e : ∀ p ∈ L, (if R p then ∑ g ∈ A.filter (fun g => P g = p), f g else 0) =
      ∑ g ∈ (A.filter (fun g => R (P g))).filter (fun g => P g = p), f g := by
    intro p _
    split_ifs with hR
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hR⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · symm
      refine Finset.sum_eq_zero fun g hg => ?_
      rw [mem_filter, mem_filter] at hg
      exact absurd (hg.2 ▸ hg.1.2) hR
  rw [Finset.sum_congr rfl e]
  exact Finset.sum_fiberwise_of_maps_to (fun g hg => hA g (mem_filter.1 hg).1) f

variable (hH : π.Hyp)

open Classical in
theorem tree_sum_eq {l : ℕ} {g : Φ} (hs : π.selected l g) (R : Fin N → Prop) :
    ∑ q ∈ (univ : Finset {q // q ∈ π.locOf l g}).filter (fun q => R q.val),
        (Proc.treeOf hH l g).σ q =
      (∑ g' ∈ (π.atom l g).filter (fun g' => R (π.P g')), π.μ g') /
        ∑ g' ∈ π.atom l g, π.μ g' := by
  rw [Finset.sum_congr rfl fun q _ => Proc.sigmaE_eq hH l g hs q, ← Finset.sum_div]
  congr 1
  exact sum_sub_fiber π.P (fun g' hg' => Proc.atom_sub_loc hH l g g' hg') R π.μ

open Classical in
theorem atom_mass_pos {l : ℕ} {g : Φ} (hs : π.selected l g) : 0 < ∑ g' ∈ π.atom l g, π.μ g' :=
  lt_of_lt_of_le (π.μ_pos g)
    (single_le_sum (fun g' _ => (π.μ_pos g').le) (π.self_mem_atom l g hs))

open Classical in
/--
The filtered set `(π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g` used by
`Eq3_7`.
-/
def Qat (π : Proc N Φ C) (l : ℕ) (g : Φ) (j : ℕ) : Finset Φ :=
  (π.atom l g).filter fun g' => Qc π l g j g' = Qc π l g j g

open Classical in
theorem ss_Qat {l : ℕ} {π₁ π₂ : Proc N Φ C} (hS : SameShift l π₁ π₂) : Qat π₁ l = Qat π₂ l := by
  funext g j
  unfold Qat
  rw [ss_atom hS, ss_Qc hS]

open Classical in
theorem px_eq {l : ℕ} {g : Φ} (hs : π.selected l g) (j : ℕ) :
    px hH l g j = (∑ g' ∈ sameV π l g j, π.μ g') / ∑ g' ∈ Qat π l g j, π.μ g' := by
  have hZ := atom_mass_pos hs
  obtain ⟨R1, hR1⟩ : ∃ R : Fin N → Prop, R = fun p =>
      π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j p =
        π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g) ∧
      (π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (j + 1) p).1 =
        (π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) (j + 1) (π.P g)).1 := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R : Fin N → Prop, R = fun p =>
      π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j p =
        π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g) := ⟨_, rfl⟩
  have h1 := tree_sum_eq hH hs R1
  have h2 := tree_sum_eq hH hs R2
  have e1 : (Finset.univ.filter (fun q : {q // q ∈ π.locOf l g} =>
      (Proc.treeOf hH l g).cell j q = (Proc.treeOf hH l g).cell j (Proc.ptOf hH l g) ∧
        ((Proc.treeOf hH l g).cell (j + 1) q).1 =
          ((Proc.treeOf hH l g).cell (j + 1) (Proc.ptOf hH l g)).1)) =
      Finset.univ.filter (fun q => R1 q.val) := by
    ext q; simp only [mem_filter, mem_univ, true_and, hR1]; exact Iff.rfl
  have e2 : (Proc.treeOf hH l g).node j (Proc.ptOf hH l g) =
      Finset.univ.filter (fun q => R2 q.val) := by
    ext q; simp only [Rectangles.Tree.mem_node, mem_filter, mem_univ, true_and, hR2]; exact Iff.rfl
  have e3 : (π.atom l g).filter (fun g' => R1 (π.P g')) = sameV π l g j := by
    ext x; unfold sameV Qc; rw [mem_filter, mem_filter, hR1]
  have e4 : (π.atom l g).filter (fun g' => R2 (π.P g')) = Qat π l g j := by
    ext x; unfold Qat Qc; rw [mem_filter, mem_filter, hR2]
  unfold px Rectangles.Tree.mass
  rw [e1, e2, h1, h2, e3, e4, div_div_div_cancel_right₀ hZ.ne']

open Classical in
theorem mass_eq {l : ℕ} {g : Φ} (hs : π.selected l g) (j : ℕ) :
    (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) =
      (∑ g' ∈ Qat π l g j, π.μ g') / ∑ g' ∈ π.atom l g, π.μ g' := by
  obtain ⟨R2, hR2⟩ : ∃ R : Fin N → Prop, R = fun p =>
      π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j p =
        π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g) := ⟨_, rfl⟩
  have h2 := tree_sum_eq hH hs R2
  have e2 : (Proc.treeOf hH l g).node j (Proc.ptOf hH l g) =
      Finset.univ.filter (fun q => R2 q.val) := by
    ext q; simp only [Rectangles.Tree.mem_node, mem_filter, mem_univ, true_and, hR2]; exact Iff.rfl
  have e4 : (π.atom l g).filter (fun g' => R2 (π.P g')) = Qat π l g j := by
    ext x; unfold Qat Qc; rw [mem_filter, mem_filter, hR2]
  unfold Rectangles.Tree.mass
  rw [e2, h2, e4]

open Classical in
theorem uInfo_eq (l : ℕ) (g : Φ) (j : ℕ) : Proc.uInfo hH l g j = -Real.logb 2 (px hH l g j) := rfl

open Classical in
theorem sameV_sub (l : ℕ) (g : Φ) (j : ℕ) : sameV π l g j ⊆ Qat π l g j := by
  intro x hx
  unfold sameV at hx; unfold Qat
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1⟩

open Classical in
theorem other_sub (l : ℕ) (g : Φ) (j : ℕ) : other π l g j ⊆ Qat π l g j := by
  intro x hx
  unfold other at hx; unfold Qat
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1⟩

open Classical in
theorem Qat_split (l : ℕ) (g : Φ) (j : ℕ) :
    ∑ g' ∈ Qat π l g j, π.μ g' = ∑ g' ∈ sameV π l g j, π.μ g' + ∑ g' ∈ other π l g j, π.μ g' := by
  have := Finset.sum_filter_add_sum_filter_not (Qat π l g j)
    (fun g' => (Qc π l g (j + 1) g').1 = (Qc π l g (j + 1) g).1) π.μ
  rw [← this]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [Qat, sameV, mem_filter, and_assoc]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [Qat, other, mem_filter, and_assoc]

open Classical in
/--
The filtered set `(π.atom l g).filter (fun g' => Qc π l g (Proc.leafDepth hH l g) g' = Qc π l
g (Proc.leafDepth hH l g) g)` used by `Eq3_7`.
-/
def leafset (l : ℕ) (g : Φ) : Finset Φ :=
  (π.atom l g).filter (fun g' => Qc π l g (Proc.leafDepth hH l g) g' =
    Qc π l g (Proc.leafDepth hH l g) g)

open Classical in
theorem leaf_mass_le {l : ℕ} {g : Φ} (hs : π.selected l g) :
    Proc.leafMass hH l g * (∑ x ∈ π.atom l g, π.μ x) ≤ ∑ g' ∈ leafset hH l g, π.μ g' := by
  have hZ := atom_mass_pos hs
  have e1 : Proc.leafMass hH l g = ∑ q ∈ (Proc.treeOf hH l g).node (Proc.leafDepth hH l g)
      (Proc.ptOf hH l g), (∑ g' ∈ (π.atom l g).filter (fun g' => π.P g' = q.val), π.μ g') /
        ∑ x ∈ π.atom l g, π.μ x := by
    unfold Proc.leafMass Rectangles.Tree.mass
    exact Finset.sum_congr rfl fun q _ => Proc.sigmaE_eq hH l g hs q
  rw [e1, ← Finset.sum_div, div_mul_cancel₀ _ hZ.ne']
  calc ∑ q ∈ (Proc.treeOf hH l g).node (Proc.leafDepth hH l g) (Proc.ptOf hH l g),
        ∑ g' ∈ (π.atom l g).filter (fun g' => π.P g' = q.val), π.μ g'
      = ∑ q ∈ (Proc.treeOf hH l g).node (Proc.leafDepth hH l g) (Proc.ptOf hH l g),
          ∑ g' ∈ π.atom l g, (if π.P g' = q.val then π.μ g' else 0) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_filter _ _
    _ = ∑ g' ∈ π.atom l g, ∑ q ∈ (Proc.treeOf hH l g).node (Proc.leafDepth hH l g)
          (Proc.ptOf hH l g), (if π.P g' = q.val then π.μ g' else 0) := Finset.sum_comm
    _ ≤ ∑ g' ∈ π.atom l g, (if Qc π l g (Proc.leafDepth hH l g) g' =
          Qc π l g (Proc.leafDepth hH l g) g then π.μ g' else 0) := by
        refine Finset.sum_le_sum fun g' hg' => ?_
        have hmem : π.P g' ∈ π.locOf l g := Proc.atom_sub_loc hH l g g' hg'
        have e2 : ∀ q : {q // q ∈ π.locOf l g}, (if π.P g' = q.val then π.μ g' else 0) =
            if (⟨π.P g', hmem⟩ : {q // q ∈ π.locOf l g}) = q then π.μ g' else 0 := by
          intro q
          have hiff : (π.P g' = q.val) ↔ ((⟨π.P g', hmem⟩ : {q // q ∈ π.locOf l g}) = q) :=
            ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
          by_cases h : π.P g' = q.val
          · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
          · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h)]
        rw [Finset.sum_congr rfl fun q _ => e2 q, Finset.sum_ite_eq]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (Rectangles.Tree.mem_node.1 h1) h2
        · exact (π.μ_pos g').le
        · exact le_rfl
    _ = ∑ g' ∈ leafset hH l g, π.μ g' := (Finset.sum_filter _ _).symm

open Classical in
theorem leafset_sub {l : ℕ} {g : Φ} {j : ℕ} (hj : j < Proc.leafDepth hH l g) :
    leafset hH l g ⊆ sameV π l g j := by
  intro g' hg'
  unfold leafset at hg'
  rw [Finset.mem_filter] at hg'
  obtain ⟨hA', hq⟩ := hg'
  have hmem : π.P g' ∈ π.locOf l g := Proc.atom_sub_loc hH l g g' hA'
  have hq' : (Proc.treeOf hH l g).cell (Proc.leafDepth hH l g) ⟨π.P g', hmem⟩ =
      (Proc.treeOf hH l g).cell (Proc.leafDepth hH l g) (Proc.ptOf hH l g) := hq
  have hj1 : (Proc.treeOf hH l g).cell (j + 1) ⟨π.P g', hmem⟩ =
      (Proc.treeOf hH l g).cell (j + 1) (Proc.ptOf hH l g) :=
    Rectangles.Tree.cell_le (by omega) hq'
  have hj0 : (Proc.treeOf hH l g).cell j ⟨π.P g', hmem⟩ =
      (Proc.treeOf hH l g).cell j (Proc.ptOf hH l g) :=
    Rectangles.Tree.cell_le (by omega) hq'
  unfold sameV
  rw [Finset.mem_filter]
  exact ⟨hA', hj0, congrArg Prod.fst hj1⟩

open Classical in
theorem leafset_Qc {l : ℕ} {g : Φ} {j : ℕ} (hj : j ≤ Proc.leafDepth hH l g) {g' : Φ}
    (hg' : g' ∈ leafset hH l g) : Qc π l g j g' = Qc π l g j g := by
  unfold leafset at hg'
  rw [Finset.mem_filter] at hg'
  obtain ⟨hA', hq⟩ := hg'
  have hmem : π.P g' ∈ π.locOf l g := Proc.atom_sub_loc hH l g g' hA'
  have hq' : (Proc.treeOf hH l g).cell (Proc.leafDepth hH l g) ⟨π.P g', hmem⟩ =
      (Proc.treeOf hH l g).cell (Proc.leafDepth hH l g) (Proc.ptOf hH l g) := hq
  exact Rectangles.Tree.cell_le hj hq'

open Classical in
theorem mass_gt {l : ℕ} {g : Φ} (hs : π.selected l g) {j : ℕ} (hj : j < Proc.leafDepth hH l g) :
    (2 : ℝ) ^ (-π.Dsc l g) < (∑ g' ∈ Qat π l g j, π.μ g') / ∑ g' ∈ π.atom l g, π.μ g' := by
  have hns := Rectangles.Tree.not_stops_of_lt (T := Proc.treeOf hH l g) hj
  unfold Rectangles.Tree.Stops at hns
  push Not at hns
  rw [← mass_eq hH hs j]
  exact hns.1

open Classical in
theorem px_le_one {l : ℕ} {g : Φ} (hs : π.selected l g) (j : ℕ) : px hH l g j ≤ 1 := by
  rw [px_eq hH hs]
  have hg : g ∈ sameV π l g j := by
    unfold sameV; rw [mem_filter]; exact ⟨π.self_mem_atom l g hs, rfl, rfl⟩
  have h0 : 0 < ∑ g' ∈ sameV π l g j, π.μ g' :=
    lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun x _ => (π.μ_pos x).le) hg)
  rw [div_le_one (lt_of_lt_of_le h0 (Finset.sum_le_sum_of_subset_of_nonneg (sameV_sub l g j)
    (fun x _ _ => (π.μ_pos x).le)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (sameV_sub l g j) (fun x _ _ => (π.μ_pos x).le)

open Classical in
theorem uInfo_bounds {l : ℕ} {g : Φ} (hreg : Proc.Regular hH l g) {j : ℕ}
    (hj : j < Proc.leafDepth hH l g) :
    0 ≤ Proc.uInfo hH l g j ∧ Proc.uInfo hH l g j ≤ π.Cc * π.Dsc l g := by
  have hs := hreg.1
  have hZ := atom_mass_pos hs
  rw [uInfo_eq]
  have hle1 := px_le_one hH hs j
  have hlow : Proc.leafMass hH l g ≤ px hH l g j := by
    rw [px_eq hH hs]
    have h1 := leaf_mass_le hH hs
    have h2 : ∑ g' ∈ leafset hH l g, π.μ g' ≤ ∑ g' ∈ sameV π l g j, π.μ g' :=
      Finset.sum_le_sum_of_subset_of_nonneg (leafset_sub hH hj) (fun x _ _ => (π.μ_pos x).le)
    have h3 : ∑ g' ∈ Qat π l g j, π.μ g' ≤ ∑ g' ∈ π.atom l g, π.μ g' :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => (π.μ_pos x).le)
    have hQ : 0 < ∑ g' ∈ Qat π l g j, π.μ g' := by
      have hg : g ∈ Qat π l g j := by
          unfold Qat; rw [mem_filter]; exact ⟨π.self_mem_atom l g hs, rfl⟩
      exact lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun x _ => (π.μ_pos x).le) hg)
    rw [le_div_iff₀ hQ]
    have hm0 : 0 ≤ Proc.leafMass hH l g :=
      le_trans (Real.rpow_nonneg (by norm_num) _) hreg.2.2
    nlinarith
  have hpos : 0 < px hH l g j := lt_of_lt_of_le (lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _)
    hreg.2.2) hlow
  constructor
  · have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hpos.le hle1
    linarith
  · have h1 : (2 : ℝ) ^ (-(π.Cc * π.Dsc l g)) ≤ px hH l g j := hreg.2.2.trans hlow
    have h2 := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos two_pos _) hpos).2 h1
    rw [Real.logb_rpow two_pos (by norm_num)] at h2
    linarith

end Atom

section Horiz

variable {π : Proc N Φ C} (hH : π.Hyp)

open Classical in
include hH in
theorem xN_mem {l : ℕ} {g g' : Φ} (hg' : g' ∈ π.atom l g) :
    0 ≤ xN π l g g' ∧ xN π l g g' < 1 := by
  have hmem : π.P g' ∈ π.locOf l g := Proc.atom_sub_loc hH l g g' hg'
  have h := π.hroot l (Proc.good_of_flag hH l g) ⟨π.P g', hmem⟩
  have hW : 0 < rootW (π.hist l g) := π.rootW_pos (Proc.good_of_flag hH l g)
  unfold xN
  exact ⟨div_nonneg h.1 hW.le, (div_lt_one hW).2 h.2.1⟩

open Classical in
include hH in
theorem Xn_eq_Qc {l : ℕ} {g g' : Φ} (hg' : g' ∈ π.atom l g) (j : ℕ) :
    ((Xn π l g j g' : ℕ) : ℤ) = (Qc π l g j g').1 ∧ 0 ≤ (Qc π l g j g').1 := by
  have hx := xN_mem hH hg'
  have e : (Qc π l g j g').1 = Covariance.dcell j (xN π l g g') := by
    simp only [Qc, Proc.cellAt, Rectangles.dyadicCell]
    unfold Covariance.dcell xN
    rw [← mul_div_assoc]
  have h0 := dcell_nonneg hx.1 j
  unfold Xn
  rw [ccell_eq hx, e, Int.toNat_of_nonneg h0]
  exact ⟨rfl, h0⟩

open Classical in
theorem Qc_half (l : ℕ) (g : Φ) (j : ℕ) (g' : Φ) :
    (Qc π l g (j + 1) g').1 / 2 = (Qc π l g j g').1 := by
  simp only [Qc, Proc.cellAt, Rectangles.dyadicCell]
  rw [mul_div_assoc, mul_div_assoc]
  exact (Rectangles.floor_half _ j).symm

end Horiz

section Hist

variable {π : Proc N Φ C}

open Classical in
theorem sig_of_hist {l : ℕ} {g g' : Φ} (h : π.hist l g' = π.hist l g) :
    sig π l g g' = π.μ g' / hm π l g := by
  unfold sig; rw [ite_eq_left h]

open Classical in
theorem sigEl_le {l : ℕ} {g : Φ} (hs : π.selected l g) :
    sigEl π l g ≤ (∑ x ∈ π.atom l g, π.μ x) / hm π l g := by
  unfold sigEl
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := π.atom l g) ?_ ?_) (le_of_eq ?_)
  · intro g' hg'
    rw [Finset.mem_filter] at hg'
    obtain ⟨-, h1, h2, h3', h4'⟩ := hg'
    exact (π.mem_atom l g g').2 ⟨(π.obs32_eq l g' g).2 ⟨h1, h2, h3'⟩, h4'.2 hs⟩
  · intro g' _ _
    exact sig_nonneg π l g g'
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun g' hg' => sig_of_hist (hist_of_mem hg')

end Hist

section Children

variable {π : Proc N Φ C}

open Classical in
theorem child_iff {l : ℕ} {g : Φ} {j : ℕ} {x y z : Φ} (hx : Qc π l g j x = Qc π l g j z)
    (hy : Qc π l g j y = Qc π l g j z)
    (hyz : (Qc π l g (j + 1) y).1 ≠ (Qc π l g (j + 1) z).1) :
    (Qc π l g (j + 1) x).1 ≠ (Qc π l g (j + 1) z).1 ↔
      (Qc π l g (j + 1) x).1 = (Qc π l g (j + 1) y).1 := by
  have h1 := Qc_half (π := π) l g j x
  have h2 := Qc_half (π := π) l g j y
  have h3 := Qc_half (π := π) l g j z
  have ex := congrArg Prod.fst hx
  have ey := congrArg Prod.fst hy
  omega

open Classical in
theorem other_symm {l : ℕ} {g ω : Φ} {j : ℕ} (hs : π.selected l g) (h : ω ∈ other π l g j) :
    g ∈ other π l ω j := by
  unfold other at h ⊢
  rw [mem_filter] at h ⊢
  obtain ⟨hA, hQ, hne⟩ := h
  have hAe := atom_eq_of_mem hA
  have hQe := Qc_eq_of_mem hA
  have hg : g ∈ π.atom l ω := by
    rw [hAe]; exact π.self_mem_atom l g hs
  rw [hQe]
  exact ⟨hg, hQ.symm, fun h' => hne h'.symm⟩

open Classical in
theorem other_eq_sameV {l : ℕ} {g ω : Φ} {j : ℕ} (h : ω ∈ other π l g j) :
    other π l g j = sameV π l ω j := by
  have h' := h
  unfold other at h'
  rw [mem_filter] at h'
  obtain ⟨hA, hQ, hne⟩ := h'
  have hAe := atom_eq_of_mem hA
  have hQe := Qc_eq_of_mem hA
  ext x
  unfold other sameV
  rw [mem_filter, mem_filter, hAe, hQe]
  constructor
  · rintro ⟨hx, hxQ, hxne⟩
    exact ⟨hx, hxQ.trans hQ.symm, (child_iff hxQ hQ hne).1 hxne⟩
  · rintro ⟨hx, hxQ, hxeq⟩
    have hxQ' : Qc π l g j x = Qc π l g j g := hxQ.trans hQ
    exact ⟨hx, hxQ', (child_iff hxQ' hQ hne).2 hxeq⟩

open Classical in
theorem sameV_eq_other {l : ℕ} {g ω : Φ} {j : ℕ} (hs : π.selected l g)
    (h : ω ∈ other π l g j) : sameV π l g j = other π l ω j := by
  have := other_eq_sameV (other_symm hs h)
  exact this.symm

end Children

section HP

variable {π : Proc N Φ C} (hH : π.Hyp)

open Classical in
theorem mass_ge_of_sub (σ : Φ → ℝ) (hσ : ∀ ω, 0 ≤ σ ω) (X : Φ → ℕ) (k : ℕ) (s : Finset Φ)
    (hs : ∀ x ∈ s, X x = k) : ∑ x ∈ s, σ x ≤ MutualInfo.mass σ X k := by
  unfold MutualInfo.mass
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
    rw [mem_filter]; exact ⟨mem_univ x, hs x hx⟩) (fun x _ _ => hσ x)

open Classical in
include hH in
theorem Xn_eq_of_Qc {l : ℕ} {g x y : Φ} (hx : x ∈ π.atom l g) (hy : y ∈ π.atom l g) {j : ℕ}
    (h : (Qc π l g j x).1 = (Qc π l g j y).1) : Xn π l g j x = Xn π l g j y := by
  have h1 := (Xn_eq_Qc hH hx j).1
  have h2 := (Xn_eq_Qc hH hy j).1
  have : ((Xn π l g j x : ℕ) : ℤ) = ((Xn π l g j y : ℕ) : ℤ) := by rw [h1, h2, h]
  exact_mod_cast this

open Classical in
include hH in
theorem Xn_ne_of_Qc {l : ℕ} {g x y : Φ} (hx : x ∈ π.atom l g) (hy : y ∈ π.atom l g) {j : ℕ}
    (h : (Qc π l g j x).1 ≠ (Qc π l g j y).1) : Xn π l g j x ≠ Xn π l g j y := by
  have h1 := (Xn_eq_Qc hH hx j).1
  have h2 := (Xn_eq_Qc hH hy j).1
  intro he
  apply h
  rw [← h1, ← h2, he]

end HP

open Classical in
theorem piSc_eq (δK : ℝ) (R h : ℕ) : MutualInfo.piSc δK R h = Rectangles.prD δK R h := rfl

open Classical in
theorem Zsc_eq' (δK : ℝ) (R : ℕ) : MutualInfo.Zsc δK R = Rectangles.Zsc δK R := rfl

open Classical in
theorem sum_fin_eq_range {R : ℕ} (F : Fin R → ℝ) :
    ∑ s : Fin R, F s = ∑ h ∈ range R, (if hh : h < R then F ⟨h, hh⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun h => if hh : h < R then F ⟨h, hh⟩ else 0) R]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dite_eq_left s.isLt]

open Classical in
theorem origin_density_fin {δK : ℝ} (hδK : 0 < δK) {R : ℕ} (hR : 0 < R) {Cc u : ℝ}
    (hC : 0 < Cc) (hu : 0 ≤ u) (cnt : Fin R → Prop)
    (hcnt : ∀ s, cnt s → u ≤ Cc * Rectangles.Dh δK s) :
    ∑ s : Fin R, Rectangles.prD δK R s * (if cnt s then u else 0) ≤
        2 * Cc / Rectangles.Zsc δK R := by
  rw [sum_fin_eq_range]
  have h := MutualInfo.origin_density hδK hR hC hu (fun h => ∃ hh : h < R, cnt ⟨h, hh⟩)
    (fun h ⟨hh, hc⟩ => hcnt ⟨h, hh⟩ hc)
  rw [Zsc_eq'] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun h hh => ?_
  have hlt : h < R := Finset.mem_range.1 hh
  rw [dite_eq_left hlt, piSc_eq]
  congr 1
  by_cases hc : cnt ⟨h, hlt⟩
  · rw [ite_eq_left hc, ite_eq_left ⟨hlt, hc⟩]
  · rw [ite_eq_right hc, ite_eq_right (fun ⟨_, h'⟩ => hc h')]

end Eq37
end Prop37
end Halving
