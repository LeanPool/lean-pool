/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.C19Geometry

/-! LeanPool C19Core coarse-graining module. -/

@[expose] public section

namespace C19Core.CoarseGraining
open BigOperators LeanDirac
noncomputable section

variable {Site Block Coarse : Type} [Fintype Site]

/-- Every site belongs to one block, and each block contains at least one site. -/
structure Partition (Site Block : Type) where
  /-- Exported field label. -/
  label : Site → Block
  onto : Function.Surjective label

/-- Exported C19Core declaration: Partition.sites. -/
def Partition.sites (p : Partition Site Block) (b : Block) : Finset Site := by
  classical
  exact Finset.univ.filter (fun i => p.label i = b)

@[simp] theorem Partition.mem_sites (p : Partition Site Block) (b : Block) (i : Site) :
    i ∈ p.sites b ↔ p.label i = b := by
  classical
  simp [Partition.sites]

/-- Exported C19Core declaration: Partition.volume. -/
def Partition.volume (p : Partition Site Block) (b : Block) : ℕ := (p.sites b).card

/-- Exported C19Core declaration: Partition.volume_pos. -/
theorem Partition.volume_pos (p : Partition Site Block) (b : Block) : 0 < p.volume b := by
  obtain ⟨i, hi⟩ := p.onto b
  exact Finset.card_pos.mpr ⟨i, (p.mem_sites b i).mpr hi⟩

/-- Exported C19Core declaration: Partition.mean. -/
def Partition.mean (p : Partition Site Block) (f : Site → ℂ) (b : Block) : ℂ :=
  (∑ i ∈ p.sites b, f i) / (p.volume b : ℂ)

/-- Exported C19Core declaration: Partition.mean_const. -/
theorem Partition.mean_const (p : Partition Site Block) (b : Block) (z : ℂ) :
    p.mean (fun _ => z) b = z := by
  have hv : (p.volume b : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (p.volume_pos b))
  unfold Partition.mean
  rw [div_eq_iff hv]
  simp [Partition.volume, mul_comm]

/-- Exported C19Core declaration: mean_sub. -/
theorem mean_sub (p : Partition Site Block) (f g : Site → ℂ) (b : Block) :
    p.mean (fun i => f i - g i) b = p.mean f b - p.mean g b := by
  simp [Partition.mean, Finset.sum_sub_distrib, sub_div]

/-- Exported C19Core declaration: mean_add. -/
theorem mean_add (p : Partition Site Block) (f g : Site → ℂ) (b : Block) :
    p.mean (fun i => f i + g i) b = p.mean f b + p.mean g b := by
  simp [Partition.mean, Finset.sum_add_distrib, add_div]

/-- Exported C19Core declaration: mean_mul. -/
theorem mean_mul (p : Partition Site Block) (a : ℂ) (f : Site → ℂ) (b : Block) :
    p.mean (fun i => a * f i) b = a * p.mean f b := by
  simp [Partition.mean, ← Finset.mul_sum, mul_div_assoc]

/-- Exact correction for multiplying two block means instead of averaging their product. -/
theorem mean_product (p : Partition Site Block) (f g : Site → ℂ) (b : Block) :
    p.mean (fun i => f i * g i) b = p.mean f b * p.mean g b +
      p.mean (fun i => (f i - p.mean f b) * (g i - p.mean g b)) b := by
  have hf : (fun i => (f i - p.mean f b) * (g i - p.mean g b)) =
      fun i => f i * g i - p.mean g b * f i - p.mean f b * g i + p.mean f b * p.mean g b := by
    funext i
    ring
  rw [hf, mean_add, mean_sub, mean_sub, mean_mul, mean_mul, Partition.mean_const]
  ring

/-- Exported C19Core declaration: Partition.fields. -/
def Partition.fields (p : Partition Site Block) (q : State Site) : State Block :=
  ⟨fun b j => p.mean (fun i => q.psi i j) b,
    fun b j => p.mean (fun i => q.chi i j) b⟩

/-- Cubic blocks of side `width` on a torus with `count` blocks along each axis. -/
def periodicPartition (width count : ℕ) [NeZero (width * count)] :
    Partition (PeriodicCubicSite (width * count)) (Fin 3 → Fin count) := by
  have hw : 0 < width := Nat.pos_of_ne_zero fun h => NeZero.ne (width * count) (by simp [h])
  refine ⟨fun i j => ⟨(i j).val / width, (Nat.div_lt_iff_lt_mul hw).mpr ?_⟩, ?_⟩
  · simpa [Nat.mul_comm] using (ZMod.val_lt (i j))
  · intro b
    refine ⟨fun j => ((b j).val * width : ℕ), ?_⟩
    funext j
    apply Fin.ext
    dsimp
    have h : (b j).val * width < width * count := by
      rw [Nat.mul_comm width count]
      exact Nat.mul_lt_mul_of_pos_right (b j).isLt hw
    rw [ZMod.val_natCast_of_lt h]
    simp [hw]

/-- Exported C19Core declaration: Partition.singleton. -/
def Partition.singleton (Site : Type) : Partition Site Site := ⟨id, Function.surjective_id⟩

@[simp] theorem Partition.singleton_fields (q : State Site) :
    (Partition.singleton Site).fields q = q := by
  classical
  have hs (i : Site) : (Partition.singleton Site).sites i = {i} := by
    ext j
    simp [Partition.singleton]
  cases q
  simp [Partition.fields, Partition.mean, Partition.volume, hs]

/-- Exported C19Core declaration: Partition.coarsen. -/
def Partition.coarsen (p : Partition Site Block) (r : Partition Block Coarse) :
    Partition Site Coarse :=
  ⟨r.label ∘ p.label, r.onto.comp p.onto⟩

/-- Exported C19Core declaration: Partition.sum_coarsen. -/
theorem Partition.sum_coarsen [Fintype Block] {A : Type*} [AddCommMonoid A]
    (p : Partition Site Block) (r : Partition Block Coarse) (b : Coarse) (f : Site → A) :
    ∑ j ∈ r.sites b, ∑ i ∈ p.sites j, f i = ∑ i ∈ (p.coarsen r).sites b, f i := by
  classical
  have he (j : Block) (hj : j ∈ r.sites b) :
      ((p.coarsen r).sites b).filter (fun i => p.label i = j) = p.sites j := by
    ext i
    simp only [Finset.mem_filter, Partition.mem_sites, Partition.coarsen, Function.comp_apply]
    constructor
    · exact And.right
    · intro hi
      exact ⟨hi ▸ (r.mem_sites b j).mp hj, hi⟩
  calc
    _ = ∑ j ∈ r.sites b, ∑ i ∈ ((p.coarsen r).sites b).filter (fun i => p.label i = j), f i :=
      Finset.sum_congr rfl (fun j hj => by rw [he j hj])
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun i hi => (r.mem_sites b (p.label i)).mpr (((p.coarsen r).mem_sites b i).mp hi)) f

/-- Exported C19Core declaration: Partition.mean_coarsen. -/
theorem Partition.mean_coarsen [Fintype Block] (p : Partition Site Block)
    (r : Partition Block Coarse) (b : Coarse) (f : Site → ℂ) :
    (∑ j ∈ r.sites b, (p.volume j : ℂ) * p.mean f j) /
       ((p.coarsen r).volume b : ℂ) = (p.coarsen r).mean f b := by
  unfold Partition.mean
  congr 1
  rw [← p.sum_coarsen r b f]
  apply Finset.sum_congr rfl
  intro j _
  have hv : (p.volume j : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (p.volume_pos j))
  field_simp

/-- The original directed bond crosses from one specified block to another. -/
def crosses (p : Partition Site Block) (g : C19Lattice Site) (b c : Block)
    (e : C19Edge Site) : Prop :=
  p.label (c19Bond g e).source = b ∧ p.label (c19Bond g e).target = c ∧ b ≠ c

omit [Fintype Site] in
/-- Exported C19Core declaration: crosses_reverse. -/
theorem crosses_reverse (p : Partition Site Block) (g : C19Lattice Site)
    (b c : Block) (e : C19Edge Site) :
    crosses p g c b (reverseC19Edge g e) ↔ crosses p g b c e := by
  unfold crosses
  rw [c19_reverse_bond_source, c19_reverse_bond_target]
  exact ⟨fun h => ⟨h.2.1, h.1, Ne.symm h.2.2⟩, fun h => ⟨h.2.1, h.1, Ne.symm h.2.2⟩⟩

omit [Fintype Site] in
/-- Exported C19Core declaration: reverse_edge_involutive. -/
theorem reverse_edge_involutive (g : C19Lattice Site) :
    Function.Involutive (reverseC19Edge g) := by
  intro e
  exact Prod.ext (g.neighbor_reverse e.1 e.2) (c19_reverse_involutive e.2)

end
end C19Core.CoarseGraining
