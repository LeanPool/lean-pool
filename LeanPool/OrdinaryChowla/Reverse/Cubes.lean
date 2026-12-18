/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Geometry.SupportedCubeEquivTransport

/-! # Counting interval cubes and their repeated vertices -/

@[expose] public section
open Filter OAI.Erdos3
open scoped Topology
namespace Chowla.Reverse

/-- Integer interval from zero to `H` with the upper endpoint excluded. -/
abbrev window (H : ℕ) : Finset ℤ := OrdinaryChowla.intervalWindow H

/-- A cube whose vertices lie in the integer window. -/
abbrev Cube (j H : ℕ) := OrdinaryChowla.Cube j H

variable {j H : ℕ}

/-- The shift attached to a vertex. All points of a supported cube are nonnegative. -/
def vertex (p : Cube j H) (ω : Fin j → Bool) : ℕ :=
  (cubeVertex p.val ω).toNat

/-- A small nonnegative box of base points and steps fits inside the interval. -/
private def smallCube {r : ℕ} (hr : r + j * r < H)
    (u : Fin (r + 1) × (Fin j → Fin (r + 1))) : Cube j H := by
  refine ⟨((fun i => ((u.2 i).val : ℤ)), (u.1.val : ℤ)), ?_⟩
  intro ω
  change ((u.1.val : ℤ) + ∑ i, if ω i then ((u.2 i).val : ℤ) else 0) ∈ window H
  have h₁ : 0 ≤ ∑ i, if ω i then ((u.2 i).val : ℤ) else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split <;> omega
  have h₂ : (∑ i, if ω i then ((u.2 i).val : ℤ) else 0) ≤ (j : ℤ) * r := by
    calc
      _ ≤ ∑ _i : Fin j, (r : ℤ) := Finset.sum_le_sum fun i _ => by split <;> omega
      _ = _ := by simp
  have h₃ : (r : ℤ) + j * (r : ℤ) < H := by exact_mod_cast hr
  exact Finset.mem_Ico.mpr (by omega)

private theorem smallCube_injective {r : ℕ} (hr : r + j * r < H) :
    Function.Injective (smallCube hr) := by
  intro u v he
  apply Prod.ext
  · apply Fin.ext
    exact_mod_cast (show (u.1.val : ℤ) = v.1.val from congrArg (fun p => p.val.2) he)
  · funext i
    apply Fin.ext
    exact_mod_cast (show ((u.2 i).val : ℤ) = (v.2 i).val from
      congrArg (fun p => p.val.1 i) he)

/-- The total number of cubes grows at least as fast as (H / (j+1))^(j+1). -/
theorem card_cube_lower (j : ℕ) (hH : 0 < H) :
    H ^ (j + 1) ≤ (j + 1) ^ (j + 1) * Nat.card (Cube j H) := by
  let r := (H - 1) / (j + 1)
  have hd : (H - 1) % (j + 1) + (j + 1) * r = H - 1 := Nat.mod_add_div _ _
  have hm := Nat.mod_lt (H - 1) (by omega : 0 < j + 1)
  have hr : r + j * r < H := by rw [add_mul, one_mul] at hd; omega
  have hu : H ≤ (j + 1) * (r + 1) := by rw [mul_add, mul_one]; omega
  have hj : (r + 1) ^ (j + 1) ≤ Nat.card (Cube j H) := by
    have h := Nat.card_le_card_of_injective (smallCube hr) (smallCube_injective hr)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, pow_succ, Nat.mul_comm (r + 1)] using h
  exact (Nat.pow_le_pow_left hu _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hj)

/-- The cubes on which two different Boolean vertices give the same shift. -/
noncomputable def diagonals (j H : ℕ) : Finset (Cube j H) :=
  Finset.univ.filter fun p => ¬ Function.Injective (vertex p)

private abbrev Witness (j : ℕ) := (Fin j → Bool) × (Fin j → Bool) × Fin j

private def Collides (p : Cube j H) (k : Witness j) : Prop :=
  k.1 k.2.2 ≠ k.2.1 k.2.2 ∧ cubeShift p.val.1 k.1 = cubeShift p.val.1 k.2.1

private theorem witness_exists (p : ↥(diagonals j H)) : ∃ k, Collides p.val k := by
  have hb : ¬ Function.Injective (vertex p.val) :=
    (Finset.mem_filter.mp p.property).2
  unfold Function.Injective at hb
  push Not at hb
  obtain ⟨ω, ω', he, hn⟩ := hb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  refine ⟨(ω, ω', i), hi, ?_⟩
  have h1 := Finset.mem_Ico.mp (p.val.property ω)
  have h2 := Finset.mem_Ico.mp (p.val.property ω')
  unfold vertex cubeVertex at he
  change cubeShift p.val.val.1 ω = cubeShift p.val.val.1 ω'
  omega

/-- Record the base in the slot of one differing bit and all the other axis points. -/
private def encode (p : Cube j H) (i : Fin j) (a : Fin j) : Fin H :=
  if a = i then
    ⟨p.val.2.toNat, by have h := Finset.mem_Ico.mp p.base_mem; omega⟩
  else
    ⟨(p.val.2 + p.val.1 a).toNat, by have h := Finset.mem_Ico.mp (p.axis_mem a); omega⟩

private theorem recover_step {u v : Fin j → ℤ} {ω ω' : Fin j → Bool} {i : Fin j}
    (hω : ω i ≠ ω' i) (hu : cubeShift u ω = cubeShift u ω')
    (hv : cubeShift v ω = cubeShift v ω') (h : ∀ a, a ≠ i → u a = v a) : u i = v i := by
  have aux (w : Fin j → Bool) :
      cubeShift u w - cubeShift v w = if w i then u i - v i else 0 := by
    unfold cubeShift
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · cases w i <;> simp
    · intro a _ ha
      simp [h a ha]
    · simp
  have h₁ := aux ω
  have h₂ := aux ω'
  rw [hu, hv] at h₁
  cases e₁ : ω i <;> cases e₂ : ω' i <;> simp [e₁, e₂] at hω h₁ h₂ <;> omega

private theorem recover_cube {p q : Cube j H} {k : Witness j}
    (hp : Collides p k) (hq : Collides q k)
    (he : encode p k.2.2 = encode q k.2.2) : p = q := by
  have hb : p.val.2 = q.val.2 := by
    have hp' := Finset.mem_Ico.mp p.base_mem
    have hq' := Finset.mem_Ico.mp q.base_mem
    have ee := congrArg Fin.val (congrFun he k.2.2)
    simp only [encode, ↓reduceIte] at ee
    omega
  have hs (a : Fin j) (ha : a ≠ k.2.2) : p.val.1 a = q.val.1 a := by
    have hp' := Finset.mem_Ico.mp (p.axis_mem a)
    have hq' := Finset.mem_Ico.mp (q.axis_mem a)
    have ee := congrArg Fin.val (congrFun he a)
    simp only [encode, ha, ↓reduceIte] at ee
    omega
  apply Subtype.ext
  refine Prod.ext (funext fun a => ?_) hb
  by_cases ha : a = k.2.2
  · subst a
    exact recover_step hp.1 hp.2 hq.2 hs
  · exact hs a ha

/-- At a fixed collision and differing bit, H^j codes suffice. -/
theorem card_diagonals_le (j H : ℕ) :
    (diagonals j H).card ≤ (2 ^ j * (2 ^ j * j)) * H ^ j := by
  choose k hk using (@witness_exists j H)
  let code (p : ↥(diagonals j H)) := (k p, encode p.val (k p).2.2)
  have hinj : Function.Injective code := by
    intro p q h
    have he : k p = k q := congrArg Prod.fst h
    have ec : encode p.val (k p).2.2 = encode q.val (k q).2.2 := congrArg Prod.snd h
    rw [he] at ec
    exact Subtype.ext (recover_cube (he ▸ hk p) (hk q) ec)
  have hcard := Fintype.card_le_of_injective code hinj
  simpa only [Witness, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] using hcard

theorem card_cube_pos (j : ℕ) (hH : 0 < H) : 0 < (Nat.card (Cube j H) : ℝ) := by
  have h : (window H).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  exact Nat.cast_pos.mpr (card_supportedCube_pos j h)

/-- The fraction of degenerate cubes tends to zero, with order-dependent bound O(1/H). -/
theorem eventually_diagonals_lt (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ((diagonals j H).card : ℝ) / Nat.card (Cube j H) < δ := by
  let B : ℕ := 2 ^ j * (2 ^ j * j)
  let C : ℕ := B * (j + 1) ^ (j + 1)
  have hlim : Tendsto (fun H : ℕ => (C : ℝ) / H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually (gt_mem_nhds hδ)]
    with H hH hsmall
  refine lt_of_le_of_lt ?_ hsmall
  rw [div_le_div_iff₀ (card_cube_pos j hH) (by positivity)]
  have hmul : (diagonals j H).card * H ≤ C * Nat.card (Cube j H) := by
    calc
      _ ≤ B * H ^ j * H := Nat.mul_le_mul_right H (card_diagonals_le j H)
      _ = B * H ^ (j + 1) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ B * ((j + 1) ^ (j + 1) * Nat.card (Cube j H)) :=
        Nat.mul_le_mul_left _ (card_cube_lower j hH)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  exact_mod_cast hmul

end Chowla.Reverse
