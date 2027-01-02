/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.Socle

/-!
# Pairings in complementary degrees of a plane section
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division
variable {n k m : ℕ} {f g h p : Form} {a b : ℝ}

/-- The canonical map from ternary forms to their classes modulo `(f, g)`. -/
abbrev rho (f g : Form) := Ideal.Quotient.mk (relations f g)

theorem eq_class {w : Form} : rho f g p = rho f g w ↔ p - w ∈ relations f g := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]

theorem powers (hh : h.IsHomogeneous 1) (k) : (h ^ k).IsHomogeneous k := by
  simpa only [one_mul] using hh.pow k

theorem regular_power (hr : Regular f g h) (k : ℕ) {u v : Form}
    (hu : rho f g (h ^ k * u) = rho f g (h ^ k * v)) : rho f g u = rho f g v := by
  rw [eq_class, ← mul_sub] at hu
  rw [eq_class]
  have aux (i : ℕ) (z : Form) (hz : h ^ i * z ∈ relations f g) : z ∈ relations f g := by
    induction i with
    | zero => simpa using hz
    | succ i ih => exact ih (hr _ (by simpa only [pow_succ', mul_assoc] using hz))
  exact aux k _ hu

/-- Two nonzero coprime forms of positive degree `n` with a regular plane section. -/
structure SectionData (n : ℕ) (f g : Form) (a b : ℝ) : Prop where
  hn : 0 < n
  hf : f.IsHomogeneous n
  hg : g.IsHomogeneous n
  f0 : f ≠ 0
  g0 : g ≠ 0
  fg : IsRelPrime f g
  reg : Regular f g (Plane a b)

variable (d : SectionData n f g a b)
include d
theorem reach {k : ℕ} {p : Form} (hm : m = n - 1 + (n - 1)) (hk : k ≤ m)
    (hp : p.IsHomogeneous k) (hl : ¬Lost f g (Plane a b) p) :
    ∃ q : Form, q.IsHomogeneous (m - k) ∧ ¬Lost f g (Plane a b) (p * q) := by
  by_cases he : k = m
  · rw [he, Nat.sub_self]
    exact ⟨1, by simpa using isHomogeneous_C (Fin 3) (1 : ℝ), by simpa⟩
  have hx : ∃ i : Fin 3, ¬Lost f g (Plane a b) (p * X i) := by
    by_contra! h
    exact hl (step d.hf d.hg d.f0 d.g0 d.fg d.reg (by omega) hp (h 0) (h 1))
  obtain ⟨i, hi⟩ := hx
  obtain ⟨q, hq, hn⟩ := reach hm (by omega : k + 1 ≤ m) (hp.mul (isHomogeneous_X _ _)) hi
  refine ⟨X i * q, ?_, by rwa [← mul_assoc]⟩
  simpa only [show 1 + (m - (k + 1)) = m - k by omega] using (isHomogeneous_X ℝ i).mul hq
termination_by m - k

theorem partner {k : ℕ} {p : Form} (hm : m = n - 1 + (n - 1)) (hk : k ≤ m)
    (hp : p.IsHomogeneous k) (hn : p ∉ relations f g) :
    ∃ q w : Form, q.IsHomogeneous m ∧ w.IsHomogeneous m ∧
      ¬Lost f g (Plane a b) w ∧ rho f g (p * q) = rho f g (Plane a b ^ k * w) := by
  by_cases he : Lost f g (Plane a b) p
  · obtain ⟨u, v, z, hz⟩ := lost_slices d.hf d.hg (plane_degree a b) hp he
    have hz' : rho f g p = rho f g (Plane a b * z.val) :=
      eq_class.mpr (Ideal.mem_span_pair.mpr ⟨u.val, v.val, by linear_combination hz⟩)
    have hne : z.val ∉ relations f g := by
      intro h
      apply hn
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change rho f g p = _
      rw [hz', map_mul, show rho f g z.val = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h, mul_zero]
    obtain ⟨hpos, hz0⟩ := (Slice.low_degree z.property).resolve_right
      (fun e => hne (e ▸ (relations f g).zero_mem))
    obtain ⟨q, w, hq, hw, hl, heq⟩ := partner hm (by omega : k - 1 ≤ m) hz0 hne
    refine ⟨q, w, hq, hw, hl, ?_⟩
    rw [map_mul, hz', map_mul, mul_assoc, ← map_mul, heq, ← map_mul, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hpos]
  · obtain ⟨q, hq, hr⟩ := reach d hm hk hp he
    refine ⟨Plane a b ^ k * q, p * q, ?_, ?_, hr, ?_⟩
    · simpa only [Nat.add_sub_of_le hk] using (powers (plane_degree a b) k).mul hq
    · simpa only [Nat.add_sub_of_le hk] using hp.mul hq
    · rw [mul_left_comm]
termination_by k

omit d in
theorem rel_low (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) (hp : p.IsHomogeneous k) :
    p ∈ relations f g ↔ (⟨p, hp⟩ : slice k) ∈ (Slice.mult k hf hg).range := by
  constructor
  · intro h
    obtain ⟨u, v, h⟩ := Ideal.mem_span_pair.mp h
    obtain ⟨w, hw⟩ := slice_multiple k hf u
    obtain ⟨z, hz⟩ := slice_multiple k hg v
    refine ⟨(w, z), Subtype.ext ?_⟩
    change w.val * f + z.val * g = p
    rw [← hw, ← hz, ← map_add, h, homogeneousComponent_of_mem hp, ite_eq_left rfl]
  · rintro ⟨⟨w, z⟩, h⟩
    exact Ideal.mem_span_pair.mpr ⟨w.val, z.val, congrArg Subtype.val h⟩

omit d in
theorem previous_size (hn : 0 < n) (hm : m + 1 = n - 1 + (n - 1)) :
    finrank ℝ (slice m) + 1 = n * n + finrank ℝ (Slice.Pair n m) := by
  have hd := slice_dimension m
  rw [Module.finrank_prod]
  by_cases h : n ≤ m
  · rw [show finrank ℝ (Slice.low n m) = finrank ℝ (slice (m - n)) by rw [Slice.low, ite_eq_left h]]
    have hl := slice_dimension (m - n)
    have he : (m + 1) * (m + 2) + 2 = 2 * (n * n) + 2 * ((m - n + 1) * (m - n + 2)) := by
      zify [h]
      have hmn : (m : ℤ) + 3 = 2 * (n : ℤ) := by omega
      rw [show (m : ℤ) = 2 * (n : ℤ) - 3 by omega]
      ring
    omega
  · have hn' : n = 2 := by omega
    have hm' : m = 1 := by omega
    subst n m
    have hzero : finrank ℝ (Slice.low 2 1) = 0 := by
      rw [Slice.low, ite_eq_right (by decide : ¬2 ≤ 1)];exact finrank_bot _ _
    rw [hzero]; omega

end ForgetDB.Harmonics.Signed.Gichev.ELK
