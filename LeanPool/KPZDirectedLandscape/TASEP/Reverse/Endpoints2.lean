/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Endpoints
import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Centers2
import LeanPool.KPZDirectedLandscape.TASEP.RightHit.Identification
import Mathlib.Data.List.OfFn

/-! Identification of the ascending bridge barriers and initial boundary modes. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem reverse_prefix_length {N : ℕ} (y : Config N) (n : Fin N) :
    (particlePrefix y n).reverse.length = n.val + 1 := by
  simp [particlePrefix]

open Classical in
private theorem reverse_prefix_get {N : ℕ} (y : Config N) (n : Fin N)
    (k : ℕ) (hk : k < (particlePrefix y n).reverse.length) :
    getElem (particlePrefix y n).reverse k hk = y.val ⟨n.val - k, by omega⟩ := by
  simp only [List.getElem_reverse, particlePrefix, List.getElem_ofFn, List.length_ofFn]
  congr 1

open Classical in
theorem reverse_particlePrefix_pairwise {N : ℕ} (y : Config N) (n : Fin N) :
    (particlePrefix y n).reverse.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [reverse_prefix_get, reverse_prefix_get]
  have hlen := reverse_prefix_length y n
  apply y.property
  change n.val - j < n.val - i
  omega

open Classical in
theorem reverse_particlePrefix_lower {N : ℕ} (y : Config N) (n : Fin N)
    (b : ℤ) (hb : b ∈ particlePrefix y n) : y.val n ≤ b := by
  rw [particlePrefix, List.mem_ofFn'] at hb
  obtain ⟨k, rfl⟩ := hb
  apply y.property.antitone
  change k.val ≤ n.val
  have := k.isLt
  omega

open Classical in
private theorem reverse_prefix_take {N : ℕ} (y : Config N) (n j : Fin N) (hj : j ≤ n) :
    (particlePrefix y n).reverse.take (n.val - j.val + 1) =
      ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) ++ [y.val j] := by
  have hj' : j.val ≤ n.val := hj
  rw [boundary_particle_centers_eq_ofFn]
  apply List.ext_getElem
  · simp only [List.length_take, reverse_prefix_length, List.length_append, List.length_ofFn,
      List.length_singleton]
    omega
  · intro i hi hl
    have hr : i < n.val - j.val + 1 := by
      exact hi.trans_le (List.length_take_le _ _)
    rw [List.getElem_take, reverse_prefix_get]
    by_cases h : i < n.val - j.val
    · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using h),
        List.getElem_ofFn]
    · have h' : (List.ofFn (fun l : Fin (n.val - j.val) =>
          y.val ⟨n.val - l.val, by omega⟩)).length ≤ i := by
        simpa only [List.length_ofFn] using (Nat.le_of_not_gt h)
      rw [List.getElem_append_right h']
      have hind : i = n.val - j.val := by omega
      subst i
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
      apply congrArg y.val
      apply Fin.ext
      change n.val - (n.val - j.val) = j.val
      omega

open Classical in
/-- At the bottom of the barrier stack the polynomial modes are right-hit probabilities. -/
theorem reverse_boundaryKernel_eq_rightModes {N : ℕ} (y : Config N) (n : Fin N) (x z : ℤ)
    (hz : z ≤ y.val n) :
    boundaryKernel y n x z = reverseRightModes x (particlePrefix y n).reverse z := by
  let bs := (particlePrefix y n).reverse
  have hlen : bs.length = n.val + 1 := reverse_prefix_length y n
  rw [boundaryKernel, reverse_rightModes_sum]
  change _ = ∑ k : Fin bs.length, qPower (bs.length - k.val) x (bs.get k) *
    rightFirstHitAtLast (bs.take (k.val + 1)) z
  let idx (j : Fin N) : Fin bs.length := ⟨n.val - j.val, by omega⟩
  refine Finset.sum_bij (fun j _ => idx j) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i hi j hj heq
    have hi' : i ≤ n := (Finset.mem_Iic).mp hi
    have hj' : j ≤ n := (Finset.mem_Iic).mp hj
    have hv := congrArg Fin.val heq
    change n.val - i.val = n.val - j.val at hv
    exact Fin.ext (by omega)
  · intro k _hk
    have hk := k.isLt
    refine ⟨⟨n.val - k.val, by omega⟩, Finset.mem_Iic.mpr (by
      change n.val - k.val ≤ n.val
      omega), ?_⟩
    apply Fin.ext
    change n.val - (n.val - k.val) = k.val
    omega
  · intro j hj
    have hj' : j ≤ n := (Finset.mem_Iic).mp hj
    have hexp : bs.length - (idx j).val = j.val + 1 := by
      change bs.length - (n.val - j.val) = j.val + 1
      omega
    have hget : bs.get (idx j) = y.val j := by
      rw [List.get_eq_getElem]
      change getElem (particlePrefix y n).reverse (n.val - j.val) _ = _
      rw [reverse_prefix_get]
      apply congrArg y.val
      apply Fin.ext
      change n.val - (n.val - j.val) = j.val
      omega
    let centers := (Finset.Ioc j n).sort (· ≥ ·) |>.map y.val
    have htake : bs.take ((idx j).val + 1) = centers ++ [y.val j] :=
      reverse_prefix_take y n j ((Finset.mem_Iic).mp hj)
    have horder : (centers ++ [y.val j]).Pairwise (· < ·) := by
      rw [← htake]
      exact (reverse_particlePrefix_pairwise y n).take
    have hstart : z ≤ (centers ++ [y.val j]).headD (y.val j) := by
      rw [← htake]
      have hnonempty : bs.take ((idx j).val + 1) ≠ [] := by
        intro h
        have hl := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hl
        have := (idx j).isLt
        omega
      have hm : (bs.take ((idx j).val + 1)).headD (y.val j) ∈ bs.take ((idx j).val + 1) := by
        cases h : bs.take ((idx j).val + 1) with
        | nil => exact (hnonempty h).elim
        | cons a as => exact List.mem_cons_self ..
      exact hz.trans (reverse_particlePrefix_lower y n _
        (List.mem_reverse.mp (List.mem_of_mem_take hm)))
    rw [hexp, hget, htake, right_hit_boundary_of_list centers (y.val j) horder z hstart,
      mul_assoc]

end KPZDirectedLandscape.TASEP
