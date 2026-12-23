/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Library.DMOP.ReverseLevels.Tail

/-! # prop:lift#step2

Identification of the representatives of the energy approximations and of the lift.
One diagonal sequence of heights suffices, since all three representatives are real valued.
-/

public section

open MeasureTheory

namespace PLaplace.Paper.prop_lift

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {Ω : TopologicalSpace.Opens (Fin n → ℝ)}

private theorem trunc_eq {t k : ℝ} (hk : 0 < k) (ht : |t| < k) : trunc k hk t = t := by
  obtain ⟨hl, hr⟩ := abs_lt.mp ht
  rw [trunc, min_eq_left hr.le, max_eq_right hl.le]

private theorem guarded_eq (hp : 1 < p) (k : ℝ) (hk : 0 < k)
    {f g h : (Fin n → ℝ) → ℝ}
    (hf : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) f)
    (hg : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) g)
    (hh : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) h)
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      |h x| < k → f x = trunc k hk (g x + h x)) :
    QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
      (fun x => |h x| < k → f x = trunc k hk (g x + h x)) := by
  let c := fun t : ℝ => max 0 (k - |t|)
  have hc := DMOP.DR1_qc_comp (F := c) (by unfold c; fun_prop) hh
  have hs := DMOP.DR1_qc_comp₂ hp (F := fun a b => a + b) continuous_add hg hh
  have ht := DMOP.DR1_qc_comp (F := trunc k hk) (by unfold trunc; fun_prop) hs
  have he : (fun x => c (h x) * f x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => c (h x) * trunc k hk (g x + h x) := by
    filter_upwards [hae] with x hx
    by_cases hlt : |h x| < k
    · rw [hx hlt]
    · have hzero : c (h x) = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt hlt))
      rw [hzero, zero_mul, zero_mul]
  have hq := Capacity.qe_eq_of_ae_eq hp Ω
    (DMOP.DR1_qc_comp₂ hp (F := fun a b => a * b) continuous_mul hc hf)
    (DMOP.DR1_qc_comp₂ hp (F := fun a b => a * b) continuous_mul hc ht) he
  refine isPolar_of_subset hq ?_
  rintro x ⟨hx, hne⟩
  exact ⟨hx, fun heq => hne fun hlt =>
    mul_left_cancel₀ (show c (h x) ≠ 0 from (lt_max_of_lt_right (sub_pos.mpr hlt)).ne') heq⟩

/-- prop:lift#step2. For any compatible real representatives of the
truncations of the sum and of the shifted solution, both identities hold off a common polar
set for every positive integer height of the chosen sequence of approximations. -/
theorem step2 (hp : 1 < p)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (u₀ : SobolevSpace Ω p) (v : (Fin n → ℝ) → ℝ)
    (hu : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => trunc k hk (u₀.value x + v x))
    (hv : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (v x))
    (ut u₀t vt : (Fin n → ℝ) → ℝ)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u₀.value x + v x)) →
      IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (h₀ : IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL u₀ u₀t)
    (hvt : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) →
      IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL w (fun x => trunc k hk (vt x))) :
    (∀ (U : ℕ → SobolevSpace Ω p) (Ut : ℕ → (Fin n → ℝ) → ℝ),
      (∀ m : ℕ, ∀ hm : 0 < m, (U m).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => u₀.value x + trunc m (Nat.cast_pos.mpr hm) (v x)) →
      (∀ m : ℕ, 0 < m → IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL (U m) (Ut m)) →
      QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => ∀ m : ℕ, ∀ hm : 0 < m,
        Ut m x = u₀t x + trunc m (Nat.cast_pos.mpr hm) (vt x))) ∧
    QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => ut x = u₀t x + vt x) := by
  constructor
  · intro U Ut hU hUt
    have H (j : ℕ) := Nat.succ_pos j
    have hq (j : ℕ) : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
        (fun x => Ut (j+1) x = u₀t x + trunc (j+1 : ℕ) (Nat.cast_pos.mpr (H j)) (vt x)) := by
      obtain ⟨w, hw⟩ := hv _ (Nat.cast_pos.mpr (H j))
      have ht := hvt _ _ w hw
      exact Capacity.qe_eq_of_ae_eq hp Ω (hUt _ (H j)).1
        (DMOP.DR1_qc_comp₂ hp (F := fun a b => a + b) continuous_add h₀.1 ht.1)
        (((hUt _ (H j)).2.1.trans (hU _ (H j))).trans
          (h₀.2.1.add (ht.2.1.trans hw)).symm)
    refine isPolar_of_subset (isPolar_iUnion hp hq) ?_
    rintro x ⟨hx, hbad⟩
    by_contra h
    apply hbad
    rintro (_ | j) hj
    · exact (lt_irrefl _ hj).elim
    · exact of_not_not fun hne => h (Set.mem_iUnion.mpr ⟨j, hx, hne⟩)
  have hq (j : ℕ) : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
      (fun x => |trunc ((j : ℝ) + 1) (by positivity) (vt x)| < (j : ℝ) + 1 →
        trunc ((j : ℝ) + 1) (by positivity) (ut x) =
          trunc ((j : ℝ) + 1) (by positivity)
            (u₀t x + trunc ((j : ℝ) + 1) (by positivity) (vt x))) := by
    let k := (j : ℝ) + 1
    have hk : 0 < k := by unfold k; positivity
    obtain ⟨w, hw⟩ := hu k hk
    obtain ⟨z, hz⟩ := hv k hk
    have hw' := hut k hk w hw
    have hz' := hvt k hk z hz
    refine guarded_eq hp k hk hw'.1 h₀.1 hz'.1 ?_
    filter_upwards [hw'.2.1.trans hw, h₀.2.1, hz'.2.1.trans hz] with x hx hy hz
    rw [hx, hy, hz]
    intro hlt
    have he : trunc k hk (v x) = v x := by
      unfold trunc at hlt ⊢
      obtain ⟨hl, hr⟩ := abs_lt.mp hlt
      have hmin : -k < min (v x) k := (lt_max_iff.mp hl).resolve_left (lt_irrefl _)
      have hmax := (max_lt_iff.mp hr).2
      have hlt' := (min_lt_iff.mp hmax).resolve_right (lt_irrefl _)
      rw [max_eq_right hmin.le, min_eq_left hlt'.le]
    rw [he]
  refine isPolar_of_subset (isPolar_iUnion hp hq) ?_
  rintro x ⟨hx, hne⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (max |vt x| (max |ut x| |u₀t x + vt x|))
  obtain ⟨hvx, hux, hs⟩ := (show |vt x| < (j : ℝ) + 1 ∧ |ut x| < (j : ℝ) + 1 ∧
      |u₀t x + vt x| < (j : ℝ) + 1 by
    simpa only [max_lt_iff] using hj.trans (lt_add_one _))
  refine Set.mem_iUnion.mpr ⟨j, hx, ?_⟩
  intro he
  rw [trunc_eq _ hvx, trunc_eq _ hux, trunc_eq _ hs] at he
  exact hne (he hvx)

end PLaplace.Paper.prop_lift

end
