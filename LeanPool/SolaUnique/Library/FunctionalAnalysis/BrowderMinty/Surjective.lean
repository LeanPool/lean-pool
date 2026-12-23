/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.FunctionalAnalysis.BrowderMinty.OutwardZero
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Browder–Minty

A monotone, hemicontinuous, coercive operator `A: X → StrongDual ℝ X` on a real reflexive Banach
space is onto (`PLaplace.surjective_of_monotone_hemicontinuous`), and it is a bijection when it is
strictly monotone (`PLaplace.existsUnique_of_strict_monotone_hemicontinuous`). Reference:
Dincă–Mawhin, Lemmas 10.1.2, 10.2.1 and Theorem 10.2.1.

The proof replaces `A` by `A - F` and finds a zero:

* `PLaplace.B2_exists_simplex_eq`: Brouwer's theorem on the standard simplex, in the form needed
  below, from (`PLaplace.exists_zero_of_outward_pairing`) on `EuclideanSpace ℝ ι` through
  a continuous retraction onto the simplex.
* `PLaplace.B2_exists_kkm`: for finitely many points `v j` there is a convex combination `u` with
  `0 ≤ A (v j) (v j - u)` for all `j` (a Knaster–Kuratowski–Mazurkiewicz argument; monotonicity
  makes the averaged inequality nonnegative).
* `PLaplace.B2_exists_zero`: the sets `{u: ‖u‖ ≤ R, A v (v - u) ≥ 0}`, `‖v‖ ≤ R`, have the finite
  intersection property; by reflexivity and Banach–Alaoglu in the bidual they have a common point
  `u`. Minty's trick with hemicontinuity gives `A u (w - u) ≥ 0` on the ball, coercivity puts `u`
  inside the ball, and then `A u = 0`.
-/

public section

namespace PLaplace

section Helpers

open Metric Set Filter Topology

section Simplex

variable {ι : Type*} [Fintype ι]

/-- A continuous retraction of `ι → ℝ` onto the standard simplex. -/
theorem B2_exists_simplex_retraction [Nonempty ι] :
    ∃ P : (ι → ℝ) → ι → ℝ, Continuous P ∧ (∀ l i, 0 ≤ P l i) ∧ (∀ l, ∑ i, P l i = 1) ∧
      ∀ l : ι → ℝ, (∀ i, 0 ≤ l i) → ∑ i, l i = 1 → P l = l := by
  set s : (ι → ℝ) → ℝ := fun l => ∑ i, max (l i) 0 with hs
  set δ : (ι → ℝ) → ℝ := fun l => max 0 (1 - s l) with hδ
  set D : (ι → ℝ) → ℝ := fun l => s l + (Fintype.card ι : ℝ) * δ l with hD
  have hδ0 : ∀ l, 0 ≤ δ l := fun l => le_max_left _ _
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hD1 : ∀ l, 1 ≤ D l := by
    intro l
    have h1 : 1 - s l ≤ δ l := le_max_right _ _
    have h2 : δ l ≤ (Fintype.card ι : ℝ) * δ l := le_mul_of_one_le_left (hδ0 l) hcard
    simp only [hD]
    linarith
  have hDpos : ∀ l, 0 < D l := fun l => lt_of_lt_of_le one_pos (hD1 l)
  have hsc : Continuous s :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).max continuous_const
  have hδc : Continuous δ := continuous_const.max (continuous_const.sub hsc)
  have hDc : Continuous D := hsc.add (continuous_const.mul hδc)
  refine ⟨fun l j => (max (l j) 0 + δ l) / D l, ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun j =>
      (((continuous_apply j).max continuous_const).add hδc).div hDc fun l => (hDpos l).ne'
  · intro l i
    exact div_nonneg (add_nonneg (le_max_right _ _) (hδ0 l)) (hDpos l).le
  · intro l
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact div_self (hDpos l).ne'
  · intro l hl hsum
    have hsl : s l = 1 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun i _ => max_eq_left (hl i)
    have hδl : δ l = 0 := by
      simp only [hδ, hsl, sub_self, max_self]
    have hDl : D l = 1 := by
      simp only [hD, hsl, hδl, mul_zero, add_zero]
    funext j
    change (max (l j) 0 + δ l) / D l = l j
    rw [hδl, hDl, add_zero, div_one, max_eq_left (hl j)]

/-- Brouwer's theorem on the standard simplex, in the form used below: a continuous nonnegative
field `ψ` whose total mass is positive on the simplex has a point `l` of the simplex with
`ψ l = (∑ ψ l) • l`. -/
theorem B2_exists_simplex_eq [Nonempty ι] (ψ : (ι → ℝ) → ι → ℝ) (hψc : Continuous ψ)
    (hψ0 : ∀ l j, 0 ≤ ψ l j)
    (hpos : ∀ l : ι → ℝ, (∀ i, 0 ≤ l i) → ∑ i, l i = 1 → 0 < ∑ j, ψ l j) :
    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ ∀ j, ψ l j = (∑ i, ψ l i) * l j := by
  obtain ⟨P, hPc, hP0, hP1, hPid⟩ := B2_exists_simplex_retraction (ι := ι)
  set σ : (ι → ℝ) → ℝ := fun l => ∑ i, ψ (P l) i with hσ
  have hσpos : ∀ l, 0 < σ l := fun l => hpos (P l) (hP0 l) (hP1 l)
  have hσc : Continuous σ :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp (hψc.comp hPc)
  let B : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y =>
    WithLp.toLp 2 (σ y.ofLp • y.ofLp - ψ (P y.ofLp))
  have h1 : Continuous fun y : EuclideanSpace ℝ ι => y.ofLp := PiLp.continuous_ofLp 2 _
  have hBc : Continuous B :=
    (PiLp.continuous_toLp 2 _).comp (((hσc.comp h1).smul h1).sub (hψc.comp (hPc.comp h1)))
  have hout : ∀ y : EuclideanSpace ℝ ι, ‖y‖ = 2 → 0 < inner ℝ (B y) y := by
    intro y hy
    have hinner : inner ℝ (B y) y = σ y.ofLp * ‖y‖ ^ 2 - ∑ j, ψ (P y.ofLp) j * y j := by
      rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [B, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      ring
    have hbound : ∑ j, ψ (P y.ofLp) j * y j ≤ σ y.ofLp * ‖y‖ := by
      rw [hσ, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj : ‖y j‖ ≤ ‖y‖ := PiLp.norm_apply_le y j
      calc ψ (P y.ofLp) j * y j ≤ ψ (P y.ofLp) j * ‖y j‖ :=
            mul_le_mul_of_nonneg_left (Real.le_norm_self _) (hψ0 _ _)
        _ ≤ ψ (P y.ofLp) j * ‖y‖ := mul_le_mul_of_nonneg_left hj (hψ0 _ _)
    rw [hinner, hy]
    rw [hy] at hbound
    have := hσpos y.ofLp
    nlinarith
  obtain ⟨y, -, hy⟩ := exists_zero_of_outward_pairing B 2 two_pos hBc.continuousOn hout
  have hyeq : ∀ j, ψ (P y.ofLp) j = σ y.ofLp * y j := by
    intro j
    have h := congrArg (fun z : EuclideanSpace ℝ ι => z j) hy
    simp only [B, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.zero_apply] at h
    linarith
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i
    have h := hyeq i
    have h0 := hψ0 (P y.ofLp) i
    rw [h] at h0
    exact (mul_nonneg_iff_of_pos_left (hσpos y.ofLp)).mp h0
  have hy1 : ∑ i, y i = 1 := by
    have h : σ y.ofLp = σ y.ofLp * ∑ i, y i := by
      conv_lhs => rw [hσ]
      simp only [hyeq, ← Finset.mul_sum]
    have hne := (hσpos y.ofLp).ne'
    field_simp at h
    linarith
  have hPy : P y.ofLp = y.ofLp := hPid _ hy0 hy1
  refine ⟨y.ofLp, hy0, hy1, fun j => ?_⟩
  have h := hyeq j
  have hσy : σ y.ofLp = ∑ i, ψ y.ofLp i := by
    simp only [hσ, hPy]
  rw [hPy] at h
  rw [h, hσy]

end Simplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Finite KKM step: for finitely many points `v j` there is a convex combination `u` of them
with `0 ≤ A (v j) (v j - u)` for all `j`. -/
theorem B2_exists_kkm {ι : Type*} [Fintype ι] [Nonempty ι] (A : X → StrongDual ℝ X)
    (hm : ∀ u v : X, 0 ≤ (A u - A v) (u - v)) (v : ι → X) :
    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
      ∀ j, 0 ≤ A (v j) (v j - ∑ i, l i • v i) := by
  by_contra H
  push Not at H
  set ψ : (ι → ℝ) → ι → ℝ := fun l j => max (-(A (v j) (v j - ∑ i, l i • v i))) 0 with hψ
  have hψc : Continuous ψ := by
    refine continuous_pi fun j => (Continuous.neg ?_).max continuous_const
    exact (A (v j)).continuous.comp (continuous_const.sub
      (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const))
  have hψ0 : ∀ l j, 0 ≤ ψ l j := fun l j => le_max_right _ _
  have hpos : ∀ l : ι → ℝ, (∀ i, 0 ≤ l i) → ∑ i, l i = 1 → 0 < ∑ j, ψ l j := by
    intro l hl hs
    obtain ⟨j, hj⟩ := H l hl hs
    exact lt_of_lt_of_le (lt_max_of_lt_left (neg_pos.mpr hj))
      (Finset.single_le_sum (fun i _ => hψ0 l i) (Finset.mem_univ j))
  obtain ⟨l, hl, hs, heq⟩ := B2_exists_simplex_eq ψ hψc hψ0 hpos
  have hσ := hpos l hl hs
  set u := ∑ i, l i • v i with hu
  set x : ι → ℝ := fun j => A (v j) (v j - u) with hx
  have hψx : ∀ j, ψ l j = max (-x j) 0 := fun j => rfl
  have hterm : ∀ j, l j * x j ≤ 0 := by
    intro j
    rcases (hl j).lt_or_eq with h | h
    · have hψpos : 0 < ψ l j := by rw [heq j]; exact mul_pos hσ h
      have hxj : x j < 0 := by
        by_contra hc
        push Not at hc
        rw [hψx, max_eq_right (by linarith)] at hψpos
        exact lt_irrefl _ hψpos
      nlinarith
    · rw [← h, zero_mul]
  have hneg : ∑ j, l j * x j < 0 := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < l j := by
      by_contra hc
      push Not at hc
      have : ∑ i, l i ≤ 0 := Finset.sum_nonpos fun i _ => hc i
      linarith
    have hψpos : 0 < ψ l j := by rw [heq j]; exact mul_pos hσ hj
    have hxj : x j < 0 := by
      by_contra hc
      push Not at hc
      rw [hψx, max_eq_right (by linarith)] at hψpos
      exact lt_irrefl _ hψpos
    calc ∑ j, l j * x j < ∑ _j : ι, (0 : ℝ) :=
          Finset.sum_lt_sum (fun i _ => hterm i) ⟨j, Finset.mem_univ _, by nlinarith⟩
      _ = 0 := by simp
  have hexp : ∀ j, x j = ∑ i, l i * A (v j) (v j - v i) := by
    intro j
    have h : v j - u = ∑ i, l i • (v j - v i) := by
      simp only [hu, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
    simp only [hx, h, map_sum, map_smul, smul_eq_mul]
  have hT : ∑ j, l j * x j = ∑ j, ∑ i, l j * l i * A (v j) (v j - v i) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hexp j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hT' : ∑ j, l j * x j = ∑ j, ∑ i, l j * l i * A (v i) (v i - v j) := by
    rw [hT, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : 2 * ∑ j, l j * x j = ∑ j, ∑ i, l j * l i * (A (v j) - A (v i)) (v j - v i) := by
    rw [two_mul]
    nth_rewrite 1 [hT]
    rw [hT', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sub_apply, map_sub]
    ring
  have hnn : 0 ≤ ∑ j, ∑ i, l j * l i * (A (v j) - A (v i)) (v j - v i) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hl j) (hl i)) (hm _ _)
  linarith

/-- Finite intersection property: finitely many points of the closed ball of radius `R` admit a
common point `u` of that ball with `0 ≤ A (v k) (v k - u)`. -/
theorem B2_exists_finset {κ : Type*} (A : X → StrongDual ℝ X)
    (hm : ∀ u v : X, 0 ≤ (A u - A v) (u - v)) {R : ℝ} (hR : 0 ≤ R) (s : Finset κ) (v : κ → X)
    (hv : ∀ k ∈ s, ‖v k‖ ≤ R) :
    ∃ u : X, ‖u‖ ≤ R ∧ ∀ k ∈ s, 0 ≤ A (v k) (v k - u) := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact ⟨0, by simpa using hR, by simp [hs]⟩
  have : Nonempty s := hs.to_subtype
  obtain ⟨l, hl, hl1, h⟩ := B2_exists_kkm A hm fun k : s => v k
  refine ⟨∑ k : s, l k • v k, ?_, fun k hk => h ⟨k, hk⟩⟩
  calc ‖∑ k : s, l k • v k‖ ≤ ∑ k : s, ‖l k • v k‖ := norm_sum_le _ _
    _ = ∑ k : s, l k * ‖v k‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hl k)]
    _ ≤ ∑ k : s, l k * R := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (hv k k.2) (hl k)
    _ = R := by rw [← Finset.sum_mul, hl1, one_mul]

/-- Minty's trick: hemicontinuity passes `0 ≤ A (u + t • w) w` for small `t > 0` to `t = 0`. -/
theorem B2_nonneg_of_eventually (A : X → StrongDual ℝ X)
    (hh : ∀ u v w : X, Continuous fun t : ℝ => A (u + t • v) w) (u w : X)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ A (u + t • w) w) : 0 ≤ A u w := by
  have ht := ((hh u w w).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [zero_smul, add_zero] at ht
  exact ge_of_tendsto ht h

/-- From the variational inequality on the ball, `0 ≤ A u w` along every direction `w` that
stays in the ball for small times. -/
theorem B2_nonneg_of_vi (A : X → StrongDual ℝ X)
    (hh : ∀ u v w : X, Continuous fun t : ℝ => A (u + t • v) w) {R : ℝ} (u : X)
    (hvi : ∀ v : X, ‖v‖ ≤ R → 0 ≤ A v (v - u)) (w : X)
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖u + t • w‖ ≤ R) : 0 ≤ A u w := by
  refine B2_nonneg_of_eventually A hh u w ?_
  filter_upwards [hw, self_mem_nhdsWithin] with t ht htpos
  have h := hvi _ ht
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
  exact (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < t from htpos)).mp h

/-- The zero of a monotone hemicontinuous operator that points outward on a sphere, on a reflexive
space. -/
theorem B2_exists_zero
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (A : X → StrongDual ℝ X) (hm : ∀ u v : X, 0 ≤ (A u - A v) (u - v))
    (hh : ∀ u v w : X, Continuous fun t : ℝ => A (u + t • v) w) {R : ℝ} (hR : 0 < R)
    (hc : ∀ u : X, ‖u‖ = R → 0 < A u u) :
    ∃ u : X, A u = 0 := by
  -- the variational inequality on the ball, by compactness in the weak-star bidual
  set J := NormedSpace.inclusionInDoubleDual ℝ X with hJ
  have hdist : ∀ x y : X, dist (J x) (J y) = dist x y :=
    (NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).dist_map
  set K : Set (WeakDual ℝ (StrongDual ℝ X)) :=
    WeakDual.toStrongDual ⁻¹' closedBall (J 0) R with hK
  have hKc : IsCompact K := WeakDual.isCompact_closedBall _ _
  let t : closedBall (0 : X) R → Set (WeakDual ℝ (StrongDual ℝ X)) := fun v =>
    {φ | φ (A v) ≤ A v v}
  have htc : ∀ v, IsClosed (t v) := fun v =>
    isClosed_le (WeakDual.eval_continuous (A v)) continuous_const
  have hfin : ∀ s : Finset (closedBall (0 : X) R), (K ∩ ⋂ v ∈ s, t v).Nonempty := by
    intro s
    obtain ⟨w, hw, hwv⟩ := B2_exists_finset A hm hR.le s (fun v => (v : X))
      fun v _ => mem_closedBall_zero_iff.mp v.2
    refine ⟨StrongDual.toWeakDual (J w), ?_, ?_⟩
    · rw [hK, Set.mem_preimage, mem_closedBall]
      change dist (J w) (J 0) ≤ R
      rw [hdist, dist_zero_right]
      exact hw
    · refine mem_iInter₂.mpr fun v hv => ?_
      have h := hwv v hv
      rw [map_sub] at h
      change A v w ≤ A v v
      linarith
  obtain ⟨φ, hφK, hφt⟩ := hKc.inter_iInter_nonempty t htc hfin
  obtain ⟨u, hu⟩ := hX (WeakDual.toStrongDual φ)
  have hunorm : ‖u‖ ≤ R := by
    rw [hK, Set.mem_preimage, mem_closedBall, ← hu, hdist, dist_zero_right] at hφK
    exact hφK
  have hvi : ∀ v : X, ‖v‖ ≤ R → 0 ≤ A v (v - u) := by
    intro v hv
    have h := mem_iInter.mp hφt ⟨v, mem_closedBall_zero_iff.mpr hv⟩
    have h' : φ (A v) ≤ A v v := h
    have hφu : φ (A v) = A v u := by
      rw [← WeakDual.toStrongDual_apply, ← hu]
      rfl
    rw [map_sub]
    linarith
  -- Minty's trick: `A u u ≤ 0`, so `u` is inside the ball, so `A u = 0`
  have hneg : 0 ≤ A u (-u) := by
    refine B2_nonneg_of_vi A hh u hvi (-u) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have he : u + t • -u = (1 - t) • u := by
      rw [sub_smul, one_smul, smul_neg, sub_eq_add_neg]
    rw [he, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    calc (1 - t) * ‖u‖ ≤ 1 * ‖u‖ := by
          gcongr
          linarith [ht.1]
      _ = ‖u‖ := one_mul _
      _ ≤ R := hunorm
  rw [map_neg] at hneg
  have hlt : ‖u‖ < R := by
    refine lt_of_le_of_ne hunorm fun heq => ?_
    have := hc u heq
    linarith
  have hdir : ∀ w : X, 0 ≤ A u w := by
    intro w
    refine B2_nonneg_of_vi A hh u hvi w ?_
    have hcont : Continuous fun t : ℝ => ‖u + t • w‖ := by fun_prop
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖u + t • w‖ < R :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
    filter_upwards [nhdsWithin_le_nhds hev] with t ht
    exact ht.le
  refine ⟨u, ContinuousLinearMap.ext fun w => ?_⟩
  have h1 := hdir w
  have h2 := hdir (-w)
  rw [map_neg] at h2
  rw [zero_apply]
  linarith

end Helpers

/-- Browder–Minty: a monotone, hemicontinuous, coercive operator on a real reflexive Banach space
is onto its dual. -/
theorem surjective_of_monotone_hemicontinuous {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (A : X → StrongDual ℝ X)
    (hm : ∀ u v : X, 0 ≤ (A u - A v) (u - v))
    (hh : ∀ u v w : X, Continuous fun t : ℝ => A (u + t • v) w)
    (hc : ∀ b : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ u : X, R ≤ ‖u‖ → b ≤ A u u / ‖u‖) :
    Function.Surjective A := by
  intro F
  obtain ⟨R, hR, hRc⟩ := hc (‖F‖ + 1)
  have hm' : ∀ u v : X, 0 ≤ ((A u - F) - (A v - F)) (u - v) := by
    intro u v
    rw [sub_sub_sub_cancel_right]
    exact hm u v
  have hh' : ∀ u v w : X, Continuous fun t : ℝ => (A (u + t • v) - F) w := by
    intro u v w
    simp only [sub_apply]
    exact (hh u v w).sub continuous_const
  have hc' : ∀ u : X, ‖u‖ = R → 0 < (A u - F) u := by
    intro u hu
    have hupos : 0 < ‖u‖ := hu ▸ hR
    have h1 := hRc u hu.ge
    rw [le_div_iff₀ hupos] at h1
    have h2 : F u ≤ ‖F‖ * ‖u‖ := (le_abs_self _).trans (F.le_opNorm u)
    rw [sub_apply]
    nlinarith
  obtain ⟨u, hu⟩ := B2_exists_zero hX (fun u => A u - F) hm' hh' hR hc'
  exact ⟨u, sub_eq_zero.mp hu⟩

/-- A strictly monotone, hemicontinuous, coercive operator on a real reflexive Banach space is a
bijection onto its dual. -/
theorem existsUnique_of_strict_monotone_hemicontinuous {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (A : X → StrongDual ℝ X)
    (hm : ∀ u v : X, u ≠ v → 0 < (A u - A v) (u - v))
    (hh : ∀ u v w : X, Continuous fun t : ℝ => A (u + t • v) w)
    (hc : ∀ b : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ u : X, R ≤ ‖u‖ → b ≤ A u u / ‖u‖)
    (F : StrongDual ℝ X) :
    ∃! u : X, A u = F := by
  have hm' : ∀ u v : X, 0 ≤ (A u - A v) (u - v) := by
    intro u v
    by_cases h : u = v
    · simp [h]
    · exact (hm u v h).le
  obtain ⟨u, hu⟩ := surjective_of_monotone_hemicontinuous hX A hm' hh hc F
  refine ⟨u, hu, fun w hw => ?_⟩
  by_contra hne
  have h := hm w u hne
  rw [hw, hu, sub_self, zero_apply] at h
  exact lt_irrefl _ h

end PLaplace

end
