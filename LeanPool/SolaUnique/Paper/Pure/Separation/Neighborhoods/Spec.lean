/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Separation.Neighborhoods
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Separating neighbourhoods: positivity, openness, disjointness
(`lem:separation#neighborhoods`)

Lemma `lem:separation`, with `dist(x, ∅) = +∞`. For pairwise
disjoint compact pieces `K¹, …, K⁴` of the carrier `𝓜`, the gap `δ₀ = separationGap …` is
positive, and the neighbourhoods `𝒩ⁱ = separationNbhd … i` are open in the subtype `↥𝓜` and
pairwise disjoint.

* Positivity: each pair term `⨅ x ∈ Kⁱ, ⨅ y ∈ Kʲ, |x - y|` (`i ≠ j`) is `⊤` when a piece is empty,
  and otherwise is bounded below by the positive minimum of `|x - y|` on the compact set
  `Kⁱ ×ˢ Kʲ`; a finite infimum of positive values is positive.
* Openness: by `iInf_lt_iff`, `𝒩ⁱ` is the union over `y ∈ Kⁱ` of the open sets
  `{x: |x - y| < δ₀/3}`.
* Disjointness: a point of `𝒩ⁱ ∩ 𝒩ʲ` gives `y ∈ Kⁱ`, `z ∈ Kʲ` with
  `δ₀ ≤ |y - z| ≤ |x - y| + |x - z| < δ₀/3 + δ₀/3 ≤ δ₀`.

The Euclidean length `len` is identified with the norm of `EuclideanSpace ℝ (Fin n)` to obtain
its triangle inequality, symmetry and definiteness.
-/

public section

namespace PLaplace.Paper

/-- The frozen Euclidean length is the norm of `EuclideanSpace ℝ (Fin n)`. -/
theorem A17_len_eq_norm {n : ℕ} (z : Fin n → ℝ) :
    len z = ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ :=
  PLaplace.len_eq_euclideanNorm z

/-- Symmetry of the Euclidean distance `len (a - b)`. -/
theorem A17_len_sub_comm {n : ℕ} (a b : Fin n → ℝ) : len (a - b) = len (b - a) :=
  PLaplace.len_sub_comm a b

/-- Triangle inequality for the Euclidean distance `len (a - b)`. -/
theorem A17_len_sub_le {n : ℕ} (a b c : Fin n → ℝ) :
    len (a - c) ≤ len (a - b) + len (b - c) :=
  PLaplace.len_sub_le a b c

/-- Definiteness of the Euclidean distance `len (a - b)`. -/
theorem A17_eq_of_len_sub_eq_zero {n : ℕ} {a b : Fin n → ℝ} (h : len (a - b) = 0) : a = b := by
  rw [A17_len_eq_norm, norm_eq_zero] at h
  have h' := congrArg WithLp.ofLp h
  rw [WithLp.ofLp_toLp, WithLp.ofLp_zero] at h'
  exact sub_eq_zero.mp h'

/-- Continuity of `z ↦ len (f z - g z)` for continuous `f`, `g`. -/
theorem A17_continuous_len_sub {n : ℕ} {X : Type*} [TopologicalSpace X] {f g : X → Fin n → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => len (f x - g x) := by
  unfold len dot
  fun_prop

/-- A finite infimum of positive extended reals is positive. -/
theorem A17_iInf_pos {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → ENNReal}
    (h : ∀ i, 0 < f i) : 0 < ⨅ i, f i := by
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := f)
  rw [← hi]
  exact h i

/-- `lem:separation#neighborhoods`: for pairwise disjoint compact pieces,
`δ₀ > 0`, and the sets `𝒩ⁱ` are relatively open in `𝓜` and pairwise disjoint. -/
theorem separationNbhd_spec {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (K : Fin 4 → Set ↥(P.carrier Ω))
    (hK : ∀ i, IsCompact (K i)) (hdisj : Pairwise (Function.onFun Disjoint K)) :
    0 < separationGap P Ω K hK hdisj ∧ (∀ i, IsOpen (separationNbhd P Ω K hK hdisj i)) ∧
      Pairwise (Function.onFun Disjoint (separationNbhd P Ω K hK hdisj)) := by
  -- each pair term with `i ≠ j` is positive
  have pair : ∀ i j, i ≠ j → 0 < ⨅ (x ∈ K i) (y ∈ K j),
      ENNReal.ofReal (len ((x : Fin n → ℝ) - (y : Fin n → ℝ))) := by
    intro i j hij
    rcases (K i ×ˢ K j).eq_empty_or_nonempty with hE | hne
    · refine lt_of_lt_of_le ENNReal.zero_lt_top (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
      have hxy := Set.mk_mem_prod hx hy
      rw [hE] at hxy
      exact hxy.elim
    · have hcont : Continuous fun p : ↥(P.carrier Ω) × ↥(P.carrier Ω) =>
          len ((p.1 : Fin n → ℝ) - (p.2 : Fin n → ℝ)) :=
        A17_continuous_len_sub (continuous_subtype_val.comp continuous_fst)
          (continuous_subtype_val.comp continuous_snd)
      obtain ⟨p, hp, hmin⟩ := ((hK i).prod (hK j)).exists_isMinOn hne hcont.continuousOn
      have hm : 0 < len ((p.1 : Fin n → ℝ) - (p.2 : Fin n → ℝ)) := by
        refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => ?_
        have heq : p.1 = p.2 := Subtype.ext (A17_eq_of_len_sub_eq_zero h0.symm)
        exact Set.disjoint_left.mp (hdisj hij) hp.1 (heq ▸ hp.2)
      refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hm)
        (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
      exact ENNReal.ofReal_le_ofReal (isMinOn_iff.mp hmin (x, y) (Set.mk_mem_prod hx hy))
  refine ⟨?_, ?_, ?_⟩
  · -- positivity of the gap
    unfold separationGap
    refine A17_iInf_pos fun i => A17_iInf_pos fun j => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · rw [iInf_pos hij]
      exact pair i j hij
  · -- openness
    intro i
    have hset : separationNbhd P Ω K hK hdisj i = ⋃ y ∈ K i,
        {x : ↥(P.carrier Ω) | ENNReal.ofReal (len ((x : Fin n → ℝ) - (y : Fin n → ℝ))) <
          separationGap P Ω K hK hdisj / 3} := by
      ext x
      simp only [separationNbhd, Set.mem_ofPred_eq, Set.mem_iUnion, iInf_lt_iff]
    rw [hset]
    refine isOpen_biUnion fun y _ => isOpen_lt ?_ continuous_const
    exact ENNReal.continuous_ofReal.comp
      (A17_continuous_len_sub continuous_subtype_val continuous_const)
  · -- disjointness
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    simp only [separationNbhd, Set.mem_ofPred_eq, iInf_lt_iff] at hxi hxj
    obtain ⟨y, hy, hxy⟩ := hxi
    obtain ⟨z, hz, hxz⟩ := hxj
    have hG : separationGap P Ω K hK hdisj ≤
        ENNReal.ofReal (len ((y : Fin n → ℝ) - (z : Fin n → ℝ))) := by
      unfold separationGap
      exact (iInf_le _ i).trans <| (iInf_le _ j).trans <| (iInf_le _ hij).trans <|
        (iInf₂_le y hy).trans (iInf₂_le z hz)
    have htri : ENNReal.ofReal (len ((y : Fin n → ℝ) - (z : Fin n → ℝ))) ≤
        ENNReal.ofReal (len ((x : Fin n → ℝ) - (y : Fin n → ℝ))) +
          ENNReal.ofReal (len ((x : Fin n → ℝ) - (z : Fin n → ℝ))) := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      rw [A17_len_sub_comm (x : Fin n → ℝ) (y : Fin n → ℝ)]
      exact A17_len_sub_le _ _ _
    have h3 : separationGap P Ω K hK hdisj / 3 + separationGap P Ω K hK hdisj / 3 ≤
        separationGap P Ω K hK hdisj :=
      le_self_add.trans (ENNReal.add_thirds _).le
    exact lt_irrefl _ (hG.trans_lt (htri.trans_lt ((ENNReal.add_lt_add hxy hxz).trans_le h3)))

end PLaplace.Paper

end
