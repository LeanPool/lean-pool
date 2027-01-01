/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BracketSpan

/-! # A finite quantitative bracket bound on compact coordinate sets -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "J" => 𝓘(ℝ,E)
variable {V : ι → Field 𝓘(ℝ, E) E} {K : Set E}

/-- The coordinate vector of the evaluated bracket word at the point. -/
def coordinateWord (V : ι → Field J E) (w : Word ι) (x : E) : E := (w.eval V).val x

theorem coordinateWord_continuous (V : ι → Field J E) (w : Word ι) :
    Continuous (coordinateWord V w) := by
  have h : ContMDiff J J ∞ (id : E → E) := contMDiff_id
  have c := (h.mvfderiv (w.eval V).property (by simp : ∞ + 1 ≤ ∞)).continuous
  have coordinate_eq :
    (fun x => NormedSpace.fromTangentSpace (𝕜 := ℝ) x ((w.eval V).val x)) =
      coordinateWord V w := rfl
  rw [← coordinate_eq]
  simpa only [mvfderiv_eq_fderiv, fderiv_id, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe] using c

theorem BracketRank.detect {x : E} (h : BracketRank V x) (l : E →L[ℝ] ℝ)
    (p : ‖l‖ = 1) : ∃ w, 0 < (l (coordinateWord V w x)) ^ 2 := by
  by_contra! e
  have a : Submodule.span ℝ (range (fun w => coordinateWord V w x)) = ⊤ :=
    bracketRank_iff.mp h
  have b : l.toLinearMap = 0 := by
    apply LinearMap.ext_on a
    rintro _ ⟨w,rfl⟩
    change l (coordinateWord V w x) = 0
    exact sq_eq_zero_iff.mp (le_antisymm (e w) (sq_nonneg _))
  have g : l = 0 := by ext v; exact DFunLike.congr_fun b v
  simp [g] at p

theorem compact_frame_bound {α : Type*} (B : α → E → E) (dB : ∀ w, Continuous (B w))
    (k : IsCompact K) (h : ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ, ‖l‖ = 1 → ∃ w, 0 < (l (B w x))^2) :
    ∃ (S : Finset α) (c : ℝ), 0 < c ∧ ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ,
      c * ‖l‖^2 ≤ ∑ w ∈ S, (l (B w x))^2 := by
  classical
  let A := K ×ˢ sphere (0 : E →L[ℝ] ℝ) 1
  have m : IsCompact A := k.prod (isCompact_sphere _ _)
  let f (w : α) (p : E × (E →L[ℝ] ℝ)) := (p.2 (B w p.1))^2
  have d (w) : Continuous (f w) :=
    (continuous_snd.clm_apply ((dB w).comp continuous_fst)).pow 2
  let U (w) := {p | 0 < f w p}
  obtain ⟨S,j⟩ := m.elim_finite_subcover U (fun w => isOpen_lt continuous_const (d w))
    (fun p i => mem_iUnion.mpr (h p.1 i.1 p.2 (by simpa [mem_sphere] using i.2)))
  let F (p) := ∑ w ∈ S, f w p
  have b : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ A, c ≤ F p := by
    rcases A.eq_empty_or_nonempty with e|e
    · exact ⟨1,one_pos,by simp [e]⟩
    obtain ⟨p,i,r⟩ := m.exists_isMinOn e
      (show Continuous F from continuous_finsetSum S (fun w _ => d w)).continuousOn
    obtain ⟨w,u,v⟩ := mem_iUnion₂.mp (j i)
    exact ⟨F p,Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨w,u,v⟩,fun _ l => r l⟩
  obtain ⟨c,q,g⟩ := b
  refine ⟨S,c,q,fun x i l => ?_⟩
  by_cases z : l = 0
  · simp [z]
  have t := norm_pos_iff.mpr z
  have y := g (x,‖l‖⁻¹ • l) ⟨i,by simp [norm_smul,inv_mul_cancel₀ t.ne']⟩
  have e (v : E) : (‖l‖⁻¹ • l) v = ‖l‖⁻¹ * l v := rfl
  simp only [F,f,e,mul_pow,inv_pow,
    ← Finset.mul_sum] at y
  rw [mul_comm]
  exact (le_inv_mul_iff₀ (by positivity : 0 < ‖l‖^2)).mp y

theorem compact_bracket_bound (k : IsCompact K) (h : ∀ x ∈ K, BracketRank V x) :
    ∃ (S : Finset (Word ι)) (c : ℝ), 0 < c ∧ ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ,
      c * ‖l‖^2 ≤ ∑ w ∈ S, (l (coordinateWord V w x))^2 :=
  compact_frame_bound (coordinateWord V) (coordinateWord_continuous V) k
    (fun x i => (h x i).detect)

/-- A fixed spanning family off the compact transition region gives the
global quantitative Hörmander bound in the DG extension argument. -/
theorem exterior_bracket_bound {α : Type*} (k : IsCompact K)
    (h : ∀ x ∈ K, BracketRank V x) (a : α → ι) (ha : Function.Injective a)
    (D : α → E) (b : Submodule.span ℝ (range D) = ⊤)
    (e : ∀ x ∉ K, ∀ i, coordinateWord V (.leaf (a i)) x = D i) :
    ∃ (S : Finset (Word ι)) (c : ℝ), 0 < c ∧ ∀ x, ∀ l : E →L[ℝ] ℝ,
      c * ‖l‖^2 ≤ ∑ w ∈ S, (l (coordinateWord V w x))^2 := by
  classical
  have g : ∀ _x ∈ ({0} : Set E), ∀ l : E →L[ℝ] ℝ, ‖l‖ = 1 →
      ∃ i, 0 < (l (D i))^2 := by
    intro x _ l p
    by_contra! r
    have m : l.toLinearMap = 0 := by
      apply LinearMap.ext_on b
      rintro _ ⟨j,rfl⟩
      change l (D j) = 0
      exact sq_eq_zero_iff.mp (le_antisymm (r _) (sq_nonneg _))
    have z : l = 0 := by ext v; exact DFunLike.congr_fun m v
    simp [z] at p
  obtain ⟨S,c,p,u⟩ := compact_bracket_bound k h
  obtain ⟨T,d,q,v⟩ := compact_frame_bound (fun i (_ : E) => D i)
    (fun _ => continuous_const) isCompact_singleton g
  let f := fun i => Word.leaf (a i)
  have j : Function.Injective f := fun _ _ i => ha (Word.leaf.inj i)
  refine ⟨S ∪ T.image f,min c d,lt_min p q,fun x l => ?_⟩
  by_cases i : x ∈ K
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      ((u x i l).trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => sq_nonneg _)))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_image j.injOn]
  simp only [f,e x i]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
    (v 0 (mem_singleton _) l)

end
end LiYau.VectorForm
