/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Estimate

/-! # Uniform quantitative rank over a compact parameter set -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T : P → VF E} {X : P → ι → VF E} {q : P → ι → Coeff E}
  {A : Set P} {O U : Set E}
open VectorForm (Word)

variable [FiniteDimensional ℝ E]

theorem compact_bound {Y : Type*} [TopologicalSpace Y] {K : Set Y} {α : Type*} (B : α → Y → E)
  (dB : ∀ w, Continuous (B w))
    (k : IsCompact K) (h : ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ, ‖l‖ = 1 → ∃ w, 0 < (l (B w x))^2) :
    ∃ (S : Finset α) (c : ℝ), 0 < c ∧ ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ,
      c * ‖l‖^2 ≤ ∑ w ∈ S, (l (B w x))^2 := by
  classical
  let A := K ×ˢ sphere (0 : E →L[ℝ] ℝ) 1
  have m : IsCompact A := k.prod (isCompact_sphere _ _)
  let f (w : α) (p : Y × (E →L[ℝ] ℝ)) := (p.2 (B w p.1))^2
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



omit [FiniteDimensional ℝ E] in
theorem partial_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → E → F} (c : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (fun z : P × E => fderiv ℝ (f z.1) z.2) := by
  let L := ContinuousLinearMap.inr ℝ P E
  have g : (fun z : P × E => fderiv ℝ (f z.1) z.2) =
      fun z => (fderiv ℝ f.uncurry z).comp L := by
    funext ⟨p,x⟩
    exact ((c.differentiable (by simp) _).hasFDerivAt.comp (f:=fun y => (p,y)) x
      ((hasFDerivAt_const (𝕜:=ℝ) p x).prodMk (hasFDerivAt_id _))).fderiv
  rw [g]
  exact (c.fderiv_right (by simp)).clm_comp contDiff_const

omit [FiniteDimensional ℝ E] in
theorem joint_word (h : ∀ i, ContDiff ℝ ∞ (fun z : P × E => (X z.1 i).val z.2))
    (w : Word ι) :
    ContDiff ℝ ∞ (fun z : P × E => (Subelliptic.word (X z.1) w).val z.2) := by
  induction w with
  | leaf i => exact h i
  | bracket u w i j =>
    let g (a : Word ι) := fun p => (Subelliptic.word (X p) a).val
    exact ((partial_space (f:=g w) j).clm_apply i).sub ((partial_space (f:=g u) i).clm_apply j)

theorem compact_rank (k : IsCompact A)
    (t : ContDiff ℝ ∞ (fun z : P × E => (T z.1).val z.2))
    (x : ∀ i, ContDiff ℝ ∞ (fun z : P × E => (X z.1 i).val z.2))
    (b : ∀ p ∈ A, Subelliptic.Rank (T p) (X p) K) :
    CommonRank (fun p : A => T p) (fun p : A => X p) K := by
  let G (w : Option (Word ι)) (z : P × E) := (Subelliptic.frame (T z.1) (X z.1) w).val z.2
  have c (w) : Continuous (G w) := by
    cases w with
    | none => exact t.continuous
    | some w => exact (joint_word x w).continuous
  obtain ⟨S,C,m,l⟩ := compact_bound G c (k.prod K.isCompact)
    (fun z hz => b _ hz.1 _ hz.2)
  refine ⟨S,C,m,fun p y hy a => ?_⟩
  have j := l (p.val,y) ⟨p.property,hy⟩ a
  rw [← Finset.sum_attach S (fun w => (a (G w (p.val,y)))^2)] at j
  exact j

end
end LiYau.Varying
