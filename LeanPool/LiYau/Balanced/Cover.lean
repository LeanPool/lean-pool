/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Balanced.Word
public import LeanPool.LiYau.BallProper
public import LeanPool.LiYau.Group.Nash

/-! # A bounded covering number from local factor balancing -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Balanced
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

variable [IsIsometricSMul X X]

/-- Uniform continuity at the identity for the family of all conjugation maps. -/
def UniformConjugation (X : Type*) [MetricSpace X] [Group X] : Prop :=
  ∀ U ∈ 𝓝 (1:X), ∀ᶠ x in 𝓝 (1:X), ∀ y : X, y*x*y⁻¹ ∈ U

omit [IsTopologicalGroup X] in
theorem factor (h : BallIntersection X) {K : Set (X × ℝ)} {δ : ℝ} (p : 0 < δ)
    (b : ∀ x : X, dist x 1 < δ → ∃ t, (x,t) ∈ K) {x : X} {n : ℕ}
    (j : dist x 1 < (n+1)*δ) : ∃ t, (x,t) ∈ cost K (n+1) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨s,a⟩ := b x (by simpa using j)
    simpa using (show ∃ t, (x*1,t) ∈ cost K (0+1) from
      ⟨_,cons a (show ((1:X),(0:ℝ)) ∈ cost K 0 from rfl)⟩)
  | succ n ih =>
    push_cast at j
    obtain ⟨y,a,c⟩ := h 1 x p (by positivity : 0 < ((n:ℝ)+1)*δ)
      (by rw [dist_comm];linarith)
    obtain ⟨s,d⟩ := b y a
    obtain ⟨t,e⟩ := ih (x:=y⁻¹*x) (by
      rw [← dist_mul_left y,mul_inv_cancel_left,mul_one,dist_comm];exact c)
    exact ⟨_,by simpa using cons d e⟩

omit [IsTopologicalGroup X] in
theorem powers {x y : X} {ε : ℝ} (a : ∀ z : X, dist (z*(x⁻¹*y)*z⁻¹) 1 < ε)
    (n : ℕ) : dist (x^n) (y^n) ≤ n*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Nat.cast_succ,add_mul,one_mul]
    refine (dist_triangle _ (x*y^n) _).trans (add_le_add ?_ ?_)
    · rwa [dist_mul_left]
    · have e := a (y^n)⁻¹
      rw [← dist_mul_left (x*y^n)] at e
      rw [show x*y^n*((y^n)⁻¹*(x⁻¹*y)*((y^n)⁻¹)⁻¹) = y*y^n by group,mul_one,dist_comm] at e
      exact e.le

open MeasureTheory FormData.IsDirichlet.Kernel

theorem volume [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsHaarMeasure]
    (h : BallIntersection X) (a : UniformConjugation X)
    {K : Set (X × ℝ)} (k : IsCompact K) (i : Improves K)
    (b : Prod.fst '' K ∈ 𝓝 (1 : X)) :
    ∃ B : ℝ, ∀ᶠ R : ℝ in atTop, μ (ball (1:X) (2*R)) ≤ ENNReal.ofReal B * μ (ball 1 R) := by
  obtain ⟨δ,p,u⟩ := Metric.mem_nhds_iff.mp b
  obtain ⟨s,l,m⟩ := Metric.mem_nhds_iff.mp (a (ball 1 (δ/4)) (ball_mem_nhds _ (by positivity)))
  let T := Prod.fst '' K
  obtain ⟨S,j⟩ := (k.image continuous_fst).elim_finite_subcover
    (fun z : T => ball (z:X) s) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self l⟩)
  refine ⟨S.card,?_⟩
  filter_upwards [eventually_gt_atTop δ] with R q
  let n := ⌊2*R/δ⌋₊
  have g : 2*R < ((n:ℝ)+1)*δ := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have rp := p.trans q
  have f : (n:ℝ)*δ ≤ 2*R := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  have e : ball (1:X) (2*R) ⊆ ⋃ z ∈ S, ball ((z:X)^(n+1)) R := by
    intro x hx
    obtain ⟨t,d⟩ := factor h p (K:=K) (fun y hy => by
      obtain ⟨⟨z,t⟩,r,rfl⟩ := u hy
      exact ⟨_,r⟩) ((mem_ball.mp hx).trans g)
    obtain ⟨y,w,r,rfl⟩ := power k i d
    obtain ⟨z,hz,h₁⟩ := mem_iUnion₂.mp (j (show y ∈ T from ⟨(y,w),r,rfl⟩))
    have v : (z:X)⁻¹*y ∈ ball (1:X) s := by
      rw [mem_ball,← dist_mul_left (z:X),mul_inv_cancel_left,mul_one];exact h₁
    refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
    rw [mem_ball,dist_comm]
    refine (powers (x:=(z:X)) (y:=y) (ε:=δ/4) (m v) _).trans_lt ?_
    push_cast
    linarith
  refine (measure_mono e).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
  simp [group_ball μ,Finset.sum_const,nsmul_eq_mul]

end Balanced
end
end LiYau
