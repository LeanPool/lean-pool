/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LevelZero
public import LeanPool.LiYau.Form.BoundedLeibniz
public import LeanPool.LiYau.Form.Truncation

/-! # Energy vanishes on level sets without continuity -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real

theorem bounded_zero_product (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (bf : ∃ M, ∀ x, |f x| ≤ M) (bg : ∃ M, ∀ x, |g x| ≤ M)
    (z : ∀ x, f x * g x = 0) :
    ∀ᵐ x ∂μ, g x ≠ 0 → h.localGamma d f x = 0 := by
  have j := h.bounded_leibniz d hf hf hg bf bg
  simp_rw [z] at j
  have k := h.localBilin_smul d hf hf 0
  simp only [zero_mul] at k
  filter_upwards [j,k,h.localBilin_self d hf] with x hx hy he i
  have q := (mul_eq_zero.mp (z x)).resolve_right i
  rw [hy,q,zero_mul,zero_add,he] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left i

theorem bounded_level_zero (e : ⇑(D.j a) =ᵐ[μ] f) {M : ℝ} (b : ∀ x, |f x| ≤ M) :
    ∀ᵐ x ∂μ, f x = 0 → h.formGamma d a x = 0 := by
  obtain ⟨ε,y,p,l,r⟩ := h.shrink_seq a
  obtain ⟨k,_,q⟩ := h.formGamma_subseq d l
  have j (n) : ∀ᵐ x ∂μ, f x = 0 → h.formGamma d (y n) x = 0 := by
    let w := fun x => shrink (ε n) (f x)
    let g := fun x => ε n - min (ε n) |f x|
    have m : ⇑(D.j (y n)) =ᵐ[μ] w := by
      filter_upwards [e,r n] with x hx hy
      rw [hy,hx]
    have u := (h.localGamma_abs_zero d (LocalDomain.of_global e)).1
    have v := (h.localGamma_trunc d u 0 (p n).le).1
    have i : D.LocalDomain univ g := by
      simpa [g,sub_eq_add_neg, max_eq_left (abs_nonneg (_:ℝ))] using
        (h.local_const univ (ε n)).linear v 1 (-1)
    have bw : ∃ C, ∀ x, |w x| ≤ C := by
      refine ⟨M,fun x => le_trans ?_ (b x)⟩
      have z : shrink (ε n) 0 = 0 := by simp [shrink,(p n).le]
      simpa [Real.dist_eq,z,w] using (shrink_lip (ε n)).dist_le_mul (f x) 0
    have bg : ∃ C, ∀ x, |g x| ≤ C := by
      refine ⟨ε n,fun x => ?_⟩
      unfold g
      rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      exact sub_le_self _ (le_min (p n).le (abs_nonneg _))
    have z (x) : w x * g x = 0 := by
      rcases le_total |f x| (ε n) with a|a
      · rw [show w x = 0 by
              unfold w shrink
              rw [max_eq_right (abs_le.mp a).1,min_eq_right (abs_le.mp a).2,sub_self],zero_mul]
      simp [g,min_eq_left a]
    filter_upwards [h.bounded_zero_product d (LocalDomain.of_global m) i bw bg z,
      h.localGamma_global d m] with x hx hy he
    rw [← hy]
    exact hx (by simp [g,he,(p n).le,(p n).ne'])
  filter_upwards [q,ae_all_iff.mpr j] with x hx hy he
  exact tendsto_nhds_unique_of_eventuallyEq hx tendsto_const_nhds
    (Eventually.of_forall fun n => hy (k n) he)

theorem form_level_zero (a : F) :
    ∀ᵐ x ∂μ, D.j a x = 0 → h.formGamma d a x = 0 := by
  obtain ⟨y,l,b⟩ := h.exact_clip_seq a
  obtain ⟨k,_,r⟩ := h.formGamma_subseq d l
  have q (n) : ∀ᵐ x ∂μ, D.j a x = 0 → h.formGamma d (y n) x = 0 := by
    have i (x : X) : |min (n:ℝ) (max (-(n:ℝ)) (D.j a x))| ≤ n :=
      abs_le.mpr ⟨le_min (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) (le_max_left _ _),
        min_le_left _ _⟩
    filter_upwards [h.bounded_level_zero d (b n) i] with x hx he
    exact hx (by simp [he])
  filter_upwards [r,ae_all_iff.mpr q] with x hx hy he
  exact tendsto_nhds_unique_of_eventuallyEq hx tendsto_const_nhds
    (Eventually.of_forall fun n => hy (k n) he)

theorem local_level_zero {U : Set X} (hf : D.LocalDomain U f) :
    ∀ᵐ x ∂μ.restrict U, f x = 0 → h.localGamma d f x = 0 := by
  apply patch_ae
  intro x hx
  obtain ⟨V,o,m,u,e⟩ := hf x hx
  refine ⟨V,o,m,?_⟩
  filter_upwards [h.localGamma_rep d o e,ae_restrict_of_ae (h.form_level_zero d u),
    (ae_restrict_iff' o.measurableSet).mpr e] with y hy he hr i
  exact hy.trans (he (hr.trans i))

theorem localBilin_values {w : X → ℝ} (hw : D.LocalDomain univ w)
    (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g) :
    ∀ᵐ x ∂μ, f x = g x → h.localBilin d w f x = h.localBilin d w g x := by
  have i := h.local_level_zero d (hf.linear hg 1 (-1))
  rw [Measure.restrict_univ] at i
  filter_upwards [i,h.localBilin_linear d hw hf hg 1 (-1),
    h.localBilin_cs d w (fun x => 1*f x + (-1)*g x)] with x hx he hj hy
  rw [hx (by simp [hy]),sqrt_zero,mul_zero,he,one_mul,neg_one_mul,← sub_eq_add_neg] at hj
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hj)

theorem localGamma_values (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g) :
    ∀ᵐ x ∂μ, f x = g x → h.localGamma d f x = h.localGamma d g x := by
  filter_upwards [h.localBilin_values d hf hf hg,h.localBilin_values d hg hf hg,
    h.localBilin_self d hf,h.localBilin_self d hg] with x hx hy he hi j
  rw [← he,← hi,hx j,h.localBilin_symm d f g,hy j]

end
end LiYau.FormData.IsDirichlet
