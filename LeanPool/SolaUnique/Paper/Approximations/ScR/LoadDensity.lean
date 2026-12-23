/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.PureEq.UnitBump
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import LeanPool.SolaUnique.Library.Classical.DualSeparation.SmoothLoads
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-! # Sc R: Load Density -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

private theorem load_add_bump {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (S : Submodule ℝ (SobolevSpace Ω p))
    {f η : (Fin n → ℝ) → ℝ} (hf : Problem.dirichlet.IsSmoothTest Ω f)
    (hη : IsUnitBump Ω η) {F B : ↥S →L[ℝ] ℝ}
    (hF : ∀ φ : S,
      F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x)
    (hB : ∀ φ : S,
      B φ = ∫ x in (Ω : Set (Fin n → ℝ)), η x * (φ : SobolevSpace Ω p).value x)
    (c : ℝ) :
    Problem.dirichlet.IsSmoothTest Ω (fun x => f x + c * η x) ∧
    ∀ φ : S,
      (F + c • B) φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        (f x + c * η x) * (φ : SobolevSpace Ω p).value x := by
  have hηs : Problem.dirichlet.IsSmoothTest Ω η := ⟨hη.1, hη.2.1, hη.2.2.1⟩
  refine ⟨H3_isSmoothTest_add hf (H3_isSmoothTest_const_mul hηs c), fun φ => ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, hF, hB]
  rw [← integral_const_mul, ← integral_add (H3_integrable_mul hf _)
    ((H3_integrable_mul hηs (φ : SobolevSpace Ω p)).const_mul c)]
  congr 1
  funext x
  ring

private theorem integral_of_load_at_one {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (S : Submodule ℝ (SobolevSpace Ω p))
    (one : S) (h1 : ⇑(one : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun _ => (1 : ℝ))
    {f : (Fin n → ℝ) → ℝ} {F : ↥S →L[ℝ] ℝ}
    (hF : ∀ φ : S, F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x) :
    F one = ∫ x in (Ω : Set (Fin n → ℝ)), f x := by
  rw [hF]
  apply integral_congr_ae
  filter_upwards [h1] with x hx
  rw [hx, mul_one]

private theorem dual_perturbation_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℕ → V →L[ℝ] ℝ) (L B : V →L[ℝ] ℝ) (c : ℕ → ℝ)
    (hF : Tendsto F atTop (𝓝 L)) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun j => F j + c j • B) atTop (𝓝 L) := by
  simpa only [zero_smul, add_zero] using hF.add (hc.smul_const B)

private theorem dual_norm_difference_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F G : ℕ → V →L[ℝ] ℝ) (f g : V →L[ℝ] ℝ)
    (hF : Tendsto F atTop (𝓝 f)) (hG : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun j => ‖F j - G j‖) atTop (𝓝 ‖f - g‖) :=
  (hF.sub hG).norm

private theorem bump_uniform_convergence {X : Type*} (f η : X → ℝ) (d : ℕ → ℝ)
    (hη : ∃ M, ∀ x, ‖η x‖ ≤ M) (hd : Tendsto d atTop (𝓝 0)) :
    TendstoUniformly (fun j x => f x + d j * η x) f atTop := by
  obtain ⟨M, hM⟩ := hη
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hsmall : Tendsto (fun j => ‖d j‖ * M) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hd.norm.mul_const M
  filter_upwards [hsmall.eventually (gt_mem_nhds hε)] with j hj x
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)).trans_lt hj

private theorem adjusted_load_at_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F B L : X →L[ℝ] ℝ) (one : X) (c : ℝ) (hF : F one = c) (hB : B one = 1) :
    (F + (L one - c) • B) one = L one := by
  rw [add_apply, smul_apply, smul_eq_mul, hB, hF, mul_one]
  ring

private theorem balanced_density_sequence {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (S : Submodule ℝ (SobolevSpace Ω p)) (one : S)
    (hone : ⇑(one : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun _ => (1 : ℝ))
    (ℒ : ↥S →L[ℝ] ℝ)
    (ℒs : ℕ → ↥S →L[ℝ] ℝ) (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (η₀ : (Fin n → ℝ) → ℝ) (hη : IsUnitBump Ω η₀)
    (f₀ : ℕ → (Fin n → ℝ) → ℝ) (F₀ : ℕ → ↥S →L[ℝ] ℝ)
    (hf₀ : ∀ l, Problem.dirichlet.IsSmoothTest Ω (f₀ l))
    (hF₀ : ∀ l (φ : S),
      F₀ l φ = ∫ x in (Ω : Set (Fin n → ℝ)), f₀ l x * (φ : SobolevSpace Ω p).value x)
    (hFt : Tendsto F₀ atTop (𝓝 ℒ)) (mass : ℕ → ℝ) (hbal : ∀ j, ℒs j one = -mass j) :
    let V := ↥S
    let represents (f : (Fin n → ℝ) → ℝ) (F : V →L[ℝ] ℝ) :=
      Problem.dirichlet.IsSmoothTest Ω f ∧
      ∀ φ : V, Integrable (fun x => f x * (φ : SobolevSpace Ω p).value x)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x
    ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → V →L[ℝ] ℝ)
      (fs : ℕ → ℕ → (Fin n → ℝ) → ℝ) (Fs : ℕ → ℕ → V →L[ℝ] ℝ),
      (∀ l, represents (f l) (F l)) ∧ (∀ l j, represents (fs l j) (Fs l j)) ∧
      Tendsto (fun l => ‖F l - ℒ‖) atTop (𝓝 0) ∧
      (∀ l j, fs l j = fun x => f l x + (ℒs j one - ℒ one) * η₀ x) ∧
      (∀ l, ∫ x in (Ω : Set (Fin n → ℝ)), f l x = ℒ one) ∧
      (∀ l j, (∫ x in (Ω : Set (Fin n → ℝ)), fs l j x = ℒs j one) ∧ ℒs j one = -mass j) ∧
      ∀ l, TendstoUniformly (fs l) (f l) atTop ∧
        Tendsto (fun j => ‖Fs l j - ℒs j‖) atTop (𝓝 ‖F l - ℒ‖) ∧
        atTop.limsup (fun j => ‖Fs l j - ℒs j‖) ≤ ‖F l - ℒ‖ := by
  intro V represents
  let iV : NormedAddCommGroup V := Submodule.normedAddCommGroup S
  let iS : NormedSpace ℝ V := Submodule.normedSpace S
  let iD : NormedAddCommGroup (V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  have hηs : Problem.dirichlet.IsSmoothTest Ω η₀ := ⟨hη.1, hη.2.1, hη.2.2.1⟩
  obtain ⟨B, hB⟩ := H3_exists_load S hηs
  have hB1 : B one = 1 := (integral_of_load_at_one Ω p S one hone hB).trans hη.2.2.2.2
  let c := fun l => ℒ one - F₀ l one
  let f := fun l x => f₀ l x + c l * η₀ x
  let F := fun l => F₀ l + c l • B
  let d := fun j => ℒs j one - ℒ one
  let fs := fun l j x => f l x + d j * η₀ x
  let Fs := fun l j => F l + d j • B
  have hfF (l : ℕ) := load_add_bump Ω p S (hf₀ l) hη (hF₀ l) hB (c l)
  have hfsFs (l j : ℕ) := load_add_bump Ω p S (hfF l).1 hη (hfF l).2 hB (d j)
  have hval {As : ℕ → ↥S →L[ℝ] ℝ}
      (ht : Tendsto As atTop (𝓝 ℒ)) :
      Tendsto (fun j => As j one) atTop (𝓝 (ℒ one)) :=
    (ContinuousLinearMap.apply ℝ ℝ one).continuous.continuousAt.tendsto.comp ht
  have hct : Tendsto c atTop (𝓝 0) := by
    simpa only [sub_self] using (hval hFt).const_sub (ℒ one)
  have hdt : Tendsto d atTop (𝓝 0) := by
    simpa only [sub_self] using (hval hℒ).sub_const (ℒ one)
  have hFT : Tendsto F atTop (𝓝 ℒ) := @dual_perturbation_limit V iV iS F₀ ℒ B c hFt hct
  have hF1 (l : ℕ) : F l one = ℒ one := by
    simp only [F, c, add_apply, smul_apply,
      smul_eq_mul, hB1, mul_one, add_sub_cancel]
  refine ⟨f, F, fs, Fs, ?_, ?_, (tendsto_iff_norm_sub_tendsto_zero (f := F) (b := ℒ)).mp hFT,
    fun _ _ => rfl, ?_, ?_, fun l => ?_⟩
  · exact fun l => ⟨(hfF l).1, fun φ => ⟨H3_integrable_mul (hfF l).1 _, (hfF l).2 φ⟩⟩
  · exact fun l j => ⟨(hfsFs l j).1, fun φ =>
      ⟨H3_integrable_mul (hfsFs l j).1 _, (hfsFs l j).2 φ⟩⟩
  · exact fun l => (integral_of_load_at_one Ω p S one hone (hfF l).2).symm.trans (hF1 l)
  · intro l j
    refine ⟨(integral_of_load_at_one Ω p S one hone (hfsFs l j).2).symm.trans ?_, hbal j⟩
    exact @adjusted_load_at_one V iV iS (F l) B (ℒs j) one (ℒ one) (hF1 l) hB1
  · constructor
    · exact bump_uniform_convergence (f l) η₀ d
        (hη.1.continuous.bounded_above_of_compact_support hη.2.1) hdt
    · have hFs : Tendsto (Fs l) atTop (𝓝 (F l)) :=
        @dual_perturbation_limit V iV iS (fun _ => F l) (F l) B d tendsto_const_nhds hdt
      have h := @dual_norm_difference_limit V iV iS (Fs l) ℒs (F l) ℒ hFs hℒ
      exact ⟨h, h.limsup_eq.le⟩

private theorem sequence_of_dense_loads {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (S : Submodule ℝ (SobolevSpace Ω p))
    (hDense : Dense {F : ↥S →L[ℝ] ℝ | ∃ f, Problem.dirichlet.IsSmoothTest Ω f ∧
      ∀ φ : S, F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x})
    (ℒ : ↥S →L[ℝ] ℝ) :
    ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → ↥S →L[ℝ] ℝ),
      (∀ l, Problem.dirichlet.IsSmoothTest Ω (f l)) ∧
      (∀ l (φ : S), F l φ = ∫ x in (Ω : Set (Fin n → ℝ)), f l x * (φ : SobolevSpace Ω p).value x) ∧
      Tendsto (fun l => ‖F l - ℒ‖) atTop (𝓝 0) ∧ Tendsto F atTop (𝓝 ℒ) := by
  have hnear (l : ℕ) : ∃ (F : ↥(S) →L[ℝ] ℝ) (f : (Fin n → ℝ) → ℝ),
      Problem.dirichlet.IsSmoothTest Ω f ∧
      (∀ φ : S,
        F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x) ∧
      ‖F - ℒ‖ < 1 / ((l : ℝ) + 1) := by
    obtain ⟨F, ⟨f, hf, hF⟩, hdist⟩ := hDense.exists_dist_lt ℒ
      (show 0 < 1 / ((l : ℝ) + 1) by positivity)
    exact ⟨F, f, hf, hF, by rw [dist_comm, dist_eq_norm F ℒ] at hdist; exact hdist⟩
  choose F₀ f₀ hf₀ hF₀ hFclose using hnear
  have hFtNorm : Tendsto (fun l => ‖F₀ l - ℒ‖) atTop (𝓝 0) :=
    squeeze_zero (fun l => norm_nonneg (F₀ l - ℒ)) (fun l => (hFclose l).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hFt : Tendsto F₀ atTop (𝓝 ℒ) :=
    (tendsto_iff_norm_sub_tendsto_zero (f := F₀) (b := ℒ)).mpr hFtNorm
  exact ⟨f₀, F₀, hf₀, hF₀, hFtNorm, hFt⟩

private theorem unchanged_density_sequence {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (S : Submodule ℝ (SobolevSpace Ω p))
    (hDense : Dense {F : ↥S →L[ℝ] ℝ | ∃ f, Problem.dirichlet.IsSmoothTest Ω f ∧
      ∀ φ : S, F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x})
    (ℒ : ↥S →L[ℝ] ℝ) (ℒs : ℕ → ↥S →L[ℝ] ℝ) (hℒ : Tendsto ℒs atTop (𝓝 ℒ)) :
    let represents (f : (Fin n → ℝ) → ℝ) (F : ↥S →L[ℝ] ℝ) :=
      Problem.dirichlet.IsSmoothTest Ω f ∧
      ∀ φ : S, Integrable (fun x => f x * (φ : SobolevSpace Ω p).value x)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x
    ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → ↥S →L[ℝ] ℝ)
      (fs : ℕ → ℕ → (Fin n → ℝ) → ℝ) (Fs : ℕ → ℕ → ↥S →L[ℝ] ℝ),
      (∀ l, represents (f l) (F l)) ∧ (∀ l j, represents (fs l j) (Fs l j)) ∧
      Tendsto (fun l => ‖F l - ℒ‖) atTop (𝓝 0) ∧ (∀ l j, fs l j = f l) ∧
      ∀ l, TendstoUniformly (fs l) (f l) atTop ∧
        Tendsto (fun j => ‖Fs l j - ℒs j‖) atTop (𝓝 ‖F l - ℒ‖) ∧
        atTop.limsup (fun j => ‖Fs l j - ℒs j‖) ≤ ‖F l - ℒ‖ := by
  intro represents
  obtain ⟨f, F, hf, hF, hFtNorm, _⟩ := sequence_of_dense_loads Ω p S hDense ℒ
  have hrep (l : ℕ) : represents (f l) (F l) :=
    ⟨hf l, fun φ => ⟨H3_integrable_mul (hf l) _, hF l φ⟩⟩
  have hconst (l : ℕ) : TendstoUniformly (fun _ : ℕ => f l) (f l) atTop := by
    rw [Metric.tendstoUniformly_iff]
    exact fun _ hε => Eventually.of_forall (fun _ _ => by simpa only [dist_self] using hε)
  have hc (l : ℕ) := @dual_norm_difference_limit _ (Submodule.normedAddCommGroup S)
    (Submodule.normedSpace S) (fun _ => F l) ℒs (F l) ℒ tendsto_const_nhds hℒ
  exact ⟨f, F, fun l _ => f l, fun l _ => F l, hrep, fun l _ => hrep l,
    hFtNorm, fun _ _ => rfl, fun l => ⟨hconst l, hc l, (hc l).limsup_eq.le⟩⟩

/-- `eq:sc-R#load-density`. Smooth density loads are norm dense,
and one fixed interior bump enforces the Neumann balances while preserving the approximation
of the limiting load. -/
theorem eq_sc_R.load_density {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) :
    let represents (S : Submodule ℝ (SobolevSpace Ω p)) (f : (Fin n → ℝ) → ℝ) (F : ↥S →L[ℝ] ℝ) :=
      Problem.dirichlet.IsSmoothTest Ω f ∧
      ∀ φ : S, Integrable (fun x => f x * (φ : SobolevSpace Ω p).value x)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x
    Dense {F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ | ∃ f, represents (P.testSubmodule Ω p) f F} ∧
    match P with
    | .dirichlet =>
      let S := Problem.dirichlet.testSubmodule Ω p
      ∀ (ℒ : ↥S →L[ℝ] ℝ) (ℒs : ℕ → ↥S →L[ℝ] ℝ), Tendsto ℒs atTop (𝓝 ℒ) →
      ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → ↥S →L[ℝ] ℝ)
        (fs : ℕ → ℕ → (Fin n → ℝ) → ℝ) (Fs : ℕ → ℕ → ↥S →L[ℝ] ℝ),
        (∀ l, represents S (f l) (F l)) ∧ (∀ l j, represents S (fs l j) (Fs l j)) ∧
        Tendsto (fun l => ‖F l - ℒ‖) atTop (𝓝 0) ∧ (∀ l j, fs l j = f l) ∧
        ∀ l, TendstoUniformly (fs l) (f l) atTop ∧
          Tendsto (fun j => ‖Fs l j - ℒs j‖) atTop (𝓝 ‖F l - ℒ‖) ∧
          atTop.limsup (fun j => ‖Fs l j - ℒs j‖) ≤ ‖F l - ℒ‖
    | .neumann =>
      let S := Problem.neumann.testSubmodule Ω p
      let one : ↥S := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
      ∀ (ℒ : ↥S →L[ℝ] ℝ) (ℒs : ℕ → ↥S →L[ℝ] ℝ), Tendsto ℒs atTop (𝓝 ℒ) →
      ∀ (η₀ : (Fin n → ℝ) → ℝ), IsUnitBump Ω η₀ →
      ∀ (lams : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω)),
        (∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j)) →
      ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → ↥S →L[ℝ] ℝ)
        (fs : ℕ → ℕ → (Fin n → ℝ) → ℝ) (Fs : ℕ → ℕ → ↥S →L[ℝ] ℝ),
        (∀ l, represents S (f l) (F l)) ∧ (∀ l j, represents S (fs l j) (Fs l j)) ∧
        Tendsto (fun l => ‖F l - ℒ‖) atTop (𝓝 0) ∧
        (∀ l j, fs l j = fun x => f l x + (ℒs j one - ℒ one) * η₀ x) ∧
        (∀ l, ∫ x in (Ω : Set (Fin n → ℝ)), f l x = ℒ one) ∧
        (∀ l j, (∫ x in (Ω : Set (Fin n → ℝ)), fs l j x = ℒs j one) ∧
          ℒs j one = -lams j Set.univ) ∧
        ∀ l, TendstoUniformly (fs l) (f l) atTop ∧
          Tendsto (fun j => ‖Fs l j - ℒs j‖) atTop (𝓝 ‖F l - ℒ‖) ∧
          atTop.limsup (fun j => ‖Fs l j - ℒs j‖) ≤ ‖F l - ℒ‖ := by
  intro represents
  have : NeZero n := ⟨by rintro rfl; norm_num at hpn; linarith⟩
  have hDense := dense_smooth_density_loads P Ω hΩb p (by linarith)
  refine ⟨hDense.mono ?_, ?_⟩
  · rintro F ⟨f, hf, hF⟩
    exact ⟨f, hf, fun φ => ⟨H3_integrable_mul hf _, hF φ⟩⟩
  cases P with
  | dirichlet => exact unchanged_density_sequence Ω p (Problem.dirichlet.testSubmodule Ω p) hDense
  | neumann =>
    intro ℒ ℒs hℒ η₀ hη lams hbal
    let S := Problem.neumann.testSubmodule Ω p
    let one : ↥S := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hone : ⇑(one : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun _ => (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
    have hb (j : ℕ) : ℒs j one = -lams j Set.univ := by
      have h := hbal j
      change lams j Set.univ + ℒs j one = 0 at h
      linarith
    obtain ⟨f₀, F₀, hf₀, hF₀, _, hFt⟩ := sequence_of_dense_loads Ω p S hDense ℒ
    exact balanced_density_sequence Ω p S one hone ℒ ℒs hℒ η₀ hη f₀ F₀ hf₀ hF₀ hFt
      (fun j => lams j Set.univ) hb

end PLaplace.Paper

end
