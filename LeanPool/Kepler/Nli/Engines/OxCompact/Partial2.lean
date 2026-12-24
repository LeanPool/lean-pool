/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Partial2

Kepler.Nli.Engines.OxCompact.Partial2 — Pure-Mathlib `coord`, `partial1`, `partial2`,
chain/product rules, and 2nd-order Lagrange Taylor identity `taylorN_exact_point`.

Shared zero-`Taylor*` calculus foundation for `LpCompact.FlatCoreSound` and
`RestCompact.Flat56Sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact.Partial2

open Filter
open scoped Topology BigOperators


/-- The real coordinate projection selected by its finite index. -/
noncomputable def coord {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

/-- First derivative in the selected coordinate direction. -/
noncomputable def partial1 {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (coord i)

/-- Second coordinate derivative obtained by differentiating a first partial derivative. -/
noncomputable def partial2 {n : ℕ} (j i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ (fun y => partial1 i f y) x (coord j)

theorem contDiffAt_partial1 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    ContDiffAt ℝ 1 (fun y => partial1 i f y) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem differentiableAt_partial1 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    DifferentiableAt ℝ (fun y => partial1 i f y) x :=
  (contDiffAt_partial1 hf i).differentiableAt one_ne_zero

theorem partial2_eq_fderiv_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j i : Fin n) :
    partial2 j i f x = fderiv ℝ (fderiv ℝ f) x (coord j) (coord i) := by
  have hc : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := fderiv_clm_apply hc (differentiableAt_const (c := coord i))
  have happ := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (coord j)) h
  simpa only [partial2, partial1, fderiv_const_apply, Pi.zero_apply, zero_apply, map_zero,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.flip_apply, zero_add] using happ

theorem partial2_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j i : Fin n) :
    partial2 j i f x = partial2 i j f x := by
  rw [partial2_eq_fderiv_fderiv hf, partial2_eq_fderiv_fderiv hf]
  exact hf.isSymmSndFDerivAt (by simp) (coord j) (coord i)

theorem partial1_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (i : Fin n) :
    partial1 i (fun y => f y + g y) x = partial1 i f x + partial1 i g x := by
  unfold partial1
  rw [fderiv_fun_add (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)]
  rfl

theorem partial1_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (i : Fin n) :
    partial1 i (fun y => f y - g y) x = partial1 i f x - partial1 i g x := by
  unfold partial1
  rw [fderiv_fun_sub (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)]
  rfl

theorem partial1_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (i : Fin n) :
    partial1 i (fun y => f y * g y) x = f x * partial1 i g x + g x * partial1 i f x := by
  unfold partial1
  rw [fderiv_fun_mul (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)]
  simp only [add_apply, smul_apply, smul_eq_mul]

theorem partial1_comp {n : ℕ} {u : ℝ → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : ContDiffAt ℝ 1 u (f x)) (hf : ContDiffAt ℝ 1 f x) (i : Fin n) :
    partial1 i (u ∘ f) x = deriv u (f x) * partial1 i f x := by
  unfold partial1
  rw [fderiv_comp x (hu.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]

theorem partial2_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (j i : Fin n) :
    partial2 j i (fun y => f y + g y) x = partial2 j i f x + partial2 j i g x := by
  have he : (fun y => partial1 i (fun z => f z + g z) y) =ᶠ[𝓝 x]
      (fun y => partial1 i f y + partial1 i g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact partial1_add (hyf.of_le (by norm_num)) (hyg.of_le (by norm_num)) i
  unfold partial2
  rw [he.fderiv_eq, fderiv_fun_add (differentiableAt_partial1 hf i) (differentiableAt_partial1 hg
    i)]
  rfl

theorem partial2_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (j i : Fin n) :
    partial2 j i (fun y => f y - g y) x = partial2 j i f x - partial2 j i g x := by
  have he : (fun y => partial1 i (fun z => f z - g z) y) =ᶠ[𝓝 x]
      (fun y => partial1 i f y - partial1 i g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact partial1_sub (hyf.of_le (by norm_num)) (hyg.of_le (by norm_num)) i
  unfold partial2
  rw [he.fderiv_eq, fderiv_fun_sub (differentiableAt_partial1 hf i) (differentiableAt_partial1 hg
    i)]
  rfl

theorem partial2_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (j i : Fin n) :
    partial2 j i (fun y => f y * g y) x =
      (f x * partial2 j i g x + partial1 i g x * partial1 j f x) +
        (g x * partial2 j i f x + partial1 i f x * partial1 j g x) := by
  have he : (fun y => partial1 i (fun z => f z * g z) y) =ᶠ[𝓝 x]
      (fun y => f y * partial1 i g y + g y * partial1 i f y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact partial1_mul (hyf.of_le (by norm_num)) (hyg.of_le (by norm_num)) i
  have hdf : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hdfi : DifferentiableAt ℝ (fun y => partial1 i f y) x := differentiableAt_partial1 hf i
  have hdgi : DifferentiableAt ℝ (fun y => partial1 i g y) x := differentiableAt_partial1 hg i
  have hder := (hdf.hasFDerivAt.mul hdgi.hasFDerivAt).add (hdg.hasFDerivAt.mul hdfi.hasFDerivAt)
  change HasFDerivAt (fun y => f y * partial1 i g y + g y * partial1 i f y)
    (f x • fderiv ℝ (fun y => partial1 i g y) x + partial1 i g x • fderiv ℝ f x +
      (g x • fderiv ℝ (fun y => partial1 i f y) x + partial1 i f x • fderiv ℝ g x)) x at hder
  unfold partial2
  rw [he.fderiv_eq, hder.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rfl

theorem partial2_comp {n : ℕ} {u : ℝ → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : ContDiffAt ℝ 2 u (f x)) (hf : ContDiffAt ℝ 2 f x) (j i : Fin n) :
    partial2 j i (u ∘ f) x =
      (deriv (deriv u) (f x) * partial1 j f x) * partial1 i f x +
        deriv u (f x) * partial2 j i f x := by
  have he : (fun y => partial1 i (u ∘ f) y) =ᶠ[𝓝 x]
      (fun y => deriv u (f y) * partial1 i f y) := by
    filter_upwards [hf.continuousAt (hu.eventually (by norm_num)),
      hf.eventually (by norm_num)] with y hyu hyf
    change ContDiffAt ℝ 2 u (f y) at hyu
    exact partial1_comp (hyu.of_le (by norm_num)) (hyf.of_le (by norm_num)) i
  have hdu : DifferentiableAt ℝ (fun y => deriv u (f y)) x := by
    have h1 : DifferentiableAt ℝ (deriv u) (f x) :=
      (hu.derivWithin (by norm_num)).differentiableAt one_ne_zero
    exact h1.comp x (hf.differentiableAt (by norm_num))
  have hdfi : DifferentiableAt ℝ (fun y => partial1 i f y) x := differentiableAt_partial1 hf i
  have he' : (fun y => deriv u (f y)) =ᶠ[𝓝 x] (deriv u ∘ f) :=
    Filter.Eventually.of_forall (fun _ => rfl)
  have hsecond : partial1 j (deriv u ∘ f) x = deriv (deriv u) (f x) * partial1 j f x :=
    partial1_comp (hu.derivWithin (by norm_num)) (hf.of_le (by norm_num)) j
  unfold partial2
  rw [he.fderiv_eq, fderiv_fun_mul hdu hdfi]
  change deriv u (f x) * fderiv ℝ (fun y => partial1 i f y) x (coord j) +
    partial1 i f x * fderiv ℝ (fun y => deriv u (f y)) x (coord j) = _
  rw [show fderiv ℝ (fun y => deriv u (f y)) x (coord j) =
    deriv (deriv u) (f x) * partial1 j f x by
      rw [← hsecond]
      apply congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (coord j))
      exact he'.fderiv_eq]
  ring

theorem clm_apply_eq_sum_coordN {n : Nat} (L : (Fin n → ℝ) →L[ℝ] ℝ) (h : Fin n → ℝ) :
    L h = ∑ i, h i * L (coord i) := by
  have hdecomp : h = ∑ i, h i • coord i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, coord, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have hjb : ¬ (j = b) := fun hj => hb hj.symm
      simp only [hjb, ite_false, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]

theorem taylorN_exact_point {n : Nat} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {c : Fin n → ℝ}
    (hc : c ∈ D)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hC2 : ∀ x ∈ D, ContDiffAt ℝ 2 f x)
    {x : Fin n → ℝ} (hx : x ∈ D) :
    ∃ ξ ∈ D,
      f x = f c + (∑ i, (x i - c i) * partial1 i f c) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, (x i - c i) * (x j - c j) * partial2 j i f ξ := by
  set h : Fin n → ℝ := fun i => x i - c i with hh
  set γ : ℝ → (Fin n → ℝ) := fun t i => c i + t * h i with hγ
  set G : ℝ → ℝ := fun t => f (γ t) with hG
  have hγ0 : γ 0 = c := by funext i; simp [hγ]
  have hγ1 : γ 1 = x := by funext i; simp only [hγ, one_mul, hh]; ring
  have hγγ : γ = fun t => c + t • h := by funext t i; simp [hγ, Pi.add_apply, Pi.smul_apply]
  have hγderiv : ∀ t, HasDerivAt γ h t := by
    intro t; rw [hγγ]
    have h1 : HasDerivAt (fun t : ℝ => t • h) ((1 : ℝ) • h) t := (hasDerivAt_id t).smul_const h
    exact (h1.const_add c).congr_deriv (by simp)
  have hγmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := fun t ht => hconv x hx t ht
  have hG2 : ContDiffOn ℝ 2 G (Set.Icc (0 : ℝ) 1) := by
    have hf2 : ContDiffOn ℝ 2 f D := fun y hy => (hC2 y hy).contDiffWithinAt
    have hγ2 : ContDiffOn ℝ 2 γ (Set.Icc (0 : ℝ) 1) := by
      rw [hγγ]; exact contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)
    exact hf2.comp hγ2 hγmem
  have hG1 : ∀ t, γ t ∈ D → HasDerivAt G (∑ i, h i * partial1 i f (γ t)) t := by
    intro t hmem
    have hfD : DifferentiableAt ℝ f (γ t) := (hC2 (γ t) hmem).differentiableAt (by norm_num)
    have hG' : HasDerivAt G (fderiv ℝ f (γ t) h) t := hfD.hasFDerivAt.comp_hasDerivAt t (hγderiv t)
    have hexp : fderiv ℝ f (γ t) h = ∑ i, h i * partial1 i f (γ t) :=
      clm_apply_eq_sum_coordN (fderiv ℝ f (γ t)) h
    simpa [hexp] using hG'
  have hG1c : ContDiffOn ℝ 1 G (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]; exact hG2.of_le (by norm_num)
  have hGd : DifferentiableOn ℝ (iteratedDerivWithin 1 G (Set.uIcc (0 : ℝ) 1))
      (Set.uIoo (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hG2.differentiableOn_iteratedDerivWithin (m := 1)
      (by norm_num) (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))).mono Set.Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, hLag⟩ :=
    taylor_mean_remainder_lagrange (f := G) (x := 1) (x₀ := 0) (n := 1) (by norm_num) hG1c hGd
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hLag
  have hξmem : ξ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hξ; exact hξ
  have hset : Set.Icc (0 : ℝ) 1 =ᶠ[𝓝[{(0 : ℝ)}ᶜ] 0] Set.Ici 0 := by
    have hmem' : Set.Iio (1 : ℝ) ∈ 𝓝[{(0 : ℝ)}ᶜ] (0 : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num))
    filter_upwards [hmem'] with y hy
    exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt (Set.mem_Iio.mp hy)⟩⟩
  have hd0 : deriv G 0 = ∑ i, h i * partial1 i f c := by
    have h := (hG1 0 (by rw [hγ0]; exact hc)).deriv; rw [hγ0] at h; exact h
  have hdw : derivWithin G (Set.Icc (0 : ℝ) 1) 0 = deriv G 0 := by
    rw [derivWithin_congr_set' 0 hset]
    have h := ((hG1 0 (by rw [hγ0]; exact hc)).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici 0)
    rw [hγ0] at h; exact h.trans hd0.symm
  have htw : taylorWithinEval G 1 (Set.Icc (0 : ℝ) 1) 0 1 = G 0 + deriv G 0 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    have h1 : iteratedDerivWithin (0 + 1) G (Set.Icc (0 : ℝ) 1) 0 = deriv G 0 := by
      rw [iteratedDerivWithin_one, hdw]
    rw [h1]; norm_num
  have hξcont : ∀ᶠ t in 𝓝 ξ, ContDiffAt ℝ 2 G t := by
    filter_upwards [isOpen_Ioo.mem_nhds hξmem] with t ht
    exact (hC2 (γ t) (hγmem t (Set.Ioo_subset_Icc_self ht))).comp t (by rw [hγγ]; fun_prop)
  have hsec : iteratedDerivWithin 2 G (Set.Icc (0 : ℝ) 1) ξ = deriv (deriv G) ξ := by
    have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hξcont.self_of_nhds (Set.Ioo_subset_Icc_self hξmem),
        iteratedDeriv_eq_iterate]; rfl
  have hTaylor : G 1 = G 0 + deriv G 0 + deriv (deriv G) ξ / 2 := by
    rw [htw, hsec] at hLag; norm_num at hLag; linarith
  have hd2 : deriv (deriv G) ξ = ∑ i, ∑ j, h i * h j * partial2 j i f (γ ξ) := by
    have hev : deriv G =ᶠ[𝓝 ξ] fun t => ∑ i, h i * partial1 i f (γ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hξmem] with t ht
      exact (hG1 t (hγmem t (Set.Ioo_subset_Icc_self ht))).deriv
    rw [hev.deriv_eq]
    have hmem : γ ξ ∈ D := hγmem ξ (Set.Ioo_subset_Icc_self hξmem)
    have hstep : ∀ i, HasDerivAt (fun t => h i * partial1 i f (γ t))
        (h i * ∑ j, h j * partial2 j i f (γ ξ)) ξ := by
      intro i
      have hfD : DifferentiableAt ℝ (fun y => partial1 i f y) (γ ξ) :=
        differentiableAt_partial1 (hC2 (γ ξ) hmem) i
      have hd : HasDerivAt (fun t => partial1 i f (γ t))
          (fderiv ℝ (fun y => partial1 i f y) (γ ξ) h) ξ :=
        hfD.hasFDerivAt.comp_hasDerivAt ξ (hγderiv ξ)
      have hexp : fderiv ℝ (fun y => partial1 i f y) (γ ξ) h = ∑ j, h j * partial2 j i f (γ ξ) :=
        clm_apply_eq_sum_coordN (fderiv ℝ (fun y => partial1 i f y) (γ ξ)) h
      rw [hexp] at hd; exact hd.const_mul (h i)
    have hfun : (fun t => ∑ i, h i * partial1 i f (γ t)) = ∑ i, (fun t => h i * partial1 i f (γ t))
      := by
      funext t; simp [Finset.sum_apply]
    have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ => hstep i)
    rw [hfun, hsum.deriv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  refine ⟨γ ξ, hγmem ξ (Set.Ioo_subset_Icc_self hξmem), ?_⟩
  have hG0 : G 0 = f c := by simp only [hG, hγ0]
  have hG1' : G 1 = f x := by simp only [hG, hγ1]
  rw [← hG1', hTaylor, hG0, hd0, hd2]; ring

end Kepler.Nli.Engines.OxCompact.Partial2
