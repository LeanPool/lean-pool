/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Detect
public import LeanPool.OrdinaryChowla.Paths.Form
public import LeanPool.OrdinaryChowla.Paths.Prune
public import LeanPool.OrdinaryChowla.Paths.Stable
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt

/-! # Polynomial dependence on the input density

For a cutoff σ ≥ A dᵏ the graph gives a path lower bound of order
d^(24 + 8k), and the common error budget may be taken of order
d^(48 + 16k). Constants here are independent of d, σ and the graph.
-/

@[expose] public section
noncomputable section

/-! ## A normalized eigenbasis for finite kernels -/

section

open Finset Matrix
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α] {w : ℝ} {T : α → α → ℝ}

omit [DecidableEq α] in
theorem basis_scale {f g : α → ℝ} (hw : 0 < w) :
    w * (∑ x, f x / Real.sqrt w * (g x / Real.sqrt w)) = ∑ x, f x * g x := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt hw.le, mul_div_cancel₀ _ hw.ne']

/-- Rescale the columns of the orthogonal matrix of the real symmetric
matrix with entries wT(x,y). -/
def frameOfSymmetric (hw : 0 < w) (hs : ∀ x y, T x y = T y x) : Frame w T := by
  let A : Matrix α α ℝ := Matrix.of (fun x y => w * T x y)
  have hA : A.IsHermitian := by
    apply Matrix.ext
    intro x y
    simp [A, hs y x]
  let U := hA.eigenvectorUnitary
  let u : α → α → ℝ := fun i x => (U : Matrix α α ℝ) x i
  refine ⟨fun i x => u i x / Real.sqrt w, hA.eigenvalues, ?_, ?_, ?_⟩
  · intro i j
    unfold dot avg
    rw [basis_scale hw]
    have h := congrArg (fun A : Matrix α α ℝ => A i j) (Unitary.coe_star_mul_self U)
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using h
  · intro i j
    rw [basis_scale hw (f := fun k => u k i) (g := fun k => u k j)]
    have h := congrArg (fun A : Matrix α α ℝ => A i j) (Unitary.coe_mul_star_self U)
    change ((U : Matrix α α ℝ) * star (U : Matrix α α ℝ)) i j = (1 : Matrix α α ℝ) i j at h
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using h
  · intro i x
    have he : (∑ y, w * T x y * u i y) = hA.eigenvalues i * u i x :=
      congrFun (hA.mulVec_eigenvectorBasis i) x
    unfold step avg
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, ← mul_assoc, he]

end Chowla.Paths

end

/-! ## The four-step path lemma for the original graph

The retained high-degree set is used as the set of permitted endpoints.
Intermediate vertices can run over the original graph, since the later
layer restriction controls exactly the paths that leave the selected layers.
-/

section

open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {T : α → α → ℝ} {w d C ε r κ σ v h : ℝ}

theorem edges_two_rect (h : Bounds w T) (s t : Finset α) :
    edges w (two w T) s t = avg w univ (fun z => deg w T z s * deg w T z t) := by
  unfold edges
  simp_rw [deg_two h]
  unfold step
  rw [avg_comm w s univ (fun x z => T x z * deg w T z t)]
  exact avg_congr fun z _ => (avg_congr fun x _ =>
    congrArg (· * deg w T z t) (h.symm x z)).trans (avg_mul _ _ _ _)

theorem two_mass_lower (ht : Bounds w T) (hm : 0 < mass w (univ : Finset α))
    {A : Finset α} (hd : 0 ≤ d)
    (he : 2 * d * mass w (univ : Finset α) ≤ edges w T A A) :
    4 * d ^ 2 * mass w (univ : Finset α) ≤ edges w (two w T) A A := by
  have he' := he.trans (ht.edges_mono (subset_univ A) (Subset.refl _))
  have hs := pow_le_pow_left₀ (mul_nonneg (by positivity) hm.le) he' 2
  have hc := hs.trans (avg_sq_le w univ (fun x => deg w T x A))
  rw [edges_two_rect ht]
  simp only [sq] at hc
  exact le_of_mul_le_mul_left (by linarith) hm

theorem dense_endpoint (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm : 0 < mass w (univ : Finset α)) (hd : 0 < d) (he : ε ≤ d)
    (hr : r ^ 2 ≤ d ^ 2)
    (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ) :
    ∃ A : Finset α, d ^ 3 / C ≤ edges w (two w T) A A - r ^ 2 * mass w A ∧
      ∀ x ∈ A, d ≤ deg w T x A := by
  obtain ⟨A, _, hA, hdeg⟩ := prune ht hw hd.le univ
  have hm' : d ≤ C * mass w (univ : Finset α) := by
    apply le_of_mul_le_mul_right _ hm
    linarith [hcomp.square ht.hw univ, mul_le_mul_of_nonneg_right he hm.le, mul_pos hd hm]
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hcomp.Cpos
  have hl : d ^ 3 / C ≤ d ^ 2 * mass w (univ : Finset α) := by
    rw [div_le_iff₀ hC]
    linarith [mul_le_mul_of_nonneg_left hm' (sq_nonneg d)]
  have hl' := two_mass_lower (A := A) ht hm hd.le (by linarith [mul_pos hd hm])
  refine ⟨A, ?_, hdeg⟩
  have hr' := mul_le_mul hr (mass_mono ht.hw (subset_univ A)) (mass_nonneg ht.hw _) (sq_nonneg _)
  linarith [mul_nonneg (sq_nonneg d) hm.le]

/-- Explicit forms of the two thresholds in the path lemma. The first is
independent of the test-set threshold σ. -/
def kappa (C d : ℝ) := (d ^ 3 / C) ^ 2 / (8 * (2 + 4 * C) ^ 2)

/-- Threshold for detecting sufficiently many pairs at density `σ`. -/
def pairThreshold (κ σ : ℝ) := κ * σ ^ 2 / 100

/-- Lower threshold for the path contribution from the detected pairs. -/
def pathThreshold (κ σ : ℝ) := (κ * pairThreshold κ σ * σ ^ 2 / 8) ^ 2 / 2

theorem kappa_pos (hc : 0 < C) (hd : 0 < d) : 0 < kappa C d := by
  unfold kappa; positivity

theorem pairThreshold_pos (hk : 0 < κ) (hs : 0 < σ) : 0 < pairThreshold κ σ := by
  unfold pairThreshold; positivity

theorem pathThreshold_pos (hk : 0 < κ) (hs : 0 < σ) : 0 < pathThreshold κ σ := by
  unfold pathThreshold
  have := pairThreshold_pos hk hs
  positivity

theorem kappa_eq (hc : 0 < C) (d : ℝ) :
    (4 * kappa C d + 4 * kappa C d) * (2 + 4 * C) ^ 2 = (d ^ 3 / C) ^ 2 := by
  unfold kappa
  have hp : 8 * (2 + 4 * C) ^ 2 ≠ 0 := by positivity
  linarith [div_mul_cancel₀ ((d ^ 3 / C) ^ 2) hp]

/-- A.25. Every vertex of the returned set also has degree at least d.
Taking d = δ/8 gives the density normalization of the manuscript. -/
theorem four_step (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm0 : 0 < mass w (univ : Finset α)) (hm : mass w (univ : Finset α) ≤ 2)
    (hd : 0 < d) (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ)
    (hr : 0 < r) (hrd : r ^ 2 ≤ d ^ 2) (he : ε ≤ d)
    (he₁ : 2 * ε ≤ r ^ 2) (he₂ : 8 * C * ε ≤ r ^ 4) (hs : 0 < σ)
    (he₃ : 64 * C * r ^ 2 ≤ kappa C d * pairThreshold (kappa C d) σ * σ ^ 2) :
    ∃ U : Finset α, kappa C d ≤ mass w U ∧ (∀ x ∈ U, d ≤ deg w T x univ) ∧
      PathBound w T U σ (pathThreshold (kappa C d) σ) := by
  classical
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hcomp.Cpos
  have hk := kappa_pos hc hd
  obtain ⟨A, hA, hdeg⟩ := dense_endpoint ht hw hcomp hm0 hd he hrd hdens
  let F := frameOfSymmetric hw ht.symm
  have hvs : 100 * pairThreshold (kappa C d) σ ≤ kappa C d * σ ^ 2 := by
    unfold pairThreshold; linarith
  obtain ⟨U, hU, hU', hp⟩ := F.paths ht hcomp hm A hr he₁ he₂ (by positivity) hA
    hk hk.le (kappa_eq hc d).le hs (pairThreshold_pos hk hs).le hvs he₃
  exact ⟨U, hU', fun x hx => (hdeg x (hU hx)).trans (ht.deg_mono x (subset_univ A)), hp⟩

end Chowla.Paths

end

/-! ## Finite construction of the subgraph for polynomial and central lifting -/

section

open Finset
namespace Chowla.Paths

/-- The pruning threshold between the two distinguished sides. -/
def side (C d : ℝ) := d * kappa C d / 100

/-- Normalized four-step path bound. -/
def beta (C d σ : ℝ) := pathThreshold (kappa C d) σ

/-- The threshold for each successive layer. -/
def floorDeg (C d σ : ℝ) := min (side C d) (beta C d σ / 1000)

/-- The upper endpoint of the small region in the prefix argument. -/
def width (C d σ : ℝ) := floorDeg C d σ / (8 * C)

/-- Numerical input to the finite construction. -/
structure Admissible (w C ε d σ r B : ℝ) : Prop where
  dpos : 0 < d
  sigpos : 0 < σ
  rpos : 0 < r
  small : r ^ 2 ≤ d ^ 2
  base : ε ≤ d
  noise : 2 * ε ≤ r ^ 2
  trace : 8 * C * ε ≤ r ^ 4
  cutError : 64 * C * r ^ 2 ≤ kappa C d * pairThreshold (kappa C d) σ * σ ^ 2
  atom : w ≤ width C d σ
  pruneNoise : 8 * ε ≤ floorDeg C d σ
  cap : 8 * B ≤ floorDeg C d σ * width C d σ
  loss : B ≤ floorDeg C d σ

variable {w C ε d σ r B : ℝ}

theorem side_pos (hc : 0 < C) (hd : 0 < d) : 0 < side C d :=
  div_pos (mul_pos hd (kappa_pos hc hd)) (by norm_num)

theorem beta_pos (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) : 0 < beta C d σ :=
  pathThreshold_pos (kappa_pos hc hd) hs

theorem floorDeg_pos (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) :
    0 < floorDeg C d σ :=
  lt_min (side_pos hc hd) (div_pos (beta_pos hc hd hs) (by norm_num))

theorem width_mul (hc : 0 < C) (d σ : ℝ) : 8 * C * width C d σ = floorDeg C d σ := by
  exact mul_div_cancel₀ _ (by positivity : 8 * C ≠ 0)

theorem floorDeg_beta (C d σ : ℝ) : 1000 * floorDeg C d σ ≤ beta C d σ := by
  have h : floorDeg C d σ ≤ beta C d σ / 1000 := min_le_right _ _
  linarith

theorem Admissible.budget (h : Admissible w C ε d σ r B) (hc : 0 < C) :
    Budget w C ε (floorDeg C d σ) (width C d σ) B := by
  have hd := floorDeg_pos hc h.dpos h.sigpos
  have hw : 0 < width C d σ := div_pos hd (by positivity)
  exact ⟨hd, hw.le, h.atom, (width_mul hc d σ).le, h.pruneNoise, h.cap⟩

/-- A.25–A.26. Build all distinguished sets and the fixed induced graph
before any external deletions. Stable.iterate accepts adaptive choices of
the subsequent subgraphs, with the single total budget B. -/
theorem prepare {α : Type*} [Fintype α] [DecidableEq α] {T : α → α → ℝ}
    (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm0 : 0 < mass w (univ : Finset α)) (hm : mass w (univ : Finset α) ≤ 2)
    (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ)
    (hs : Admissible w C ε d σ r B) :
    ∃ U W : Finset α, let V := layer w T (floorDeg C d σ) (U ∪ W)
      Stable w C ε (side C d) (floorDeg C d σ) (width C d σ) B σ (beta C d σ)
        (cut T (V 4)) U W V := by
  obtain ⟨A, ha, hdeg, hpaths⟩ := four_step ht hw hcomp hm0 hm hs.dpos hdens
    hs.rpos hs.small hs.base hs.noise hs.trace hs.sigpos hs.cutError
  have hc : 0 < C := zero_lt_one.trans_le hcomp.Cpos
  have ht0 := side_pos hc hs.dpos
  have hsmall : 5 * side C d ≤ d * kappa C d := by unfold side at ht0 ⊢; linarith
  obtain ⟨U, hU, W, _, hu, hw', huw, hwu⟩ := bipartite ht hw hm hs.dpos.le ht0.le ha hdeg hsmall
  have hp : PathBound w T U σ (beta C d σ) :=
    fun s hs' t ht' => hpaths s (hs'.trans hU) t (ht'.trans hU)
  have hb := hs.budget hc
  have hdb : 32 * floorDeg C d σ ≤ beta C d σ := by
    linarith [floorDeg_beta C d σ, hb.dpos]
  have hdt : floorDeg C d σ ≤ side C d := min_le_left _ _
  refine ⟨U, W, build_design ht hm hb.dpos hdt hdb hu hw' huw hwu hp,
    hcomp.mono (cut_le ht _), hb, ?_⟩
  linarith [hb.small hcomp.Cpos, hb.dpos, hs.loss, floorDeg_beta C d σ]

end Chowla.Paths

end

namespace Chowla.Paths

/-- The density and lower bound on the two test-set masses. -/
structure Range (A : ℝ) (k : ℕ) (d σ : ℝ) : Prop where
  dpos : 0 < d
  dle : d ≤ 1
  sig : A * d ^ k ≤ σ

/-- A uniform lower bound, indexed by its exponent in d. -/
def PowerBound (A : ℝ) (k n : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ d σ, Range A k d σ → a * d ^ n ≤ f d σ

namespace PowerBound

variable {A : ℝ} {k m n : ℕ} {f g : ℝ → ℝ → ℝ}

theorem nonneg (h : PowerBound A k n f) {d σ : ℝ} (hR : Range A k d σ) :
    0 ≤ f d σ := by
  obtain ⟨a, ha, h⟩ := h
  exact (mul_nonneg ha.le (pow_nonneg hR.dpos.le _)).trans (h _ _ hR)

theorem base (A : ℝ) (k : ℕ) : PowerBound A k 1 (fun d _ => d) :=
  ⟨1, zero_lt_one, fun d _ _ => by simp⟩

theorem sigma (hA : 0 < A) (k : ℕ) : PowerBound A k k (fun _ σ => σ) :=
  ⟨A, hA, fun _ _ hR => hR.sig⟩

theorem weaken {m : ℕ} (h : PowerBound A k n f) (hn : n ≤ m) :
    PowerBound A k m f := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, ?_⟩
  intro d σ hR
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR.dpos.le hR.dle hn) ha.le).trans
    (h d σ hR)

theorem mul (hf : PowerBound A k m f) (hg : PowerBound A k n g) :
    PowerBound A k (m + n) (fun d σ => f d σ * g d σ) := by
  obtain ⟨a, ha, h₁⟩ := hf
  obtain ⟨b, hb, h₂⟩ := hg
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  intro d σ hR
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h₁ d σ hR) (h₂ d σ hR) (mul_nonneg hb.le (pow_nonneg hR.dpos.le n))
    ((mul_nonneg ha.le (pow_nonneg hR.dpos.le m)).trans (h₁ d σ hR))

theorem pow (hf : PowerBound A k m f) (n : ℕ) :
    PowerBound A k (m * n) (fun d σ => f d σ ^ n) := by
  obtain ⟨a, ha, h⟩ := hf
  refine ⟨a ^ n, pow_pos ha n, ?_⟩
  intro d σ hR
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha.le (pow_nonneg hR.dpos.le _)) (h d σ hR) _

theorem div (hf : PowerBound A k m f) {b : ℝ} (hb : 0 < b) :
    PowerBound A k m (fun d σ => f d σ / b) := by
  obtain ⟨a, ha, h⟩ := hf
  refine ⟨a / b, div_pos ha hb, ?_⟩
  intro d σ hR
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h d σ hR) hb.le

theorem min (hf : PowerBound A k n f) (hg : PowerBound A k n g) :
    PowerBound A k n (fun d σ => Min.min (f d σ) (g d σ)) := by
  obtain ⟨a, ha, h₁⟩ := hf
  obtain ⟨b, hb, h₂⟩ := hg
  refine ⟨Min.min a b, lt_min ha hb, ?_⟩
  intro d σ hR
  have hp := pow_nonneg hR.dpos.le n
  exact le_min ((mul_le_mul_of_nonneg_right (min_le_left a b) hp).trans (h₁ d σ hR))
    ((mul_le_mul_of_nonneg_right (min_le_right a b) hp).trans (h₂ d σ hR))

theorem cast (hf : PowerBound A k m f) (he : m = n) : PowerBound A k n f := he ▸ hf

end PowerBound

variable {A C : ℝ} {k : ℕ}

theorem bound_kappa (A : ℝ) (k : ℕ) (hc : 0 < C) :
    PowerBound A k 6 (fun d _ => kappa C d) :=
  ((((PowerBound.base A k).pow 3).div hc).pow 2).div
    (show 0 < 8 * (2 + 4 * C) ^ 2 by positivity)

theorem bound_side (A : ℝ) (k : ℕ) (hc : 0 < C) :
    PowerBound A k 7 (fun d _ => side C d) :=
  ((PowerBound.base A k).mul (bound_kappa A k hc)).div (show (0 : ℝ) < 100 by norm_num)

/-- Reachability scale determined by the kernel bound and the starting density. -/
def reachScale (C d σ : ℝ) := kappa C d * pairThreshold (kappa C d) σ * σ ^ 2

theorem bound_reach (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (12 + 4 * k) (reachScale C) := by
  have hk := bound_kappa A k hc
  have hs := (PowerBound.sigma hA k).pow 2
  exact ((hk.mul ((hk.mul hs).div (show (0 : ℝ) < 100 by norm_num))).mul hs).cast (by ring)

theorem bound_beta (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8 * k) (beta C) :=
  ((((bound_reach hA k hc).div (show (0 : ℝ) < 8 by norm_num)).pow 2).div
    (show (0 : ℝ) < 2 by norm_num)).cast (by ring)

theorem bound_floorDeg (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8 * k) (floorDeg C) :=
  ((bound_side A k hc).weaken (show 7 ≤ 24 + 8 * k by omega)).min
    ((bound_beta hA k hc).div (show (0 : ℝ) < 1000 by norm_num))

theorem bound_width (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8 * k) (width C) :=
  (bound_floorDeg hA k hc).div (show 0 < 8 * C by positivity)

/-- A simultaneous lower bound for every density-dependent budget. -/
def capacity (C d σ : ℝ) :=
  min (d ^ 2)
    (min (reachScale C d σ / (64 * C))
      (min (width C d σ)
        (min (floorDeg C d σ / 8) (floorDeg C d σ * width C d σ / 8))))

theorem bound_capacity (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (48 + 16 * k) (capacity C) := by
  have hf := bound_floorDeg hA k hc
  have hw := bound_width hA k hc
  have h₈ : (0 : ℝ) < 8 := by norm_num
  have hd := ((PowerBound.base A k).pow 2).weaken (show 1 * 2 ≤ 48 + 16 * k by omega)
  have hr := ((bound_reach hA k hc).div (show 0 < 64 * C by positivity)).weaken
    (show 12 + 4 * k ≤ 48 + 16 * k by omega)
  have hn : 24 + 8 * k ≤ 48 + 16 * k := by omega
  have he := (((hf.mul hw).div h₈).cast
    (show (24 + 8 * k) + (24 + 8 * k) = 48 + 16 * k by ring))
  exact hd.min (hr.min ((hw.weaken hn).min (((hf.div h₈).weaken hn).min he)))

end Chowla.Paths
