/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import LeanPool.SetsOfUniqueness.Wiener
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Pseudofunctions, the action of the Wiener algebra, supports (PROOF.md, 1.4 and 1.6)

A pseudofunction `S` is a family of coefficients `S n`, `n ∈ ℤ`, that tends to `0`; it stands for
the series `∑ S(n) exp (i n x)`. The Wiener algebra acts on it by formal multiplication,
`(f • S)(n) = ∑ f̂(k) S(n - k)`, and `pair f S = ⟨f, S⟩ = (f • S)(0)` is the duality between the two
spaces. `SuppIn T F` says that `T` is supported in `F`: every `f` that vanishes near `F` annihilates
`T`. The file proves the module laws and the rules for supports.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set
open scoped ZeroAtInfty

/-- Pseudofunctions: series whose coefficients tend to `0`, with the supremum norm. This is a type
of its own and not an abbreviation: with `abbrev` the instance paths of `C₀(ℤ, ℂ)` make
`rw [mul_smul, h, smul_zero]` fail (tested with Lean 4.35.0). -/
def PF : Type := C₀(ℤ, ℂ)

noncomputable instance : NormedAddCommGroup PF := inferInstanceAs (NormedAddCommGroup C₀(ℤ, ℂ))
noncomputable instance : NormedSpace ℂ PF := inferInstanceAs (NormedSpace ℂ C₀(ℤ, ℂ))
instance : CompleteSpace PF := inferInstanceAs (CompleteSpace C₀(ℤ, ℂ))
instance : FunLike PF ℤ ℂ := inferInstanceAs (FunLike C₀(ℤ, ℂ) ℤ ℂ)

/-- Every coefficient is at most the norm: `|S(n)| ≤ ‖S‖`. -/
theorem norm_apply_le (S : PF) (n : ℤ) : ‖S n‖ ≤ ‖S‖ :=
  (ZeroAtInftyContinuousMap.toBCF (show C₀(ℤ, ℂ) from S)).norm_coe_le_norm n

/-- The coefficients of a pseudofunction tend to `0`. -/
theorem tendsto_cofinite (S : PF) : Tendsto (fun n : ℤ => S n) cofinite (𝓝 0) := by
  have h := (show C₀(ℤ, ℂ) from S).zero_at_infty'
  rw [cocompact_eq_cofinite] at h; exact h

/-- If all coefficients are at most `C` in absolute value, the norm is at most `C`. -/
theorem norm_le_of_apply {S : PF} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖S n‖ ≤ C) : ‖S‖ ≤ C := by
  change ‖ZeroAtInftyContinuousMap.toBCF (show C₀(ℤ, ℂ) from S)‖ ≤ _
  exact (BoundedContinuousFunction.norm_le hC).mpr h

/-- The convolution series `∑_k f̂(k) S(n - k)` converges. -/
theorem summable_conv (f : Wiener) (S : PF) (n : ℤ) :
    Summable fun k : ℤ => coeff f k * S (n - k) := by
  refine Summable.of_norm_bounded ((summable_norm_coeff f).mul_right ‖S‖) fun k => ?_
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_apply_le S _) (norm_nonneg _)

/-- The convolution `n ↦ ∑_k f̂(k) S(n - k)` tends to `0` at infinity. -/
theorem act_zero_at_infty (f : Wiener) (S : PF) :
    Tendsto (fun n : ℤ => ∑' k, coeff f k * S (n - k)) (cocompact ℤ) (𝓝 0) := by
  rw [cocompact_eq_cofinite]
  have : (0 : ℂ) = ∑' k : ℤ, (0 : ℂ) := by simp
  rw [this]
  refine tendsto_tsum_of_dominated_convergence ((summable_norm_coeff f).mul_right ‖S‖) (fun k => ?_)
    (Eventually.of_forall fun n k => ?_)
  · have h1 : Tendsto (fun n : ℤ => S (n - k)) cofinite (𝓝 0) :=
      (tendsto_cofinite S).comp (sub_left_injective).tendsto_cofinite
    simpa using h1.const_mul (coeff f k)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_apply_le S _) (norm_nonneg _)

/-- The product of a function of the Wiener algebra and a pseudofunction: its `n`-th coefficient is
`∑_k f̂(k) S(n - k)`. -/
noncomputable def act (f : Wiener) (S : PF) : PF :=
  show C₀(ℤ, ℂ) from
    { toFun := fun n => ∑' k, coeff f k * S (n - k)
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by exact act_zero_at_infty f S }

/-- The `n`-th coefficient of `act f S` is `∑_k f̂(k) S(n - k)`. -/
theorem act_apply (f : Wiener) (S : PF) (n : ℤ) : (act f S) n = ∑' k, coeff f k * S (n - k) := rfl
/-- Two pseudofunctions with the same coefficients are equal. -/
theorem PF_ext {S T : PF} (h : ∀ n, S n = T n) : S = T := DFunLike.ext _ _ h

/-- The constant function `1` has the coefficient `1` at `0`, and `0` elsewhere. -/
theorem coeff_one (k : ℤ) : coeff 1 k = if k = 0 then 1 else 0 := by
  obtain ⟨e, -, h1, h2⟩ := exists_character 0
  have : e = 1 := ev_ext fun x => by rw [h1, ev_one]; simp
  rw [← this]; exact h2 k

/-- The function `1` acts as the identity. -/
theorem act_one (S : PF) : act 1 S = S := PF_ext fun n => by
  rw [act_apply, tsum_eq_single 0]
  · simp [coeff_one]
  · intro k hk; simp [coeff_one, hk]

/-- The coefficients of a sum of pseudofunctions are the sums of the coefficients. -/
theorem PF_add_apply (S T : PF) (n : ℤ) : (S + T) n = S n + T n := rfl
/-- The coefficients of the pseudofunction `0` are `0`. -/
theorem PF_zero_apply (n : ℤ) : (0 : PF) n = 0 := rfl
/-- The coefficients of the scalar multiple `c • S` are `c S(n)`. -/
theorem PF_smul_apply (c : ℂ) (S : PF) (n : ℤ) : (c • S) n = c * S n := rfl

/-- Every function sends the pseudofunction `0` to `0`. -/
theorem act_zero_right (f : Wiener) : act f 0 = 0 := PF_ext fun n => by
  rw [act_apply]; simp [PF_zero_apply]
/-- The action is additive in the pseudofunction. -/
theorem act_add (f : Wiener) (S T : PF) : act f (S + T) = act f S + act f T := PF_ext fun n => by
  rw [PF_add_apply, act_apply, act_apply, act_apply,
    ← (summable_conv f S n).tsum_add (summable_conv f T n)]
  simp [PF_add_apply, mul_add]
/-- The action is additive in the function. -/
theorem add_act (f g : Wiener) (S : PF) : act (f + g) S = act f S + act g S := PF_ext fun n => by
  rw [PF_add_apply, act_apply, act_apply, act_apply,
    ← (summable_conv f S n).tsum_add (summable_conv g S n)]
  simp [coeff_add, add_mul]
/-- The coefficients of the function `0` are `0`. -/
theorem coeff_zero (n : ℤ) : coeff 0 n = 0 := by
  have := coeff_smul 0 0 n; rw [zero_smul, zero_mul] at this; exact this
/-- The function `0` sends every pseudofunction to `0`. -/
theorem zero_act (S : PF) : act 0 S = 0 := PF_ext fun n => by
  rw [act_apply]; simp [PF_zero_apply, coeff_zero]
/-- Scalars can be taken out of the function: `(c f) • S = c (f • S)`. -/
theorem smul_act (c : ℂ) (f : Wiener) (S : PF) : act (c • f) S = c • act f S := PF_ext fun n => by
  rw [PF_smul_apply, act_apply, act_apply, ← tsum_mul_left]
  simp [coeff_smul, mul_assoc]

/-- The action is associative: `(f g) • S = f • (g • S)`. -/
theorem mul_act (f g : Wiener) (S : PF) : act (f * g) S = act f (act g S) := PF_ext fun n => by
  rw [act_apply, act_apply]
  have hs : Summable fun p : ℤ × ℤ => coeff f p.1 * (coeff g p.2 * S (n - p.1 - p.2)) := by
    refine Summable.of_norm_bounded
      (((summable_norm_coeff f).mul_of_nonneg (summable_norm_coeff g) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).mul_right ‖S‖) fun p => ?_
    rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_apply_le S _) (by positivity)
  have h1 : ∑' k, coeff f k * (act g S) (n - k) =
      ∑' p : ℤ × ℤ, coeff f p.1 * (coeff g p.2 * S (n - p.1 - p.2)) := by
    rw [hs.tsum_prod]
    refine tsum_congr fun k => ?_
    rw [act_apply, ← tsum_mul_left]
  rw [h1]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← e.tsum_eq]
  have hs' := (e.summable_iff
    (f := fun p : ℤ × ℤ => coeff f p.1 * (coeff g p.2 * S (n - p.1 - p.2)))).mpr hs
  have := hs'.tsum_prod
  simp only [Function.comp_def] at this
  rw [this]
  refine tsum_congr fun m => ?_
  rw [← (hasSum_coeff_mul f g m).tsum_eq, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  change _ = coeff f k * (coeff g (m - k) * S (n - k - (m - k)))
  rw [show n - k - (m - k) = n - m by ring, mul_assoc]

noncomputable instance : Module Wiener PF where
  smul := act
  one_smul := by exact act_one
  mul_smul := by exact mul_act
  smul_zero := by exact act_zero_right
  smul_add := by exact act_add
  add_smul := by exact add_act
  zero_smul := by exact zero_act

instance : IsScalarTower ℂ Wiener PF where
  smul_assoc := by exact smul_act

/-- The coefficients of `f • S` are the convolution `∑_k f̂(k) S(n - k)`. -/
theorem hasSum_smul_apply (f : Wiener) (S : PF) (n : ℤ) :
    HasSum (fun k : ℤ => coeff f k * S (n - k)) ((f • S : PF) n) := by
  exact (summable_conv f S n).hasSum

/-- The action is bounded: `‖f • S‖ ≤ ‖f‖_A ‖S‖`. -/
theorem norm_smul_le_wnorm (f : Wiener) (S : PF) : ‖f • S‖ ≤ wnorm f * ‖S‖ := by
  have h : ∀ n, ‖(f • S : PF) n‖ ≤ wnorm f * ‖S‖ := fun n => by
    rw [← (hasSum_smul_apply f S n).tsum_eq, wnorm, ← tsum_mul_right]
    refine tsum_of_norm_bounded ((summable_norm_coeff f).mul_right ‖S‖).hasSum fun k => ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_apply_le S _) (norm_nonneg _)
  change ‖ZeroAtInftyContinuousMap.toBCF (show C₀(ℤ, ℂ) from (f • S : PF))‖ ≤ _
  exact (BoundedContinuousFunction.norm_le (mul_nonneg (wnorm_nonneg f) (norm_nonneg S))).mpr h

/-- The pairing `⟨f, S⟩ = ∑ f̂(n) S(-n)`, defined as the coefficient `(f • S)(0)`. -/
noncomputable def pair (f : Wiener) (S : PF) : ℂ := (f • S) 0

/-- The pairing as a series: `⟨f, S⟩ = ∑_k f̂(k) S(-k)`. -/
theorem pair_eq (f : Wiener) (S : PF) : pair f S = ∑' k, coeff f k * S (-k) := by
  rw [pair, ← (hasSum_smul_apply f S 0).tsum_eq]; simp

/-- Pairing with the character `exp (i m x)` gives the coefficient `T(-m)`. -/
theorem pair_character (m : ℤ) (e : Wiener) (he : ∀ k : ℤ, coeff e k = if k = m then 1 else 0)
    (T : PF) :
    pair e T = T (-m) := by
  rw [pair_eq, tsum_eq_single m]
  · simp [he]
  · intro k hk; simp [he, hk]

/-- The pairing is additive in the pseudofunction. -/
theorem pair_add_right (f : Wiener) (S T : PF) : pair f (S + T) = pair f S + pair f T := by
  simp only [pair, smul_add]; rfl
/-- The pairing is homogeneous in the pseudofunction: `⟨f, c S⟩ = c ⟨f, S⟩`. -/
theorem pair_smul_right (f : Wiener) (c : ℂ) (S : PF) : pair f (c • S) = c * pair f S := by
  have : f • (c • S) = c • (f • S) := by
    have e1 : c • S = (c • (1 : Wiener)) • S := by rw [smul_assoc, one_smul]
    rw [e1, smul_smul, mul_smul_comm, mul_one, smul_assoc]
  rw [pair, this]; rfl


/-- A factor can be moved across the pairing: `⟨f, g • S⟩ = ⟨f g, S⟩`. -/
theorem pair_smul (f g : Wiener) (S : PF) : pair f (g • S) = pair (f * g) S := by
  simp only [pair, smul_smul]

/-- The two functions can be exchanged: `⟨f, g • S⟩ = ⟨g, f • S⟩`. -/
theorem pair_comm_smul (f g : Wiener) (S : PF) : pair f (g • S) = pair g (f • S) := by
  rw [pair_smul, pair_smul, mul_comm]

/-- For a fixed function `f` the pairing `S ↦ ⟨f, S⟩` is continuous. -/
theorem continuous_pair (f : Wiener) : Continuous (pair f) := by
  have h1 : ∀ S T : PF, dist (pair f S) (pair f T) ≤ wnorm f * dist S T := fun S T => by
    rw [dist_eq_norm, dist_eq_norm]
    have : pair f S - pair f T = (f • (S - T) : PF) 0 := by
      rw [smul_sub]; rfl
    rw [this]
    exact (norm_apply_le _ 0).trans (norm_smul_le_wnorm f _)
  exact (LipschitzWith.of_dist_le_mul (K := ⟨wnorm f, wnorm_nonneg f⟩) h1).continuous

/-- A pseudofunction that every function annihilates is `0`. -/
theorem eq_zero_of_pair (T : PF) (h : ∀ g : Wiener, pair g T = 0) : T = 0 := by
  exact PF_ext fun n => by
    obtain ⟨e, -, -, he⟩ := exists_character (-n)
    have := pair_character (-n) e he T
    rw [neg_neg] at this
    rw [← this, h]; rfl

/-- `T` is supported in `F`: every `f` that vanishes near `F` annihilates `T`. -/
def SuppIn (T : PF) (F : Set 𝕋) : Prop :=
  ∀ f : Wiener, (∀ᶠ x in 𝓝ˢ F, ev f x = 0) → pair f T = 0

/-- (1.6.1) A pseudofunction supported in `F` is supported in every larger set. -/
theorem SuppIn.mono {T : PF} {F F' : Set 𝕋} (h : SuppIn T F) (hF : F ⊆ F') : SuppIn T F' :=
  fun f hf => h f (hf.filter_mono (nhdsSet_mono hF))

/-- (1.6.1) Every pseudofunction is supported in the whole circle. -/
theorem suppIn_univ (T : PF) : SuppIn T univ := by
  intro f hf
  have : f = 0 := ev_ext fun x => by
    have := eventually_nhdsSet_iff_forall.mp hf x (mem_univ x)
    rw [this.self_of_nhds, ev_zero]
  rw [this, pair, zero_smul]; rfl

/-- (1.6.1) The pseudofunction `0` is supported in every set. -/
theorem suppIn_zero (F : Set 𝕋) : SuppIn 0 F := by
  intro f _
  rw [pair, smul_zero]; rfl

/-- (1.6.1) A sum of two pseudofunctions supported in `F` is supported in `F`. -/
theorem SuppIn.add {T T' : PF} {F : Set 𝕋} (h : SuppIn T F) (h' : SuppIn T' F) :
    SuppIn (T + T') F := by exact fun f hf => by rw [pair_add_right, h f hf, h' f hf, add_zero]

/-- (1.6.1) A scalar multiple of a pseudofunction supported in `F` is supported in `F`. -/
theorem SuppIn.const_smul {T : PF} {F : Set 𝕋} (h : SuppIn T F) (c : ℂ) : SuppIn (c • T) F := by
  exact
    fun f hf => by rw [pair_smul_right, h f hf, mul_zero]

/-- (1.6.2) Multiplication by a function does not enlarge the support. -/
theorem SuppIn.smul {T : PF} {F : Set 𝕋} (h : SuppIn T F) (u : Wiener) : SuppIn (u • T) F := by
  intro f hf
  rw [pair_smul]
  exact h _ (hf.mono fun x hx => by rw [ev_mul, hx, zero_mul])

/-- (1.6.3) Multiplication by a function `g` that vanishes off a closed set `K`: if `T` is supported
in `F`, then `g • T` is supported in `F ∩ K`. -/
theorem SuppIn.smul_inter {T : PF} {F K : Set 𝕋} (hK : IsClosed K) (h : SuppIn T F) (g : Wiener)
    (hg : ∀ x ∉ K, ev g x = 0) : SuppIn (g • T) (F ∩ K) := by
  intro f hf
  rw [pair_smul]
  refine h _ (eventually_nhdsSet_iff_forall.mpr fun x hx => ?_)
  by_cases hxK : x ∈ K
  · exact (eventually_nhdsSet_iff_forall.mp hf x ⟨hx, hxK⟩).mono fun y hy => by
      rw [ev_mul, hy, zero_mul]
  · filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    rw [ev_mul, hg y hy, mul_zero]

/-- (1.6.4) A pseudofunction supported in the empty set is `0`. -/
theorem SuppIn.eq_zero {T : PF} (h : SuppIn T ∅) : T = 0 := by
  exact
    eq_zero_of_pair T fun g => h g (by simp)

/-- (1.6.5) A function that is `1` near the support acts as the identity. -/
theorem SuppIn.smul_eq_self {T : PF} {F : Set 𝕋} (h : SuppIn T F) (u : Wiener)
    (hu : ∀ᶠ x in 𝓝ˢ F, ev u x = 1) : u • T = T := by
  rw [← sub_eq_zero]
  refine eq_zero_of_pair _ fun g => ?_
  have e : u • T - T = (u - 1) • T := by rw [sub_smul, one_smul]
  rw [e, pair_smul]
  exact h _ (hu.mono fun x hx => by rw [ev_mul, ev_sub, hx, ev_one, sub_self, mul_zero])

/-- (1.6.6) Supports pass to limits along decreasing closed sets: if `T n` is supported in `F n` and
`T n → T'`, then `T'` is supported in `⋂ n, F n`. -/
theorem suppIn_iInter_of_tendsto (T : ℕ → PF) (T' : PF) (F : ℕ → Set 𝕋)
    (hF : ∀ n, IsClosed (F n)) (hmono : Antitone F) (hT : ∀ n, SuppIn (T n) (F n))
    (hlim : Tendsto T atTop (𝓝 T')) : SuppIn T' (⋂ n, F n) := by
  exact fun f hf => by
    obtain ⟨U, hU, hFU, hUf⟩ := mem_nhdsSet_iff_exists.mp hf
    obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact (V := F) hmono.directed_ge
      (fun n => (hF n).isCompact) (U := U) (hU.mem_nhdsSet.mpr hFU)
    have h1 := ((continuous_pair f).tendsto T').comp hlim
    have h2 : ∀ᶠ n in atTop, (pair f ∘ T) n = 0 := by
      filter_upwards [eventually_ge_atTop k] with n hn
      refine hT n f (eventually_nhdsSet_iff_forall.mpr fun x hx => ?_)
      filter_upwards [hU.mem_nhds (hk (hmono hn hx))] with y hy using hUf hy
    exact tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds

end Uniq
