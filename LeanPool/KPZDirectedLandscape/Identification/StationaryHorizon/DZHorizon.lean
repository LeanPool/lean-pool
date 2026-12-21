/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.MulticlassBurke
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic

/-! # Dauvergne–Zhang's stationary-horizon tuple and its queueing form (nodes SH0, SH1)

Dauvergne–Zhang (arXiv:2412.13032v3, §2.3, (16)): for `f = (f₁, …, f_k)` and `π₁ ≥ ⋯ ≥ π_k`,

`|π|_f = f_k(π_k) + Σ_{j<k} (f_j(π_j) - f_j(π_{j+1}))`,  `f[k → x] = sup_{π₁ = x} |π|_f`,

and `R_i(x) = B[i → x] - B[i → 0]` for independent two-sided Brownian motions `B_i` with slopes
`a_i` (diffusion coefficient 2). The definitions below are literal, with junk value `0` for `R_i`
when `x ↦ B[i → x] - B[i → 0]` is not continuous.

Node SH1 (SS23b Lemma 7.1 after the reflection of SS23b Lemma 9.4): if the reflected paths
`ρf(t) = -f(-t)` have strictly increasing slopes `a_j` at `+∞`, then
`f[k → x] = -D⁽ᵏ⁾(ρf)(-x) + C` for a constant `C`, the supremum being attained. Hence
`R_i = bar(ρ) (η^i)` with `η = D⁽ᵏ⁾(ρB)` and `bar(ρ) g = ρ g - ρ g (0)`. -/

public section

open Set
open scoped BigOperators

namespace KPZIdentification.StationaryHorizon

/-! ### Definitions (node SH0) -/

/-- DZ's path weight `|π|_f` (dz 757–762), `0`-based, for `k + 1` functions. -/
@[expose] noncomputable def dzWeight {k : ℕ} (f : Fin (k + 1) → C(ℝ, ℝ)) (π : Fin (k + 1) → ℝ) :
    ℝ :=
  f (Fin.last k) (π (Fin.last k)) +
    ∑ j : Fin k, (f j.castSucc (π j.castSucc) - f j.castSucc (π j.succ))

/-- DZ's last-passage value `f[k + 1 → x] = sup {|π|_f : π₀ ≥ ⋯ ≥ π_k, π₀ = x}` (dz 757–762). -/
@[expose] noncomputable def dzLPP {k : ℕ} (f : Fin (k + 1) → C(ℝ, ℝ)) (x : ℝ) : ℝ :=
  sSup (dzWeight f '' {π | Antitone π ∧ π 0 = x})

/-- DZ (16): `R_i(x) = B[i → x] - B[i → 0]` for the first `i + 1` paths (`0`-based `i`). -/
@[expose] noncomputable def dzHorizonFun {k : ℕ} (B : Fin k → C(ℝ, ℝ)) (i : Fin k) (x : ℝ) : ℝ :=
  dzLPP (fun j : Fin (i + 1) => B (Fin.castLE i.2 j)) x -
    dzLPP (fun j : Fin (i + 1) => B (Fin.castLE i.2 j)) 0

/-- DZ's stationary-horizon tuple `R = (R_i)` of (16), as continuous paths (junk value `0`
if `R_i` is not continuous). -/
@[expose] noncomputable def dzHorizon {k : ℕ} (B : Fin k → C(ℝ, ℝ)) (i : Fin k) : C(ℝ, ℝ) :=
  open Classical in
  if h : Continuous (dzHorizonFun B i) then ⟨dzHorizonFun B i, h⟩ else 0

/-! ### Reflection -/

/-- The time reflection `ρ f (t) = -f (-t)` (SS23b Lemma 9.4). -/
@[expose] noncomputable def reflectPath (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => -f (-t), by fun_prop⟩

/-- The recentered reflection `bar(ρ) f (t) = -f (-t) + f 0`. -/
@[expose] noncomputable def reflectCenter (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => -f (-t) + f 0, by fun_prop⟩

theorem reflectPath_apply (f : C(ℝ, ℝ)) (t : ℝ) : reflectPath f t = -f (-t) := rfl

theorem reflectCenter_apply (f : C(ℝ, ℝ)) (t : ℝ) : reflectCenter f t = -f (-t) + f 0 := rfl

theorem measurable_reflectPath : Measurable reflectPath :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval (-t)).neg

theorem measurable_reflectCenter : Measurable reflectCenter :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (ContinuousMap.measurable_eval (-t)).neg.add (ContinuousMap.measurable_eval 0)

/-! ### Node SH1: the supremum is the reflected iterated queue -/

theorem dzWeight_cons {k : ℕ} (f₀ : C(ℝ, ℝ)) (f : Fin (k + 1) → C(ℝ, ℝ)) (x : ℝ)
    (π : Fin (k + 1) → ℝ) :
    dzWeight (Fin.cons f₀ f) (Fin.cons x π) = f₀ x - f₀ (π 0) + dzWeight f π := by
  simp only [dzWeight, Fin.sum_univ_succ, ← Fin.succ_last, Fin.cons_succ, Fin.castSucc_zero,
    Fin.cons_zero, ← Fin.succ_castSucc]
  ring

private theorem antitone_cons_iff {k : ℕ} (x : ℝ) (π : Fin (k + 1) → ℝ) :
    Antitone (Fin.cons x π : Fin (k + 2) → ℝ) ↔ Antitone π ∧ π 0 ≤ x := by
  rw [Fin.antitone_iff_succ_le, Fin.antitone_iff_succ_le]
  constructor
  · intro h
    refine ⟨fun i => ?_, by simpa using h 0⟩
    simpa [← Fin.succ_castSucc] using h i.succ
  · rintro ⟨h, h0⟩ i
    refine Fin.cases (by simpa using h0) (fun j => ?_) i
    simpa [← Fin.succ_castSucc] using h j

/-- The set of DZ weights at the endpoint `x`. -/
@[expose] noncomputable def dzWeights {k : ℕ} (f : Fin (k + 1) → C(ℝ, ℝ)) (x : ℝ) : Set ℝ :=
  dzWeight f '' {π | Antitone π ∧ π 0 = x}

/-- **SS23b Lemma 7.1, reflected** (node SH1): the DZ supremum is attained-free least upper bound
`-D⁽ᵏ⁺¹⁾(ρf)(-x) + C`, under strictly increasing slopes of the reflected paths. -/
theorem isLUB_dzWeights : ∀ {k : ℕ} (f : Fin (k + 1) → C(ℝ, ℝ)) (a : Fin (k + 1) → ℝ),
    StrictMono a → (∀ j, HasSlope (reflectPath (f j)) (a j)) →
    ∃ C : ℝ, ∀ x, IsLUB (dzWeights f x)
      (-iterD k (extSeq fun j => reflectPath (f j)) (-x) + C)
  | 0, f, a, _, _ => by
    refine ⟨0, fun x => ?_⟩
    have hset : dzWeights f x = {f 0 x} := by
      ext w
      simp only [dzWeights, dzWeight, mem_image, mem_ofPred_eq, mem_singleton_iff,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.last_zero]
      constructor
      · rintro ⟨π, ⟨-, hπ⟩, rfl⟩; rw [hπ]
      · rintro rfl
        exact ⟨fun _ => x, ⟨fun _ _ _ => le_rfl, rfl⟩, rfl⟩
    rw [hset, iterD_zero, extSeq_of_lt _ (Nat.succ_pos 0)]
    simp [reflectPath_apply]
  | k + 1, f, a, ha, hf => by
    set f' : Fin (k + 1) → C(ℝ, ℝ) := Fin.tail f
    obtain ⟨C, hC⟩ := isLUB_dzWeights f' (Fin.tail a) (ha.comp Fin.strictMono_succ)
      fun j => hf j.succ
    set E : ℕ → C(ℝ, ℝ) := extSeq fun j => reflectPath (f j)
    set I : C(ℝ, ℝ) := iterD k (extSeq fun j => reflectPath (f' j))
    have hshift : seqShift E = extSeq fun j => reflectPath (f' j) := by
      rw [seqShift_extSeq]; rfl
    have hE0 : E 0 = reflectPath (f 0) := extSeq_of_lt _ (Nat.succ_pos _)
    have hI : HasSlope I (a (Fin.last (k + 1))) := by
      have := hasSlope_iterD (slopesUpTo_extSeq (Z := fun j => reflectPath (f' j))
        (ha.comp Fin.strictMono_succ) (fun j => hf j.succ) (Fin.last k))
      simp only [extLam, Fin.is_lt, dite_true] at this
      exact this
    have hdec : FutureDecay (reflectPath (f 0) - I) :=
      hI.futureDecay_sub (hf 0) (ha Fin.last_pos)
    set g := reflectPath (f 0) - I
    refine ⟨C + fsup g 0, fun x => ?_⟩
    have hval : -iterD (k + 1) E (-x) + (C + fsup g 0) = f 0 x + C + fsup g (-x) := by
      rw [iterD_succ, hshift, hE0, queueD_apply, reflectPath_apply, neg_neg]
      ring
    rw [hval]
    obtain ⟨s, hxs, hs⟩ := exists_fsup_eq hdec (-x)
    have hgz (z : ℝ) : g (-z) = -f 0 z - I (-z) := by
      simp [g, reflectPath_apply]
    constructor
    · rintro _ ⟨π, ⟨hπa, hπ0⟩, rfl⟩
      rw [← Fin.cons_self_tail π, hπ0]
      have hπcons : Antitone (Fin.cons x (Fin.tail π)) := by
        rw [← hπ0, Fin.cons_self_tail]
        exact hπa
      have hcons := (antitone_cons_iff x (Fin.tail π)).1 hπcons
      conv_lhs => rw [← Fin.cons_self_tail f]
      rw [dzWeight_cons]
      have hw := (hC (Fin.tail π 0)).1 ⟨Fin.tail π, ⟨hcons.1, rfl⟩, rfl⟩
      have hle : g (-(Fin.tail π 0)) ≤ fsup g (-x) := le_fsup hdec (neg_le_neg hcons.2)
      rw [hgz] at hle
      simp only [f', Fin.tail] at hw hle ⊢
      linarith
    · intro b hb
      set z := -s
      have hzx : z ≤ x := by simp only [z]; linarith
      have hsub : -iterD k (extSeq fun j => reflectPath (f' j)) (-z) + C ≤ b - f 0 x + f 0 z := by
        refine (hC z).2 fun w ⟨π', ⟨hπ'a, hπ'0⟩, hw⟩ => ?_
        have hmem : dzWeight f (Fin.cons x π') ∈ dzWeights f x := by
          refine ⟨Fin.cons x π', ⟨?_, rfl⟩, rfl⟩
          exact (antitone_cons_iff x π').2 ⟨hπ'a, hπ'0 ▸ hzx⟩
        have := hb hmem
        rw [← Fin.cons_self_tail f, dzWeight_cons, hπ'0] at this
        rw [← hw]
        simp only [f'] at *
        linarith
      have hgs : g s = -f 0 z - I (-z) := by rw [← hgz]; simp [z]
      rw [← hs, hgs]
      simp only [I] at hsub ⊢
      linarith

/-- The DZ supremum in closed form. -/
theorem dzLPP_eq {k : ℕ} (f : Fin (k + 1) → C(ℝ, ℝ)) (a : Fin (k + 1) → ℝ) (ha : StrictMono a)
    (hf : ∀ j, HasSlope (reflectPath (f j)) (a j)) :
    ∃ C : ℝ, ∀ x, dzLPP f x = -iterD k (extSeq fun j => reflectPath (f j)) (-x) + C := by
  obtain ⟨C, hC⟩ := isLUB_dzWeights f a ha hf
  refine ⟨C, fun x => (hC x).csSup_eq ?_⟩
  exact ⟨_, fun _ => x, ⟨fun _ _ _ => le_rfl, rfl⟩, rfl⟩

/-- **DZ (16) in queueing form**: `R_i = bar(ρ) (D⁽ᵏ⁾(ρB))_i` when the reflected inputs have
strictly
increasing slopes. -/
theorem dzHorizon_eq {k : ℕ} (B : Fin k → C(ℝ, ℝ)) (a : Fin k → ℝ) (ha : StrictMono a)
    (hB : ∀ j, HasSlope (reflectPath (B j)) (a j)) (i : Fin k) :
    dzHorizon B i = reflectCenter (multiclassMap k (fun j => reflectPath (B j)) i) := by
  set f : Fin (i + 1) → C(ℝ, ℝ) := fun j => B (Fin.castLE i.2 j)
  obtain ⟨C, hC⟩ := dzLPP_eq f (fun j => a (Fin.castLE i.2 j))
    (ha.comp (Fin.strictMono_castLE i.2)) fun j => hB _
  have hη : iterD i (extSeq fun j => reflectPath (f j)) =
      multiclassMap k (fun j => reflectPath (B j)) i := by
    refine iterD_congr fun j hj => ?_
    rw [extSeq_of_lt _ (by omega : j < i + 1), extSeq_of_lt _ (by omega : j < k)]
    rfl
  have hfun : dzHorizonFun B i = reflectCenter (multiclassMap k (fun j => reflectPath (B j)) i)
    := by
    funext x
    simp only [dzHorizonFun, reflectCenter_apply]
    change dzLPP f x - dzLPP f 0 = _
    rw [hC x, hC 0, hη, neg_zero]
    ring
  have hc : Continuous (dzHorizonFun B i) := by rw [hfun]; exact ContinuousMap.continuous _
  rw [dzHorizon, dite_eq_left hc]
  ext x
  exact congrFun hfun x

end KPZIdentification.StationaryHorizon
