/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Jet
public import LeanPool.YuHalfStability.YuHalf.Cert.Ball96Sound
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# `YuHalf.Cert.JetSound`: Pointwise & Interval Soundness of `Jet2` and `Jet4`

Defines `HasJet2At` and `HasJet4At` using explicit `HasDerivAt` chains on neighborhoods of a real
point `x : ℝ` together with `Bmem` enclosures of the normalized Taylor coefficients `f^(k)(x) / k!`.

Because `Bmem` is pointwise compositional (`Bmem p x` holds for every real `x` in an interval ball
`p = B.hull pa pb`), applying the compositional rules at an arbitrary `x ∈ [pa.lbOf, pb.ubOf]`
simultaneously certifies uniform enclosures of `f(x), f'(x), ..., f^(4)(x)` across the entire
interval!
-/

@[expose] public section

namespace YuHalf.Cert

/-! ## Order-2 Normalized Taylor Jet Soundness (`[f(x), f'(x), f''(x)/2]`) -/

/-- `HasJet2At f f₁ f₂ x j` certifies that `f` is twice differentiable at `x` with first derivative
`f₁`
near `x` and second derivative `f₂ x` at `x`, and that `j` encloses `[f(x), f₁(x), f₂(x)/2]`. -/
structure HasJet2At (f f₁ f₂ : ℝ → ℝ) (x : ℝ) (j : Jet2) : Prop where
  deriv1 : ∀ᶠ y in nhds x, HasDerivAt f (f₁ y) y
  deriv2 : HasDerivAt f₁ (f₂ x) x
  mem0   : Bmem j.c0 (f x)
  mem1   : Bmem j.c1 (f₁ x)
  mem2   : Bmem j.c2 (f₂ x / 2)

namespace HasJet2At

theorem const {c : B} {v : ℝ} (hv : Bmem c v) (x : ℝ) :
    HasJet2At (fun _ => v) (fun _ => 0) (fun _ => 0) x (Jet2.const c) := by
  refine ⟨Filter.Eventually.of_forall fun y => hasDerivAt_const y v,
    hasDerivAt_const x 0, hv, Bmem_zero, ?_⟩
  rw [zero_div]; exact Bmem_zero

theorem var {p : B} {x : ℝ} (hx : Bmem p x) :
    HasJet2At (fun y => y) (fun _ => 1) (fun _ => 0) x (Jet2.var p) := by
  refine ⟨Filter.Eventually.of_forall fun y => hasDerivAt_id y,
    hasDerivAt_const x 1, hx, Bmem_one, ?_⟩
  rw [zero_div]; exact Bmem_zero

theorem add {f f₁ f₂ g g₁ g₂ : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) (hb : HasJet2At g g₁ g₂ x jb) :
    HasJet2At (fun y => f y + g y) (fun y => f₁ y + g₁ y) (fun y => f₂ y + g₂ y)
      x (Jet2.add ja jb) := by
  refine ⟨(ha.deriv1.and hb.deriv1).mono fun y hy => hy.1.add hy.2,
    ha.deriv2.add hb.deriv2, Bmem_add ha.mem0 hb.mem0, Bmem_add ha.mem1 hb.mem1, ?_⟩
  rw [add_div]
  exact Bmem_add ha.mem2 hb.mem2

theorem neg {f f₁ f₂ : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) :
    HasJet2At (fun y => -f y) (fun y => -f₁ y) (fun y => -f₂ y) x (Jet2.neg ja) := by
  refine ⟨ha.deriv1.mono fun y hy => hy.neg,
    ha.deriv2.neg, Bmem_neg ha.mem0, Bmem_neg ha.mem1, ?_⟩
  rw [neg_div]
  exact Bmem_neg ha.mem2

theorem sub {f f₁ f₂ g g₁ g₂ : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) (hb : HasJet2At g g₁ g₂ x jb) :
    HasJet2At (fun y => f y - g y) (fun y => f₁ y - g₁ y) (fun y => f₂ y - g₂ y)
      x (Jet2.sub ja jb) := by
  refine ⟨(ha.deriv1.and hb.deriv1).mono fun y hy => hy.1.sub hy.2,
    ha.deriv2.sub hb.deriv2, Bmem_sub ha.mem0 hb.mem0, Bmem_sub ha.mem1 hb.mem1, ?_⟩
  rw [sub_div]
  exact Bmem_sub ha.mem2 hb.mem2

theorem scale {s : B} {sv : ℝ} {f f₁ f₂ : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : HasJet2At f f₁ f₂ x ja) :
    HasJet2At (fun y => sv * f y) (fun y => sv * f₁ y) (fun y => sv * f₂ y)
      x (Jet2.scale s ja) := by
  refine ⟨ha.deriv1.mono fun y hy => hy.const_mul sv,
    ha.deriv2.const_mul sv, Bmem_mul hs ha.mem0, Bmem_mul hs ha.mem1, ?_⟩
  rw [mul_div_assoc]
  exact Bmem_mul hs ha.mem2

theorem addConst {s : B} {sv : ℝ} {f f₁ f₂ : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : HasJet2At f f₁ f₂ x ja) :
    HasJet2At (fun y => sv + f y) f₁ f₂ x (Jet2.addConst s ja) := by
  unfold Jet2.addConst
  refine ⟨ha.deriv1.mono fun y hy => by simpa using hy,
    ha.deriv2, Bmem_add hs ha.mem0, ha.mem1, ha.mem2⟩

private theorem hasDerivAt_div_step {N D : ℝ → ℝ} {N' D' y : ℝ}
    (hN : HasDerivAt N N' y) (hD : HasDerivAt D D' y) (hy : D y ≠ 0) :
    HasDerivAt (fun z => N z / D z) ((N' - (N y / D y) * D') / D y) y :=
  (hN.fun_div hD hy).congr_deriv (by field_simp)

theorem mul {f f₁ f₂ g g₁ g₂ : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) (hb : HasJet2At g g₁ g₂ x jb) :
    HasJet2At (fun y => f y * g y)
      (fun y => f y * g₁ y + f₁ y * g y)
      (fun y => f y * g₂ y + 2 * (f₁ y * g₁ y) + f₂ y * g y)
      x (Jet2.mul ja jb) := by
  unfold Jet2.mul
  have hf_x : HasDerivAt f (f₁ x) x := ha.deriv1.self_of_nhds
  have hg_x : HasDerivAt g (g₁ x) x := hb.deriv1.self_of_nhds
  refine ⟨(ha.deriv1.and hb.deriv1).mono fun y ⟨hyf, hyg⟩ =>
      (hyf.fun_mul hyg).congr_deriv (by ring),
    ((hf_x.fun_mul hb.deriv2).fun_add (ha.deriv2.fun_mul hg_x)).congr_deriv (by ring),
    Bmem_mul ha.mem0 hb.mem0,
    Bmem_add (Bmem_mul ha.mem0 hb.mem1) (Bmem_mul ha.mem1 hb.mem0),
    ?_⟩
  have he : (f x * g₂ x + 2 * (f₁ x * g₁ x) + f₂ x * g x) / 2 =
      (f x * (g₂ x / 2) + f₁ x * g₁ x) + (f₂ x / 2) * g x := by ring
  rw [he]
  exact Bmem_add (Bmem_add (Bmem_mul ha.mem0 hb.mem2) (Bmem_mul ha.mem1 hb.mem1))
    (Bmem_mul ha.mem2 hb.mem0)

private theorem mkJet2_of_mem {f f₁ f₂ : ℝ → ℝ} {x : ℝ} {c0 c1 c2 : B} {j : Jet2}
    (hd1 : ∀ᶠ y in nhds x, HasDerivAt f (f₁ y) y)
    (hd2 : HasDerivAt f₁ (f₂ x) x)
    (hm0 : Bmem c0 (f x))
    (hm1 : Bmem c1 (f₁ x))
    (hm2 : Bmem c2 (f₂ x / 2))
    (hj : j = Jet2.mk c0 c1 c2) :
    HasJet2At f f₁ f₂ x j := by
  subst hj
  exact ⟨hd1, hd2, hm0, hm1, hm2⟩

theorem div {f f₁ f₂ g g₁ g₂ : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) (hb : HasJet2At g g₁ g₂ x jb) (hg : g x ≠ 0) :
    let q := fun y => f y / g y
    let q₁ := fun y => (f₁ y - q y * g₁ y) / g y
    let q₂ := fun y => (f₂ y - q y * g₂ y - 2 * q₁ y * g₁ y) / g y
    HasJet2At q q₁ q₂ x (Jet2.div ja jb) := by
  intro q q₁ q₂
  have hg_x : HasDerivAt g (g₁ x) x := hb.deriv1.self_of_nhds
  have hg_ev : ∀ᶠ y in nhds x, g y ≠ 0 := hg_x.continuousAt.eventually_ne hg
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt q (q₁ y) y :=
    (ha.deriv1.and (hb.deriv1.and hg_ev)).mono fun y ⟨hyf, hyg, hgy⟩ =>
      hasDerivAt_div_step hyf hyg hgy
  have hq_x : HasDerivAt q (q₁ x) x := hd1.self_of_nhds
  have hd2 : HasDerivAt q₁ (q₂ x) x :=
    (hasDerivAt_div_step (ha.deriv2.fun_sub (hq_x.fun_mul hb.deriv2)) hg_x hg).congr_deriv
      (by simp only [q₁, q₂]; ring)
  have hm0 := Bmem_div ha.mem0 hb.mem0
  have hm1 := Bmem_div (Bmem_sub ha.mem1 (Bmem_mul hm0 hb.mem1)) hb.mem0
  have hm2 := Bmem_div (Bmem_sub (Bmem_sub ha.mem2 (Bmem_mul hm0 hb.mem2)) (Bmem_mul hm1 hb.mem1))
    hb.mem0
  rw [show ((f₂ x / 2 - q x * (g₂ x / 2)) - q₁ x * g₁ x) / g x = q₂ x / 2 by
    simp only [q₂]; ring] at hm2
  exact mkJet2_of_mem hd1 hd2 hm0 hm1 hm2 rfl

theorem sqrt {f f₁ f₂ : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) (hf : 0 < f x) :
    let s := fun y => Real.sqrt (f y)
    let s₁ := fun y => f₁ y / (2 * s y)
    let s₂ := fun y => (f₂ y - 2 * (s₁ y) ^ 2) / (2 * s y)
    HasJet2At s s₁ s₂ x (Jet2.sqrt ja) := by
  intro s s₁ s₂
  dsimp only [Jet2.sqrt]
  have hf_x : HasDerivAt f (f₁ x) x := ha.deriv1.self_of_nhds
  have hf_ev : ∀ᶠ y in nhds x, 0 < f y := hf_x.continuousAt.eventually (lt_mem_nhds hf)
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt s (s₁ y) y :=
    (ha.deriv1.and hf_ev).mono fun y ⟨hyf, hfy⟩ => hyf.sqrt hfy.ne'
  have hs_x : HasDerivAt s (s₁ x) x := hd1.self_of_nhds
  have h2s_ne : 2 * s x ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hf).ne'
  have hd2 : HasDerivAt s₁ (s₂ x) x :=
    (hasDerivAt_div_step ha.deriv2 (hs_x.const_mul 2) h2s_ne).congr_deriv
      (by simp only [s₁, s₂]; ring)
  have hm0 : Bmem _ (s x) := Bmem_sqrt ha.mem0
  have h2m0 : Bmem _ (2 * s x) := Bmem_mul Bmem_two hm0
  have hm1 : Bmem _ (s₁ x) := Bmem_div ha.mem1 h2m0
  refine ⟨hd1, hd2, hm0, hm1, ?_⟩
  have he : s₂ x / 2 = (f₂ x / 2 - s₁ x * s₁ x) / (2 * s x) := by
    simp only [s₂]; ring
  rw [he]
  exact Bmem_div (Bmem_sub ha.mem2 (Bmem_mul hm1 hm1)) h2m0

end HasJet2At

/-! ## Order-4 Normalized Taylor Jet Soundness (`[f, f', f''/2, f'''/6, f''''/24]`) -/

/-- `HasJet4At f f₁ f₂ f₃ f₄ x j` certifies a 4th-order `HasDerivAt` chain at `x` together with
`Bmem`
enclosures of `[f(x), f₁(x), f₂(x)/2, f₃(x)/6, f₄(x)/24]`. -/
structure HasJet4At (f f₁ f₂ f₃ f₄ : ℝ → ℝ) (x : ℝ) (j : Jet4) : Prop where
  deriv1 : ∀ᶠ y in nhds x, HasDerivAt f (f₁ y) y
  deriv2 : ∀ᶠ y in nhds x, HasDerivAt f₁ (f₂ y) y
  deriv3 : ∀ᶠ y in nhds x, HasDerivAt f₂ (f₃ y) y
  deriv4 : HasDerivAt f₃ (f₄ x) x
  mem0   : Bmem j.c0 (f x)
  mem1   : Bmem j.c1 (f₁ x)
  mem2   : Bmem j.c2 (f₂ x / 2)
  mem3   : Bmem j.c3 (f₃ x / 6)
  mem4   : Bmem j.c4 (f₄ x / 24)

namespace HasJet4At

theorem const {c : B} {v : ℝ} (hv : Bmem c v) (x : ℝ) :
    HasJet4At (fun _ => v) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      x (Jet4.const c) := by
  refine ⟨Filter.Eventually.of_forall fun y => hasDerivAt_const y v,
    Filter.Eventually.of_forall fun y => hasDerivAt_const y 0,
    Filter.Eventually.of_forall fun y => hasDerivAt_const y 0,
    hasDerivAt_const x 0, hv, Bmem_zero, ?_, ?_, ?_⟩ <;> (rw [zero_div]; exact Bmem_zero)

theorem var {p : B} {x : ℝ} (hx : Bmem p x) :
    HasJet4At (fun y => y) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      x (Jet4.var p) := by
  refine ⟨Filter.Eventually.of_forall fun y => hasDerivAt_id y,
    Filter.Eventually.of_forall fun y => hasDerivAt_const y 1,
    Filter.Eventually.of_forall fun y => hasDerivAt_const y 0,
    hasDerivAt_const x 0, hx, Bmem_one, ?_, ?_, ?_⟩ <;> (rw [zero_div]; exact Bmem_zero)

theorem add {f f₁ f₂ f₃ f₄ g g₁ g₂ g₃ g₄ : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) (hb : HasJet4At g g₁ g₂ g₃ g₄ x jb) :
    HasJet4At (fun y => f y + g y) (fun y => f₁ y + g₁ y) (fun y => f₂ y + g₂ y)
      (fun y => f₃ y + g₃ y) (fun y => f₄ y + g₄ y) x (Jet4.add ja jb) := by
  refine ⟨(ha.deriv1.and hb.deriv1).mono fun y hy => hy.1.add hy.2,
    (ha.deriv2.and hb.deriv2).mono fun y hy => hy.1.add hy.2,
    (ha.deriv3.and hb.deriv3).mono fun y hy => hy.1.add hy.2,
    ha.deriv4.add hb.deriv4,
    Bmem_add ha.mem0 hb.mem0, Bmem_add ha.mem1 hb.mem1, ?_, ?_, ?_⟩ <;>
  · rw [add_div]
    first
    | exact Bmem_add ha.mem2 hb.mem2
    | exact Bmem_add ha.mem3 hb.mem3
    | exact Bmem_add ha.mem4 hb.mem4

theorem neg {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) :
    HasJet4At (fun y => -f y) (fun y => -f₁ y) (fun y => -f₂ y)
      (fun y => -f₃ y) (fun y => -f₄ y) x (Jet4.neg ja) := by
  refine ⟨ha.deriv1.mono fun y hy => hy.neg,
    ha.deriv2.mono fun y hy => hy.neg,
    ha.deriv3.mono fun y hy => hy.neg,
    ha.deriv4.neg,
    Bmem_neg ha.mem0, Bmem_neg ha.mem1, ?_, ?_, ?_⟩ <;>
  · rw [neg_div]; first | exact Bmem_neg ha.mem2 | exact Bmem_neg ha.mem3 | exact Bmem_neg ha.mem4

theorem sub {f f₁ f₂ f₃ f₄ g g₁ g₂ g₃ g₄ : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) (hb : HasJet4At g g₁ g₂ g₃ g₄ x jb) :
    HasJet4At (fun y => f y - g y) (fun y => f₁ y - g₁ y) (fun y => f₂ y - g₂ y)
      (fun y => f₃ y - g₃ y) (fun y => f₄ y - g₄ y) x (Jet4.sub ja jb) := by
  refine ⟨(ha.deriv1.and hb.deriv1).mono fun y hy => hy.1.sub hy.2,
    (ha.deriv2.and hb.deriv2).mono fun y hy => hy.1.sub hy.2,
    (ha.deriv3.and hb.deriv3).mono fun y hy => hy.1.sub hy.2,
    ha.deriv4.sub hb.deriv4,
    Bmem_sub ha.mem0 hb.mem0, Bmem_sub ha.mem1 hb.mem1, ?_, ?_, ?_⟩ <;>
  · rw [sub_div]
    first
    | exact Bmem_sub ha.mem2 hb.mem2
    | exact Bmem_sub ha.mem3 hb.mem3
    | exact Bmem_sub ha.mem4 hb.mem4

theorem scale {s : B} {sv : ℝ} {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (hs : Bmem s sv) (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) :
    HasJet4At (fun y => sv * f y) (fun y => sv * f₁ y) (fun y => sv * f₂ y)
      (fun y => sv * f₃ y) (fun y => sv * f₄ y) x (Jet4.scale s ja) := by
  refine ⟨ha.deriv1.mono fun y hy => hy.const_mul sv,
    ha.deriv2.mono fun y hy => hy.const_mul sv,
    ha.deriv3.mono fun y hy => hy.const_mul sv,
    ha.deriv4.const_mul sv,
    Bmem_mul hs ha.mem0, Bmem_mul hs ha.mem1, ?_, ?_, ?_⟩ <;>
  · rw [mul_div_assoc]
    first
    | exact Bmem_mul hs ha.mem2
    | exact Bmem_mul hs ha.mem3
    | exact Bmem_mul hs ha.mem4

theorem addConst {s : B} {sv : ℝ} {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (hs : Bmem s sv) (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) :
    HasJet4At (fun y => sv + f y) f₁ f₂ f₃ f₄ x (Jet4.addConst s ja) := by
  unfold Jet4.addConst
  refine ⟨ha.deriv1.mono fun y hy => by simpa using hy,
    ha.deriv2, ha.deriv3, ha.deriv4,
    Bmem_add hs ha.mem0, ha.mem1, ha.mem2, ha.mem3, ha.mem4⟩

theorem mul {f f₁ f₂ f₃ f₄ g g₁ g₂ g₃ g₄ : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) (hb : HasJet4At g g₁ g₂ g₃ g₄ x jb) :
    HasJet4At (fun y => f y * g y)
      (fun y => f y * g₁ y + f₁ y * g y)
      (fun y => f y * g₂ y + 2 * f₁ y * g₁ y + f₂ y * g y)
      (fun y => f y * g₃ y + 3 * f₁ y * g₂ y + 3 * f₂ y * g₁ y + f₃ y * g y)
      (fun y => f y * g₄ y + 4 * f₁ y * g₃ y + 6 * f₂ y * g₂ y + 4 * f₃ y * g₁ y + f₄ y * g y)
      x (Jet4.mul ja jb) := by
  unfold Jet4.mul
  have hf_x : HasDerivAt f (f₁ x) x := ha.deriv1.self_of_nhds
  have hf1_x : HasDerivAt f₁ (f₂ x) x := ha.deriv2.self_of_nhds
  have hf2_x : HasDerivAt f₂ (f₃ x) x := ha.deriv3.self_of_nhds
  have hg_x : HasDerivAt g (g₁ x) x := hb.deriv1.self_of_nhds
  have hg1_x : HasDerivAt g₁ (g₂ x) x := hb.deriv2.self_of_nhds
  have hg2_x : HasDerivAt g₂ (g₃ x) x := hb.deriv3.self_of_nhds
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt (fun z => f z * g z) (f y * g₁ y + f₁ y * g y) y :=
    (ha.deriv1.and hb.deriv1).mono fun y ⟨hyf, hyg⟩ => (hyf.fun_mul hyg).congr_deriv (by ring)
  have hd2 : ∀ᶠ y in nhds x, HasDerivAt (fun z => f z * g₁ z + f₁ z * g z)
      (f y * g₂ y + 2 * f₁ y * g₁ y + f₂ y * g y) y :=
    (ha.deriv1.and (ha.deriv2.and (hb.deriv1.and hb.deriv2))).mono
      fun y ⟨hf0, hf1, hg0, hg1⟩ =>
        ((hf0.fun_mul hg1).fun_add (hf1.fun_mul hg0)).congr_deriv (by ring)
  have hd3 : ∀ᶠ y in nhds x, HasDerivAt (fun z => f z * g₂ z + 2 * f₁ z * g₁ z + f₂ z * g z)
      (f y * g₃ y + 3 * f₁ y * g₂ y + 3 * f₂ y * g₁ y + f₃ y * g y) y :=
    (ha.deriv1.and (ha.deriv2.and (ha.deriv3.and
      (hb.deriv1.and (hb.deriv2.and hb.deriv3))))).mono
      fun y ⟨hf0, hf1, hf2, hg0, hg1, hg2⟩ =>
        (((hf0.fun_mul hg2).fun_add ((hf1.const_mul 2).fun_mul hg1)).fun_add
          (hf2.fun_mul hg0)).congr_deriv (by ring)
  have hd4 : HasDerivAt
      (fun z => f z * g₃ z + 3 * f₁ z * g₂ z + 3 * f₂ z * g₁ z + f₃ z * g z)
      (f x * g₄ x + 4 * f₁ x * g₃ x + 6 * f₂ x * g₂ x + 4 * f₃ x * g₁ x + f₄ x * g x) x :=
    ((((hf_x.fun_mul hb.deriv4).fun_add ((hf1_x.const_mul 3).fun_mul hg2_x)).fun_add
      ((hf2_x.const_mul 3).fun_mul hg1_x)).fun_add (ha.deriv4.fun_mul hg_x)).congr_deriv (by ring)
  refine ⟨hd1, hd2, hd3, hd4,
    Bmem_mul ha.mem0 hb.mem0,
    Bmem_add (Bmem_mul ha.mem0 hb.mem1) (Bmem_mul ha.mem1 hb.mem0),
    ?_, ?_, ?_⟩
  · have he : (f x * g₂ x + 2 * f₁ x * g₁ x + f₂ x * g x) / 2 =
        (f x * (g₂ x / 2) + f₁ x * g₁ x) + (f₂ x / 2) * g x := by ring
    rw [he]
    exact Bmem_add (Bmem_add (Bmem_mul ha.mem0 hb.mem2) (Bmem_mul ha.mem1 hb.mem1))
      (Bmem_mul ha.mem2 hb.mem0)
  · have he : (f x * g₃ x + 3 * f₁ x * g₂ x + 3 * f₂ x * g₁ x + f₃ x * g x) / 6 =
        ((f x * (g₃ x / 6) + f₁ x * (g₂ x / 2)) + (f₂ x / 2) * g₁ x) + (f₃ x / 6) * g x := by ring
    rw [he]
    exact Bmem_add
      (Bmem_add (Bmem_add (Bmem_mul ha.mem0 hb.mem3) (Bmem_mul ha.mem1 hb.mem2))
        (Bmem_mul ha.mem2 hb.mem1))
      (Bmem_mul ha.mem3 hb.mem0)
  · have he : (f x * g₄ x + 4 * f₁ x * g₃ x + 6 * f₂ x * g₂ x + 4 * f₃ x * g₁ x + f₄ x * g x) / 24 =
        (((f x * (g₄ x / 24) + f₁ x * (g₃ x / 6)) + (f₂ x / 2) * (g₂ x / 2)) +
          (f₃ x / 6) * g₁ x) + (f₄ x / 24) * g x := by ring
    rw [he]
    exact Bmem_add
      (Bmem_add
        (Bmem_add (Bmem_add (Bmem_mul ha.mem0 hb.mem4) (Bmem_mul ha.mem1 hb.mem3))
          (Bmem_mul ha.mem2 hb.mem2))
        (Bmem_mul ha.mem3 hb.mem1))
      (Bmem_mul ha.mem4 hb.mem0)

private theorem mkJet4_of_mem {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ} {c0 c1 c2 c3 c4 : B} {j : Jet4}
    (hd1 : ∀ᶠ y in nhds x, HasDerivAt f (f₁ y) y)
    (hd2 : ∀ᶠ y in nhds x, HasDerivAt f₁ (f₂ y) y)
    (hd3 : ∀ᶠ y in nhds x, HasDerivAt f₂ (f₃ y) y)
    (hd4 : HasDerivAt f₃ (f₄ x) x)
    (hm0 : Bmem c0 (f x))
    (hm1 : Bmem c1 (f₁ x))
    (hm2 : Bmem c2 (f₂ x / 2))
    (hm3 : Bmem c3 (f₃ x / 6))
    (hm4 : Bmem c4 (f₄ x / 24))
    (hj : j = Jet4.mk c0 c1 c2 c3 c4) :
    HasJet4At f f₁ f₂ f₃ f₄ x j := by
  subst hj
  exact ⟨hd1, hd2, hd3, hd4, hm0, hm1, hm2, hm3, hm4⟩

theorem div {f f₁ f₂ f₃ f₄ g g₁ g₂ g₃ g₄ : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) (hb : HasJet4At g g₁ g₂ g₃ g₄ x jb) (hg : g x ≠ 0) :
    let q := fun y => f y / g y
    let q₁ := fun y => (f₁ y - q y * g₁ y) / g y
    let q₂ := fun y => (f₂ y - q y * g₂ y - 2 * q₁ y * g₁ y) / g y
    let q₃ := fun y => (f₃ y - q y * g₃ y - 3 * q₁ y * g₂ y - 3 * q₂ y * g₁ y) / g y
    let q₄ := fun y =>
      (f₄ y - q y * g₄ y - 4 * q₁ y * g₃ y - 6 * q₂ y * g₂ y - 4 * q₃ y * g₁ y) / g y
    HasJet4At q q₁ q₂ q₃ q₄ x (Jet4.div ja jb) := by
  intro q q₁ q₂ q₃ q₄
  have hg_x : HasDerivAt g (g₁ x) x := hb.deriv1.self_of_nhds
  have hg1_x : HasDerivAt g₁ (g₂ x) x := hb.deriv2.self_of_nhds
  have hg2_x : HasDerivAt g₂ (g₃ x) x := hb.deriv3.self_of_nhds
  have hg_ev : ∀ᶠ y in nhds x, g y ≠ 0 := hg_x.continuousAt.eventually_ne hg
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt q (q₁ y) y :=
    (ha.deriv1.and (hb.deriv1.and hg_ev)).mono fun y ⟨hyf, hyg, hgy⟩ =>
      HasJet2At.hasDerivAt_div_step hyf hyg hgy
  have hd2 : ∀ᶠ y in nhds x, HasDerivAt q₁ (q₂ y) y :=
    (ha.deriv2.and (hd1.and (hb.deriv1.and (hb.deriv2.and hg_ev)))).mono
      fun y ⟨hf1, hq0, hg0, hg1, hgy⟩ =>
        (HasJet2At.hasDerivAt_div_step (hf1.fun_sub (hq0.fun_mul hg1)) hg0 hgy).congr_deriv
          (by simp only [q₁, q₂]; ring)
  have hd3 : ∀ᶠ y in nhds x, HasDerivAt q₂ (q₃ y) y :=
    (ha.deriv3.and (hd1.and (hd2.and (hb.deriv1.and (hb.deriv2.and (hb.deriv3.and hg_ev)))))).mono
      fun y ⟨hf2, hq0, hq1, hg0, hg1, hg2, hgy⟩ =>
        (HasJet2At.hasDerivAt_div_step
          ((hf2.fun_sub (hq0.fun_mul hg2)).fun_sub ((hq1.const_mul 2).fun_mul hg1))
          hg0 hgy).congr_deriv (by simp only [q₂, q₃]; ring)
  have hq0_x : HasDerivAt q (q₁ x) x := hd1.self_of_nhds
  have hq1_x : HasDerivAt q₁ (q₂ x) x := hd2.self_of_nhds
  have hq2_x : HasDerivAt q₂ (q₃ x) x := hd3.self_of_nhds
  have hd4 : HasDerivAt q₃ (q₄ x) x :=
    (HasJet2At.hasDerivAt_div_step
      (((ha.deriv4.fun_sub (hq0_x.fun_mul hb.deriv4)).fun_sub
        ((hq1_x.const_mul 3).fun_mul hg2_x)).fun_sub
        ((hq2_x.const_mul 3).fun_mul hg1_x))
      hg_x hg).congr_deriv (by simp only [q₃, q₄]; ring)
  have hm0 := Bmem_div ha.mem0 hb.mem0
  have hm1 := Bmem_div (Bmem_sub ha.mem1 (Bmem_mul hm0 hb.mem1)) hb.mem0
  have hm2 := Bmem_div (Bmem_sub (Bmem_sub ha.mem2 (Bmem_mul hm0 hb.mem2)) (Bmem_mul hm1 hb.mem1))
    hb.mem0
  rw [show ((f₂ x / 2 - q x * (g₂ x / 2)) - q₁ x * g₁ x) / g x = q₂ x / 2 by
    simp only [q₂]; ring] at hm2
  have hm3 := Bmem_div
    (Bmem_sub (Bmem_sub (Bmem_sub ha.mem3 (Bmem_mul hm0 hb.mem3)) (Bmem_mul hm1 hb.mem2))
      (Bmem_mul hm2 hb.mem1))
    hb.mem0
  rw [show (((f₃ x / 6 - q x * (g₃ x / 6)) - q₁ x * (g₂ x / 2)) - (q₂ x / 2) * g₁ x) / g x =
      q₃ x / 6 by simp only [q₃]; ring] at hm3
  have hm4 := Bmem_div
    (Bmem_sub
      (Bmem_sub (Bmem_sub (Bmem_sub ha.mem4 (Bmem_mul hm0 hb.mem4)) (Bmem_mul hm1 hb.mem3))
        (Bmem_mul hm2 hb.mem2))
      (Bmem_mul hm3 hb.mem1))
    hb.mem0
  rw [show ((((f₄ x / 24 - q x * (g₄ x / 24)) - q₁ x * (g₃ x / 6)) - (q₂ x / 2) * (g₂ x / 2)) -
      (q₃ x / 6) * g₁ x) / g x = q₄ x / 24 by simp only [q₄]; ring] at hm4
  exact mkJet4_of_mem hd1 hd2 hd3 hd4 hm0 hm1 hm2 hm3 hm4 rfl

theorem sqrt {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) (hf : 0 < f x) :
    let s := fun y => Real.sqrt (f y)
    let s₁ := fun y => f₁ y / (2 * s y)
    let s₂ := fun y => (f₂ y - 2 * s₁ y * s₁ y) / (2 * s y)
    let s₃ := fun y => (f₃ y - 6 * s₁ y * s₂ y) / (2 * s y)
    let s₄ := fun y => (f₄ y - 8 * s₁ y * s₃ y - 6 * s₂ y * s₂ y) / (2 * s y)
    HasJet4At s s₁ s₂ s₃ s₄ x (Jet4.sqrt ja) := by
  intro s s₁ s₂ s₃ s₄
  have hf_x : HasDerivAt f (f₁ x) x := ha.deriv1.self_of_nhds
  have hf_ev : ∀ᶠ y in nhds x, 0 < f y := hf_x.continuousAt.eventually (lt_mem_nhds hf)
  have h2s_ev : ∀ᶠ y in nhds x, 2 * s y ≠ 0 :=
    hf_ev.mono fun y hfy => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hfy).ne'
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt s (s₁ y) y :=
    (ha.deriv1.and hf_ev).mono fun y ⟨hyf, hfy⟩ => hyf.sqrt hfy.ne'
  have hd2 : ∀ᶠ y in nhds x, HasDerivAt s₁ (s₂ y) y :=
    (ha.deriv2.and (hd1.and h2s_ev)).mono fun y ⟨hf1, hs0, h2sy⟩ =>
      (HasJet2At.hasDerivAt_div_step hf1 (hs0.const_mul 2) h2sy).congr_deriv
        (by simp only [s₁, s₂]; ring)
  have hd3 : ∀ᶠ y in nhds x, HasDerivAt s₂ (s₃ y) y :=
    (ha.deriv3.and (hd1.and (hd2.and h2s_ev))).mono fun y ⟨hf2, hs0, hs1, h2sy⟩ =>
      (HasJet2At.hasDerivAt_div_step
        (hf2.fun_sub ((hs1.const_mul 2).fun_mul hs1)) (hs0.const_mul 2) h2sy).congr_deriv
        (by simp only [s₂, s₃]; ring)
  have hs0_x : HasDerivAt s (s₁ x) x := hd1.self_of_nhds
  have hs1_x : HasDerivAt s₁ (s₂ x) x := hd2.self_of_nhds
  have hs2_x : HasDerivAt s₂ (s₃ x) x := hd3.self_of_nhds
  have h2s_x : 2 * s x ≠ 0 := h2s_ev.self_of_nhds
  have hd4 : HasDerivAt s₃ (s₄ x) x :=
    (HasJet2At.hasDerivAt_div_step
      (ha.deriv4.fun_sub ((hs1_x.const_mul 6).fun_mul hs2_x))
      (hs0_x.const_mul 2) h2s_x).congr_deriv (by simp only [s₃, s₄]; ring)
  have hm0 := Bmem_sqrt ha.mem0
  have h2m0 := Bmem_mul Bmem_two hm0
  have hm1 := Bmem_div ha.mem1 h2m0
  have hm2 := Bmem_div (Bmem_sub ha.mem2 (Bmem_mul hm1 hm1)) h2m0
  rw [show (f₂ x / 2 - s₁ x * s₁ x) / (2 * s x) = s₂ x / 2 by simp only [s₂]; ring] at hm2
  have hm3 := Bmem_div (Bmem_sub (Bmem_sub ha.mem3 (Bmem_mul hm1 hm2)) (Bmem_mul hm2 hm1)) h2m0
  rw [show ((f₃ x / 6 - s₁ x * (s₂ x / 2)) - (s₂ x / 2) * s₁ x) / (2 * s x) = s₃ x / 6 by
    simp only [s₃]; ring] at hm3
  have hm4 := Bmem_div
    (Bmem_sub (Bmem_sub (Bmem_sub ha.mem4 (Bmem_mul hm1 hm3)) (Bmem_mul hm2 hm2))
      (Bmem_mul hm3 hm1))
    h2m0
  rw [show (((f₄ x / 24 - s₁ x * (s₃ x / 6)) - (s₂ x / 2) * (s₂ x / 2)) - (s₃ x / 6) * s₁ x) /
      (2 * s x) = s₄ x / 24 by simp only [s₄]; ring] at hm4
  exact mkJet4_of_mem hd1 hd2 hd3 hd4 hm0 hm1 hm2 hm3 hm4 rfl

end HasJet4At

/-- Existential wrapper `∃ f₁ f₂, HasJet2At f f₁ f₂ x j` that composes without tracking symbolic
`f₁, f₂`
and extracts canonical `deriv f` and `deriv (deriv f)` enclosures at `x`. -/
def ExistsJet2At (f : ℝ → ℝ) (x : ℝ) (j : Jet2) : Prop :=
  ∃ f₁ f₂, HasJet2At f f₁ f₂ x j

theorem ExistsJet2At.to_deriv {f : ℝ → ℝ} {x : ℝ} {j : Jet2} (h : ExistsJet2At f x j) :
    HasJet2At f (deriv f) (deriv (deriv f)) x j := by
  rcases h with ⟨f₁, f₂, hj⟩
  have heq1 : f₁ =ᶠ[nhds x] deriv f := hj.deriv1.mono fun y hy => hy.deriv.symm
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt f (deriv f y) y :=
    (hj.deriv1.and heq1).mono fun y ⟨hy, he⟩ => he ▸ hy
  have hd2 : HasDerivAt (deriv f) (f₂ x) x := hj.deriv2.congr_of_eventuallyEq heq1.symm
  have hx1 : f₁ x = deriv f x := heq1.eq_of_nhds
  have hx2 : f₂ x = deriv (deriv f) x := hd2.deriv.symm
  exact ⟨hd1, hx2 ▸ hd2, hj.mem0, hx1 ▸ hj.mem1, hx2 ▸ hj.mem2⟩

/-- Existential wrapper `∃ f₁ f₂ f₃ f₄, HasJet4At f f₁ f₂ f₃ f₄ x j` that extracts canonical
iterated `deriv` enclosures up to order 4 at `x`. -/
def ExistsJet4At (f : ℝ → ℝ) (x : ℝ) (j : Jet4) : Prop :=
  ∃ f₁ f₂ f₃ f₄, HasJet4At f f₁ f₂ f₃ f₄ x j

theorem ExistsJet4At.to_deriv {f : ℝ → ℝ} {x : ℝ} {j : Jet4} (h : ExistsJet4At f x j) :
    HasJet4At f (deriv f) (deriv^[2] f) (deriv^[3] f) (deriv^[4] f) x j := by
  rcases h with ⟨f₁, f₂, f₃, f₄, hj⟩
  have heq1 : f₁ =ᶠ[nhds x] deriv f := hj.deriv1.mono fun y hy => hy.deriv.symm
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt f (deriv f y) y :=
    (hj.deriv1.and heq1).mono fun y ⟨hy, he⟩ => he ▸ hy
  have hd2_raw : ∀ᶠ y in nhds x, HasDerivAt (deriv f) (f₂ y) y :=
    (hj.deriv2.and heq1.eventuallyEq_nhds).mono fun y ⟨hy, he⟩ => hy.congr_of_eventuallyEq he.symm
  have heq2 : f₂ =ᶠ[nhds x] deriv^[2] f := hd2_raw.mono fun y hy => hy.deriv.symm
  have hd2 : ∀ᶠ y in nhds x, HasDerivAt (deriv f) (deriv^[2] f y) y :=
    (hd2_raw.and heq2).mono fun y ⟨hy, he⟩ => he ▸ hy
  have hd3_raw : ∀ᶠ y in nhds x, HasDerivAt (deriv^[2] f) (f₃ y) y :=
    (hj.deriv3.and heq2.eventuallyEq_nhds).mono fun y ⟨hy, he⟩ => hy.congr_of_eventuallyEq he.symm
  have heq3 : f₃ =ᶠ[nhds x] deriv^[3] f := hd3_raw.mono fun y hy => hy.deriv.symm
  have hd3 : ∀ᶠ y in nhds x, HasDerivAt (deriv^[2] f) (deriv^[3] f y) y :=
    (hd3_raw.and heq3).mono fun y ⟨hy, he⟩ => he ▸ hy
  have hd4_raw : HasDerivAt (deriv^[3] f) (f₄ x) x := hj.deriv4.congr_of_eventuallyEq heq3.symm
  have hx1 : f₁ x = deriv f x := heq1.eq_of_nhds
  have hx2 : f₂ x = deriv^[2] f x := heq2.eq_of_nhds
  have hx3 : f₃ x = deriv^[3] f x := heq3.eq_of_nhds
  have hx4 : f₄ x = deriv^[4] f x := hd4_raw.deriv.symm
  exact ⟨hd1, hd2, hd3, hx4 ▸ hd4_raw, hj.mem0, hx1 ▸ hj.mem1, hx2 ▸ hj.mem2, hx3 ▸ hj.mem3,
    hx4 ▸ hj.mem4⟩

end YuHalf.Cert
