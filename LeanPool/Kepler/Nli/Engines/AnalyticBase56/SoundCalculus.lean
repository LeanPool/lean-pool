/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.SoundEnclosures

/-! # Differentiation and arithmetic for analytic enclosures -/

@[expose] public section

namespace Kepler.Nli.Engines.AnalyticBase56

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Filter
open scoped Topology BigOperators

/-! ## 3. Calculus Helpers & Core `AJ` Combinator Soundness -/

theorem hasFDerivAt_coord6 (k : Fin 6) (x : Fin 6 → ℝ) :
    HasFDerivAt (fun y : Fin 6 → ℝ => y k) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 =>
      ℝ) k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).hasFDerivAt

theorem hasFDerivAt_sq6 (k : Fin 6) (x : Fin 6 → ℝ) :
    HasFDerivAt (fun y : Fin 6 → ℝ => y k * y k)
      ((2 * x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k) x :=
  ((hasFDerivAt_coord6 k x).mul (hasFDerivAt_coord6 k x)).congr_fderiv (by ext v; simp; ring)

theorem contDiff_coord6 (k : Fin 6) : ContDiff ℝ 2 (fun y : Fin 6 → ℝ => y k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).contDiff

theorem contDiff_sq6 (k : Fin 6) : ContDiff ℝ 2 (fun y : Fin 6 → ℝ => y k * y k) :=
  (contDiff_coord6 k).mul (contDiff_coord6 k)

theorem partial1_coord6 (i k : Fin 6) (x : Fin 6 → ℝ) :
    partial1 i (fun y : Fin 6 → ℝ => y k) x = if i = k then 1 else 0 := by
  unfold partial1; rw [(hasFDerivAt_coord6 k x).fderiv]
  by_cases hik : i = k <;> simp [coord, hik]

theorem partial2_coord6 (j i k : Fin 6) (x : Fin 6 → ℝ) :
    partial2 j i (fun y : Fin 6 → ℝ => y k) x = 0 := by
  unfold partial2
  rw [show (fun y => partial1 i (fun z : Fin 6 → ℝ => z k) y) = fun _ => if i = k then 1 else 0
      from funext (partial1_coord6 i k)]
  simp

theorem partial1_const6 (c : ℝ) (i : Fin 6) (x : Fin 6 → ℝ) :
    partial1 i (fun _ : Fin 6 → ℝ => c) x = 0 := by
  unfold partial1; simp

theorem partial2_const6 (c : ℝ) (j i : Fin 6) (x : Fin 6 → ℝ) :
    partial2 j i (fun _ : Fin 6 → ℝ => c) x = 0 := by
  unfold partial2; simp [partial1_const6]

theorem partial1_sq_coord6 (i k : Fin 6) (x : Fin 6 → ℝ) :
    partial1 i (fun y : Fin 6 → ℝ => y k * y k) x = if i = k then x k + x k else 0 := by
  have hd : ContDiffAt ℝ 1 (fun y : Fin 6 → ℝ => y k) x := (contDiff_coord6 k).contDiffAt.of_le (by
    norm_num)
  rw [partial1_mul hd hd i, partial1_coord6]
  by_cases hik : i = k <;> simp [hik]

theorem partial2_sq_coord6 (j i k : Fin 6) (x : Fin 6 → ℝ) :
    partial2 j i (fun y : Fin 6 → ℝ => y k * y k) x = if i = k ∧ j = k then 2 else 0 := by
  have hd : ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => y k) x := (contDiff_coord6 k).contDiffAt
  rw [partial2_mul hd hd j i, partial1_coord6, partial1_coord6, partial2_coord6]
  by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]; norm_num

theorem partial1_eq_of_hd {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (i : Fin 6) {v : ℝ}
    (hd : HasDerivAt (fun t => f (Function.update x i t)) v (x i)) :
    partial1 i f x = v := by
  have h1 : HasDerivAt (fun s => Function.update x i s) (coord i) (x i) := by
    have hupd : (fun s => Function.update x i s) = (fun s => x + (s - x i) • coord i) := by
      funext s k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord]
      by_cases h : k = i <;> simp [Function.update, Pi.single, h]
    rw [hupd]
    exact (((hasDerivAt_id (x i)).sub_const (x i)).smul_const (coord i) |>.const_add x).congr_deriv
      (by simp)
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  exact (hfd.comp_hasDerivAt (x i) h1).unique hd

theorem hd_upd_sq (x : Fin 6 → ℝ) (i k : Fin 6) :
    HasDerivAt (fun t => Function.update x i t k * Function.update x i t k)
      (if k = i then 2 * x i else 0) (x i) := by
  by_cases h : k = i
  · subst h; simp only [Function.update_self, ↓reduceIte]
    exact ((hasDerivAt_id (x k)).mul (hasDerivAt_id (x k))).congr_deriv (by simp; ring)
  · simp only [Function.update_of_ne h, h, ↓reduceIte]
    exact hasDerivAt_const (x i) (x k * x k)

theorem hd_upd_y (x : Fin 6 → ℝ) (i k : Fin 6) :
    HasDerivAt (fun t => Function.update x i t k) (if k = i then 1 else 0) (x i) := by
  by_cases h : k = i
  · subst h; simp only [Function.update_self, ↓reduceIte]; exact hasDerivAt_id (x k)
  · simp only [Function.update_of_ne h, h, ↓reduceIte]; exact hasDerivAt_const (x i) (x k)

theorem aEncl_of_ev {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hf : AEncl b f A) (hev : ∀ x, boxMemV2 b x → f =ᶠ[𝓝 x] g) : AEncl b g A where
  valid := hf.valid
  diff2 := fun x hx => (hf.diff2 x hx).congr_of_eventuallyEq (hev x hx).symm
  v_mem := by rw [← (hev _ hf.mid_mem).eq_of_nhds]; exact hf.v_mem
  g_mem := fun i => by
    have h : partial1 i g (boxMidV2 b) = partial1 i f (boxMidV2 b) := by
      unfold partial1; rw [(hev _ hf.mid_mem).symm.fderiv_eq]
    rw [h]; exact hf.g_mem i
  e_mem := fun i j ξ hξ => by
    have hp1 : (fun y => partial1 i g y) =ᶠ[𝓝 ξ] (fun y => partial1 i f y) := by
      filter_upwards [(hev ξ hξ).eventually_nhds] with y hy
      unfold partial1; rw [Filter.EventuallyEq.fderiv_eq (Filter.EventuallyEq.symm hy)]
    have h : partial2 j i g ξ = partial2 j i f ξ := by unfold partial2; rw [hp1.fderiv_eq]
    rw [h]; exact hf.e_mem i j ξ hξ

theorem aEncl_of_lower {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hd : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f x)
    (hv_m : siMem A.v (f (boxMidV2 b)))
    (hg0 : siMem A.g.g0 (partial1 0 f (boxMidV2 b)))
    (hg1 : siMem A.g.g1 (partial1 1 f (boxMidV2 b)))
    (hg2 : siMem A.g.g2 (partial1 2 f (boxMidV2 b)))
    (hg3 : siMem A.g.g3 (partial1 3 f (boxMidV2 b)))
    (hg4 : siMem A.g.g4 (partial1 4 f (boxMidV2 b)))
    (hg5 : siMem A.g.g5 (partial1 5 f (boxMidV2 b)))
    (he00 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h00 (partial2 0 0 f ξ))
    (he10 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h10 (partial2 0 1 f ξ))
    (he11 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h11 (partial2 1 1 f ξ))
    (he20 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h20 (partial2 0 2 f ξ))
    (he21 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h21 (partial2 1 2 f ξ))
    (he22 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h22 (partial2 2 2 f ξ))
    (he30 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h30 (partial2 0 3 f ξ))
    (he31 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h31 (partial2 1 3 f ξ))
    (he32 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h32 (partial2 2 3 f ξ))
    (he33 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h33 (partial2 3 3 f ξ))
    (he40 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h40 (partial2 0 4 f ξ))
    (he41 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h41 (partial2 1 4 f ξ))
    (he42 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h42 (partial2 2 4 f ξ))
    (he43 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h43 (partial2 3 4 f ξ))
    (he44 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h44 (partial2 4 4 f ξ))
    (he50 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h50 (partial2 0 5 f ξ))
    (he51 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h51 (partial2 1 5 f ξ))
    (he52 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h52 (partial2 2 5 f ξ))
    (he53 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h53 (partial2 3 5 f ξ))
    (he54 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h54 (partial2 4 5 f ξ))
    (he55 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h55 (partial2 5 5 f ξ)) :
    AEncl b f A where
  valid := hv
  diff2 := hd
  v_mem := hv_m
  g_mem := fun i => by fin_cases i <;> assumption
  e_mem := fun i j ξ hξ => by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact he00 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 1 0]; exact he10 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 2 0]; exact he20 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 3 0]; exact he30 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 0]; exact he40 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 0]; exact he50 ξ hξ
    · exact he10 ξ hξ
    · exact he11 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 2 1]; exact he21 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 3 1]; exact he31 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 1]; exact he41 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 1]; exact he51 ξ hξ
    · exact he20 ξ hξ
    · exact he21 ξ hξ
    · exact he22 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 3 2]; exact he32 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 2]; exact he42 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 2]; exact he52 ξ hξ
    · exact he30 ξ hξ
    · exact he31 ξ hξ
    · exact he32 ξ hξ
    · exact he33 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 3]; exact he43 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 3]; exact he53 ξ hξ
    · exact he40 ξ hξ
    · exact he41 ξ hξ
    · exact he42 ξ hξ
    · exact he43 ξ hξ
    · exact he44 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 4]; exact he54 ξ hξ
    · exact he50 ξ hξ
    · exact he51 ξ hξ
    · exact he52 ξ hξ
    · exact he53 ξ hξ
    · exact he54 ξ hξ
    · exact he55 ξ hξ

theorem aEncl_const_add {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {cI : SI} {cR : ℝ} (hc : siMem cI cR) :
    AEncl b (fun x => cR + f x) ⟨siAddK cI A.v, A.g, A.h⟩ where
  valid := hA.valid
  diff2 := fun x hx => contDiffAt_const.add (hA.diff2 x hx)
  v_mem := siMem_addK hc hA.v_mem
  g_mem := fun i => by
    rw [partial1_add contDiffAt_const ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) i,
        partial1_const6, zero_add]; exact hA.g_mem i
  e_mem := fun i j ξ hξ => by
    rw [partial2_add contDiffAt_const (hA.diff2 ξ hξ) j i,
        partial2_const6, zero_add]; exact hA.e_mem i j ξ hξ

theorem aNeg_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => -f x) (aNeg A) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).neg
  v_mem := siMem_negK hA.v_mem
  g_mem := fun i => by
    have hp : partial1 i (fun x => -f x) (boxMidV2 b) = -partial1 i f (boxMidV2 b) := by
      unfold partial1; change (fderiv ℝ (-f) (boxMidV2 b)) _ = _; rw [fderiv_neg]; rfl
    have hgi := hA.g_mem i
    rw [hp]; fin_cases i <;> exact siMem_negK hgi
  e_mem := fun i j ξ hξ => by
    have hp1 : (fun y => partial1 i (fun x => -f x) y) = fun y => -partial1 i f y := by
      funext y; unfold partial1; change (fderiv ℝ (-f) y) _ = _; rw [fderiv_neg]; rfl
    have hp2 : partial2 j i (fun x => -f x) ξ = -partial2 j i f ξ := by
      unfold partial2; rw [hp1]; change (fderiv ℝ (-fun y => partial1 i f y) ξ) _ = _; rw
        [fderiv_neg]; rfl
    have heij := hA.e_mem i j ξ hξ
    rw [hp2]; fin_cases i <;> fin_cases j <;> exact siMem_negK heij

theorem aAdd_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x + g x) (aAdd A B) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).add (hB.diff2 x hx)
  v_mem := siMem_addK hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_add ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le
      (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i <;> exact siMem_addK hga hgb
  e_mem := fun i j ξ hξ => by
    rw [partial2_add (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ; have heb := hB.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_addK hea heb

theorem aSub_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x - g x) (aSub A B) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).sub (hB.diff2 x hx)
  v_mem := siMem_subK hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_sub ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le
      (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i <;> exact siMem_subK hga hgb
  e_mem := fun i j ξ hξ => by
    rw [partial2_sub (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ; have heb := hB.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_subK hea heb

theorem aMulK_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {kI : SI} {kR : ℝ} (hk : siMem kI kR) :
    AEncl b (fun x => f x * kR) (aMulK A kI) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul contDiffAt_const
  v_mem := siMem_mul56K hA.v_mem hk
  g_mem := fun i => by
    rw [partial1_mul ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) contDiffAt_const i,
        partial1_const6, mul_zero, zero_add, mul_comm]
    have hga := hA.g_mem i
    fin_cases i <;> exact siMem_mul56K hga hk
  e_mem := fun i j ξ hξ => by
    rw [partial2_mul (hA.diff2 ξ hξ) contDiffAt_const j i,
        partial1_const6, partial1_const6, partial2_const6,
        mul_zero, zero_mul, mul_zero, zero_add, add_zero, zero_add, mul_comm]
    have hea := hA.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_mul56K hea hk

theorem aDbl_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => f x + f x) (aDbl A) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).add (hA.diff2 x hx)
  v_mem := siMem_dblK hA.v_mem
  g_mem := fun i => by
    rw [partial1_add ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hA.diff2 _ hA.mid_mem).of_le
      (by norm_num)) i]
    have hga := hA.g_mem i
    fin_cases i <;> exact siMem_dblK hga
  e_mem := fun i j ξ hξ => by
    rw [partial2_add (hA.diff2 ξ hξ) (hA.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_dblK hea

end Kepler.Nli.Engines.AnalyticBase56
