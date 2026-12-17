/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.Calibration

/-! # Local clock inference on C19. Comparison -/

@[expose] public section

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

theorem uZero (q) : U (shift q 0) = u₀ := by rw [U,yZero]; rfl
theorem vZero (q) : V (shift q 0) = v₀ := by rw [V,yZero]; rfl
theorem jZero (q) : J (shift q 0) = 1 := by rw [J,shift0]; ring

theorem dPK (q) : HasDerivAt (fun s => pk q s (shift q s)) (pRate q) 0 := by
  have t := hasDerivAt_id' (0:ℝ)
  have l := ((((dU q).mul_const a).sub_const 1).sub t).pow 2
  have m := (((dU q).sub (t.const_mul q)).pow 2).const_mul j
  convert (l.add m).const_mul bath using 1
  · rfl
  simp only [Pi.sub_apply,uZero,pRate]; ring

theorem dCK (q) : HasDerivAt (fun s => ck (shift q s)) cRate 0 := by
  have e := dV q
  have g := dJ q
  convert (((e.pow 2).sub (((e.const_mul 2).mul g).mul_const b)).add (g.pow 2)).const_mul (r^2)
    using 1
  · rfl
  simp only [vZero,jZero,cRate]; ring

theorem dMeter (q) : HasDerivAt (actual q) (eRate q) 0 := by
  have k := ((dPK q).add (dCK q)).div_const (2*h^2)
  have z := (dY q)
  have pot := ((((z.sub_const 361).pow 6).div_const (4*19^8)).add
    ((z.mul_const bath).div_const 2)).add_const (bath^2/4)
  have spr := ((dShift q).pow 2).const_mul (12*r^2)
  rw [show actual q = meter q from funext (measured q)]
  convert (k.add pot).add spr using 1
  · rfl
  rw [yZero,shift0]; unfold eRate; ring

theorem rates : 4900 < inferredRate ∧ inferredRate < 5000 ∧
    1900 < eRate 5 ∧ eRate 5 < 2100 ∧ 29000 < eRate (-5) ∧ eRate (-5) < 31000 := by
  norm_num [inferredRate,eRate,pRate,cRate,dj,dv,du,dy,dx,u₀,v₀,a,b,j,
    V2.centeredPhaseRateSq,f,h,D,K,bath,Stage2.slope,w,r]

end Dent.Inference

namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Only the central clock differs on the release layer. The apparent density
in its neighbors has the opposite sign, with the reverse C19 weights. -/
theorem rim (q s : ℝ) (d : C19Neighbor) :
    decode (observed q s) (nb O d) =
      -(c19Weight d/24)*decode (observed q s) O := by
  have rev : c19Weight (c19Reverse d) = c19Weight d := by fin_cases d <;> rfl
  have back : nb (nb O d) (c19Reverse d) = O := infiniteGeometry.neighbor_reverse O d
  have z (k : C19Neighbor) (hk : k ≠ c19Reverse d) :
      observed q s (nb (nb O d) k) = 0 :=
    ordinary _ _ _ (fun e => hk (Point.nb_unique _ (e.trans back.symm)))
  rw [central]
  unfold decode FlatClock.L radialLaplacian
  simp only [← show nb = infiniteGeometry.neighbor from rfl,ordinary _ _ _ (face0 d)]
  rw [Finset.sum_eq_single_of_mem (c19Reverse d) (Finset.mem_univ _) (by
    intro k _ hk; rw [z k hk]; ring),back,read,normalizedWeight,rev,
      show mark O s = s by simp [mark]]
  ring

theorem sum_zero (q s : ℝ) :
    decode (observed q s) O + ∑ d, decode (observed q s) (nb O d) = 0 := by
  simp only [rim,← Finset.sum_mul,Finset.sum_neg_distrib,← Finset.sum_div,total_weight]
  ring

theorem no_tail (q s : ℝ) (i : Dent.Site) (hi : i ≠ O) (h : ∀ d, nb i d ≠ O) :
    decode (observed q s) i = 0 := by
  have z (d) := ordinary q s _ (h d)
  simp [decode,FlatClock.L,radialLaplacian,ordinary q s i hi,
    ← show nb = infiniteGeometry.neighbor from rfl,z]

theorem same_clocks (q s) : observed (-q) s = observed q s := by
  funext i
  simp only [read,shift,neg_sq]

theorem quiet (q) : decode (observed q 0) O = 0 := by
  simp [central,shift0,ratio]

end Dent.Inference

namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

theorem bounds {g : ℝ → ℝ} {m l u : ℝ} (d : HasDerivAt g m 0) (lo : l < m) (hi : m < u) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), l*s < g s - g 0 ∧ g s - g 0 < u*s := by
  have z := d.tendsto_slope_zero_right
  filter_upwards [z.eventually (Ioo_mem_nhds lo hi),self_mem_nhdsWithin] with s e hs
  change 0 < s at hs
  simp only [zero_add,smul_eq_mul,← div_eq_inv_mul] at e
  exact ⟨(lt_div_iff₀ hs).mp e.1,(div_lt_iff₀ hs).mp e.2⟩

/-- Static inverse applied to the positive phase preparation. -/
def apparent (s : ℝ) := decode (observed 5 s) O

/-- Change in central energy from the unmarked reference. -/
def excess (q s : ℝ) := actual q s - actual q 0

theorem order {s x y z : ℝ} (hs : 0 < s)
    (hx : 4900 * s < x ∧ x < 5000 * s) (hy : 1900 * s < y ∧ y < 2100 * s)
    (hz : 29000 * s < z ∧ z < 31000 * s) :
    0 < y ∧ 2*y < x ∧ x < z := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem comparison : ∀ᶠ s in 𝓝[>] (0:ℝ),
    0 < excess 5 s ∧ 2 * excess 5 s < apparent s ∧ apparent s < excess (-5) s := by
  obtain ⟨a,b,c,d,e,f⟩ := rates
  filter_upwards [bounds (dDecode 5) a b,bounds (dMeter 5) c d,
    bounds (dMeter (-5)) e f,self_mem_nhdsWithin] with s x y z hs
  change 0 < s at hs
  rw [quiet,sub_zero] at x
  exact order hs x y z

theorem local_reference (q s i) (e : i ≠ O) :
    V37CycleClockLoad.clock (state (path q s 2)) i = χref/19 := by
  have u := ordinary q s i e
  unfold observed at u
  linarith only [u]

theorem two_clock (q s) :
    observed q s O = 1 - V37CycleClockLoad.clock (state (path q s 2)) O /
      V37CycleClockLoad.clock (state (path q s 2)) R := by
  rw [local_reference _ _ _ R_ne]; rfl

theorem initial_excess (q s : ℝ) (hs : 0 < s) :
    wt ((path q 0 1).p O) < wt ((path q s 1).p O) := by
  change wt ((hit q 0).p O) < wt ((hit q s).p O)
  simp only [hit,mark,ite_true,boost_norm]
  apply mul_lt_mul_of_pos_left _ background_interior.1
  rw [← im2]
  nlinarith only [hs,sq_nonneg s,mul_nonneg (mul_nonneg (sq_nonneg wave.im)
    (sq_nonneg q)) (sq_nonneg s)]

theorem positive_clock (s : ℝ) (p : 0 < apparent s) : 0 < observed 5 s O := by
  rw [apparent,central] at p
  rw [read,show mark O s = s by simp [mark]]
  exact pos_of_mul_pos_right p (mul_nonneg (by norm_num) background_interior.2.1.le)

/-- Finite release, calibration error and compensation on the same histories. -/
structure Reading (s : ℝ) : Prop where
  launch : ∀ q, Stage1.FreelyEvolves h (fun n => state (path q s n))
  control : ∀ q, Stage1.FreelyEvolves h (fun n => state (path q 0 n))
  initiallyUniform : ∀ q i, (path q s 0).c i = (path q 0 0).c i ∧
    (path q s 1).c i = (path q 0 1).c i
  compact : ∀ q i, i ≠ O →
    (path q s 0).p i = (path q 0 0).p i ∧ (path q s 1).p i = (path q 0 1).p i
  loaded : ∀ q, wt ((path q 0 1).p O) < wt ((path q s 1).p O)
  released : ∀ q i, (path q s 2).p i = (path q 0 2).p i
  dent : 0 < observed 5 s O
  indistinguishable : observed (-5) s = observed 5 s
  bias : 0 < excess 5 s ∧ 2 * excess 5 s < apparent s ∧ apparent s < excess (-5) s
  compensated : apparent s + ∑ d, decode (observed 5 s) (nb O d) = 0
  noExterior : ∀ i, i ≠ O → observed 5 s i = 0

theorem residual_clock_bias :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Reading s := by
  filter_upwards [comparison,self_mem_nhdsWithin] with s b hs
  refine ⟨fun q => native_free q s,fun q => native_free q 0,
    fun q i => ⟨(unmarked q s i).1,(unmarked q s i).2.1⟩,
    fun q i => untouched q s i,fun q => initial_excess q s hs,
    fun q i => (unmarked q s i).2.2,positive_clock s (by linarith only [b]),
    same_clocks 5 s,b,sum_zero 5 s,fun i => ordinary 5 s i⟩

theorem exists_local_excess : ∃ s : ℝ, 0 < s ∧ Reading s :=
  ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and residual_clock_bias).exists

end Dent.Inference
