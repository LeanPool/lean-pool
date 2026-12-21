/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CYLimit
public import LeanPool.LiYau.Form.JetPair

/-! # From doubling, Poincaré and Cheng–Yau to weak Bakry–Émery at the same radius -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel

/-- The bound on the elliptic gradient obtained from the weak Bakry–Émery estimate. -/
def ellipticCost (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  36*C*(1+correctionCost hc hC*(nashPair hc hC+1))

omit K m Dbl P in
theorem cy_scale_end (ht : 0 < t) (M : ℝ) :
    cyEnd (correctionCost hc hC) C M ((nashPair hc hC+1)*M/t) (√t/3) =
      ellipticCost hc hC / √t * M := by
  unfold cyEnd cyStart ellipticCost
  generalize correctionCost hc hC = H
  generalize nashPair hc hC = B
  have e : ∀ s : ℝ, 0 < s →
      3*(M+H*(s/3)^2*((B+1)*M/s^2))*(C/(s/3/4)) +
        96*H*C*((B+1)*M/s^2)*(s/3) = 36*C*(1+H*(B+1))/s*M := by
    intro s hs
    field_simp
    ring
  simpa only [sq_sqrt ht.le] using e (√t) (sqrt_pos.mpr ht)

theorem elliptic_pair (Y : h.HasCYBound d R C) (hR : 0 < R) (ht : 0 < t) (j : t ≤ R ^ 2)
    {f : X → ℝ} (i : MemLp f 2 μ) (b : ∀ y, |f y| ≤ M) (hM : 0 < M) :
    ∀ᵐ x ∂μ, √(h.localGamma d (fun x => ∫ y, p t x y * f y ∂μ) x) ≤
      ellipticCost hc hC / √t * M := by
  let v := i.toLp f
  let w := -h.jet 1 t v
  obtain ⟨a,e,z⟩ := h.jet_operator 0 ht v
  rw [h.jet_zero] at e
  have l : D.HasOperator (D.j a) w := ⟨a,rfl,z⟩
  have g := K.pair_version i ht
  have q : ∀ᵐ x ∂μ, |D.j a x| ≤ M := by
    rw [e]
    filter_upwards [g] with x hx
    rw [hx]
    exact K.pair_bound i b ht x
  have u : ∀ᵐ x ∂μ, |v x| ≤ M := i.coeFn_toLp.mono fun x hx => hx.symm ▸ b x
  have y : ∀ᵐ x ∂μ, |w x| ≤ (nashPair hc hC+1)*M/t := by
    filter_upwards [K.jet_one_version h ht v,Lp.coeFn_neg (h.jet 1 t v)] with x hx hy
    unfold w
    rw [hy,Pi.neg_apply,abs_neg,hx]
    exact (K.nash_pair h d m hc Dbl hC P hR ht j hM.le u x).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hM.le) ht.le)
  have a' := nashPair_nonneg hc hC
  have b' := sqrt_pos.mpr ht
  have z' := K.cy_generator h d m hc Dbl hC P l Y (show 0 < √t/3 by positivity)
    (by linarith [(sqrt_le_sqrt j).trans_eq (sqrt_sq hR.le)]) hM.le (by positivity) q y
  rw [cy_scale_end hc hC ht M] at z'
  have r : ⇑(D.j a) =ᵐ[μ] fun x => ∫ y, p t x y * f y ∂μ := by rw [e];exact g
  filter_upwards [z',h.localGamma_global d r] with x hx hy
  rwa [hy]

theorem elliptic_to_wbe (Y : h.HasCYBound d R C) (hR : 0 < R) :
    h.HasWBE d p R (ellipticCost hc hC) := by
  intro t ht j f i M b k
  by_cases a : 0 < M
  · exact K.elliptic_pair h d m hc Dbl hC P Y hR ht j (mem_compact i ⟨M,b⟩ k) b a
  have z (x) : f x = 0 := abs_nonpos_iff.mp ((b x).trans (not_lt.mp a))
  simp only [z,mul_zero,integral_zero]
  filter_upwards [h.localGamma_constant d 0] with x hx
  rw [hx,sqrt_zero]
  have e := le_antisymm (not_lt.mp a) ((abs_nonneg _).trans (b x))
  rw [e,mul_zero]

/-- Under doubling and Poincaré the estimate already implies the version with
domain membership, at exactly the same radius and with the same constant.
The reverse implication above used only the estimate. -/
theorem hasCY_iff_bound (hR : 0 < R) : h.HasCY d R C ↔ h.HasCYBound d R C := by
  refine ⟨fun Y => Y.bound h d, ?_⟩
  intro Y z r a j u q n
  have W := K.elliptic_to_wbe h d m hc Dbl hC P Y hR
  have W' := W.mono h d (le_max_right 0 _)
  have phi := K.wbe_weak_phi h d m hc Dbl (le_max_left 0 _) W' hR
  exact ⟨h.harmonic_log_local d m phi hR (lt_of_lt_of_le one_pos (le_max_left _ _))
    isOpen_ball q n, Y z r a j u q n⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
