/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralAllocationTaylor

/-! General adjacent-integer and cubic-order quantization join. Its analytic
interface is the actual curve's contact and fraction shape. All discrete
feasibility, product separation, positive Q and compact-uniform constants are
derived here. Actual literal-H specialization is a separate source join. -/

@[expose] public section


noncomputable section
open Filter Asymptotics
open scoped Topology
namespace C149.GeneralAllocationQuantization
open C149.GeneralAllocationScalar C149.GeneralAllocationAdjacent
open C149.GeneralAllocationTaylor C149IntegerRounding

/-- The fraction value is nondecreasing up to the contact fraction on the admissible positive
branch and nonincreasing thereafter, for inputs strictly between contact and saturation. -/
structure FractionShape (H : ℝ → ℝ) (a beta contact : ℝ) : Prop where
  before : ∀ xi, contact < xi → xi < beta → ∀ u v,
    0 < u → 0 ≤ fractionInput beta xi u → u ≤ v → v ≤ theta beta contact xi →
    fractionValue H a beta xi u ≤ fractionValue H a beta xi v
  after : ∀ xi, contact < xi → xi < beta → ∀ u v,
    theta beta contact xi ≤ u → u ≤ v → fractionValue H a beta xi v ≤ fractionValue H a beta xi u

theorem eventually_adjacent_fractions_uniform (H : ℝ → ℝ) (a beta contact L U : ℝ)
    (hc : 0 < contact) (hcb : contact < beta) (hL : contact < L) (hU : U < beta)
    (hs : FractionShape H a beta contact) :
    ∀ᶠ N : ℕ in atTop, ∀ xi ∈ Set.Icc L U,
      finiteAllocation H a beta N xi=max (a*xi)
        (max (fractionValue H a beta xi ((⌊(N:ℝ)*theta beta contact xi⌋:ℝ)/(N:ℝ)))
          (fractionValue H a beta xi ((⌈(N:ℝ)*theta beta contact xi⌉:ℝ)/(N:ℝ)))) := by
  filter_upwards [eventually_floor_feasible_uniform beta contact L U hc hcb hU] with N hN xi hxi
  have hxc : contact < xi := hL.trans_le hxi.1
  have hxb : xi < beta := hxi.2.trans_lt hU
  have hb := adjacent_bounds hN.1 beta contact xi hxc hxb
  have hf := finiteAllocation_adjacent_of_shape H a beta contact hc.le hN.1 xi hxc hxb
    (hs.before xi hxc hxb) (hs.after xi hxc hxb)
  rw [candidateValue_fraction H a beta hN.1 (hN.2 xi hxi).1 hb.1 xi (hN.2 xi hxi).2,
    ceil_candidateValue_fraction H a beta contact hc.le hN.1 xi hxc hxb] at hf
  have hp : 0 ≤ (N:ℝ)*theta beta contact xi := mul_nonneg (Nat.cast_nonneg N)
    (theta_mem beta contact xi hxc hxb).1.le
  simpa only [natCast_floor_eq_intCast_floor hp,natCast_ceil_eq_intCast_ceil hp] using hf

theorem product_gap (H : ℝ → ℝ) (a beta contact xi : ℝ) :
    contactLine H a beta contact xi-a*xi=(a-deriv H contact)*(beta-xi) := by
  unfold contactLine
  ring

/-- The general Section 6 / Appendix C expansion, with the exact real
integer distance and a remainder uniform on every compact chord interval.
The positive coefficient is the printed derivative formula, not a fitted
constant or a lower bound of positive order N^-2 at every N. -/
theorem uniform_quantization_bound (H : ℝ → ℝ) (a beta contact L U : ℝ)
    (hc : 0 < contact) (hcb : contact < beta) (hL : contact < L) (hU : U < beta)
    (hH : ContDiffAt ℝ 3 H contact)
    (ht : H contact + (beta - contact) * deriv H contact = a * beta)
    (hlambda : deriv H contact < a) (hneg : deriv (deriv H) contact < 0)
    (hs : FractionShape H a beta contact) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ xi ∈ Set.Icc L U,
      |contactLine H a beta contact xi-finiteAllocation H a beta N xi-
        coefficient H beta contact xi*distanceZ ((N:ℝ)*theta beta contact xi)^2/(N:ℝ)^2|
          ≤ C/(N:ℝ)^3 := by
  obtain ⟨δ,hδ,C,hC,hlocal⟩ := uniform_cubic H a beta contact L U hH hcb ht hU
  let A := Set.Icc L U
  let eta : ℝ := (a-deriv H contact)*(beta-U)
  have heta : 0 < eta := mul_pos (sub_pos.mpr hlambda) (sub_pos.mpr hU)
  have hQ : ∀ x : A, 0 ≤ coefficient H beta contact x := by
    intro x
    exact (coefficient_pos H beta contact x hcb (x.property.2.trans_lt hU) hneg).le
  have hgap : ∀ x : A, eta ≤ contactLine H a beta contact x-a*(x:ℝ) := by
    intro x
    rw [product_gap]
    exact mul_le_mul_of_nonneg_left (by linarith [x.property.2]) (sub_pos.mpr hlambda).le
  have hK : ∀ x : A, coefficient H beta contact x ≤ coefficient H beta contact U := by
    intro x
    exact coefficient_le H beta contact x U hcb hU x.property.2 hneg.le
  have he := eventually_uniform_rounding_error_bound_with_product
    (A:=A) (f:=fun x u => fractionValue H a beta x u)
    (E:=fun x => contactLine H a beta contact x) (Q:=fun x => coefficient H beta contact x)
    (θ:=fun x => theta beta contact x) (P:=fun x => a*(x:ℝ))
    hδ hQ hC heta hgap hK (fun x u hu => hlocal x x.property u hu)
  have hf := eventually_adjacent_fractions_uniform H a beta contact L U hc hcb hL hU hs
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hf] with N heN hfN xi hxi
  have hb := heN (⟨xi,hxi⟩ : A)
  change |contactLine H a beta contact xi-max (a*xi)
    (max (fractionValue H a beta xi ((⌊(N:ℝ)*theta beta contact xi⌋:ℝ)/N))
      (fractionValue H a beta xi ((⌈(N:ℝ)*theta beta contact xi⌉:ℝ)/N)))-
    coefficient H beta contact xi*distanceZ ((N:ℝ)*theta beta contact xi)^2/(N:ℝ)^2|
      ≤ C/(N:ℝ)^3 at hb
  rw [hfN xi hxi]
  exact hb

theorem quantization_isBigO (H : ℝ → ℝ) (a beta contact xi : ℝ)
    (hc : 0 < contact) (hcb : contact < beta) (hxi : contact < xi) (hxb : xi < beta)
    (hH : ContDiffAt ℝ 3 H contact)
    (ht : H contact + (beta - contact) * deriv H contact = a * beta)
    (hlambda : deriv H contact < a) (hneg : deriv (deriv H) contact < 0)
    (hs : FractionShape H a beta contact) :
    (fun N : ℕ => contactLine H a beta contact xi-finiteAllocation H a beta N xi-
      coefficient H beta contact xi*distanceZ ((N:ℝ)*theta beta contact xi)^2/(N:ℝ)^2)
      =O[atTop] (fun N : ℕ => (1:ℝ)/(N:ℝ)^3) := by
  obtain ⟨C,hC,hb⟩ := uniform_quantization_bound H a beta contact xi xi hc hcb hxi hxb
    hH ht hlambda hneg hs
  apply Asymptotics.isBigO_iff.2
  refine ⟨C,?_⟩
  filter_upwards [hb] with N hN
  simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(N:ℝ)^3),mul_one_div]
    using hN xi ⟨le_rfl,le_rfl⟩

end C149.GeneralAllocationQuantization
