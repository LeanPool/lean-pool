/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.Chudnovsky.Quasiperiods
public import LeanPool.Chudnovsky.WeierstrassMore
public import LeanPool.ClassicalEllipticFunctions.WeierstrassP
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The Laurent expansion and the quasi-periodicity of the Weierstrass `ζ` function

This file declares no Weierstrass `ζ` function and no quasi-period map of its own. It works with
the `ζ` function of a lattice `L`, `ζ(z) = 1/z + Σ'_{w ≠ 0} (1/(z − w) + 1/w + z/w²)`, its
quasi-periods `η₁ = 2ζ(ω₁/2)`, `η₂ = 2ζ(ω₂/2)` and the identities `ζ' = −℘`, `ζ(−z) = −ζ(z)`,
`ζ(z + ω₁) = ζ(z) + η₁`, `ζ(z + ω₂) = ζ(z) + η₂` of the `Chudnovsky` project
(`PeriodPair.weierstrassZeta`, `PeriodPair.eta₁`, `PeriodPair.eta₂`,
`PeriodPair.deriv_weierstrassZeta`, `PeriodPair.weierstrassZeta_neg`,
`PeriodPair.weierstrassZeta_add_ω₁`, `PeriodPair.weierstrassZeta_add_ω₂`), and derives the
following from them.

## Main results

* `hasSum_weierstrassZeta_sub_inv`: if `r ≤ ‖l‖` for every nonzero period `l` (for instance `r`
  the least norm of a nonzero period), then `ζ(z) − 1/z = −Σ_{k ≥ 0} G_{2k+4} z^{2k+3}` for
  `‖z‖ < r`, that is `ζ(z) = 1/z − G₄z³ − G₆z⁵ − ⋯`;
* `iteratedDeriv_weierstrassZeta_sub_inv`: the Taylor coefficients of `ζ(z) − 1/z` at `0`: its
  derivative of order `n + 1` at `0` is `−(n + 1)! G_{n+2}` for `n ≥ 1`;
* `weierstrassZeta_add_int_mul_add`: `ζ(z + mω₁ + nω₂) = ζ(z) + mη₁ + nη₂` off the lattice, so
  every period `l` has the quasi-period `ζ(z + l) − ζ(z)`, independent of `z`
  (`weierstrassZeta_add_sub_eq_add_sub`), additive in `l` (`weierstrassZeta_add_add_sub`), and
  equal to `2ζ(l/2)` when `l/2` is not a period (`weierstrassZeta_add_of_half_notMem`);
* `weierstrassZeta_half_periods_sum`: `ζ(ω₁/2) + ζ(ω₂/2) + ζ(−(ω₁ + ω₂)/2) = 0`;
* `weierstrassZeta_add_sub_eq_tsum`: for a nonzero period `ω`,
  `ζ(z + ω) − ζ(z) = 3/ω − ω² Σ'_{a ≠ 0, ω} 1/(a²(a − ω))`, an absolutely convergent lattice sum;
* `tendsto_sub_mul_weierstrassZeta`: `ζ` has a simple pole of residue `1` at every period.
-/

@[expose] public section

namespace LeanPool.ClassicalEllipticFunctions

open Complex PeriodPair Filter
open scoped Topology Nat

variable (L : PeriodPair)

/-! ### The series of `ζ(z) − 1/z` near `0` -/

/-- The term `1/(z − l) + 1/l + z/l²` of the `ζ` series, indexed by the whole lattice, with the
term of `l = 0` set to `0`. -/
private noncomputable def zetaSummand (l : L.lattice) : ℂ → ℂ :=
  if l.val = 0 then 0 else fun z => weierstrassZetaTerm z l

/-- `ζ(z) − 1/z`, as the sum of `zetaSummand` on the whole plane. -/
private noncomputable def zetaExcept (z : ℂ) : ℂ := ∑' l : L.lattice, zetaSummand L l z

private theorem weierstrassZeta_eq (z : ℂ) : L.weierstrassZeta z = 1 / z + zetaExcept L z := by
  rw [PeriodPair.weierstrassZeta, zetaExcept]
  congr 1
  rw [show (∑' l : {l : L.lattice // l ≠ 0}, weierstrassZetaTerm z (l.val : ℂ)) =
      ∑' l : ({l | l ≠ 0} : Set L.lattice), weierstrassZetaTerm z (l.val : ℂ) from rfl,
    tsum_subtype (s := {l : L.lattice | l ≠ 0}) (f := fun l => weierstrassZetaTerm z (l : ℂ))]
  congr 1 with l
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, zetaSummand, ne_eq,
    ZeroMemClass.coe_eq_zero]
  split_ifs <;> simp_all

private theorem zetaExcept_eq : zetaExcept L = fun u => L.weierstrassZeta u - 1 / u := by
  funext u
  rw [weierstrassZeta_eq]
  ring

private theorem norm_zetaSummand_le (r : ℝ) (hr : 0 < r) (s : ℂ) (hs : ‖s‖ < r) (l : ℂ)
    (h : 2 * r ≤ ‖l‖) : ‖weierstrassZetaTerm s l‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl : 0 < ‖l‖ := by linarith
  have hl0 : l ≠ 0 := norm_pos_iff.1 hl
  have hsl' : ‖l‖ / 2 ≤ ‖s - l‖ := by
    rw [norm_sub_rev]; linarith [norm_sub_norm_le l s]
  have hsl : s - l ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hsl'; linarith
  have e : weierstrassZetaTerm s l = s ^ 2 / (l ^ 2 * (s - l)) := by
    rw [weierstrassZetaTerm]
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_pow, Real.rpow_neg hl.le,
    show ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ (3 : ℕ) by norm_cast]
  calc ‖s‖ ^ 2 / (‖l‖ ^ 2 * ‖s - l‖) ≤ r ^ 2 / (‖l‖ ^ 2 * (‖l‖ / 2)) := by
        gcongr
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ := by field_simp

private theorem hasSumLocallyUniformly_zetaExcept :
    HasSumLocallyUniformly (zetaSummand L) (zetaExcept L) := by
  refine L.hasSumLocallyUniformly_aux (f := zetaSummand L)
    (u := fun r l => 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  simp only [zetaSummand]
  split_ifs
  · simp only [Pi.zero_apply, norm_zero]; positivity
  · exact norm_zetaSummand_le r hr s hs l h

private theorem differentiableAt_zetaSummand (l : L.lattice) {x : ℂ} (hx : l.val = 0 ∨ x ≠ l) :
    DifferentiableAt ℂ (zetaSummand L l) x := by
  simp only [zetaSummand]
  split_ifs with h
  · exact differentiableAt_const _
  · have hx' : x - l ≠ 0 := sub_ne_zero.2 (hx.resolve_left h)
    unfold weierstrassZetaTerm
    exact .add (.add (.div (by fun_prop) (by fun_prop) hx') (by fun_prop)) (by fun_prop)

private theorem differentiableOn_zetaExcept :
    DifferentiableOn ℂ (zetaExcept L) (L.lattice \ {0})ᶜ := by
  refine (hasSumLocallyUniformly_zetaExcept L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i _ ↦ ?_) L.isOpen_compl_lattice_sdiff
  intro x hx
  refine (differentiableAt_zetaSummand L i ?_).differentiableWithinAt
  by_cases hi : i.val = 0
  · exact .inl hi
  · exact .inr fun e => hx ⟨e ▸ i.property, e ▸ hi⟩

private theorem analyticAt_zetaExcept : AnalyticAt ℂ (zetaExcept L) 0 :=
  (differentiableOn_zetaExcept L).analyticAt (L.compl_lattice_sdiff_singleton_mem_nhds 0)

private theorem zetaExcept_zero : zetaExcept L 0 = 0 := by
  have h := L.weierstrassZeta_neg 0
  rw [weierstrassZeta_eq, neg_zero, weierstrassZeta_eq] at h
  simp only [div_zero, zero_add] at h
  exact CharZero.eq_neg_self_iff.1 h

/-- Off the lattice, `(ζ(z) − 1/z)' = −℘(z) + 1/z²`, from `ζ' = −℘`. -/
private theorem deriv_zetaExcept_of_notMem {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (zetaExcept L) z = -L.weierstrassPExcept 0 z := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ L.lattice.zero_mem)
  have hζ : HasDerivAt L.weierstrassZeta (-℘[L] z) z := by
    have := (L.differentiableOn_weierstrassZeta.differentiableAt
      ((isOpen_compl_lattice L).mem_nhds hz)).hasDerivAt
    rwa [L.deriv_weierstrassZeta z hz] at this
  have hinv : HasDerivAt (fun u : ℂ => 1 / u) (-(z ^ 2)⁻¹) z := by
    simpa only [one_div] using hasDerivAt_inv hz0
  rw [zetaExcept_eq, show (fun u => L.weierstrassZeta u - 1 / u) =
    L.weierstrassZeta - fun u => 1 / u from rfl, (hζ.sub hinv).deriv,
    ← L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩ z]
  simp only [sub_zero, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero]
  ring

/-- Near `0`, `(ζ(z) − 1/z)' = −℘(z) + 1/z²`, the right side being extended by continuity
at `0`. -/
private theorem deriv_zetaExcept_eventuallyEq :
    deriv (zetaExcept L) =ᶠ[𝓝 0] fun z => -L.weierstrassPExcept 0 z := by
  have hU := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have hpunct : deriv (zetaExcept L) =ᶠ[𝓝[≠] 0] fun z => -L.weierstrassPExcept 0 z := by
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with z hz hz0
    exact deriv_zetaExcept_of_notMem L fun h => hz ⟨h, hz0⟩
  have h0 : deriv (zetaExcept L) 0 = -L.weierstrassPExcept 0 0 := by
    have h1 := ((analyticAt_zetaExcept L).deriv.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hpunct
    have h2 := ((L.analyticAt_weierstrassPExcept 0).continuousAt.neg.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ)))
    exact tendsto_nhds_unique h1 h2
  filter_upwards [hU] with z hz
  by_cases hz0 : z = 0
  · rw [hz0]; exact h0
  · exact deriv_zetaExcept_of_notMem L fun h => hz ⟨h, hz0⟩

/-! ### The Laurent expansion at `0` -/

/-- `ζ(z) − 1/z` is analytic at `0`. -/
theorem analyticAt_weierstrassZeta_sub_inv :
    AnalyticAt ℂ (fun u => L.weierstrassZeta u - 1 / u) 0 := by
  rw [← zetaExcept_eq]
  exact analyticAt_zetaExcept L

/-- **The Taylor coefficients of `ζ(z) − 1/z` at `0`.** The derivative of order `n + 1` of
`ζ(z) − 1/z` at `0` is `−(n + 1)! G_{n+2}` for `n ≥ 1`. -/
theorem iteratedDeriv_weierstrassZeta_sub_inv {n : ℕ} (hn : n ≠ 0) :
    iteratedDeriv (n + 1) (fun u => L.weierstrassZeta u - 1 / u) 0 =
      -((n + 1)! * L.G (n + 2)) := by
  rw [← zetaExcept_eq, iteratedDeriv_succ', ((deriv_zetaExcept_eventuallyEq L).iteratedDeriv
    n).eq_of_nhds, iteratedDeriv_fun_neg, L.iteratedDeriv_weierstrassPExcept_self 0,
    L.sumInvPow_zero]
  simp [hn]

private theorem weierstrassPExcept_zero_zero : L.weierstrassPExcept 0 0 = 0 := by
  rw [PeriodPair.weierstrassPExcept]
  simp

/-- **The Laurent expansion of `ζ` at `0`.** If `r ≤ ‖l‖` for every nonzero period `l`, then
for `‖z‖ < r`, `ζ(z) − 1/z = −Σ_{k ≥ 0} G_{2k+4} z^{2k+3}`, that is
`ζ(z) = 1/z − G₄z³ − G₆z⁵ − ⋯` (both sides vanish at `z = 0`). -/
theorem hasSum_weierstrassZeta_sub_inv {r : ℝ} (hr : ∀ l ∈ L.lattice, l ≠ 0 → r ≤ ‖l‖)
    {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun k : ℕ => -(L.G (2 * k + 4) * z ^ (2 * k + 3)))
      (L.weierstrassZeta z - 1 / z) := by
  set f : ℂ → ℂ := fun u => L.weierstrassZeta u - 1 / u with hf
  have hball : Metric.ball (0 : ℂ) r ⊆ (L.lattice \ {0} : Set ℂ)ᶜ := by
    rintro w hw ⟨hwL, hw0⟩
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (hr w hwL hw0).not_gt hw
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := by
    rw [hf, ← zetaExcept_eq]
    exact (differentiableOn_zetaExcept L).mono hball
  have hT := Complex.hasSum_taylorSeries_on_ball hd (z := z) (by simpa using hz)
  rw [← hasSum_nat_add_iff' 2] at hT
  have h0 : iteratedDeriv 0 f 0 = 0 := by
    rw [iteratedDeriv_zero, hf, ← zetaExcept_eq]
    exact zetaExcept_zero L
  have h1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one, hf, ← zetaExcept_eq,
      (deriv_zetaExcept_eventuallyEq L).eq_of_nhds, weierstrassPExcept_zero_zero, neg_zero]
  have hterm : ∀ n : ℕ, ((n + 2)! : ℂ)⁻¹ • z ^ (n + 2) • iteratedDeriv (n + 2) f 0 =
      -(L.G (n + 3) * z ^ (n + 2)) := by
    intro n
    have e := iteratedDeriv_weierstrassZeta_sub_inv L (n := n + 1) (Nat.succ_ne_zero n)
    rw [← hf] at e
    rw [show n + 2 = n + 1 + 1 by ring, e, smul_eq_mul, smul_eq_mul]
    have : ((n + 1 + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  simp only [sub_zero] at hT
  simp only [hterm, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, smul_zero, zero_add,
    sub_zero] at hT
  have hinj : Function.Injective fun k : ℕ => 2 * k + 1 := fun a b h => by
    simp only at h; omega
  have hodd : ∀ x : ℕ, x ∉ Set.range (fun k : ℕ => 2 * k + 1) →
      -(L.G (x + 3) * z ^ (x + 2)) = 0 := by
    intro x hx
    obtain ⟨k, rfl⟩ : Even x := by
      rcases Nat.even_or_odd x with h | ⟨k, rfl⟩
      · exact h
      · exact absurd ⟨k, rfl⟩ hx
    rw [L.G_eq_zero_of_odd _ ⟨k + 1, by ring⟩, zero_mul, neg_zero]
  have := (hinj.hasSum_iff hodd).2 hT
  convert this using 2 with k
  simp only [Function.comp_apply]

/-! ### The quasi-periods of all periods -/

private theorem add_notMem {l : ℂ} (hl : l ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    z + l ∉ L.lattice := fun h => hz (by simpa using sub_mem h hl)

private theorem intCast_mul_mem {p : ℂ} (hp : p ∈ L.lattice) (m : ℤ) :
    (m : ℂ) * p ∈ L.lattice := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hp m

/-- If `ζ(z + p) = ζ(z) + c` off the lattice, then `ζ(z + mp) = ζ(z) + mc` for every integer
`m`. -/
private theorem weierstrassZeta_add_intCast_mul {p c : ℂ} (hp : p ∈ L.lattice)
    (h : ∀ z ∉ L.lattice, L.weierstrassZeta (z + p) = L.weierstrassZeta z + c) (m : ℤ)
    {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassZeta (z + m * p) = L.weierstrassZeta z + m * c := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hk := add_notMem L (intCast_mul_mem L hp k) hz
    rw [show z + ((k + 1 : ℤ) : ℂ) * p = z + (k : ℤ) * p + p by push_cast; ring, h _ hk, ih]
    push_cast
    ring
  | pred k ih =>
    have hw := add_notMem L (intCast_mul_mem L hp (-(k : ℤ) - 1)) hz
    have e := h _ hw
    rw [show z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * p + p = z + ((-(k : ℤ) : ℤ) : ℂ) * p by
      push_cast; ring, ih] at e
    push_cast at e ⊢
    linear_combination -e

/-- **The quasi-periodicity of `ζ`.** `ζ(z + mω₁ + nω₂) = ζ(z) + mη₁ + nη₂` for all integers `m`,
`n` and `z` off the lattice. -/
theorem weierstrassZeta_add_int_mul_add (m n : ℤ) {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassZeta (z + (m * L.ω₁ + n * L.ω₂)) =
      L.weierstrassZeta z + (m * L.eta₁ + n * L.eta₂) := by
  have h1 := weierstrassZeta_add_intCast_mul L L.ω₁_mem_lattice
    (fun w hw => L.weierstrassZeta_add_ω₁ w hw) m hz
  have h2 := weierstrassZeta_add_intCast_mul L L.ω₂_mem_lattice
    (fun w hw => L.weierstrassZeta_add_ω₂ w hw) n
    (add_notMem L (intCast_mul_mem L L.ω₁_mem_lattice m) hz)
  rw [← add_assoc, h2, h1]
  ring

/-- For a period `l`, `ζ(z + l) − ζ(z)` is the same for all `z` off the lattice. -/
theorem weierstrassZeta_add_sub_eq_add_sub {l : ℂ} (hl : l ∈ L.lattice) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    L.weierstrassZeta (z + l) - L.weierstrassZeta z =
      L.weierstrassZeta (w + l) - L.weierstrassZeta w := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
  rw [weierstrassZeta_add_int_mul_add L m n hz, weierstrassZeta_add_int_mul_add L m n hw]
  ring

/-- The quasi-period `ζ(z + l) − ζ(z)` is additive in the period `l`. -/
theorem weierstrassZeta_add_add_sub {l l' : ℂ} (hl : l ∈ L.lattice) (hl' : l' ∈ L.lattice)
    {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassZeta (z + (l + l')) - L.weierstrassZeta z =
      (L.weierstrassZeta (z + l) - L.weierstrassZeta z) +
        (L.weierstrassZeta (z + l') - L.weierstrassZeta z) := by
  have e := weierstrassZeta_add_sub_eq_add_sub L hl' (add_notMem L hl hz) hz
  rw [← add_assoc]
  linear_combination e

/-- For a period `l` with `l/2` not a period, the quasi-period of `l` is `2ζ(l/2)`. -/
theorem weierstrassZeta_add_of_half_notMem {l : ℂ} (hl : l ∈ L.lattice)
    (h2 : l / 2 ∉ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassZeta (z + l) = L.weierstrassZeta z + 2 * L.weierstrassZeta (l / 2) := by
  have h' : -(l / 2) ∉ L.lattice := fun h => h2 (by simpa using neg_mem h)
  have e := weierstrassZeta_add_sub_eq_add_sub L hl hz h'
  rw [show -(l / 2) + l = l / 2 by ring, L.weierstrassZeta_neg] at e
  linear_combination e

/-- `2ζ((ω₁ + ω₂)/2) = η₁ + η₂`. -/
theorem two_mul_weierstrassZeta_add_div_two :
    2 * L.weierstrassZeta ((L.ω₁ + L.ω₂) / 2) = L.eta₁ + L.eta₂ := by
  have hs := L.add_div_two_notMem_lattice
  have hs' : -((L.ω₁ + L.ω₂) / 2) ∉ L.lattice := fun h => hs (by simpa using neg_mem h)
  have e := weierstrassZeta_add_int_mul_add L 1 1 hs'
  rw [show -((L.ω₁ + L.ω₂) / 2) + (((1 : ℤ) : ℂ) * L.ω₁ + ((1 : ℤ) : ℂ) * L.ω₂) =
    (L.ω₁ + L.ω₂) / 2 by push_cast; ring, L.weierstrassZeta_neg] at e
  push_cast at e
  linear_combination e

/-- With `ω₃ = −ω₁ − ω₂`: `ζ(ω₁/2) + ζ(ω₂/2) + ζ(ω₃/2) = 0`. -/
theorem weierstrassZeta_half_periods_sum :
    L.weierstrassZeta (L.ω₁ / 2) + L.weierstrassZeta (L.ω₂ / 2) +
      L.weierstrassZeta (-(L.ω₁ + L.ω₂) / 2) = 0 := by
  have e := two_mul_weierstrassZeta_add_div_two L
  rw [show -(L.ω₁ + L.ω₂) / 2 = -((L.ω₁ + L.ω₂) / 2) by ring, L.weierstrassZeta_neg]
  simp only [PeriodPair.eta₁, PeriodPair.eta₂] at e
  linear_combination (-1 / 2 : ℂ) * e

/-! ### The poles of `ζ` -/

private theorem continuousAt_zetaExcept_zero : ContinuousAt (zetaExcept L) 0 :=
  (analyticAt_zetaExcept L).continuousAt

/-- `ζ` has a simple pole of residue `1` at `0`. -/
theorem tendsto_mul_weierstrassZeta :
    Tendsto (fun z => z * L.weierstrassZeta z) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun z => 1 + z * zetaExcept L z) (𝓝 0) (𝓝 (1 + 0 * zetaExcept L 0)) :=
    tendsto_const_nhds.add (tendsto_id.mul (continuousAt_zetaExcept_zero L))
  rw [zero_mul, add_zero] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [weierstrassZeta_eq, mul_add]
  rw [mul_one_div_cancel hz]

/-- `ζ` has a simple pole of residue `1` at every period. -/
theorem tendsto_sub_mul_weierstrassZeta {w : ℂ} (hw : w ∈ L.lattice) :
    Tendsto (fun z => (z - w) * L.weierstrassZeta z) (𝓝[≠] w) (𝓝 1) := by
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hw
  set c := (m : ℂ) * L.eta₁ + n * L.eta₂
  have hT : Tendsto (fun z => z - w) (𝓝[≠] w) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun z => z - w) (𝓝 w) (𝓝 (w - w)) := tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_ne_zero.2 hz
  have h1 := (tendsto_mul_weierstrassZeta L).comp hT
  have h2 : Tendsto (fun z => (z - w) * c) (𝓝[≠] w) (𝓝 0) := by
    have : Tendsto (fun z => (z - w) * c) (𝓝 w) (𝓝 ((w - w) * c)) :=
      (tendsto_id.sub tendsto_const_nhds).mul tendsto_const_nhds
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds w),
    self_mem_nhdsWithin] with z hz hzw
  have hz' : z - w ∉ L.lattice := fun h => hz ⟨by simpa using add_mem h hw, hzw⟩
  have e := weierstrassZeta_add_int_mul_add L m n hz'
  rw [hmn, sub_add_cancel] at e
  simp only [Function.comp_apply, e]
  ring

/-! ### The quasi-period as a lattice sum -/

private theorem zetaSummand_zero (l : L.lattice) : zetaSummand L l 0 = 0 := by
  simp only [zetaSummand]
  split_ifs with h
  · rfl
  · simp only [weierstrassZetaTerm]
    rw [zero_sub, one_div_neg_eq_neg_one_div]
    ring

/-- The summand of `ζ(z + ω) − ζ(z)`, with the term `l = ω` removed. -/
private noncomputable def shiftSummand (ω : ℂ) (l : L.lattice) : ℂ → ℂ :=
  if l.val = ω then 0 else fun z => zetaSummand L l (z + ω) - zetaSummand L l z

private theorem hasSumLocallyUniformly_shiftSummand (ω : ℂ) :
    HasSumLocallyUniformly (shiftSummand L ω) (∑' j, shiftSummand L ω j ·) := by
  refine L.hasSumLocallyUniformly_aux (f := shiftSummand L ω)
    (u := fun r l => 4 * (r + ‖ω‖) ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * (r + ‖ω‖), ?_⟩
  rintro _ h s hs l rfl
  have hr' : 0 < r + ‖ω‖ := by positivity
  have b1 : ‖zetaSummand L l (s + ω)‖ ≤ 2 * (r + ‖ω‖) ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ) := by
    simp only [zetaSummand]
    split_ifs
    · simp only [Pi.zero_apply, norm_zero]; positivity
    · exact norm_zetaSummand_le _ hr' _ (by linarith [norm_add_le s ω]) _ h
  have b2 : ‖zetaSummand L l s‖ ≤ 2 * (r + ‖ω‖) ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ) := by
    simp only [zetaSummand]
    split_ifs
    · simp only [Pi.zero_apply, norm_zero]; positivity
    · exact norm_zetaSummand_le _ hr' _ (by linarith [norm_nonneg ω]) _ h
  simp only [shiftSummand]
  split_ifs
  · simp only [Pi.zero_apply, norm_zero]; positivity
  · calc _ ≤ ‖zetaSummand L l (s + ω)‖ + ‖zetaSummand L l s‖ := norm_sub_le _ _
      _ ≤ _ := by linarith

private theorem continuousAt_tsum_shiftSummand {ω : ℂ} (hω : ω ∈ L.lattice) :
    ContinuousAt (∑' j, shiftSummand L ω j ·) 0 := by
  refine ((hasSumLocallyUniformly_shiftSummand L ω).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i hi ↦ ?_) L.isOpen_compl_lattice_sdiff
    |>.differentiableAt (L.compl_lattice_sdiff_singleton_mem_nhds 0)).continuousAt
  intro x hx
  simp only [shiftSummand]
  split_ifs with h
  · exact differentiableWithinAt_const _
  · refine DifferentiableAt.differentiableWithinAt (.sub ?_ ?_)
    · refine (differentiableAt_zetaSummand L i (x := x + ω) ?_).comp x (by fun_prop)
      by_cases hi : i.val = 0
      · exact .inl hi
      · refine .inr fun e => hx ⟨?_, ?_⟩
        · have : x = i - ω := by rw [← e]; ring
          rw [this]; exact sub_mem i.property hω
        · intro hx0
          rw [Set.mem_singleton_iff] at hx0
          rw [hx0, zero_add] at e
          exact h e.symm
    · by_cases hi : i.val = 0
      · exact differentiableAt_zetaSummand L i (.inl hi)
      · refine differentiableAt_zetaSummand L i (.inr fun e => hx ⟨?_, ?_⟩)
        · rw [e]; exact i.property
        · rw [e]; exact hi

private theorem weierstrassZeta_add_sub_eq_shift {ω : ℂ} (hω : ω ∈ L.lattice) (hω0 : ω ≠ 0)
    (z : ℂ) : L.weierstrassZeta (z + ω) - L.weierstrassZeta z =
      1 / (z + ω) + 1 / ω - 1 / (z - ω) + ∑' j, shiftSummand L ω j z := by
  have s1 := ((hasSumLocallyUniformly_zetaExcept L).hasSum (x := z + ω)).summable
  have s2 := ((hasSumLocallyUniformly_zetaExcept L).hasSum (x := z)).summable
  have hsub : zetaExcept L (z + ω) - zetaExcept L z =
      ∑' l, (zetaSummand L l (z + ω) - zetaSummand L l z) := by
    rw [zetaExcept, zetaExcept, ← s1.tsum_sub s2]
  have hs := s1.sub s2
  rw [hs.tsum_eq_add_tsum_ite ⟨ω, hω⟩] at hsub
  have hq : (∑' l, if l = (⟨ω, hω⟩ : L.lattice) then 0
      else zetaSummand L l (z + ω) - zetaSummand L l z) = ∑' j, shiftSummand L ω j z := by
    congr 1 with l
    simp only [shiftSummand, Subtype.ext_iff]
    split_ifs <;> rfl
  rw [hq] at hsub
  have hω' : zetaSummand L ⟨ω, hω⟩ (z + ω) - zetaSummand L ⟨ω, hω⟩ z =
      1 / z + 1 / ω - 1 / (z - ω) := by
    simp only [zetaSummand, hω0, ↓reduceIte, weierstrassZetaTerm]
    rw [add_sub_cancel_right]
    field_simp
    ring
  rw [hω'] at hsub
  simp only [weierstrassZeta_eq]
  linear_combination hsub

/-- **The quasi-period as an absolutely convergent lattice sum.** For a nonzero period `ω` and
`z` off the lattice, `ζ(z + ω) − ζ(z) = 3/ω − ω² Σ'_{a ≠ 0, ω} 1/(a²(a − ω))`. -/
theorem weierstrassZeta_add_sub_eq_tsum {ω : ℂ} (hω : ω ∈ L.lattice) (hω0 : ω ≠ 0) {z : ℂ}
    (hz : z ∉ L.lattice) :
    L.weierstrassZeta (z + ω) - L.weierstrassZeta z = 3 / ω - ω ^ 2 * ∑' l : L.lattice,
      if l.val = 0 ∨ l.val = ω then 0 else 1 / ((l : ℂ) ^ 2 * (l - ω)) := by
  set K := L.weierstrassZeta (z + ω) - L.weierstrassZeta z
  have hev : ∀ᶠ y in 𝓝[≠] (0 : ℂ), K =
      1 / (y + ω) + 1 / ω - 1 / (y - ω) + ∑' j, shiftSummand L ω j y := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with y hy hy0
    rw [← weierstrassZeta_add_sub_eq_shift L hω hω0 y]
    exact weierstrassZeta_add_sub_eq_add_sub L hω hz fun h => hy ⟨h, hy0⟩
  have hc : ContinuousAt (fun y => 1 / (y + ω) + 1 / ω - 1 / (y - ω) +
      ∑' j, shiftSummand L ω j y) 0 := by
    have h1 : (0 : ℂ) + ω ≠ 0 := by simpa using hω0
    have h2 : (0 : ℂ) - ω ≠ 0 := by simpa using hω0
    exact ((continuousAt_const.div (continuousAt_id.add continuousAt_const) h1).add
      continuousAt_const |>.sub (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      h2)).add (continuousAt_tsum_shiftSummand L hω)
  have hlim := (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h => h.symm)
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [this, zero_add, zero_sub, ← tsum_mul_left]
  have hterm : ∀ l : L.lattice, shiftSummand L ω l 0 = -(ω ^ 2 *
      if l.val = 0 ∨ l.val = ω then 0 else 1 / ((l : ℂ) ^ 2 * (l - ω))) := by
    intro l
    simp only [shiftSummand]
    by_cases h1 : l.val = ω
    · simp [h1]
    · simp only [h1, ↓reduceIte, zero_add, zetaSummand_zero, sub_zero, or_false]
      simp only [zetaSummand]
      by_cases h0 : l.val = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, weierstrassZetaTerm]
        have hl : (l : ℂ) - ω ≠ 0 := sub_ne_zero.2 h1
        have hω' : ω - l ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
        field_simp
        ring
  simp only [hterm, tsum_neg]
  field_simp
  ring

end LeanPool.ClassicalEllipticFunctions
