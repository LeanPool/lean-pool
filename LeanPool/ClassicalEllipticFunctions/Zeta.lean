/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.Chudnovsky.Quasiperiods
public import LeanPool.ClassicalEllipticFunctions.WeierstrassP
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The Laurent expansion and the quasi-periods of the Weierstrass `ζ` function

The Weierstrass function `ζ(z) = 1/z + Σ'_{w ≠ 0} (1/(z − w) + 1/w + z/w²)` of a lattice `L`, its
oddness, `ζ' = −℘` and the quasi-periods `η₁ = 2ζ(ω₁/2)`, `η₂ = 2ζ(ω₂/2)` are those of the
`Chudnovsky` project (`PeriodPair.weierstrassZeta`, `PeriodPair.eta₁`, `PeriodPair.eta₂`). This
file adds the Laurent expansion at `0`, the quasi-period attached to an arbitrary period, and an
absolutely convergent lattice sum for it.

## Main results

* `analyticAt_weierstrassZeta_sub_inv`, `iteratedDeriv_weierstrassZeta_sub_inv`: `ζ(z) − 1/z` is
  analytic at `0`, vanishes there, and its Taylor coefficient of `z^{n+1}` is `−G_{n+2}` for
  `n ≥ 1`: `ζ(z) = 1/z − G₄z³ − G₆z⁵ − ⋯`;
* `weierstrassZeta_add`: `ζ(z + l) = ζ(z) + η(l)` for every period `l` and `z` off the lattice,
  where `η = quasiPeriod L` is additive on the lattice (`quasiPeriod_add`), with
  `η(mω₁ + nω₂) = mη₁ + nη₂` (`quasiPeriod_int_mul_add`);
* `quasiPeriod_eq_two_mul`: `η(l) = 2ζ(l/2)` when `l/2` is not a period, and
  `weierstrassZeta_half_periods_sum`: `ζ(ω₁/2) + ζ(ω₂/2) + ζ(−(ω₁ + ω₂)/2) = 0`;
* `quasiPeriod_eq_tsum`: for a nonzero period `ω`,
  `η(ω) = 3/ω − ω² Σ'_{a ≠ 0, ω} 1/(a²(a − ω))`, an absolutely convergent lattice sum;
* `tendsto_sub_mul_weierstrassZeta`: `ζ` has a simple pole of residue `1` at every period.
-/

@[expose] public section

namespace LeanPool.ClassicalEllipticFunctions

open Complex PeriodPair Filter
open scoped Topology Nat

variable (L : PeriodPair)

/-- The summand of `ζ(z) − 1/z`: `1/(z − l) + 1/l + z/l²` for `l ≠ 0`, and `0` for `l = 0`. -/
noncomputable def zetaSummand (l : L.lattice) : ℂ → ℂ :=
  if l.val = 0 then 0 else fun z => 1 / (z - l) + 1 / l + z / l ^ 2

/-- `ζ(z) − 1/z = Σ' (1/(z − l) + 1/l + z/l²)`, as a function on the whole plane. -/
noncomputable def zetaExcept (z : ℂ) : ℂ := ∑' l : L.lattice, zetaSummand L l z

theorem weierstrassZeta_eq (z : ℂ) : L.weierstrassZeta z = 1 / z + zetaExcept L z := by
  rw [PeriodPair.weierstrassZeta, zetaExcept]
  congr 1
  rw [show (∑' l : {l : L.lattice // l ≠ 0}, weierstrassZetaTerm z (l.1 : ℂ)) =
      ∑' l : ({l | l ≠ 0} : Set L.lattice), weierstrassZetaTerm z (l.1 : ℂ) from rfl,
    tsum_subtype (s := {l : L.lattice | l ≠ 0}) (f := fun l => weierstrassZetaTerm z (l : ℂ))]
  congr 1 with l
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, zetaSummand, ne_eq,
    ZeroMemClass.coe_eq_zero, weierstrassZetaTerm]
  split_ifs <;> simp_all

theorem norm_zetaSummand_le (r : ℝ) (hr : 0 < r) (s : ℂ) (hs : ‖s‖ < r) (l : ℂ)
    (h : 2 * r ≤ ‖l‖) : ‖1 / (s - l) + 1 / l + s / l ^ 2‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl : 0 < ‖l‖ := by linarith
  have hl0 : l ≠ 0 := norm_pos_iff.1 hl
  have hsl' : ‖l‖ / 2 ≤ ‖s - l‖ := by
    rw [norm_sub_rev]; linarith [norm_sub_norm_le l s]
  have hsl : s - l ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hsl'; linarith
  have e : 1 / (s - l) + 1 / l + s / l ^ 2 = s ^ 2 / (l ^ 2 * (s - l)) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_pow, Real.rpow_neg hl.le,
    show ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ (3 : ℕ) by norm_cast]
  calc ‖s‖ ^ 2 / (‖l‖ ^ 2 * ‖s - l‖) ≤ r ^ 2 / (‖l‖ ^ 2 * (‖l‖ / 2)) := by
        gcongr
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ := by field_simp

theorem hasSumLocallyUniformly_zetaExcept :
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

theorem differentiableOn_zetaExcept :
    DifferentiableOn ℂ (zetaExcept L) (L.lattice \ {0})ᶜ := by
  refine (hasSumLocallyUniformly_zetaExcept L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i hi ↦ ?_) L.isOpen_compl_lattice_sdiff
  simp only [zetaSummand]
  split_ifs
  · simp
  · exact .add (.add (.div (by fun_prop) (by fun_prop) (by aesop (add simp sub_eq_zero)))
      (by fun_prop)) (by fun_prop)

/-- The termwise derivatives `1/l² − 1/(z − l)²`. -/
noncomputable def zetaDerivSummand (l : L.lattice) : ℂ → ℂ :=
  if l.val = 0 then 0 else fun z => 1 / l ^ 2 - 1 / (z - l) ^ 2

theorem hasSumLocallyUniformly_zetaDerivSummand :
    HasSumLocallyUniformly (zetaDerivSummand L) (∑' j, zetaDerivSummand L j ·) := by
  refine L.hasSumLocallyUniformly_aux (f := zetaDerivSummand L) (u := (10 * · * ‖·‖ ^ (-3 : ℝ)))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  simp only [zetaDerivSummand]
  split_ifs
  · simpa using! show 0 ≤ 10 * r * (‖↑l‖ ^ 3)⁻¹ by positivity
  · rw [norm_sub_rev]; exact PeriodPair.weierstrassP_bound r hr s hs l h

theorem tsum_zetaDerivSummand (z : ℂ) :
    ∑' j, zetaDerivSummand L j z = -L.weierstrassPExcept 0 z := by
  rw [weierstrassPExcept, ← tsum_neg]
  congr 1 with l
  simp only [zetaDerivSummand]
  split_ifs
  · simp
  · beta_reduce; ring

theorem eqOn_deriv_zetaExcept :
    Set.EqOn (deriv (zetaExcept L)) (fun z => -L.weierstrassPExcept 0 z) (L.lattice \ {0})ᶜ := by
  suffices H : Set.EqOn (deriv (zetaExcept L)) (∑' j, zetaDerivSummand L j ·)
      (L.lattice \ {0})ᶜ by
    intro z hz
    exact (H hz).trans (tsum_zetaDerivSummand L z)
  refine ((hasSumLocallyUniformly_zetaExcept L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) L.isOpen_compl_lattice_sdiff).unique ?_
  · refine .fun_sum fun i hi ↦ ?_
    simp only [zetaSummand]
    split_ifs
    · simp
    refine .add (.add (.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_) (by fun_prop))
      (by fun_prop)
    have : x ≠ i := by rintro rfl; simp_all
    simpa [sub_eq_zero]
  · refine (hasSumLocallyUniformly_zetaDerivSummand L).tendstoLocallyUniformlyOn.congr ?_
    intro s x hx
    simp only [Function.comp_apply]
    rw [deriv_fun_sum]
    · congr with l
      simp only [zetaSummand, zetaDerivSummand]
      split_ifs with hl₁
      · simp
      have hl₁ : x - l ≠ 0 := fun e ↦ hl₁ (by
        obtain rfl := sub_eq_zero.mp e
        simpa using hx)
      have h1 : HasDerivAt (fun y : ℂ => 1 / (y - l)) (-1 / (x - l) ^ 2) x := by
        have := (hasDerivAt_const x (1 : ℂ)).div ((hasDerivAt_id x).sub_const (l : ℂ)) hl₁
        exact this.congr_deriv (by simp)
      have h2 : HasDerivAt (fun y : ℂ => 1 / (y - l) + 1 / l + y / l ^ 2)
          (-1 / (x - l) ^ 2 + 0 + 1 / l ^ 2) x :=
        (h1.add_const _).add ((hasDerivAt_id x).div_const _) |>.congr_deriv (by simp)
      rw [h2.deriv]
      ring
    · intro l _
      simp only [zetaSummand]
      split_ifs with hl₁
      · simp
      have hl₁ : x - l ≠ 0 := fun e ↦ hl₁ (by
        obtain rfl := sub_eq_zero.mp e
        simpa using hx)
      exact .add (.add (.div (by fun_prop) (by fun_prop) hl₁) (by fun_prop)) (by fun_prop)

theorem zetaExcept_zero : zetaExcept L 0 = 0 := by
  have h := L.weierstrassZeta_neg 0
  rw [weierstrassZeta_eq, neg_zero, weierstrassZeta_eq] at h
  simp only [div_zero, zero_add] at h
  exact CharZero.eq_neg_self_iff.1 h

/-! ### The Laurent expansion at `0` -/

theorem weierstrassZeta_sub_inv : (fun u => L.weierstrassZeta u - 1 / u) = zetaExcept L := by
  funext u
  rw [weierstrassZeta_eq]
  ring

/-- `ζ(z) − 1/z` is analytic at `0`. -/
theorem analyticAt_weierstrassZeta_sub_inv :
    AnalyticAt ℂ (fun u => L.weierstrassZeta u - 1 / u) 0 := by
  rw [weierstrassZeta_sub_inv]
  exact (differentiableOn_zetaExcept L).analyticAt (L.compl_lattice_sdiff_singleton_mem_nhds 0)

/-- `ζ(z) − 1/z` vanishes at `0`. -/
theorem weierstrassZeta_sub_inv_zero : L.weierstrassZeta 0 - 1 / 0 = 0 := by
  rw [weierstrassZeta_eq]
  simpa using zetaExcept_zero L

/-- **The Laurent expansion of `ζ`.** The derivative of order `n + 1` of `ζ(z) − 1/z` at `0` is
`−(n + 1)! G_{n+2}` for `n ≥ 1`: `ζ(z) = 1/z − Σ_{k ≥ 1} G_{2k+2} z^{2k+1}`. -/
theorem iteratedDeriv_weierstrassZeta_sub_inv {n : ℕ} (hn : n ≠ 0) :
    iteratedDeriv (n + 1) (fun u => L.weierstrassZeta u - 1 / u) 0 =
      -((n + 1)! * L.G (n + 2)) := by
  rw [weierstrassZeta_sub_inv]
  have hev : deriv (zetaExcept L) =ᶠ[𝓝 0] fun z => -L.weierstrassPExcept 0 z := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    exact eqOn_deriv_zetaExcept L hz
  rw [iteratedDeriv_succ', (hev.iteratedDeriv n).eq_of_nhds, iteratedDeriv_fun_neg,
    L.iteratedDeriv_weierstrassPExcept_self 0, L.sumInvPow_zero]
  simp [hn]

/-- The Taylor coefficient of `z^{2k+1}` in `ζ(z) − 1/z` is `−G_{2k+2}`, for `k ≥ 1`. -/
theorem taylorCoeff_weierstrassZeta_sub_inv {k : ℕ} (hk : k ≠ 0) :
    iteratedDeriv (2 * k + 1) (fun u => L.weierstrassZeta u - 1 / u) 0 / (2 * k + 1)! =
      -L.G (2 * k + 2) := by
  rw [iteratedDeriv_weierstrassZeta_sub_inv L (n := 2 * k) (by omega)]
  have : ((2 * k + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

/-! ### The quasi-periods -/

theorem hasDerivAt_weierstrassZeta {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassZeta (-℘[L] z) z := by
  have h := (L.differentiableOn_weierstrassZeta.differentiableAt
    ((isOpen_compl_lattice L).mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassZeta z hz] at h

/-- The quasi-period attached to `l`: `ζ(z + l) − ζ(z)`, which does not depend on `z`
(`weierstrassZeta_add`). -/
noncomputable def quasiPeriod (l : ℂ) : ℂ :=
  L.weierstrassZeta (L.ω₁ / 2 + l) - L.weierstrassZeta (L.ω₁ / 2)

/-- `ζ(z + l) = ζ(z) + η(l)` for a period `l` and `z` off the lattice. -/
theorem weierstrassZeta_add {l : ℂ} (hl : l ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassZeta (z + l) = L.weierstrassZeta z + quasiPeriod L l := by
  have hs := isOpen_compl_lattice L
  have hshift : ∀ w ∉ L.lattice, w + l ∉ L.lattice := fun w hw h =>
    hw (by simpa using sub_mem h hl)
  have hd : ∀ w ∉ L.lattice,
      HasDerivAt (fun w => L.weierstrassZeta (w + l) - L.weierstrassZeta w) 0 w := by
    intro w hw
    have h1 := (hasDerivAt_weierstrassZeta L (hshift w hw)).comp_add_const w l
    have := h1.sub (hasDerivAt_weierstrassZeta L hw)
    refine this.congr_deriv ?_
    rw [PeriodPair.weierstrassP_add_coe L w ⟨l, hl⟩]
    ring
  have hc := hs.is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L)
    (f := fun w => L.weierstrassZeta (w + l) - L.weierstrassZeta w)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (x := z) (y := L.ω₁ / 2)
    L.ω₁_div_two_notMem_lattice
  rw [quasiPeriod, ← hc, add_sub_cancel]

/-- The quasi-periods are additive on the lattice. -/
theorem quasiPeriod_add {l l' : ℂ} (hl : l ∈ L.lattice) (hl' : l' ∈ L.lattice) :
    quasiPeriod L (l + l') = quasiPeriod L l + quasiPeriod L l' := by
  have h0 := L.ω₁_div_two_notMem_lattice
  have h1 : L.ω₁ / 2 + l ∉ L.lattice := fun h => h0 (by simpa using sub_mem h hl)
  have e := weierstrassZeta_add L hl' h1
  rw [quasiPeriod, ← add_assoc, e, quasiPeriod, quasiPeriod]
  ring

theorem quasiPeriod_zero : quasiPeriod L 0 = 0 := by simp [quasiPeriod]

/-- The quasi-period map, as an additive map on the lattice. -/
noncomputable def quasiPeriodHom : L.lattice →+ ℂ :=
  AddMonoidHom.mk' (fun l => quasiPeriod L l) fun l l' => quasiPeriod_add L l.2 l'.2

/-- `η(l) = 2ζ(l/2)` when `l/2` is not a period. -/
theorem quasiPeriod_eq_two_mul {l : ℂ} (hl : l ∈ L.lattice) (h2 : l / 2 ∉ L.lattice) :
    quasiPeriod L l = 2 * L.weierstrassZeta (l / 2) := by
  have h' : -(l / 2) ∉ L.lattice := fun h => h2 (by simpa using neg_mem h)
  have e := weierstrassZeta_add L hl h'
  rw [show -(l / 2) + l = l / 2 by ring, L.weierstrassZeta_neg] at e
  linear_combination -e

theorem quasiPeriod_ω₁ : quasiPeriod L L.ω₁ = L.eta₁ :=
  quasiPeriod_eq_two_mul L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice

theorem quasiPeriod_ω₂ : quasiPeriod L L.ω₂ = L.eta₂ :=
  quasiPeriod_eq_two_mul L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice

/-- `η(mω₁ + nω₂) = mη₁ + nη₂`. -/
theorem quasiPeriod_int_mul_add (m n : ℤ) :
    quasiPeriod L (m * L.ω₁ + n * L.ω₂) = m * L.eta₁ + n * L.eta₂ := by
  have h₁ : (m : ℂ) * L.ω₁ ∈ L.lattice := by
    rw [← zsmul_eq_mul]; exact zsmul_mem L.ω₁_mem_lattice m
  have h₂ : (n : ℂ) * L.ω₂ ∈ L.lattice := by
    rw [← zsmul_eq_mul]; exact zsmul_mem L.ω₂_mem_lattice n
  have e₁ := map_zsmul (quasiPeriodHom L) m ⟨L.ω₁, L.ω₁_mem_lattice⟩
  have e₂ := map_zsmul (quasiPeriodHom L) n ⟨L.ω₂, L.ω₂_mem_lattice⟩
  simp only [quasiPeriodHom, AddMonoidHom.mk'_apply, SetLike.val_smul, zsmul_eq_mul,
    quasiPeriod_ω₁, quasiPeriod_ω₂] at e₁ e₂
  rw [quasiPeriod_add L h₁ h₂, e₁, e₂]

theorem add_div_two_notMem_lattice : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
  intro h
  have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 1 / 2) (β := 1 / 2)).1
    (by convert h using 1; push_cast; ring)
  norm_num at this

/-- With `ω₃ = −ω₁ − ω₂`: `ζ(ω₁/2) + ζ(ω₂/2) + ζ(ω₃/2) = 0`. -/
theorem weierstrassZeta_half_periods_sum :
    L.weierstrassZeta (L.ω₁ / 2) + L.weierstrassZeta (L.ω₂ / 2) +
      L.weierstrassZeta (-(L.ω₁ + L.ω₂) / 2) = 0 := by
  have h1 := quasiPeriod_eq_two_mul L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice
  have h2 := quasiPeriod_eq_two_mul L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice
  have h3 := quasiPeriod_eq_two_mul L (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
    (add_div_two_notMem_lattice L)
  have ha := quasiPeriod_add L L.ω₁_mem_lattice L.ω₂_mem_lattice
  rw [show -(L.ω₁ + L.ω₂) / 2 = -((L.ω₁ + L.ω₂) / 2) by ring, L.weierstrassZeta_neg]
  linear_combination (h3 - ha - h1 - h2) / 2

theorem continuousAt_zetaExcept_zero : ContinuousAt (zetaExcept L) 0 :=
  ((differentiableOn_zetaExcept L).differentiableAt
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)).continuousAt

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
  have hT : Tendsto (fun z => z - w) (𝓝[≠] w) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun z => z - w) (𝓝 w) (𝓝 (w - w)) := tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_ne_zero.2 hz
  have h1 := (tendsto_mul_weierstrassZeta L).comp hT
  have h2 : Tendsto (fun z => (z - w) * quasiPeriod L w) (𝓝[≠] w) (𝓝 0) := by
    have : Tendsto (fun z => (z - w) * quasiPeriod L w) (𝓝 w) (𝓝 ((w - w) * quasiPeriod L w)) :=
      (tendsto_id.sub tendsto_const_nhds).mul tendsto_const_nhds
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds w),
    self_mem_nhdsWithin] with z hz hzw
  have hz' : z - w ∉ L.lattice := fun h => hz ⟨by simpa using add_mem h hw, hzw⟩
  have e := weierstrassZeta_add L hw hz'
  rw [sub_add_cancel] at e
  simp only [Function.comp_apply, e]
  ring

/-! ### The quasi-period as a lattice sum -/

theorem differentiableAt_zetaSummand (l : L.lattice) {x : ℂ} (hx : l.val = 0 ∨ x ≠ l) :
    DifferentiableAt ℂ (zetaSummand L l) x := by
  simp only [zetaSummand]
  split_ifs with h
  · exact differentiableAt_const _
  · have hx' : x - l ≠ 0 := sub_ne_zero.2 (hx.resolve_left h)
    exact .add (.add (.div (by fun_prop) (by fun_prop) hx') (by fun_prop)) (by fun_prop)

theorem zetaSummand_zero (l : L.lattice) : zetaSummand L l 0 = 0 := by
  simp only [zetaSummand]
  split_ifs with h
  · rfl
  · beta_reduce
    rw [zero_sub, one_div_neg_eq_neg_one_div]
    ring

/-- The summand of `ζ(z + ω) − ζ(z)`, with the term `l = ω` removed. -/
noncomputable def shiftSummand (ω : ℂ) (l : L.lattice) : ℂ → ℂ :=
  if l.val = ω then 0 else fun z => zetaSummand L l (z + ω) - zetaSummand L l z

theorem hasSumLocallyUniformly_shiftSummand (ω : ℂ) :
    HasSumLocallyUniformly (shiftSummand L ω) (∑' j, shiftSummand L ω j ·) := by
  refine L.hasSumLocallyUniformly_aux (f := shiftSummand L ω)
    (u := fun r l => 4 * (r + ‖ω‖) ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * (r + ‖ω‖), ?_⟩
  rintro _ h s hs l rfl
  have hr' : 0 < r + ‖ω‖ := by positivity
  have hu : 0 ≤ ‖(l : ℂ)‖ ^ (-3 : ℝ) := by positivity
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

theorem continuousAt_tsum_shiftSummand {ω : ℂ} (hω : ω ∈ L.lattice) :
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

theorem weierstrassZeta_add_sub {ω : ℂ} (hω : ω ∈ L.lattice) (hω0 : ω ≠ 0) (z : ℂ) :
    L.weierstrassZeta (z + ω) - L.weierstrassZeta z =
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
    simp only [zetaSummand, hω0, ↓reduceIte]
    rw [add_sub_cancel_right]
    field_simp
    ring
  rw [hω'] at hsub
  simp only [weierstrassZeta_eq]
  linear_combination hsub

/-- **The quasi-period as an absolutely convergent lattice sum.** For a nonzero period `ω`,
`η(ω) = ζ(z + ω) − ζ(z) = 3/ω − ω² Σ'_{a ≠ 0, ω} 1/(a²(a − ω))`. -/
theorem quasiPeriod_eq_tsum {ω : ℂ} (hω : ω ∈ L.lattice) (hω0 : ω ≠ 0) :
    quasiPeriod L ω = 3 / ω - ω ^ 2 * ∑' l : L.lattice,
      if l.val = 0 ∨ l.val = ω then 0 else 1 / ((l : ℂ) ^ 2 * (l - ω)) := by
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), quasiPeriod L ω =
      1 / (z + ω) + 1 / ω - 1 / (z - ω) + ∑' j, shiftSummand L ω j z := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with z hz hz0
    have hz' : z ∉ L.lattice := fun h => hz ⟨h, hz0⟩
    rw [← weierstrassZeta_add_sub L hω hω0 z, weierstrassZeta_add L hω hz']
    ring
  have hc : ContinuousAt (fun z => 1 / (z + ω) + 1 / ω - 1 / (z - ω) +
      ∑' j, shiftSummand L ω j z) 0 := by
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
      · simp only [h0, ↓reduceIte]
        have hl : (l : ℂ) - ω ≠ 0 := sub_ne_zero.2 h1
        have hω' : ω - l ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
        field_simp
        ring
  simp only [hterm, tsum_neg]
  field_simp
  ring

end LeanPool.ClassicalEllipticFunctions
