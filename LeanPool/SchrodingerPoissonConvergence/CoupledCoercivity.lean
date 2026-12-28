/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.CompensatedWork
public import LeanPool.SchrodingerPoissonConvergence.EnergyCoercivity

/-! # The combined relative energy controls both fields -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Filter Topology Finset LeanDirac Stage1Native.SharedAction
noncomputable section

private theorem onsite_absorption_small (a b u v : Profile CubicSite) {eps U E : ℝ}
    (he : 0 < eps) (hU : 0 ≤ U) (hE : 0 ≤ E) (hB : ∀ i, ‖b i + v i‖ ≤ eps ^ 2 / 608)
    (ha : Summable (fun i => ‖a i‖ ^ 3)) (hau : (∑' i, ‖a i‖ ^ 3) ≤ (eps / 4864) ^ 3)
    (hu : Summable (fun i => ‖u i‖ ^ 2)) (huu : (∑' i, ‖u i‖ ^ 2) ≤ U ^ 2)
    (hfar : Tendsto v cofinite (𝓝 0))
    (hv : Summable (fun i => bondPair infiniteC19 v v i)) (hvu : totalBondSq v ≤ E) :
    let f := fun i => leadingRelativePotential (a i) (b i) (u i) (v i)
    Summable (fun i => |f i|) ∧ (∑' i, |f i|) ≤ (3 * (eps * U) ^ 2 + E) / 64 := by
  let f := fun i => leadingRelativePotential (a i) (b i) (u i) (v i)
  have heq (i : CubicSite) : f i =
      19 * (b i + v i).re * normSq (u i) + 38 * (v i).re * realPair (a i) (u i) := by
    simp only [f, leadingRelativePotential, Complex.add_re]
    ring
  let cap (δ : ℝ) := 19 * (eps ^ 2 / 608) * (U + δ) ^ 2 + 152 * (eps / 4864) * (U + δ) * Real.sqrt
    (E + δ)
  have hb (δ : ℝ) (hδ : 0 < δ) :
      Summable (fun i => |f i|) ∧ (∑' i, |f i|) ≤ cap δ := by
    simp only [heq, cap]
    exact native_onsite_work_bound a (fun i => b i + v i) u v
      (show 0 < eps / 4864 by positivity) (show 0 ≤ eps ^ 2 / 608 by positivity)
      (show 0 < U + δ by positivity) (show 0 < E + δ by positivity) hB ha hau hu
      (huu.trans (pow_le_pow_left₀ hU (by linarith only [hδ]) 2)) hfar hv
      (hvu.trans (le_add_of_nonneg_right hδ.le))
  have hcap : Continuous cap := by dsimp [cap]; fun_prop
  have hlim : Tendsto cap (𝓝[>] (0 : ℝ)) (𝓝 (cap 0)) :=
    hcap.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : (∑' i, |f i|) ≤ cap 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hb δ hδ).2
  refine ⟨(hb 1 one_pos).1, hsum.trans ?_⟩
  have hx := sq_nonneg (eps * U - Real.sqrt E)
  rw [sub_sq, Real.sq_sqrt hE] at hx
  dsimp [cap]
  simp only [add_zero]
  linarith only [hx]

private theorem squared_sum_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith only [hn, sq_nonneg (‖a‖ - ‖b‖)]

private theorem l2_next_bound (z : ℂ) (hz : ‖z‖ = 1) (a b : Profile CubicSite)
    (ha : Summable (fun i => ‖a i‖ ^ 2)) (hd : Summable (fun i => ‖b i - z * a i‖ ^ 2)) :
    Summable (fun i => ‖b i‖ ^ 2) ∧
      (∑' i, ‖b i‖ ^ 2) ≤ 2 * ((∑' i, ‖a i‖ ^ 2) + (∑' i, ‖b i - z * a i‖ ^ 2)) := by
  have hb (i : CubicSite) : ‖b i‖ ^ 2 ≤ 2 * (‖a i‖ ^ 2 + ‖b i - z * a i‖ ^ 2) := by
    have h := squared_sum_le (z * a i) (b i - z * a i)
    rw [show z * a i + (b i - z * a i) = b i by ring, norm_mul, hz, one_mul] at h
    exact h
  have hg := (ha.add hd).mul_left (2 : ℝ)
  have hs := hg.of_nonneg_of_le (fun _ => sq_nonneg _) hb
  refine ⟨hs, ?_⟩
  have ht := Summable.tsum_le_tsum hb hs hg
  rwa [tsum_mul_left, ha.tsum_add hd] at ht

/-- Square-summable time increments propagate finite spatial bond energy. -/
theorem bond_next_bound (a b : Profile CubicSite)
    (ha : Summable (fun i => bondPair infiniteC19 a a i))
    (hd : Summable (fun i => ‖b i - a i‖ ^ 2)) :
    Summable (fun i => bondPair infiniteC19 b b i) ∧
      totalBondSq b ≤ 2 * (totalBondSq a + 96 * (∑' i, ‖b i - a i‖ ^ 2)) := by
  let d := fun i => b i - a i
  have hdB := total_bond_sq_le_l2 d hd
  have hloc (i : CubicSite) :
      bondPair infiniteC19 b b i ≤ 2 * (bondPair infiniteC19 a a i + bondPair infiniteC19 d d i)
        := by
    rw [bondPair_self, bondPair_self, bondPair_self, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro j _
    rw [← mul_add, mul_left_comm (2 : ℝ)]
    have hh : edgeDifference infiniteC19 b i j =
        edgeDifference infiniteC19 a i j + edgeDifference infiniteC19 d i j := by
      unfold edgeDifference
      dsimp [d]
      ring
    rw [hh]
    exact mul_le_mul_of_nonneg_left (squared_sum_le _ _) (c19_weight_positive j).le
  have hg := (ha.add hdB.1).mul_left (2 : ℝ)
  have hs := hg.of_nonneg_of_le (native_bond_energy_nonneg b) hloc
  refine ⟨hs, ?_⟩
  have ht := Summable.tsum_le_tsum hloc hs hg
  rw [tsum_mul_left, ha.tsum_add hdB.1] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdB.2) (by norm_num))

/-- The summed compensated energy and carrier charge on one time link.
    The weight of the charge gives the matter norm at slow scale. -/
def coupledRelativeEnergy (h eps : ℝ) (z : ℂ)
    (a b u v : ℕ → Profile CubicSite) (n : ℕ) : ℝ :=
  (∑' i, linkEnergy infiniteC19 h z (u n) (u (n + 1)) i) +
  (∑' i, linkEnergy infiniteC19 h 1 (v n) (v (n + 1)) i) +
  4 * eps ^ 2 * (∑' i, carrierDensity u z n i) +
  (∑' i, leadingRelativePotential (a n i) (b n i) (u n i) (v n i)) +
  (∑' i, leadingRelativePotential (a (n + 1) i) (b (n + 1) i) (u (n + 1) i) (v (n + 1) i))

/-- The signed compensated energy controls both bond and adjusted
    increment norms and the scaled matter amplitude. The χ displacement
    has homogeneous bond energy only. The next-layer energies in the
    two relative potentials are estimated from the actual link increment. -/
theorem coupled_relative_energy_coercive (h eps : ℝ) (z : ℂ)
    (hh : 0 < h) (hstep : h ≤ 1 / 32) (he : 0 < eps) (he₁ : eps ≤ 1)
    (hz : ‖z‖ = 1) (hphase : 1 / 2 ≤ z.re) (hgap : 4 * h ≤ |z.im|)
    (a b u v : ℕ → Profile CubicSite) (n : ℕ)
    (ha : ∀ j ∈ ({n, n + 1} : Finset ℕ),
      Summable (fun i => ‖a j i‖ ^ 3) ∧ (∑' i, ‖a j i‖ ^ 3) ≤ (eps / 4864) ^ 3)
    (hb : ∀ j ∈ ({n, n + 1} : Finset ℕ), ∀ i, ‖b j i + v j i‖ ≤ eps ^ 2 / 608)
    (hfar : ∀ j ∈ ({n, n + 1} : Finset ℕ), Tendsto (v j) cofinite (𝓝 0))
    (hu : Summable (fun i => ‖u n i‖ ^ 2))
    (huB : Summable (fun i => bondPair infiniteC19 (u n) (u n) i))
    (hvB : Summable (fun i => bondPair infiniteC19 (v n) (v n) i))
    (hdu : Summable (fun i => ‖carrierMismatch u z n i‖ ^ 2))
    (hdv : Summable (fun i => ‖v (n + 1) i - v n i‖ ^ 2)) :
    (1 / 4) * (((∑' i, ‖carrierMismatch u z n i‖ ^ 2) + ∑' i, ‖v (n + 1) i - v n i‖ ^ 2) / h ^ 2) +
      (1 / 8) * (totalBondSq (u n) + totalBondSq (v n)) +
      eps ^ 2 * (∑' i, ‖u n i‖ ^ 2) ≤ coupledRelativeEnergy h eps z a b u v n := by
  let U := ∑' i, ‖u n i‖ ^ 2
  let V := totalBondSq (v n)
  let G := totalBondSq (u n)
  let Dψ := ∑' i, ‖carrierMismatch u z n i‖ ^ 2
  let Dχ := ∑' i, ‖v (n + 1) i - v n i‖ ^ 2
  have hU : 0 ≤ U := tsum_nonneg fun _ => sq_nonneg _
  have hV : 0 ≤ V := tsum_nonneg (native_bond_energy_nonneg (v n))
  have hG : 0 ≤ G := tsum_nonneg (native_bond_energy_nonneg (u n))
  have hDψ : 0 ≤ Dψ := tsum_nonneg fun _ => sq_nonneg _
  have hDχ : 0 ≤ Dχ := tsum_nonneg fun _ => sq_nonneg _
  have hun := l2_next_bound z hz (u n) (u (n + 1)) hu hdu
  have hvn := bond_next_bound (v n) (v (n + 1)) hvB hdv
  have hn : n ∈ ({n, n + 1} : Finset ℕ) := by simp
  have hn' : n + 1 ∈ ({n, n + 1} : Finset ℕ) := by simp
  have hR₀ := onsite_absorption_small (a n) (b n) (u n) (v n) he
    (Real.sqrt_nonneg U) hV (hb n hn) (ha n hn).1 (ha n hn).2 hu
    (by rw [Real.sq_sqrt hU]) (hfar n hn) hvB le_rfl
  have hU' : 0 ≤ 2 * (U + Dψ) := by positivity
  have hV' : 0 ≤ 2 * (V + 96 * Dχ) := by positivity
  have hR₁ := onsite_absorption_small (a (n + 1)) (b (n + 1)) (u (n + 1)) (v (n + 1)) he
    (Real.sqrt_nonneg (2 * (U + Dψ))) hV' (hb (n + 1) hn') (ha (n + 1) hn').1 (ha (n + 1) hn').2
    hun.1 (by rw [Real.sq_sqrt hU']; exact hun.2) (hfar (n + 1) hn') hvn.1 hvn.2
  have hψ := (physical_link_charge_coercive h eps hh hstep he.le he₁ z hphase hgap u n
    hu huB hdu).2
  have hχ := (physical_link_energy_coercive h hh hstep 1 (by norm_num) (v n) (v (n + 1)) hvB
    (by simpa only [one_mul] using hdv)).2
  simp only [one_mul] at hχ
  let r j := fun i => leadingRelativePotential (a j i) (b j i) (u j i) (v j i)
  have hlow₀ : -(3 * (eps * Real.sqrt U) ^ 2 + V) / 64 ≤ ∑' i, r n i := by
    have hs := Summable.tsum_le_tsum (fun i => neg_abs_le (r n i)) hR₀.1.neg
      (Summable.of_norm (by simpa only [Real.norm_eq_abs] using hR₀.1))
    rw [tsum_neg] at hs
    linarith only [hs, hR₀.2]
  have hlow₁ : -(3 * (eps * Real.sqrt (2 * (U + Dψ))) ^ 2 + 2 * (V + 96 * Dχ)) / 64 ≤ ∑' i,
    r (n + 1) i := by
    have hs := Summable.tsum_le_tsum (fun i => neg_abs_le (r (n + 1) i)) hR₁.1.neg
      (Summable.of_norm (by simpa only [Real.norm_eq_abs] using hR₁.1))
    rw [tsum_neg] at hs
    linarith only [hs, hR₁.2]
  rw [mul_pow, Real.sq_sqrt hU] at hlow₀
  rw [mul_pow, Real.sq_sqrt hU'] at hlow₁
  have hscaleψ : Dψ ≤ (Dψ / h ^ 2) / 1024 := by
    have hh₂ : h ^ 2 ≤ 1 / 1024 := by nlinarith only [pow_le_pow_left₀ hh.le hstep 2]
    have hh' := mul_le_mul_of_nonneg_right hh₂ (div_nonneg hDψ (sq_nonneg h))
    calc
      Dψ = h ^ 2 * (Dψ / h ^ 2) := by field_simp
      _ ≤ _ := by linarith only [hh']
  have hscaleχ : Dχ ≤ (Dχ / h ^ 2) / 1024 := by
    have hh₂ : h ^ 2 ≤ 1 / 1024 := by nlinarith only [pow_le_pow_left₀ hh.le hstep 2]
    have hh' := mul_le_mul_of_nonneg_right hh₂ (div_nonneg hDχ (sq_nonneg h))
    calc
      Dχ = h ^ 2 * (Dχ / h ^ 2) := by field_simp
      _ ≤ _ := by linarith only [hh']
  have he₂ : eps ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ he.le he₁ 2
  have hεDψ := mul_le_mul_of_nonneg_right he₂ hDψ
  have hεU : 0 ≤ eps ^ 2 * U := by positivity
  have hDψ' : 0 ≤ Dψ / h ^ 2 := by positivity
  have hDχ' : 0 ≤ Dχ / h ^ 2 := by positivity
  change (1 / 2) * (Dψ / h ^ 2) + (1 / 4) * G + 2 * eps ^ 2 * U ≤ _ at hψ
  change (3 / 4) * (Dχ / h ^ 2) + (1 / 4) * V ≤ _ at hχ
  rw [coupledRelativeEnergy]
  change (1 / 4) * ((Dψ + Dχ) / h ^ 2) + (1 / 8) * (G + V) + eps ^ 2 * U ≤ _
  rw [add_div]
  linarith only [hψ, hχ, hlow₀, hlow₁, hscaleψ, hscaleχ, hεDψ, hεU, hG, hV, hDψ', hDχ']

end
end C19SchrodingerPoisson
