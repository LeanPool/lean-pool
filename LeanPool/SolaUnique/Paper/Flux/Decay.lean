/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.PhiD
public import LeanPool.SolaUnique.Paper.Ratio.UVS
import LeanPool.SolaUnique.Paper.Flux.Decay.ApproxOscillation
import LeanPool.SolaUnique.Paper.Flux.Decay.ApproxGradient
import LeanPool.SolaUnique.Paper.Flux.Decay.ClosedBallLimit
import LeanPool.SolaUnique.Library.Common.EuclideanBalls
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Crossover.LogChainRule
import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.DirichletProblem

/-!
# Excess decay (`lem:decay`)

The setting is (L) (`SatisfiesLocalFluxAssumptions`) with
`m_{i,j} ≥ 0`; the field `b` has the structure constants `ν, Λ`. The limit measure `m` of (L2) is
an argument with the clause (L2) for it, and `v = v_i` is the fixed limit of (L3) for the index
`i`, with weak gradient `Dv` (`IsLocalFluxLimit`, as in `IsRatioSetting`). The ball is
`B̄_R(x₀) ⊂ Q`. `Φ` and `𝓜` are `fluxExcess` and `fluxDensity` of `eq:PhiD`.

Constants: `c₁ = c₁(data)` and `β ∈ (0,1)` are chosen after `n, p, ν, Λ` only; the error constant
`c(σ) = c(data, σ)` and `c₂ = c₂(data, s)` are functions of `σ` and of `s` alone, chosen at the same
place, so that `c(σ)` does not depend on `s` and `c₂` does not depend on `σ`; all are chosen before
the approximating data and the ball. The source says that `β` is the exponent of Lemma
`lem:local-reg`; here `β` is existential, as the map asks ("choose structural `c₁` and `β`").

`m ≥ 0` (needed by `fluxDensity`) and the integrability of `v` on the balls `B_r(x₀)`,
`0 < r ≤ R` (needed by `fluxExcess`), follow from the setting and are part of the conclusion; the
integrability of `|Dv|^s` on `B_{R/2}` is too.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported

namespace PLaplace.Paper

private theorem exists_homogeneous_comparison {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < n)
    {ν Λ : ℝ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b)
    {v : (Fin n → ℝ) → ℝ} {Dv : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolevLoc Q p (by linarith) v Dv)
    (x : Fin n → ℝ) (R : ℝ)
    (hBQ : {y | len (y - x) ≤ R} ⊆ (Q : Set (Fin n → ℝ))) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    let B := euclidBall x R
    ∃ (h : (Fin n → ℝ) → ℝ) (Dh : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolev B p (by linarith) h Dh ∧
      (∃ w ∈ zeroTraceSubspace B p,
        w.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] fun y => h y - v y) ∧
      IsLocalWeakSolution B p hp hpn b
        (IsCenteredField.mono (fun y (hy : len (y - x) < R) => hBQ (le_of_lt hy))
          ⟨ν, Λ, hb⟩) h .eq := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro B
  let μ := volume.restrict (B : Set (Fin n → ℝ))
  have hcl : closure (B : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) :=
    (Positive.Z3_closure_euclidBall_subset x R).trans hBQ
  have hcpt := Positive.Z3_isCompact_closure_euclidBall x R
  have hB : (B : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hcl
  have hbdd : Bornology.IsBounded (B : Set (Fin n → ℝ)) :=
    Metric.isBounded_ball.subset (euclidBall_subset_ball x R)
  have hμ : μ ≤ volume.restrict (Q : Set (Fin n → ℝ)) := Measure.restrict_mono hB le_rfl
  have hmon := ae_mono hμ hb.2.2.2.2
  have hΛ : 0 ≤ Λ := zero_le_one.trans hb.2.2.2.1
  have hν : 0 < ν := hb.2.1
  have hstruct : Positive.StructureOn B p ν Λ b := by
    refine ⟨by linarith, ⟨fun z => (hb.1.1 z).mono_measure hμ, ae_mono hμ hb.1.2⟩, ?_⟩
    filter_upwards [hmon] with y hy ξ
    have hz : len (b y 0) = 0 := le_antisymm
      (by simpa only [len_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] using (hy 0
          0 0).1)
      (len_nonneg _)
    have hzero : b y 0 = 0 := by
      apply (EuclideanSpace.equiv (Fin n) ℝ).symm.injective
      rw [map_zero, ← norm_eq_zero, norm_symm_eq_len, hz]
    exact ⟨by simpa only [hzero, sub_zero] using (hy ξ ξ 0).2, (hy ξ ξ 0).1⟩
  have hmono : ∀ᵐ y ∂μ, ∀ ξ η : Fin n → ℝ, 0 ≤ dot (b y ξ - b y η) (ξ - η) := by
    filter_upwards [hmon] with y hy ξ η
    exact (mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg (ξ - η)) _)).trans (hy ξ ξ η).2
  have hn : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hvB : MemSobolev B p Fact.out v Dv :=
    ⟨hv.1 B hcpt hcl, hv.2.1 B hcpt hcl, hasWeakGradient_mono hv.2.2 hB⟩
  obtain ⟨w, hw⟩ := WU2_exists_dirichlet hn hp.le hbdd hν hΛ hstruct hmono hvB.2.1
  let W : SobolevSpace B p := w
  let h := fun y => v y + W.value y
  let Dh := fun y => Dv y + WithLp.ofLp (W.grad y)
  have hW := memSobolev_of_sobolevSpace W
  have hh : MemSobolev B p Fact.out h Dh :=
    ⟨hvB.1.add hW.1, hvB.2.1.add hW.2.1, hasWeakGradient_add hvB.2.2 hW.2.2⟩
  refine ⟨h, Dh, hh, ⟨W, w.property, Eventually.of_forall (fun y => ?_)⟩, ?_⟩
  · dsimp only [h]
    ring
  · refine ⟨Dh, ⟨fun V _ hV => hh.1.mono_measure (Measure.restrict_mono (subset_closure.trans
      hV) le_rfl),
      fun V _ hV => hh.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      hh.2.2⟩, ?_⟩
    intro φ hφ hc hs
    obtain ⟨ψ, hψ, -, hψg⟩ := exists_zeroTrace_of_smooth_compactSupport B p φ hφ hc hs
    change (∫ y in (B : Set (Fin n → ℝ)), dot (b y (Dh y)) (fun k => fderiv ℝ φ y (Pi.single k
        1))) = 0
    rw [← hw ⟨ψ, hψ⟩]
    apply integral_congr_ae
    filter_upwards [hψg] with y hy
    change dot (b y (Dh y)) (fun k => fderiv ℝ φ y (Pi.single k 1)) =
      dot (b y (Dh y)) (WithLp.ofLp (ψ.grad y))
    rw [hy]

/-- `lem:decay`: under (L) with `m_{i,j} ≥ 0` and `B̄_R(x₀) ⊂ Q`,
`Φ(σR) ≤ c₁ σ^β Φ(R) + c(σ) 𝓜(R)` for every `0 < σ ≤ 1/4` and
`R (⨍_{B_{R/2}} |Dv|^s)^{1/s} ≤ c₂ [Φ(R) + 𝓜(R)]` for every `1 ≤ s < s*`, with
`c₁ = c₁(data)`, `c(σ) = c(data, σ)` and `c₂ = c₂(data, s)`. -/
theorem lem_decay (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    ∃ (c₁ β : ℝ) (cσ c₂ : ℝ → ℝ), 0 < c₁ ∧ 0 < β ∧ β < 1 ∧
      (∀ σ : ℝ, 0 < σ → σ ≤ 1 / 4 → 0 < cσ σ) ∧
      (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn → 0 < c₂ s) ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        SatisfiesCenteredStructure Q p hp hpn ν Λ b →
      ∀ (I : ℕ) (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q)
        (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ),
        SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq →
        (∀ i j, (mSeq i j).neg = 0) →
      ∀ m : Radon.LocalSigned Q,
        (∀ (i : Fin I) (φ : C_c(Q, ℝ)),
          Tendsto (fun j => (∫ x, φ x ∂(mSeq i j).pos) - ∫ x, φ x ∂(mSeq i j).neg)
            atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg))) →
      ∀ (i : Fin I) (v : (Fin n → ℝ) → ℝ) (Dv : (Fin n → ℝ) → (Fin n → ℝ)),
        IsLocalFluxLimit Q p hp hpn (vSeq i) v Dv →
      ∀ (x₀ : Q) (R : ℝ) (hR : 0 < R)
        (hBQ : {y | len (y - (x₀ : Fin n → ℝ)) ≤ R} ⊆ (Q : Set (Fin n → ℝ))),
        ∃ (hm0 : m.neg = 0) (hvint : ∀ r : ℝ, 0 < r → r ≤ R →
            IntegrableOn v (euclidBall (x₀ : Fin n → ℝ) r : Set (Fin n → ℝ))),
          let Φ := fluxExcess Q v x₀ R hR hBQ (hvint R hR le_rfl)
          let M := fluxDensity Q p hp hpn m hm0 x₀ R hR hBQ
          (∀ (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4),
            fluxExcess Q v x₀ (σ * R) (mul_pos hσ hR)
                (fun y (hy : len (y - (x₀ : Fin n → ℝ)) ≤ σ * R) =>
                  hBQ (show len (y - (x₀ : Fin n → ℝ)) ≤ R from
                    hy.trans (mul_le_of_le_one_left hR.le (by linarith))))
                (hvint (σ * R) (mul_pos hσ hR) (mul_le_of_le_one_left hR.le (by linarith))) ≤
              c₁ * σ ^ β * Φ + cσ σ * M) ∧
          (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
            IntegrableOn (fun x => len (Dv x) ^ s)
              (euclidBall (x₀ : Fin n → ℝ) (R / 2) : Set (Fin n → ℝ)) ∧
            R * (⨍ x in (euclidBall (x₀ : Fin n → ℝ) (R / 2) : Set (Fin n → ℝ)),
                len (Dv x) ^ s) ^ (1 / s) ≤ c₂ s * (Φ + M)) := by
  obtain ⟨c₁, β, cσ, hc₁, hβ, hβ₁, hcσ, Hosc⟩ :=
    lem_decay.approx_oscillation n p hp hpn ν Λ
  have hC (s : ℝ) (hs : 1 ≤ s) (hss : s < sStar n p hp hpn) :=
    lem_decay.approx_gradient n p hp hpn ν Λ s hs hss
  choose C hCpos Hgrad using hC
  let c₂ (s : ℝ) := if hs : 1 ≤ s ∧ s < sStar n p hp hpn then C s hs.1 hs.2 else 1
  have hc₂_eq (s : ℝ) (hs : 1 ≤ s) (hss : s < sStar n p hp hpn) : c₂ s = C s hs hss := by
    have hrange : 1 ≤ s ∧ s < sStar n p hp hpn := ⟨hs, hss⟩
    dsimp only [c₂]
    rw [dite_eq_left hrange]
  have hc₂ (s : ℝ) (hs : 1 ≤ s) (hss : s < sStar n p hp hpn) : 0 < c₂ s :=
    (hc₂_eq s hs hss).symm ▸ hCpos s hs hss
  refine ⟨c₁, β, cσ, c₂, hc₁, hβ, hβ₁, hcσ, hc₂, ?_⟩
  intro Q b hb I hI mSeq vSeq hL hnonneg m hmconv i v Dv hlim x₀ R hR hBQ
  obtain ⟨G, hG, hconv, _⟩ := hlim
  have hcompare (j : ℕ) := exists_homogeneous_comparison hp hpn hb (hG j) (x₀ : Fin n → ℝ) R hBQ
  have hpass := lem_decay.closed_ball_limit n p hp hpn c₁ β cσ c₂
    (fun σ hσ hσ' => (hcσ σ hσ hσ').le) (fun s hs hss => (hc₂ s hs hss).le)
    Q (mSeq i) m (hnonneg i) (hmconv i) (vSeq i) v G Dv hG hconv x₀ R hR hBQ
  obtain ⟨hm0, hvint, -, -, hgradConv, -, -, -, hosc, hgrad⟩ := hpass
    (fun j σ hσ hσ' => by
      obtain ⟨h, Dh, hh, htrace, hsol⟩ := hcompare j
      obtain ⟨_, hest⟩ := Hosc Q b hb I hI mSeq vSeq hL hnonneg i x₀ R hR hBQ
        j (G j) (hG j) h Dh hh htrace hsol
      exact hest σ hσ hσ')
    (fun j s hs hss => by
      obtain ⟨h, Dh, hh, htrace, hsol⟩ := hcompare j
      obtain ⟨_, _, hest⟩ := Hgrad s hs hss Q b hb I hI mSeq vSeq hL hnonneg i x₀ R hR hBQ
        j (G j) (hG j) h Dh hh htrace hsol
      simpa only [hc₂_eq s hs hss, fluxExcess, add_comm] using hest)
  refine ⟨hm0, hvint, ?_, ?_⟩
  · intro σ hσ hσ'
    simpa only [fluxExcess, fluxDensity, hm0, measureReal_zero_apply, sub_zero] using hosc σ hσ hσ'
  · intro s hs hss
    refine ⟨(hgradConv s hs hss).1, ?_⟩
    simpa only [fluxExcess, fluxDensity, hm0, measureReal_zero_apply, sub_zero] using hgrad s hs hss

end PLaplace.Paper

end
