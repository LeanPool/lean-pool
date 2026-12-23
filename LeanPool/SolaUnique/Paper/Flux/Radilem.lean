/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Record
public import LeanPool.SolaUnique.Paper.Flux.Radilem.Step4
public import LeanPool.SolaUnique.Paper.Ratio.UVS
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Common radii (`radilem`)

The setting is (L) (`SatisfiesLocalFluxAssumptions`) with
`m_{i,j} ≥ 0` for all `i, j`; the field `b` has the structure constants `ν, Λ`. The limit measure
`m` of (L2) is an argument with the clause (L2) for it, and it is carried by a polar set (both
Jordan parts vanish, as outer measures, off it; the set is not required to be Borel). The limits
`v_i` of (L3), with weak gradients `Dv_i`, are a family indexed by `i` (`IsLocalFluxLimit` for
each `i`).

Constants: `ϰ > n - p` and `θ ∈ (0, 1/4)` depend only on `data = (n, p, ν, Λ)` and are chosen
first; the constant `c = c(data, q)` of (r2) is a function of `q` alone, chosen at the same place,
before the setting, the point and the radius. "`m`-almost every `x₀ ∈ Q`" is almost every point
for the total variation `m⁺ + m⁻`. Record radii are the indices `k` of `IsRecordRadius` (radius
`R_k = θ^k R₀`), `m(B̄_r)` is `m⁺(B̄_r) - m⁻(B̄_r)` on relative closed balls, as there.

* (r1): the set of record indices is infinite and `R_k^{-ϰ} m(B̄_{R_k}) → ∞` as `k → ∞` along it.
* (r2): for every `1 < q < n/(n-1)`, for all sufficiently large record indices `k` (all
  sufficiently small record radii `r = R_k`), every `i` satisfies
  `(⨍_{B_{2r}} |b(x, Dv_i)|^q)^{1/q} ≤ c(q) m(B̄_r) / r^{n-1}` (with the integrability of the
  integrand), which is the bound on the maximum over `i`, and `m(B̄_{2r}) ≤ θ^{-ϰ} m(B̄_r)`. The
  threshold is uniform in `i`, as in the source.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported

namespace PLaplace.Paper

/-- `radilem`: under (L) with `m_{i,j} ≥ 0` and `m` carried by a polar
set, there are `ϰ > n - p` and `θ ∈ (0, 1/4)` depending only on `data` such that, for `m`-a.e.
`x₀` and every admissible `R₀`, (r1) there are infinitely many record radii, along which
`r^{-ϰ} m(B̄_r(x₀)) → ∞`, and (r2) for every `1 < q < n/(n-1)` all sufficiently small record radii
satisfy (eq:record-est) with a constant `c(data, q)`. -/
theorem radilem (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ (ϰ θ : ℝ) (hϰ : (n : ℝ) - p < ϰ) (hθ : 0 < θ) (hθ' : θ < 1 / 4) (c : ℝ → ℝ),
      (∀ q : ℝ, 1 < q → q < (n : ℝ) / ((n : ℝ) - 1) → 0 < c q) ∧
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
        (∃ N : Set Q, IsPolar p (Subtype.val '' N) ∧ m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) →
      ∀ (v : Fin I → (Fin n → ℝ) → ℝ) (Dv : Fin I → (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ i, IsLocalFluxLimit Q p hp hpn (vSeq i) (v i) (Dv i)) →
      ∀ᵐ x₀ : Q ∂(m.pos + m.neg), ∀ (R₀ : ℝ) (hR₀ : 0 < R₀)
        (hadm : {y | len (y - (x₀ : Fin n → ℝ)) ≤ 3 * R₀} ⊆ (Q : Set (Fin n → ℝ))),
        let mB : ℝ → ℝ := fun r =>
          m.pos.real (Radon.closedBallIn Q x₀ r) - m.neg.real (Radon.closedBallIn Q x₀ r)
        let records : Set ℕ :=
          {k | IsRecordRadius Q m p hp hpn x₀ R₀ hR₀ hadm ϰ hϰ θ hθ hθ' k}
        -- (r1)
        (records.Infinite ∧
          Tendsto (fun k : ℕ => (θ ^ k * R₀) ^ (-ϰ) * mB (θ ^ k * R₀))
            (atTop ⊓ 𝓟 records) atTop) ∧
        -- (r2)
        ∀ q : ℝ, 1 < q → q < (n : ℝ) / ((n : ℝ) - 1) →
          ∀ᶠ k in atTop, k ∈ records →
            (∀ i : Fin I,
              IntegrableOn (fun x => len (b x (Dv i x)) ^ q)
                (euclidBall (x₀ : Fin n → ℝ) (2 * (θ ^ k * R₀)) : Set (Fin n → ℝ)) ∧
              (⨍ x in (euclidBall (x₀ : Fin n → ℝ) (2 * (θ ^ k * R₀)) : Set (Fin n → ℝ)),
                  len (b x (Dv i x)) ^ q) ^ (1 / q) ≤
                c q * mB (θ ^ k * R₀) / (θ ^ k * R₀) ^ ((n : ℝ) - 1)) ∧
            mB (2 * (θ ^ k * R₀)) ≤ θ ^ (-ϰ) * mB (θ ^ k * R₀) := by
  obtain ⟨ϰ, θ, hϰ, hθ, hθ', c, hc, hstep⟩ := radilem.step4 n p hp hpn ν Λ
  refine ⟨ϰ, θ, hϰ, hθ, hθ', c, fun q hq hq' => zero_lt_one.trans_le (hc q hq hq'), ?_⟩
  intro Q b hb I hI mSeq vSeq hL hnonneg m hm hpolar v Dv hv
  filter_upwards [hstep Q b hb I hI mSeq vSeq hL hnonneg m hm hpolar v Dv hv] with x₀ hx₀
  intro R₀ hR₀ hadm
  obtain ⟨hr1, hmass, hflux⟩ := hx₀ R₀ hR₀ hadm
  refine ⟨hr1, ?_⟩
  intro q hq hq'
  filter_upwards [hflux q hq hq'] with k hk hrecord
  exact ⟨hk hrecord, hmass k hrecord⟩

end PLaplace.Paper

end
