/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.UVS
public import LeanPool.SolaUnique.Paper.Ratio.CvLocal.SobolevTest
public import LeanPool.SolaUnique.Paper.Prelim.Ramps
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Basic.Trunc

/-!
# Local renormalized identities (`lem:cv-local`)

The standing assumptions are (L)
and, from the start of Section 4 on, that `b = A + E` is a centered field with recession
rate in `Q`. Lemma: "Assume (L) and `m_{i,j} ≥ 0` for all `i, j`. Fix `i`, denote
`v ≡ vᵢ` and let `m = m_d + m_c` be the capacitary decomposition of `m`. (i) For every Lipschitz
function `φ` with compact support in `Q` and every Lipschitz function `h : ℝ → ℝ` whose derivative
has compact support, `∫_Q h'(v) φ b(Dv)·Dv dx + ∫_Q h(v) b(Dv)·Dφ dx = ∫_Q h(ṽ) φ dm_d +
h(+∞) ∫_Q φ dm_c`. In particular, taking `h ≡ 1` yields `∫_Q b(Dv)·Dφ dx = ∫_Q φ dm`. (ii) For
every `f ∈ Lip_c(ℝ)` and every `ψ ∈ W^{1,p}(Q) ∩ L^∞(Q)` with compact support in `Q`,
`∫_Q b(Dv)·D(f(v)ψ) dx = ∫_Q f(ṽ) ψ̃ dm_d`."

Reading in Lean.
* `m` is the measure of (L2), the same for all `i` (`IsLocalFluxLimitMeasure`); `v` with weak
  gradient `H` is the limit of (L3) for the index `i` (`IsLocalFluxLimit`).
* Since `m_{i,j} ≥ 0`, `m` is nonnegative (`m.neg = 0` follows from (L2)); its capacitary
  decomposition (Lemma `cap-dec`; local form `cap_dec.local`) is
  `IsLocalCapacitaryDecomposition p m.pos m_d m_c`. It is unique, so quantifying over it is the
  paper's "let `m = m_d + m_c` be the capacitary decomposition". It and `ṽ` enter only (i) and
  (ii); the clause "in particular" is about `m` alone.
* `ṽ` is the function of Lemma `lem:finite` (local form): `T_k(ṽ)` is the quasi
  continuous representative of `T_k v` q.e. in `Q` for every `k > 0` (`IsLocalTruncationRep`).
  The paper's `ṽ` is finite q.e. in `Q` (Lemma `lem:super`), so it is taken real
  valued; every real function with this property equals the paper's `ṽ` q.e., and `m_d` does not
  charge polar sets. Every such `ṽ` is allowed.
* `ψ̃` is any quasi continuous representative of `ψ` in `Q` (Lemma `lem:qc`(ii), local form;
  `IsLocalQuasiContinuousRep`).
* The gradient of a Lipschitz `φ` is its a.e. derivative, `smoothGradient φ` (Rademacher), as in
  (L1). `h'` and `f'` are Lean's `deriv`, which is the a.e. derivative of a Lipschitz function;
  `D(f(v)ψ) = f'(v) ψ Dv + f(v) Dψ`. `h(+∞) := lim_{s→∞} h(s)` is any
  `hInf` with `h → hInf`; it exists since `h'` has compact support.
* The integrability of every integrand is part of the conclusion (as in the paper's
  proof), so that no identity holds through Lean's value `0` for non-integrable functions.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported

namespace PLaplace.Paper

/-- Clause (L2) of `SatisfiesLocalFluxAssumptions` with the measure named: `m` is
the vague limit in `Q` of `m_{i,j}` as `j → ∞`, the same for all `i`. -/
def IsLocalFluxLimitMeasure {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) {I : ℕ}
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q) : Prop :=
  ∀ (i : Fin I) (φ : C_c(Q, ℝ)),
    Tendsto (fun j => (∫ x, φ x ∂(mSeq i j).pos) - ∫ x, φ x ∂(mSeq i j).neg)
      atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg))

/-- Lemma `lem:qc`(ii), local form: `f` is a quasi continuous representative in
the open set `Q` of `w ∈ W^{1,p}_loc(Q)`: `f` is quasi continuous on `Q` and equal to `w` a.e. in
`Q`. -/
def IsLocalQuasiContinuousRep {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (w f : (Fin n → ℝ) → ℝ) : Prop :=
  IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f ∧
    f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w

/-- Lemma `lem:finite`, local form: `ṽ` is the function with `T_k(ṽ) = (T_k v)~`
quasi everywhere in `Q` for every `k > 0`, for every quasi continuous representative `(T_k v)~`
of `T_k v` in `Q`. Real valued: used for functions that are finite q.e. -/
def IsLocalTruncationRep {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (v vt : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (k : ℝ) (hk : 0 < k) (f : (Fin n → ℝ) → ℝ),
    IsLocalQuasiContinuousRep Q p (fun x => trunc k hk (v x)) f →
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => trunc k hk (vt x) = f x)

/-- Lemma `cap-dec` for a nonnegative locally finite measure on an open set `Q`
(local form, as in `cap_dec.local`): `μ = μ_d + μ_c` is the capacitary decomposition of `μ`:
`μ_d` charges no polar Borel set and `μ_c` is carried by a polar Borel set. -/
def IsLocalCapacitaryDecomposition {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} (p : ℝ)
    [Fact (1 ≤ p)] (μ μd μc : Measure Q) : Prop :=
  μ = μd + μc ∧
    (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → μd E = 0) ∧
    ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ μc Nᶜ = 0

/-- `lem:cv-local`: under (L), the recession-rate context and
`m_{i,j} ≥ 0`, the limit `v = vᵢ` satisfies (i) the renormalized identity `(cvcv-local-1)` for
Lipschitz `φ` with compact support in `Q` and Lipschitz `h` with compactly supported derivative,
in particular `∫_Q b(Dv)·Dφ = ∫_Q φ dm`, and (ii) the identity `(cvcv-local-2)` for `f ∈ Lip_c(ℝ)`
and `ψ ∈ W^{1,p}(Q) ∩ L^∞(Q)` with compact support in `Q`. -/
theorem lem_cv_local {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 1 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (hnonneg : ∀ i j, (mSeq i j).neg = 0)
    (hrec : IsCenteredFieldWithRecessionRate Q p hp hpn b)
    (m : Radon.LocalSigned Q) (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (i : Fin I) (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ))
    (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v H) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    -- (i), `(cvcv-local-1)`
    (∀ md mc : Measure Q, IsLocalCapacitaryDecomposition p m.pos md mc →
      ∀ vt : (Fin n → ℝ) → ℝ, IsLocalTruncationRep Q p v vt →
      ∀ φ : (Fin n → ℝ) → ℝ, (∃ K : NNReal, LipschitzWith K φ) → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) →
      ∀ h : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K h) → HasCompactSupport (deriv h) →
      ∀ hInf : ℝ, Tendsto h atTop (𝓝 hInf) →
        IntegrableOn (fun x => deriv h (v x) * φ x * dot (b x (H x)) (H x))
          (Q : Set (Fin n → ℝ)) ∧
        IntegrableOn (fun x => h (v x) * dot (b x (H x)) (WithLp.ofLp (smoothGradient φ x)))
          (Q : Set (Fin n → ℝ)) ∧
        Integrable (fun x : Q => h (vt x) * φ x) md ∧
        Integrable (fun x : Q => φ x) mc ∧
        (∫ x in (Q : Set (Fin n → ℝ)), deriv h (v x) * φ x * dot (b x (H x)) (H x)) +
            (∫ x in (Q : Set (Fin n → ℝ)),
              h (v x) * dot (b x (H x)) (WithLp.ofLp (smoothGradient φ x))) =
          (∫ x : Q, h (vt x) * φ x ∂md) + hInf * ∫ x : Q, φ x ∂mc) ∧
    -- (i), in particular, `h ≡ 1`
    (∀ φ : (Fin n → ℝ) → ℝ, (∃ K : NNReal, LipschitzWith K φ) → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) →
        IntegrableOn (fun x => dot (b x (H x)) (WithLp.ofLp (smoothGradient φ x)))
          (Q : Set (Fin n → ℝ)) ∧
        ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (H x)) (WithLp.ofLp (smoothGradient φ x)) =
          (∫ x : Q, φ x ∂m.pos) - ∫ x : Q, φ x ∂m.neg) ∧
    -- (ii), `(cvcv-local-2)`
    (∀ md mc : Measure Q, IsLocalCapacitaryDecomposition p m.pos md mc →
      ∀ vt : (Fin n → ℝ) → ℝ, IsLocalTruncationRep Q p v vt →
      ∀ f : ℝ → ℝ, IsLipc f →
      ∀ (ψ : (Fin n → ℝ) → ℝ) (Ψ : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolev Q p (by linarith) ψ Ψ →
      MemLp ψ ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) →
      (∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ (Q : Set (Fin n → ℝ)) ∧
        ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → ψ x = 0) →
      ∀ ψt : (Fin n → ℝ) → ℝ, IsLocalQuasiContinuousRep Q p ψ ψt →
        IntegrableOn (fun x => dot (b x (H x)) ((deriv f (v x) * ψ x) • H x + f (v x) • Ψ x))
          (Q : Set (Fin n → ℝ)) ∧
        Integrable (fun x : Q => f (vt x) * ψt x) md ∧
        ∫ x in (Q : Set (Fin n → ℝ)),
            dot (b x (H x)) ((deriv f (v x) * ψ x) • H x + f (v x) • Ψ x) =
          ∫ x : Q, f (vt x) * ψt x ∂md) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  have hrep {vt : (Fin n → ℝ) → ℝ} (hvt : IsLocalTruncationRep Q p v vt)
      (k : ℝ) (hk : 0 < k) (w : (Fin n → ℝ) → ℝ)
      (hqc : IsQuasiContinuousOn p (Q : Set _) w)
      (hae : w =ᵐ[volume.restrict (Q : Set _)] (fun x => trunc k hk (v x))) :
      QuasiEverywhereOn p (Q : Set _) (fun x => trunc k hk (vt x) = w x) :=
    hvt k hk w ⟨hqc, hae⟩
  obtain ⟨hlip, hweak⟩ :=
    lem_cv_local.lip_test Q p hp hpn b I hI mSeq vSeq hL hnonneg hrec m hm i v H hv
  refine ⟨?_, hweak, ?_⟩
  · intro md mc ⟨he, hd, hc⟩ vt hvt φ hφ hφc hφQ h hh hhc hInf hlim
    obtain ⟨l, hl, hi⟩ := hlip md mc he hd hc vt (hrep hvt) φ hφ hφc hφQ h hh hhc
    simpa only [tendsto_nhds_unique hl hlim] using hi
  · intro md mc ⟨he, hd, hc⟩ vt hvt f hf ψ Ψ hψ hbound hsupport ψt ⟨hqc, hae⟩
    exact (lem_cv_local.sobolev_test Q p hp hpn b I hI mSeq vSeq hL hnonneg hrec m hm i v H hv
      md mc he hd hc vt (hrep hvt) f hf ψ Ψ hψ hbound hsupport ψt hqc hae).2

end PLaplace.Paper

end
