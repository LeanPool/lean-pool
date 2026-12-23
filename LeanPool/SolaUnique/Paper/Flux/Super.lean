/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.L1
public import LeanPool.SolaUnique.Paper.Ratio.UVS
public import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
import LeanPool.SolaUnique.Paper.Flux.Super.Lower
import LeanPool.SolaUnique.Paper.Flux.Super.LinearEnergy
import LeanPool.SolaUnique.Paper.Flux.Super.Step2
import LeanPool.SolaUnique.Paper.Flux.Super.Step3
import LeanPool.SolaUnique.Paper.Flux.Super.PolarCarrier

/-!
# Superharmonic limits (`lem:super`)

The setting is (L) (`SatisfiesLocalFluxAssumptions`) with
`m_{i,j} ≥ 0` for all `i, j` (zero negative Jordan parts). The limit measure `m` of (L2) is an
argument, with the clause (L2) for it; the fixed index `i` has the limit `v = v_i` of (L3), with
weak gradient `Dv` (`IsLocalFluxLimit`, the clause (L3) for one index), as in `IsRatioSetting`.

* (su1), (su2): for every compact `K ⊂ Q` a constant `C_K`, chosen after `K` and before `j` (and,
  in (su2), before the height `H > 0`). `|DT_H(·)|` is read through any weak gradient of the
  truncation `T_H(·)` in `W^{1,1}_loc(Q)` (gradients are unique a.e.), and the integrability on
  `K` is part of the conclusion. The two clauses have their own constants, as in the source.
* (su3): a `b`-superharmonic `u` with `u = v` a.e. in `Q`, whose Riesz measure is `m`: `m ≥ 0`,
  `Positive.IsRieszMeasure Q b u m⁺`, and (eq:riesz) with `Dv` (`fieldlem.WeakEquation`). The
  function `ṽ` of Lemma `lem:finite` is not a project definition: the clause holds for every
  `U : ℝⁿ → [-∞, ∞]` with `ṽ_k = T_k U` quasi everywhere in `Q` for every `k > 0` and every
  quasi continuous representative `ṽ_k` of `T_k v` on `Q` (its defining property): such `U` equals
  `u` and is finite quasi everywhere in `Q`.
* (su4): for the capacitary decomposition `m = m_d + m_c` (in the form of `cap_dec.local`),
  `u = +∞` holds `m_c`-a.e.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported

namespace PLaplace.Paper

/-- `lem:super`: under (L) with `m_{i,j} ≥ 0`, for a fixed index `i`, the
approximants and the limit `v = v_i` are locally bounded below (su1), have linear truncated energy
(su2), `v` has a `b`-superharmonic representative `u` with Riesz measure `m` that agrees quasi
everywhere with `ṽ` (su3), and `u = +∞` holds `m_c`-a.e. (su4). -/
theorem lem_super {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 1 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (hnonneg : ∀ i j, (mSeq i j).neg = 0)
    (m : Radon.LocalSigned Q)
    (hm : ∀ (i : Fin I) (φ : C_c(Q, ℝ)),
      Tendsto (fun j => (∫ x, φ x ∂(mSeq i j).pos) - ∫ x, φ x ∂(mSeq i j).neg)
        atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg)))
    (i : Fin I) (v : (Fin n → ℝ) → ℝ) (Dv : (Fin n → ℝ) → (Fin n → ℝ))
    (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v Dv) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    -- (su1)
    (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) → ∃ CK : ℝ,
      (∀ j : ℕ, ∀ᵐ x ∂volume.restrict K, -CK ≤ vSeq i j x) ∧
        ∀ᵐ x ∂volume.restrict K, -CK ≤ v x) ∧
    -- (su2)
    (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) → ∃ CK : ℝ,
      (∀ (j : ℕ) (H : ℝ) (hH : 0 < H) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolevLoc Q 1 le_rfl (fun x => trunc H hH (vSeq i j x)) G →
        IntegrableOn (fun x => len (G x) ^ p) K ∧ ∫ x in K, len (G x) ^ p ≤ CK * H) ∧
      ∀ (H : ℝ) (hH : 0 < H) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolevLoc Q 1 le_rfl (fun x => trunc H hH (v x)) G →
        IntegrableOn (fun x => len (G x) ^ p) K ∧ ∫ x in K, len (G x) ^ p ≤ CK * H) ∧
    -- (su3) and (su4)
    ∃ u : (Fin n → ℝ) → EReal,
      -- (su3)
      IsSuperharmonic Q p hp hpn b hL.1 u ∧
      u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => (v x : EReal)) ∧
      m.neg = 0 ∧ Positive.IsRieszMeasure Q b u m.pos ∧
      fieldlem.WeakEquation Q b Dv m.pos m.neg ∧
      (∀ U : (Fin n → ℝ) → EReal,
        (∀ (k : ℝ) (hk : 0 < k) (wt : (Fin n → ℝ) → ℝ),
          IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) wt →
          wt =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) →
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
            (fun x => wt x = (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal)) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => U x = u x ∧ U x ≠ ⊤ ∧ U x ≠ ⊥)) ∧
      -- (su4)
      ∀ md mc : Measure Q, m.pos = md + mc →
        (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → md E = 0) →
        (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ mc Nᶜ = 0) →
        ∀ᵐ x : Q ∂mc, u (x : Fin n → ℝ) = ⊤ := by
  have hlower := lem_super.lower Q p hp hpn b I hI mSeq vSeq hL hnonneg i v Dv hv
  have henergy := lem_super.linear_energy Q p hp hpn b I hI mSeq vSeq hL hnonneg i v Dv hv
  obtain ⟨hcap, u, hu, huv⟩ := lem_super.step2 Q p hp hpn b I hI mSeq vSeq hL hnonneg i v Dv hv
  have hlower_v K hK hKQ := (hlower K hK hKQ).imp fun _ h => h.2
  have henergy_v K hK hKQ := (henergy K hK hKQ).imp fun _ h => h.2
  obtain ⟨hm0, hRiesz, hEq, hreps⟩ :=
    lem_super.step3 Q p hp hpn b I hI mSeq vSeq hL m hm i v Dv hv u hu huv hcap hlower_v henergy_v
  exact ⟨hlower, henergy, u, hu, huv, hm0, hRiesz, hEq, hreps,
    lem_super.polar_carrier Q p hp hpn b hL.1 u hu m.pos hRiesz⟩

end PLaplace.Paper

end
