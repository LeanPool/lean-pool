/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.Step2
import all LeanPool.SolaUnique.Paper.Excess.NoExcessp.Step2
import all LeanPool.SolaUnique.Paper.Excess.NoExcessp.DirichletBallEstimate

/-! # No Excessp: Neumann Interior -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper.no_excessp

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}

private theorem neumann_both (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (ks : ℕ → ℝ) (hks : Tendsto ks atTop atTop)
    (B D : FiniteMeasure ↥(closure (Ω : Set (Fin n → ℝ))))
    (hb : Tendsto (fun j => (d.beta (ks j)).map (Set.inclusion
      (Set.Subset.refl (closure (Ω : Set (Fin n → ℝ)))))) atTop (𝓝 B))
    (hd : Tendsto (fun j => (d.neg.beta (ks j)).map (Set.inclusion
      (Set.Subset.refl (closure (Ω : Set (Fin n → ℝ)))))) atTop (𝓝 D))
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, Both Ω p hp hpn c C (2 * d.M₀) d.u d.ut
      ((B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))).map Subtype.val)
      ((D : Measure ↥(closure (Ω : Set (Fin n → ℝ)))).map Subtype.val) := by
  obtain ⟨C, -, H⟩ := flat_bound p hp hpn ν Λ hν hνΛ c hc
  refine ⟨C, ?_⟩
  intro ℓ hℓ
  obtain ⟨ς, fς, hς⟩ := d.levels ℓ hℓ
  obtain ⟨τ, fτ, hτ⟩ := d.neg.levels ℓ hℓ
  obtain ⟨⟨hs, ht⟩, ⟨hs', ht'⟩, ⟨hs'', ht''⟩, -⟩ := d.sinks hℓ hς hτ
  refine ⟨(d.sink ℓ ς).map Subtype.val, (d.neg.sink ℓ τ).map Subtype.val,
    sink_on_map (carrier_meas _ _) hs hs' hs'', sink_on_map (carrier_meas _ _) ht ht' ht'',
    H (Q := Ω) d Set.Subset.rfl (.inr rfl) d.u (Set.eqOn_refl _ _) Set.Subset.rfl
      ks hks B hb ℓ hℓ ς fς hς, ?_⟩
  have h := H (Q := Ω) d.neg Set.Subset.rfl (.inr rfl) (fun x => -d.u x)
    (fun _ _ => rfl) Set.Subset.rfl ks hks D hd ℓ hℓ τ fτ hτ
  simpa only [lt_neg] using h

private theorem circ_pos (n : ℕ) :
    0 < volume.real (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) / (2 * 16 ^ n) :=
  div_pos (ENNReal.toReal_pos (volume_euclidBall_ne_zero _ zero_lt_one)
    (volume_euclidBall_ne_top _ _)) (by positivity)

/-- `no-excessp#neumann-interior`. On the interior the two
sign limits have a common polar Borel carrier and are mutually singular. -/
theorem neumann_interior {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(Problem.neumann.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, Problem.neumann.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), Problem.neumann.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k))
    -- `ū̃`
    (ut : (Fin n → ℝ) → ℝ) (_hutm : Measurable ut)
    (_hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    -- `Dū` (lem:trunc, (ts1))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (_hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    -- `m_*` (lem:trunc, (ts2))
    (mstar : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (_hmstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k}) :
    let P := Problem.neumann
    let i : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := Set.Subset.rfl
    let b : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}), inferInstance⟩
    let c : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}), inferInstance⟩

    ∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
      ∀ B C : FiniteMeasure ↥(closure (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (b (ks j)).map (Set.inclusion i)) atTop (𝓝 B) →
      Tendsto (fun j => (c (ks j)).map (Set.inclusion i)) atTop (𝓝 C) →
      let U : Set ↥(closure (Ω : Set (Fin n → ℝ))) := Subtype.val ⁻¹' (Ω : Set (Fin n → ℝ))
      (∃ N ⊆ U, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        (B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) (U \ N) = 0 ∧
        (C : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) (U \ N) = 0) ∧
      (B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))).restrict U ⟂ₘ
        (C : Measure ↥(closure (Ω : Set (Fin n → ℝ)))).restrict U := by
  intro P i b c ks hks B C hb hc
  let d : TData P Ω p hp hpn ν Λ hν hνΛ :=
    ⟨hΩb, _hΩc, hΩL, a, _ha, _hgrowth, _ha0, u, _hu, M₀, _hT, m, _hm, ut, _hutm, _hut,
      G, _hG, mstar, _hmstar⟩
  have hw : TruncBounds Ω p u :=
    d.trunc_bounds Set.Subset.rfl (.inr rfl) (fun _ hx => (Set.indicator_of_mem hx _).symm)
  have hrep : LocalRep Ω p u ut := by
    intro j hj
    obtain ⟨v, hv, -⟩ := _hT j hj
    have h := _hut _ hj _ hv
    refine ⟨?_, h.2.1.trans hv⟩
    intro ε hε
    obtain ⟨U, hU, hcap, hcont⟩ := h.1 ε hε
    exact ⟨U, hU, hcap, hcont.mono (Set.sdiff_subset_sdiff_left subset_closure)⟩
  have hn : Tendsto (fun j => (d.neg.beta (ks j)).map (Set.inclusion i)) atTop (𝓝 C) := by
    simp only [TData.beta_neg]
    exact hc
  obtain ⟨L, hL⟩ := neumann_both d ks hks B C hb hn (circ_pos n)
  exact flat_pull (apply_local hΩb hw hrep (circ_pos n) le_rfl hL).1

end PLaplace.Paper.no_excessp

end
