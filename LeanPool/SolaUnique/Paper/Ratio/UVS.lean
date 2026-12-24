/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.L1
public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct

/-!
# Shifted pair, sum and ratio (`eq:UVS`)

Subsection "The sum and the ratio of two solutions": "Assume (L) with
`I ≥ 2` and `m_{i,j} ≥ 0`, and consider the two limits `v₁, v₂`. Let `u₁, u₂` be their
`b`-superharmonic representatives provided by Lemma `lem:super`. We fix an open set `Q' ⋐ Q`. …
we can choose a constant `c_*` such that `uᵢ + c_* ≥ 1` holds on `Q̄'` for `i ∈ {1,2}`. We then set
`U := v₁ + c_*`, `V := v₂ + c_*`, `S := U + V`, `t := U/S`, … and
`ξ := DU = Dv₁`, `ζ := DV = Dv₂`, `𝒢 := |ξ| + |ζ|`, `Z := (1-t)ξ - tζ`. With `N ≥ 1` we define the
band of the sum `D_N := {x ∈ Q' : N < S(x) < 2N}`." The section's standing context
adds that `b = A + E` is a centered field with recession rate in `Q`.

The objects are functions of the limits `v₁, v₂`, their weak gradients `H₁, H₂` and the shift
`c_*`, one definition each, so that each can be named. The setting is the predicate
`IsRatioSetting`: the standing assumptions (L) for the sequences, `I ≥ 2`, `m_{i,j} ≥ 0`, the
recession rate, `v₁, v₂` (with gradients `H₁, H₂`) the limits in (L3) of the first two sequences
(`IsLocalFluxLimit`, the clause (L3) of `SatisfiesLocalFluxAssumptions` for one index), `Q' ⋐ Q`,
`u₁, u₂` superharmonic representatives (`IsSuperharmonic`, equal to `vᵢ` a.e. in `Q`), and the
shift. The limits are ambient functions, so every representative is allowed. The ratio
`t = U/S` is Lean's quotient; `S ≥ 2` a.e. in `Q'` (`IsRatioSetting.ae_bounds`) makes it the
paper's `t` there. `|·|` is the frozen Euclidean `len`.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace PLaplace.Paper

/-- Clause (L3) of `SatisfiesLocalFluxAssumptions` for one index: `v` with
weak gradient `H` is the limit of the sequence `vs` in `W^{1,s}_loc(Q)` for every `1 ≤ s < s*`,
and the truncations of `vs` have locally bounded `p`-energy, for weak gradients `G j` of `vs j`. -/
def IsLocalFluxLimit {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (hpn : p < n) (vs : ℕ → (Fin n → ℝ) → ℝ) (v : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  let hp1 : 1 ≤ p := le_of_lt (one_lt_two.trans hp)
  ∃ G : ℕ → (Fin n → ℝ) → (Fin n → ℝ),
    (∀ j, MemSobolevLoc Q p hp1 (vs j) (G j)) ∧
    (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolevLoc Q s hs v H ∧
      ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
        IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Q →
        let μ := volume.restrict (V : Set (Fin n → ℝ))
        Tendsto (fun j => eLpNorm (vs j - v) (ENNReal.ofReal s) μ) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun x => len (G j x - H x)) (ENNReal.ofReal s) μ)
          atTop (𝓝 0)) ∧
    ∀ (k : ℝ), 0 < k → ∀ (x₀ : Fin n → ℝ) (r : ℝ), 0 < r →
      closure (euclidBall x₀ r : Set (Fin n → ℝ)) ⊆ Q →
      (⨆ j : ℕ, ∫⁻ x in (euclidBall x₀ r : Set (Fin n → ℝ)),
        ENNReal.ofReal (len (if |vs j x| < k then G j x else 0) ^ p)) < ⊤

/-- `eq:UVS`: the setting of the sum and the ratio. (L) holds
with `I ≥ 2` and `m_{i,j} ≥ 0`, `b` is a centered field with recession rate in `Q`, `v₁, v₂` with
weak gradients `H₁, H₂` are the limits in (L3) of the first two sequences, `Q'` is open with
`Q' ⋐ Q`, `u₁, u₂` are `b`-superharmonic representatives of `v₁, v₂`, and the shift `c_*`
satisfies `uᵢ + c_* ≥ 1` on `Q̄'` for `i = 1, 2`. -/
structure IsRatioSetting {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ) :
    Prop where
  /-- The standing assumptions (L). -/
  localFlux : SatisfiesLocalFluxAssumptions Q p hp hpn b I (by omega) mSeq vSeq
  /-- `m_{i,j} ≥ 0`. -/
  nonneg : ∀ i j, (mSeq i j).neg = 0
  /-- `b = A + E` is a centered field with recession rate in `Q`. -/
  recession : IsCenteredFieldWithRecessionRate Q p hp hpn b
  /-- `v₁` is the first limit in (L3). -/
  limit₁ : IsLocalFluxLimit Q p hp hpn (vSeq ⟨0, by omega⟩) v₁ H₁
  /-- `v₂` is the second limit in (L3). -/
  limit₂ : IsLocalFluxLimit Q p hp hpn (vSeq ⟨1, by omega⟩) v₂ H₂
  /-- `Q' ⋐ Q`. -/
  compact_closure : IsCompact (closure (Q' : Set (Fin n → ℝ)))
  closure_subset : closure (Q' : Set (Fin n → ℝ)) ⊆ Q
  /-- `u₁` is a `b`-superharmonic representative of `v₁`. -/
  superharmonic₁ : IsSuperharmonic Q p hp hpn b localFlux.1 u₁
  ae_eq₁ : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), u₁ x = (v₁ x : EReal)
  /-- `u₂` is a `b`-superharmonic representative of `v₂`. -/
  superharmonic₂ : IsSuperharmonic Q p hp hpn b localFlux.1 u₂
  ae_eq₂ : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), u₂ x = (v₂ x : EReal)
  /-- `uᵢ + c_* ≥ 1` on `Q̄'` for `i ∈ {1, 2}`. -/
  shift : ∀ x ∈ closure (Q' : Set (Fin n → ℝ)), 1 ≤ u₁ x + cStar ∧ 1 ≤ u₂ x + cStar

/-- `eq:UVS`: `U = v₁ + c_*`. -/
def ratioU {n : ℕ} (v₁ : (Fin n → ℝ) → ℝ) (cStar : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => v₁ x + cStar

/-- `eq:UVS`: `V = v₂ + c_*`. -/
def ratioV {n : ℕ} (v₂ : (Fin n → ℝ) → ℝ) (cStar : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => v₂ x + cStar

/-- `eq:UVS`: `S = U + V`. -/
def ratioS {n : ℕ} (v₁ v₂ : (Fin n → ℝ) → ℝ) (cStar : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => ratioU v₁ cStar x + ratioV v₂ cStar x

/-- `eq:UVS`: `t = U / S`. -/
noncomputable def ratioT {n : ℕ} (v₁ v₂ : (Fin n → ℝ) → ℝ) (cStar : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => ratioU v₁ cStar x / ratioS v₁ v₂ cStar x

/-- `eq:UVS`: `ξ = DU = Dv₁`, the weak gradient `H₁` of `v₁`. -/
def ratioXi {n : ℕ} (H₁ : (Fin n → ℝ) → (Fin n → ℝ)) : (Fin n → ℝ) → (Fin n → ℝ) :=
  H₁

/-- `eq:UVS`: `ζ = DV = Dv₂`, the weak gradient `H₂` of `v₂`. -/
def ratioZeta {n : ℕ} (H₂ : (Fin n → ℝ) → (Fin n → ℝ)) : (Fin n → ℝ) → (Fin n → ℝ) :=
  H₂

/-- `eq:UVS`: `𝒢 = |ξ| + |ζ|`. -/
noncomputable def ratioGradSum {n : ℕ} (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)) : (Fin n → ℝ) → ℝ :=
  fun x => len (ratioXi H₁ x) + len (ratioZeta H₂ x)

/-- `eq:UVS`: `Z = (1 - t) ξ - t ζ`. -/
noncomputable def ratioZ {n : ℕ} (v₁ v₂ : (Fin n → ℝ) → ℝ) (cStar : ℝ)
    (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)) : (Fin n → ℝ) → (Fin n → ℝ) :=
  fun x => (1 - ratioT v₁ v₂ cStar x) • ratioXi H₁ x - ratioT v₁ v₂ cStar x • ratioZeta H₂ x

/-- `eq:UVS`: the band of the sum `D_N = {x ∈ Q' : N < S(x) < 2N}`,
`N ≥ 1`. -/
def ratioBand {n : ℕ} (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (v₁ v₂ : (Fin n → ℝ) → ℝ)
    (cStar : ℝ) (N : ℝ) (_hN : 1 ≤ N) : Set (Fin n → ℝ) :=
  {x | x ∈ Q' ∧ N < ratioS v₁ v₂ cStar x ∧ ratioS v₁ v₂ cStar x < 2 * N}

/-- `eq:UVS`: `U - V = v₁ - v₂`. -/
theorem ratioU_sub_ratioV {n : ℕ} (v₁ v₂ : (Fin n → ℝ) → ℝ) (cStar : ℝ) (x : Fin n → ℝ) :
    ratioU v₁ cStar x - ratioV v₂ cStar x = v₁ x - v₂ x := by
  simp only [ratioU, ratioV]
  ring

/-- `eq:UVS`: in the setting, `U, V ≥ 1`, `S ≥ 2` and `0 < t < 1` hold almost
everywhere in `Q'`. -/
theorem IsRatioSetting.ae_bounds {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {hp : 2 < p} {hpn : p < n} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {I : ℕ}
    {hI : 2 ≤ I} {mSeq : Fin I → ℕ → Radon.LocalSigned Q} {vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ}
    {v₁ v₂ : (Fin n → ℝ) → ℝ} {H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)}
    {Q' : TopologicalSpace.Opens (Fin n → ℝ)} {u₁ u₂ : (Fin n → ℝ) → EReal} {cStar : ℝ}
    (h : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar) :
    ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)),
      1 ≤ ratioU v₁ cStar x ∧ 1 ≤ ratioV v₂ cStar x ∧ 2 ≤ ratioS v₁ v₂ cStar x ∧
        0 < ratioT v₁ v₂ cStar x ∧ ratioT v₁ v₂ cStar x < 1 := by
  have hle : volume.restrict (Q' : Set (Fin n → ℝ)) ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (subset_closure.trans h.closure_subset) le_rfl
  filter_upwards [ae_mono hle h.ae_eq₁, ae_mono hle h.ae_eq₂,
    ae_restrict_mem Q'.isOpen.measurableSet] with x h1 h2 hx
  obtain ⟨s1, s2⟩ := h.shift x (subset_closure hx)
  rw [h1, ← EReal.coe_add, ← EReal.coe_one, EReal.coe_le_coe_iff] at s1
  rw [h2, ← EReal.coe_add, ← EReal.coe_one, EReal.coe_le_coe_iff] at s2
  have hU : 1 ≤ ratioU v₁ cStar x := s1
  have hV : 1 ≤ ratioV v₂ cStar x := s2
  have hS : ratioS v₁ v₂ cStar x = ratioU v₁ cStar x + ratioV v₂ cStar x := rfl
  refine ⟨hU, hV, by linarith, div_pos (by linarith) (by linarith), ?_⟩
  rw [ratioT, div_lt_one (by linarith)]
  linarith

/-- `eq:UVS`: adding the common shift preserves the weak gradients
of both limits in `W^{1,s}_loc(Q)` for `1 ≤ s < s*`. -/
theorem IsRatioSetting.gradients {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {hp : 2 < p} {hpn : p < n} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {I : ℕ}
    {hI : 2 ≤ I} {mSeq : Fin I → ℕ → Radon.LocalSigned Q} {vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ}
    {v₁ v₂ : (Fin n → ℝ) → ℝ} {H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)}
    {Q' : TopologicalSpace.Opens (Fin n → ℝ)} {u₁ u₂ : (Fin n → ℝ) → EReal} {cStar : ℝ}
    (h : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (s : ℝ) (hs : 1 ≤ s) (hsStar : s < sStar n p hp hpn) :
    MemSobolevLoc Q s hs (ratioU v₁ cStar) (ratioXi H₁) ∧
      MemSobolevLoc Q s hs (ratioV v₂ cStar) (ratioZeta H₂) := by
  obtain ⟨_, _, h₁, _⟩ := h.limit₁
  obtain ⟨_, _, h₂, _⟩ := h.limit₂
  exact ⟨add_const_locJet (h₁ s hs hsStar).1 cStar, add_const_locJet (h₂ s hs hsStar).1 cStar⟩

end PLaplace.Paper

end
