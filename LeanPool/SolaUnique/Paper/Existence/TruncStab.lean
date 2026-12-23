/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Setup
public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Step1
public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Reflection
public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Step2
public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Step3
public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Step4
public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Step5
import all LeanPool.SolaUnique.Paper.Existence.TruncStab.Step2Estimates
import all LeanPool.SolaUnique.Paper.Existence.TruncStab.Step5Limits

/-!
# Stability with respect to the load (`lem:trunc-stab`)

In the Neumann setting of Subsection `neumannsec`
(`𝓜 = closure Ω`, `V = W^{1,p}(Ω)`): "Let `b` be a centered field in `Ω`, let `λ`
be a finite signed measure on `closure Ω`, and let `ℒ_i → ℒ` in `(W^{1,p})'`. Let `u_i` be
absolute renormalized solutions for `(b, λ, ℒ_i)`, and let `u` be a function such that
`u_i − u ∈ W^{1,p}(Ω)` for every `i`, `u_i − u → 0` in `W^{1,p}(Ω)`. Then `T_k u_i → T_k u`
strongly in `W^{1,p}(Ω)` for every `k > 0`, and `u` is an absolute renormalized solution for
`(b, λ, ℒ)`."

* "`u_i − u ∈ W^{1,p}` and `→ 0`": a sequence `w i ∈ W^{1,p}(Ω)` with value `u_i − u` a.e. in `Ω`
  and `w i → 0` in norm.
* "`T_k u_i → T_k u` strongly": `T_k u` has a class in `W^{1,p}(Ω)`, and every sequence of classes
  of the `T_k u_i` converges to it in norm, along the whole sequence.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

namespace lem_trunc_stab

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "E₂" => (EuclideanSpace ℝ (Fin n))
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "MΩ" => (Subtype (· ∈ Problem.neumann.carrier Ω))
local notation "VΩ" => (Subtype (· ∈ Problem.neumann.testSubmodule Ω p))

private theorem disjoint_carriers {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c) :
    ∃ Cp Cm : Set MΩ, MeasurableSet Cp ∧ MeasurableSet Cm ∧ Disjoint Cp Cm ∧
      IsPolar p (Subtype.val '' Cp) ∧ IsPolar p (Subtype.val '' Cm) ∧
      (a : Measure MΩ) Cpᶜ = 0 ∧ (c : Measure MΩ) Cmᶜ = 0 := by
  obtain ⟨-, -, ⟨E, hE, hEa, hEc⟩, ⟨A, hA, hpA, ha⟩, ⟨C, hC, hpC, hc⟩⟩ := hd
  refine ⟨A ∩ Eᶜ, C ∩ E, hA.inter hE.compl, hC.inter hE,
    Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy.2),
    isPolar_mono (Set.image_mono Set.inter_subset_left) hpA,
    isPolar_mono (Set.image_mono Set.inter_subset_left) hpC, ?_, ?_⟩
  · rw [Set.compl_inter, compl_compl]
    exact measure_union_null ha hEa
  · rw [Set.compl_inter]
    exact measure_union_null hc hEc

private theorem strong_on_ae
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K) (hL : ∀ i, L i ∈ K)
    {B : ℝ} (hstrip : ∀ i (k : ℝ), 0 < k → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v i y ∧ σ * v i y < 0 + k}.indicator (fun y => len (D i y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k))
    {ut : ℕ → X → ℝ}
    (hr : ∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut i x)))
    {u : X → ℝ} {G : X → X}
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => D i x) atTop (𝓝 (G x)))
    (hf : ∀ i, MemLp (fun x => WithLp.toLp 2 (b x (D i x))) 1 mΩ)
    (hg : MemLp (fun x => WithLp.toLp 2 (b x (G x))) 1 mΩ)
    (ht : Tendsto (fun i => eLpNorm ((fun x => WithLp.toLp 2 (b x (D i x))) -
      (fun x => WithLp.toLp 2 (b x (G x)))) 1 mΩ) atTop (𝓝 0))
    (hdecay : ∀ (i : ℕ → ℕ) (κ ℓ : ℕ → ℝ) (σ : ℝ), (∀ j, 0 ≤ κ j) →
      ∀ hℓ : ∀ j, 0 < ℓ j, Tendsto ℓ atTop atTop → σ = 1 ∨ σ = -1 →
      (∀ w : ℕ → SobolevSpace Ω p,
        (∀ j, (w j).value =ᵐ[mΩ] fun x => ramp (κ j) (ℓ j) (hℓ j) (σ * v (i j) x)) →
        Tendsto w atTop (𝓝 0)) ∧
      Tendsto (fun j => ∫ x : MΩ, ramp (κ j) (ℓ j) (hℓ j) (σ * ut (i j) x)
        ∂d.totalVariation) atTop (𝓝 0))
    (hu : MemSobolev Ω 1 le_rfl u G)
    {w θ : ℕ → SobolevSpace Ω p}
    (hw : ∀ i, (w i).value =ᵐ[mΩ] fun x => v i x - u x) (hw0 : Tendsto w atTop (𝓝 0))
    (hθ : ∀ i, (θ i).value =ᵐ[mΩ] fun x => min 1 |v i x - u x|) (hθ0 : Tendsto θ atTop (𝓝 0))
    (k : ℝ) (hk : 0 < k) :
    ∃ U : SobolevSpace Ω p, U.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) ∧
      (∀ T : ℕ → SobolevSpace Ω p, (∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) →
        Tendsto T atTop (𝓝 U)) ∧
      (∫ x, ‖U.grad x‖ ^ p ∂mΩ) ≤ 2 * B * (1 + k) := by
  obtain ⟨Cp, Cm, hCp, hCm, hdis, hpC, hmC, hpa, hmc⟩ := disjoint_carriers hd
  refine step4 hΩb hb hu hv ha w hw hw0 (fun i _ h => has_trunc (hs i) h) B hstrip k hk ?_
  intro T hT ε hε
  have ha' := ha.mono (fun _ hx => hx.1)
  obtain ⟨Kp, Km, hpK, -, hap, hmK, -, hcm', Gp, Gm, -, -, -, -, -, -, hsep, φp, φm,
    ⟨-, -, hsp, -, -⟩, ⟨-, -, hsm, -, -⟩, _, -, -, -, -, -, ψp, ψm,
    ⟨hcp, -, hsubp, hbp, hep⟩, ⟨hcm, -, hsubm, hbm, hem⟩, hnear⟩ :=
    step2 hΩc hb hd hs hv hK hL hstrip hr ha' hf hg ht hdecay Cp Cm hCp hCm hdis hpC hmC
      hpa hmc k hk ε hε
  have hsub {φ : X → ℝ} {S : Set X} (hh : tsupport φ ⊆ S) : {x | φ x = 1} ⊆ closure S := by
    intro x hx
    refine subset_closure (hh (subset_tsupport _ ?_))
    exact (show φ x = 1 from hx).trans_ne one_ne_zero
  have hψ := hsep.mono (hsubp.trans (hsub hsp)) (hsubm.trans (hsub hsm))
  obtain ⟨-, hφ, -, hi, -, -, -, hfar⟩ := step3 hΩc hb hd hs hv hK hL hstrip hr ha' hf hg ht
    hdecay hθ hθ0 k hk ε hε hpK hmK hap hcm' hcp hcm hψ hbp hbm hep hem
  exact ⟨ψp, ψm, fun x => (1 - ψp x - ψm x) ^ p,
    fun x => ⟨(hbp x).1, (hbm x).1, (hφ x).1, (hφ x).2.2⟩,
    fun ψ h => hnear ψ h T hT, hi, hfar⟩


private theorem close_on_ae
    (hΩb : Bornology.IsBounded (Ω : Set X)) (hΩc : IsConnected (Ω : Set X))
    (hΩL : IsLipschitzDomain (Ω : Set X)) {hp : 2 < p} {hpn : p < n}
    {b : X → X → X} (hb : IsCenteredField Ω p hp hpn b)
    {μ : SignedMeasure MΩ} {L : ℕ → VΩ →L[ℝ] ℝ} {L₀ : VΩ →L[ℝ] ℝ}
    (hL : Tendsto L atTop (𝓝 L₀)) {v : ℕ → X → ℝ}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    {u : X → ℝ} {w : ℕ → SobolevSpace Ω p}
    (hw : ∀ i, (w i).value =ᵐ[mΩ] fun x => v i x - u x) (hw0 : Tendsto w atTop (𝓝 0))
    {D : ℕ → X → X} {G : X → X}
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i)) (hu : MemSobolev Ω 1 le_rfl u G)
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => D i x) atTop (𝓝 (G x))) :
    (∀ (k : ℝ) (hk : 0 < k), ∃ U : SobolevSpace Ω p,
      U.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) ∧ ∀ T : ℕ → SobolevSpace Ω p,
        (∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) → Tendsto T atTop (𝓝 U)) ∧
    IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ L₀ u := by
  obtain ⟨⟨θ, hθ, -, hθ0⟩, hreg, hflux, -, hK, A, hA⟩ :=
    setup Ω hΩb hΩc hΩL p hp hpn b hb μ L L₀ hL v hs u w hw hw0
  obtain ⟨ν, Λ, hstruct⟩ := hb
  obtain ⟨-, _, _, d, a, c, hd, -⟩ := hs 0
  choose ut hr _ using fun i => r4_witness hd (hs i) (hv i)
  obtain ⟨B, -, hB⟩ := step1 p hp ν (volume (Ω : Set X)).toReal |A| hstruct.2.1
    ENNReal.toReal_nonneg (abs_nonneg _)
  obtain ⟨hstrip, hdecay⟩ := hB Ω hΩb hΩc hΩL hpn rfl Λ b hstruct μ d a c hd L v hs
    (fun i => (hA (Set.mem_range_self i)).trans (le_abs_self _)) D ut hv hr
  obtain ⟨-, hf, hg, ht⟩ := hflux D G hv hu
  have hconv := strong_on_ae hΩc hstruct hd hs hv hK (fun i => Set.mem_insert_of_mem _
    (Set.mem_range_self i)) (B := B) (fun i k hk s hsj =>
      ⟨(hstrip i 0 k s le_rfl hk hsj).1, (hstrip i 0 k s le_rfl hk hsj).2.1⟩)
    hr ha hf hg ht (fun i κ ℓ s hκ hℓ hinf hsj => hdecay i κ ℓ (fun _ => s) hκ hℓ hinf
      (fun _ => hsj)) hu hw hw0 hθ hθ0
  have hdata : ∀ (D : ℕ → X → X) (G : X → X),
      (∀ i, MemSobolev Ω 1 le_rfl (v i) (D i)) → MemSobolev Ω 1 le_rfl u G →
      (∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)) ∧
        Tendsto (fun i => D i x) atTop (𝓝 (G x))) ∧
      (∀ i, MemLp (fun x => WithLp.toLp 2 (b x (D i x))) 1 mΩ) ∧
      MemLp (fun x => WithLp.toLp 2 (b x (G x))) 1 mΩ ∧
      Tendsto (fun i => eLpNorm ((fun x => WithLp.toLp 2 (b x (D i x))) -
        (fun x => WithLp.toLp 2 (b x (G x)))) 1 mΩ) atTop (𝓝 0) := by
    intro D' G' hv' hu'
    refine ⟨?_, (hflux D' G' hv' hu').2⟩
    have H (i : ℕ) := weakGradient_ae_eq_of_memLpLoc (jet_one (hv i)) (jet_one (hv' i))
    filter_upwards [ha, ae_all_iff.mpr H, weakGradient_ae_eq_of_memLpLoc (jet_one hu) (jet_one hu')]
      with x hx he he'
    rw [← he']
    exact ⟨hx.1, hx.2.congr he⟩
  have hsol := (step5 hΩc hstruct hd hs hL hreg hdata hconv).2.2.2.2
  exact ⟨fun k hk => (hconv k hk).imp fun _ h => ⟨h.1, h.2.1⟩, hsol⟩

end lem_trunc_stab

/-- `lem:trunc-stab`: absolute renormalized Neumann solutions are stable
under norm convergence of the loads when the solutions converge in `W^{1,p}(Ω)`. -/
theorem lem_trunc_stab {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_hb : IsCenteredField Ω p hp hpn b)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (_hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (us : ℕ → (Fin n → ℝ) → ℝ)
    (_hus : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (ℒs i) (us i))
    (u : (Fin n → ℝ) → ℝ)
    (w : ℕ → SobolevSpace Ω p)
    (_hw : ∀ i, (w i).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => us i x - u x)
    (_hw0 : Tendsto w atTop (𝓝 0)) :
    (∀ (k : ℝ) (hk : 0 < k), ∃ T : SobolevSpace Ω p,
      T.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) ∧
      ∀ Ts : ℕ → SobolevSpace Ω p,
        (∀ i, (Ts i).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => trunc k hk (us i x))) →
        Tendsto Ts atTop (𝓝 T)) ∧
    IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ ℒ u := by
  obtain ⟨-, ⟨G, hG⟩, -, hextract, -⟩ :=
    lem_trunc_stab.setup Ω hΩb _hΩc hΩL p hp hpn b _hb μ ℒs ℒ _hℒ us _hus u w _hw _hw0
  have h1 : 1 < sStar n p hp hpn := lt_trans (by linarith) (sStar_spec n p hp hpn).1
  have hD (i : ℕ) : ∃ D, MemSobolev Ω 1 le_rfl (us i) D := by
    obtain ⟨-, D, _, _, _, _, -, h, -⟩ := _hus i
    exact ⟨D, h 1 le_rfl h1⟩
  choose D hv using hD
  have hu := hG 1 le_rfl h1
  have refined (σ : ℕ → ℕ) (hσ : StrictMono σ) : ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ (k : ℝ) (hk : 0 < k), ∃ T : SobolevSpace Ω p,
        T.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) ∧
        ∀ Ts : ℕ → SobolevSpace Ω p,
          (∀ i, (Ts i).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => trunc k hk (us (σ (τ i)) x))) →
          Tendsto Ts atTop (𝓝 T)) ∧
      IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ ℒ u := by
    obtain ⟨τ, hτ, ha⟩ := hextract σ hσ
    have ht := (hσ.comp hτ).tendsto_atTop
    exact ⟨τ, hτ, lem_trunc_stab.close_on_ae hΩb _hΩc hΩL _hb (_hℒ.comp ht)
      (v := us ∘ σ ∘ τ) (fun i => _hus (σ (τ i))) (w := w ∘ σ ∘ τ)
      (fun i => _hw (σ (τ i))) (_hw0.comp ht) (D := D ∘ σ ∘ τ)
      (fun i => hv (σ (τ i))) hu (ha D G hv hu)⟩
  obtain ⟨_, -, htr, hsol⟩ := refined id strictMono_id
  refine ⟨fun k hk => ?_, hsol⟩
  obtain ⟨U, hU, -⟩ := htr k hk
  refine ⟨U, hU, fun T hT => tendsto_of_subseq_tendsto fun seq hseq => ?_⟩
  obtain ⟨ρ, -, hρ⟩ := strictMono_subseq_of_tendsto_atTop hseq
  obtain ⟨τ, -, htr', -⟩ := refined (seq ∘ ρ) hρ
  obtain ⟨V, hV, hlim⟩ := htr' k hk
  have hEq : V = U := lem_trunc_stab.class_ext (hV.trans hU.symm)
  rw [hEq] at hlim
  exact ⟨ρ ∘ τ, hlim _ (fun i => hT (seq (ρ (τ i))))⟩

end PLaplace.Paper

end
