/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Library.FunctionalAnalysis.BrowderMinty.Surjective
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives
public import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Action
public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.Foundations
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergySolutions
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals

/-!
# Energy solutions

Browder–Minty gives the energy solution. For an integrable diffuse load,
its Sobolev truncations also give a tail solution.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

variable {n : ℕ}

/-- On a bounded open set, the graph norm on `W^{1,p}_0(Ω)` is controlled by the gradient norm
(the zero-trace Poincaré inequality). -/
theorem DE1_norm_le_grad (hn : 1 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] :
    ∃ K : ℝ, 0 < K ∧ ∀ w : zeroTraceSubspace Ω p,
      ‖w‖ ≤ K * ‖(w : SobolevSpace Ω p).grad‖ := by
  obtain ⟨CP, hCP⟩ := norm_le_grad_of_memW10_boundedOpen hn p Ω hΩb
  refine ⟨1 + CP, by positivity, fun w => ?_⟩
  have h2 : ‖(w : SobolevSpace Ω p).value‖ ≤ CP * ‖(w : SobolevSpace Ω p).grad‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    calc _ ≤ ((CP : ENNReal) * eLpNorm (⇑(w : SobolevSpace Ω p).grad) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))
          (hCP w)
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  calc ‖w‖ = ‖(w : SobolevSpace Ω p)‖ := rfl
    _ ≤ ‖(w : SobolevSpace Ω p).value‖ + ‖(w : SobolevSpace Ω p).grad‖ := sobolev_norm_le_add _
    _ ≤ CP * ‖(w : SobolevSpace Ω p).grad‖ + ‖(w : SobolevSpace Ω p).grad‖ := by linarith
    _ = (1 + (CP : ℝ)) * ‖(w : SobolevSpace Ω p).grad‖ := by ring

/-- Strict monotonicity of the Leray–Lions operator `A`: for `u ≠ v`, the defect
`∫ (a(x, Du) - a(x, Dv))·(Du - Dv)` is positive, since it vanishes only when `Du = Dv` a.e.,
and then `u = v` by the Poincaré bound (`DE1_norm_le_grad`). -/
theorem DE1_strictMono {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (A : zeroTraceSubspace Ω p → StrongDual ℝ (zeroTraceSubspace Ω p))
    (hA : ∀ u z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = A u z)
    (hstrict : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η))
    (hn : 1 ≤ n) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (u v : zeroTraceSubspace Ω p) (huv : u ≠ v) : 0 < (A u - A v) (u - v) := by
  obtain ⟨K, -, hK⟩ := DE1_norm_le_grad hn Ω hΩb p
  obtain ⟨hi, he⟩ := integral_fluxDefect_eq_dual_sub a (A v) (A u) v u (hA v) (hA u)
  rw [← he]
  have hδ0 : 0 ≤ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x =>
      dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((u : SobolevSpace Ω p).grad x) -
          WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) := by
    filter_upwards [hstrict] with x hx
    by_cases h : WithLp.ofLp ((u : SobolevSpace Ω p).grad x) =
        WithLp.ofLp ((v : SobolevSpace Ω p).grad x)
    · rw [h, sub_self, sub_self]
      simp [dot]
    · exact (hx _ _ h).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hδ0) fun h0 => huv ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hδ0 hi).1 h0.symm
  have hg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (u : SobolevSpace Ω p).grad x = (v : SobolevSpace Ω p).grad x := by
    filter_upwards [hz, hstrict] with x hx hx'
    by_contra h
    have h' : WithLp.ofLp ((u : SobolevSpace Ω p).grad x) ≠
        WithLp.ofLp ((v : SobolevSpace Ω p).grad x) := fun e => h (WithLp.ofLp_injective _ e)
    have h2 := hx' _ _ h'
    have h3 : dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((u : SobolevSpace Ω p).grad x) -
          WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) = 0 := hx
    linarith
  have hgz : ((u - v : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad = 0 := by
    rw [zeroTrace_grad_sub]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (u : SobolevSpace Ω p).grad (v : SobolevSpace Ω p).grad,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))), hg] with x h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3, sub_self, Pi.zero_apply]
  have h := hK (u - v)
  rw [hgz, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- Step 3 of the route, energy solutions: under the structure conditions of the target and a
Poincaré bound `‖w‖ ≤ K ‖Dw‖ₚ` on `W^{1,p}_0(Ω)`, every `L ∈ (W^{1,p}_0(Ω))′` has a solution
`U ∈ W^{1,p}_0(Ω)` of `∫ a(x, DU)·Dz = L z` for all `z` (Browder–Minty, on the reflexive
zero-trace space). -/
theorem DE1_exists_energySolution {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (hn : 1 ≤ n) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (L : StrongDual ℝ (zeroTraceSubspace Ω p)) :
    ∃ U : zeroTraceSubspace Ω p, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = L z := by
  have hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ Λ * k₀ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ Λ * len ξ ^ (p - 1) + Λ * k₀ x :=
    hfield.mono fun x hx => ⟨mul_nonneg hΛ.le hx.1, fun ξ => by
      have := (hx.2.1 ξ).2
      linarith⟩
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ ξ : Fin n → ℝ, ν * len ξ ^ p - (fun _ => (0 : ℝ)) x ≤ dot (a x ξ) ξ :=
    hfield.mono fun x hx ξ => by
      have := (hx.2.1 ξ).1
      simpa using this
  have ha₁ : MemLp (fun x => Λ * k₀ x) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hk₀.const_mul Λ
  obtain ⟨K, hK0, hK⟩ := DE1_norm_le_grad hn Ω hΩb p
  choose A hA using fun u : zeroTraceSubspace Ω p =>
    exists_dual_of_flux hp ha hΛ ha₁ hgrow (u : SobolevSpace Ω p)
  have hmono := DE1_strictMono A hA (hfield.mono fun x hx => hx.2.2) hn hΩb
  have hhemi := continuous_flux_dual_along_line hp ha hΛ ha₁ hgrow A hA
  have hcoerc := exists_coercive_radius hp hK0 hν (le_of_eq (integral_zero _ _).symm) (fun u =>
      A u u)
    (fun u : zeroTraceSubspace Ω p => ‖(u : SobolevSpace Ω p).grad‖) hK
    (flux_dual_apply_self_lower_bound A hA (integrable_zero _ _ _) hcoer)
  -- Browder–Minty on the reflexive space `W^{1,p}_0(Ω)`
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  obtain ⟨U, hU, -⟩ := existsUnique_of_strict_monotone_hemicontinuous
    (reflexive_w1pZero Ω p hp) A hmono hhemi hcoerc L
  exact ⟨U, fun z => ⟨(hA U z).1, (hA U z).2.trans (by rw [hU])⟩⟩

/-- An element `w ∈ W^{1,p}_0(Ω)` has compatible truncation representatives with `G = Dw`:
its truncations `T_k w` are in `W^{1,p}_0(Ω)` with gradient `1_{|w| < k} Dw`, and the truncation
representative theorem
supplies the Borel representative `U`; its quasi-everywhere clause depends only on the
values of the truncations, so it transfers to `T_k w`. -/
theorem DE1_truncationRep_of_mem {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    (w : SobolevSpace Ω p) (hw : w ∈ zeroTraceSubspace Ω p) :
    ∃ U : (Fin n → ℝ) → EReal,
      TruncationRep hn Ω hΩ p hp (⇑w.value) (fun x => WithLp.ofLp (w.grad x)) U := by
  have hTk : ∀ (k : ℝ) (hk : 0 < k), ∃ v ∈ zeroTraceSubspace Ω p,
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (w.value x)) :=
    fun k hk => by
      obtain ⟨T, -, hT⟩ := continuous_truncW (Ω := Ω) (r := p) k hk
      exact ⟨T w, truncW_mem_zero k hk hw (hT w), (hT w).1⟩
  obtain ⟨G', U', hrep, -⟩ := exists_truncationRep hn Ω hΩ p hp (⇑w.value)
    (Lp.aestronglyMeasurable _).aemeasurable hTk
  obtain ⟨hu, -, hUm, hUu, htr⟩ := hrep
  refine ⟨U', hu, (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable _), hUm, hUu, fun k hk => ?_⟩
  obtain ⟨T, -, hT⟩ := continuous_truncW (Ω := Ω) (r := p) k hk
  obtain ⟨v, -, hvv, -, hvq⟩ := htr k hk
  refine ⟨T w, truncW_mem_zero k hk hw (hT w), (hT w).1, ?_,
    fun vt hvt hvte => hvq vt hvt (hvte.trans ((hT w).1.trans hvv.symm))⟩
  filter_upwards [(hT w).2] with x hx
  rw [hx]
  by_cases h : |w.value x| < k
  · rw [Set.indicator_of_mem (show x ∈ {x | |w.value x| < k} from h)]
    simp only [h, ↓reduceIte]
  · rw [Set.indicator_of_notMem (show x ∉ {x | |w.value x| < k} from h)]
    simp only [h, ↓reduceIte, WithLp.ofLp_zero]

/-- Gradient moments of an `Lᵖ` gradient: for `p ≤ n` and `q < n/(n-1)`,
`|Dw|^{p-1} ∈ L^q(Ω)` on a bounded `Ω`, since `q < n/(n-1) ≤ p/(p-1)`. -/
theorem DE1_memLp_grad_pow {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) (w : SobolevSpace Ω p) (q : ℝ) (hq : q < (n : ℝ) / ((n : ℝ) - 1)) :
    MemLp (fun x => len (WithLp.ofLp (w.grad x)) ^ (p - 1)) (ENNReal.ofReal q)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : 0 < p - 1 := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow : MemLp (fun x => ‖w.grad x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := (Lp.memLp w.grad).norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1] at h
    exact h
  have hqp : q ≤ p / (p - 1) := by
    refine hq.le.trans ?_
    rw [div_le_div_iff₀ hn1 hp1]
    nlinarith
  have e : (fun x => len (WithLp.ofLp (w.grad x)) ^ (p - 1)) =
      fun x => ‖w.grad x‖ ^ (p - 1) := by
    funext x
    rw [norm_ofLp_eq_len]
  rw [e]
  exact hpow.mono_exponent (ENNReal.ofReal_le_ofReal hqp)

/-- Step 3 of the route, continued: an energy solution `w ∈ W^{1,p}_0(Ω)` of
`-div a(x, Dw) = f - div g`, tested against bounded elements of `W^{1,p}_0(Ω)`, where the signed
measure `ν'` is represented as `f - div g` on smooth tests, is a tail solution of the triple
`(ν', 0, 0)` with `G = Dw` (by the diffuse measure action formula). -/
theorem DE1_isTail_of_energy {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {ν' : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      ν'.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•ν' =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    (w : SobolevSpace Ω p) (hw : w ∈ zeroTraceSubspace Ω p)
    (heq : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      MemLp z.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x))) :
    ∃ U : (Fin n → ℝ) → EReal,
      IsTail hn Ω hΩ p hp a ν' 0 0 (⇑w.value) (fun x => WithLp.ofLp (w.grad x)) U := by
  obtain ⟨U, hU⟩ := DE1_truncationRep_of_mem (hn := hn) (hΩ := hΩ) (hp := hp) w hw
  refine ⟨U, hU, fun q _ hq => DE1_memLp_grad_pow (hn := hn) hΩ hp hpn w q hq, ?_⟩
  intro z hz0 hzb k r wp wm _ _ _ _ _ _ _ _ _ _ wt hwt hwtz
  obtain ⟨hi1, -, -, hD⟩ :=
    integral_qc_of_representsLoad hn Ω hΩ p hp hf hg h z hz0 hzb wt hwt hwtz
  obtain ⟨hI, hE⟩ := heq z hz0 hzb
  refine ⟨hI, hi1, ?_, ?_, ?_⟩
  · rw [FiniteMeasure.toMeasure_zero]
    exact integrable_zero_measure
  · rw [FiniteMeasure.toMeasure_zero]
    exact integrable_zero_measure
  · rw [hE, hD, FiniteMeasure.toMeasure_zero, integral_zero_measure, integral_zero_measure]
    ring

/-- An `L^{p'}` function `F` defines a continuous linear functional `z ↦ ∫ F z` on
`W^{1,p}_0(Ω)` (Hölder). -/
theorem DE1_exists_dual_value {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (F : (Fin n → ℝ) → ℝ)
    (hF : MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ ℓ : StrongDual ℝ (zeroTraceSubspace Ω p), ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => F x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), F x * (z : SobolevSpace Ω p).value x = ℓ z := by
  have hp0 : 0 < p := by linarith
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hint : ∀ y : SobolevSpace Ω p,
      Integrable (fun x => F x * y.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      |∫ x in (Ω : Set (Fin n → ℝ)), F x * y.value x| ≤
        (∫ x in (Ω : Set (Fin n → ℝ)), ‖F x‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
          ‖y.value‖ := by
    intro y
    have hg : MemLp (fun x => ‖y.value x‖) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := (Lp.memLp y.value).norm
    have hI : Integrable (fun x => F x * y.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      hF.integrable_mul (Lp.memLp y.value)
    have hprod : Integrable (fun x => ‖F x‖ * ‖y.value x‖)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := hF.norm.integrable_mul hg
    refine ⟨hI, ?_⟩
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Eventually.of_forall fun x => norm_nonneg (F x))
      (Eventually.of_forall fun x => norm_nonneg (y.value x)) hF.norm (by simpa using hg)
    have hgnorm : (∫ x in (Ω : Set (Fin n → ℝ)), ‖y.value x‖ ^ p) ^ (1 / p) = ‖y.value‖ := by
      rw [integral_Lp_norm_rpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne',
        Real.rpow_one]
    rw [hgnorm] at hH
    calc |∫ x in (Ω : Set (Fin n → ℝ)), F x * y.value x|
        = ‖∫ x in (Ω : Set (Fin n → ℝ)), F x * y.value x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), ‖F x‖ * ‖y.value x‖ :=
          norm_integral_le_of_norm_le hprod (Eventually.of_forall fun x => by
            rw [norm_mul])
      _ ≤ _ := hH
  set C : ℝ := (∫ x in (Ω : Set (Fin n → ℝ)), ‖F x‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  let L : zeroTraceSubspace Ω p →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∫ x in (Ω : Set (Fin n → ℝ)), F x * (z : SobolevSpace Ω p).value x
      map_add' := fun z₁ z₂ => by
        have e : ((z₁ + z₂ : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value =
            (z₁ : SobolevSpace Ω p).value + (z₂ : SobolevSpace Ω p).value := rfl
        rw [← integral_add (hint _).1 (hint _).1]
        refine integral_congr_ae ?_
        rw [e]
        filter_upwards [Lp.coeFn_add (z₁ : SobolevSpace Ω p).value
          (z₂ : SobolevSpace Ω p).value] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c z => by
        have e : ((c • z : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value =
            c • (z : SobolevSpace Ω p).value := rfl
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        rw [e]
        filter_upwards [Lp.coeFn_smul c (z : SobolevSpace Ω p).value] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
  have hLb : ∀ z : zeroTraceSubspace Ω p, ‖L z‖ ≤ C * ‖z‖ := by
    intro z
    rw [Real.norm_eq_abs]
    refine (hint _).2.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _))
    exact WithLp.norm_fst_le _ ((z : SobolevSpace Ω p) : WithLp (ENNReal.ofReal p)
      (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))))
  exact ⟨L.mkContinuous C hLb, fun z => ⟨(hint _).1, rfl⟩⟩

/-- Step 3 of the route, assembled: for a signed measure `ν'` represented as `f - div g` on smooth
tests, with `f ∈ L¹ ∩ L^{p'}` and `g ∈ L^{p'}`, and a Poincaré bound on `W^{1,p}_0(Ω)`, the energy
solution `w ∈ W^{1,p}_0(Ω)` of `-div a(x, Dw) = f - div g` exists and is a tail solution of the
triple `(ν', 0, 0)`. -/
theorem DE1_exists_approxSolution {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    {ν' : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfp : MemLp f (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      ν'.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•ν' =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1))) :
    ∃ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p ∧
      (∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
        Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
          (∫ x in (Ω : Set (Fin n → ℝ)), f x * z.value x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x))) ∧
      ∃ U : (Fin n → ℝ) → EReal,
        IsTail hn Ω hΩ p hp a ν' 0 0 (⇑w.value) (fun x => WithLp.ofLp (w.grad x)) U := by
  obtain ⟨ℓ₁, hℓ₁⟩ := DE1_exists_dual_value hp f hfp
  have hE : MemLp (fun x => (EuclideanSpace.equiv (Fin n) ℝ).symm (g x))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hg
  have hlen : MemLp (fun x => len (g x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hE.norm.ae_eq (Eventually.of_forall fun x => by
      simp only
      rw [norm_ofLp_eq_len]
      rfl)
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_dual_of_vectorField (Ω := Ω) hp g hg.aestronglyMeasurable hlen
  obtain ⟨W, hW⟩ := DE1_exists_energySolution hp ha hν hΛ hk₀ hfield (by omega) hΩ (ℓ₁ + ℓ₂)
  have heq : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp (z.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)) := fun z hz => by
    obtain ⟨hI, hE'⟩ := hW ⟨z, hz⟩
    refine ⟨hI, ?_⟩
    rw [hE', add_apply, ← (hℓ₁ ⟨z, hz⟩).2, ← (hℓ₂ ⟨z, hz⟩).2]
  exact ⟨W, W.property, heq,
    DE1_isTail_of_energy (hn := hn) hΩ hp hpn hf hg h W W.property fun z hz _ => heq z hz⟩

end PLaplace.DMOP

end
