/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LeanPool.MandelbrotLocalConnectivity.Amplification

/-!
# Walks of lifted leaves ([Jas26a, Section 3]): tools

What the count needs and what does not depend on the surfaces: `Tower` (components of the
pullbacks, Lemma 2.1), `Flow` and `Flow.length_area`, `end_length`, `end_area` (Lemma 3.2),
the first disks that a walk meets (`vis`, `met`, `hit`, `Reach`), buffers (`exists_buffers`),
`JoinsDistinct`.

The count itself is in `MLC/CtA.lean`, `CtB.lean`, `CtC.lean` (general numbers `τ`, `d`) and
`MLC/WalksB.lean` ([Jas26a]: `τ = 8`, `d = 2 ^ 8`).
-/

@[expose] public section

open Set MeasureTheory ENNReal
open scoped Finset

noncomputable section
namespace MLC.Walks

/-! ## Lemma 3.3 -/

/--
Lemma 2.1 in abstract form: the components of `(f^n)⁻¹(K)` in `U_n`, the maps `f_n` between them,
and the
primary components, the copies of `K_0, …, K_{p-1}`. `NEW` (Lemma 2.1, elementary). -/
structure Tower (p : ℕ) where
  /-- components of level `n` -/
  C : ℕ → Type
  /-- the map induced by `f_n` -/
  f : ∀ n, C (n + 1) → C n
  /-- the primary component `ι_n⁻¹(K_j)` -/
  prim : ∀ n, ZMod p → C n
  /-- distinct `K_j` have distinct copies (Lemma 2.1) -/
  prim_inj : ∀ n, Function.Injective (prim n)
  /-- `f_n` maps the copy of `K_j` to that of `K_{j+1}` (Lemma 2.1) -/
  f_prim : ∀ n j, f n (prim (n + 1) j) = prim n (j + 1)

namespace Tower
variable {p : ℕ} (T : Tower p)

open scoped Classical in
/--
Degree of `f^n` on a component of level `n`: a factor 2 at each passage through the copy of `K_0`,
which
contains the critical point, and 1 elsewhere. -/
def deg : ∀ n, T.C n → ℕ
  | 0, _ => 1
  | n + 1, Y => by
    classical
    exact (if Y = T.prim (n + 1) 0 then 2 else 1) * deg n (T.f n Y)

lemma deg_prim (n : ℕ) (j : ZMod p) :
    T.deg n (T.prim n j) = 2 ^ #{t ∈ Finset.range n | (j + (t : ℕ) : ZMod p) = 0} := by
  classical
  induction n generalizing j with
  | zero => simp [deg]
  | succ n ih =>
    rw [deg, T.f_prim, ih, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
    simp only [(T.prim_inj (n + 1)).eq_iff, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
    have : ∀ t : ℕ, (j + 1 + (t : ZMod p) = 0) = (j + ((t : ZMod p) + 1) = 0) := fun t => by
      congr 1; ring
    simp only [this]
    by_cases hj : j = 0 <;> simp [hj, pow_succ, mul_comm]

lemma card_zero_le (hp : 0 < p) {n : ℕ} (hn : n ≤ 8 * p) (j : ZMod p) :
    #{t ∈ Finset.range n | (j + (t : ℕ) : ZMod p) = 0} ≤ 8 := by
  have : NeZero p := ⟨hp.ne'⟩
  refine le_trans (Finset.card_le_card fun t ht => ?_) (Amp.critical_visits_eq p j.val hp).le
  simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
  refine ⟨by omega, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact ht.2

lemma card_zero_eq (hp : 0 < p) (j : ZMod p) :
    #{t ∈ Finset.range (8 * p) | (j + (t : ℕ) : ZMod p) = 0} = 8 := by
  have : NeZero p := ⟨hp.ne'⟩
  refine Eq.trans (congrArg Finset.card ?_) (Amp.critical_visits_eq p j.val hp)
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ => ?_
  rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]

/-- **Lemma 3.3**, all components: the degree of `g = f^{8p}` is a power of 2 at most `2 ^ 8`. -/
theorem exists_deg_eq (hp : 0 < p) : ∀ n ≤ 8 * p, ∀ Y : T.C n, ∃ k ≤ 8, T.deg n Y = 2 ^ k := by
  classical
  intro n
  induction n with
  | zero => intro _ Y; exact ⟨0, by norm_num, rfl⟩
  | succ n ih =>
    intro hn Y
    by_cases hY : Y = T.prim (n + 1) 0
    · exact ⟨_, card_zero_le hp hn 0, hY ▸ T.deg_prim (n + 1) 0⟩
    · obtain ⟨k, hk, h⟩ := ih (by omega) (T.f n Y)
      exact ⟨k, hk, by rw [deg, ite_eq_right hY, one_mul, h]⟩

/-- **Lemma 3.3**, primary components: degree exactly `2 ^ 8`. -/
theorem deg_primary (hp : 0 < p) (j : ZMod p) : T.deg (8 * p) (T.prim (8 * p) j) = 2 ^ 8 := by
  rw [deg_prim, card_zero_eq hp]

/-- The critical values `f^{k+1}(c_k)`, `k < 8p`, of `g` lying in `K_i`: exactly eight. -/
theorem card_critical_values (hp : 0 < p) (i : ZMod p) :
    #{k ∈ Finset.range (8 * p) | ((k : ℕ) + 1 : ZMod p) = i} = 8 := by
  refine Eq.trans (congrArg Finset.card ?_) (card_zero_eq hp (1 - i))
  ext t
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  rw [← sub_eq_zero]; constructor <;> intro h <;> rw [← h] <;> ring

end Tower

/-! ## Lemma 3.6 : order of the local monodromy group -/

/-- **Lemma 3.6**, group theory: a permutation group with at most `n` generators and all orbits of
at most
`d` elements has order at most `(d!) ^ ((d!) ^ n)`, whatever the number of points. (The paper has
`n = 8`.) -/
theorem card_closure_le {X : Type*} [Finite X] {d n : ℕ} (S : Set (Equiv.Perm X)) (hS : S.Finite)
    (hn : S.ncard ≤ n)
    (horb : ∀ x : X, (MulAction.orbit (Subgroup.closure S) x).ncard ≤ d) :
    Nat.card (Subgroup.closure S) ≤ (d.factorial) ^ ((d.factorial) ^ n) := by
  classical
  set H := Subgroup.closure S
  have hd1 : 1 ≤ d.factorial := Nat.succ_le_of_lt d.factorial_pos
  -- number the sheets of each orbit
  have hemb : ∀ x : X, Nonempty (MulAction.orbit H x ↪ Fin d) := by
    intro x
    have := Fintype.ofFinite (MulAction.orbit H x)
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact horb x
  let ψ := fun x => (hemb x).some
  let e : ∀ x, MulAction.orbit H x ≃ {k : Fin d // k ∈ Set.range (ψ x)} := fun x =>
    Equiv.ofInjective (ψ x) (ψ x).injective
  let φ : X → (H →* Equiv.Perm (Fin d)) := fun x =>
    (Equiv.Perm.extendDomainHom (e x)).comp (MulAction.toPermHom H (MulAction.orbit H x))
  have hφ : ∀ x (h : H), φ x h = 1 → h • x = x := by
    intro x h hh
    have h1 : MulAction.toPermHom H (MulAction.orbit H x) h = 1 :=
      Equiv.Perm.extendDomainHom_injective (e x) (by rw [map_one]; exact hh)
    have := congrArg (fun q : Equiv.Perm (MulAction.orbit H x) => (q ⟨x, MulAction.mem_orbit_self
        x⟩ : X)) h1
    simpa using this
  -- the homomorphisms are determined on generators
  have : Finite S := hS
  have := Fintype.ofFinite S
  let ev : Set.range φ → (S → Equiv.Perm (Fin d)) :=
    fun F s => F.val ⟨s.val, Subgroup.subset_closure s.property⟩
  have hev : Function.Injective ev := by
    rintro ⟨F, hF⟩ ⟨F', hF'⟩ h
    refine Subtype.ext (MonoidHom.ext fun x => ?_)
    obtain ⟨x, hx⟩ := x
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact congrFun h ⟨x, hx⟩
    | one => exact (map_one F).trans (map_one F').symm
    | mul x y hx hy h1 h2 =>
      have := congrArg₂ (· * ·) h1 h2
      simp only [← map_mul] at this
      exact this
    | inv x hx h1 =>
      have := congrArg (·⁻¹) h1
      simp only [← map_inv] at this
      exact this
  have : Finite (Set.range φ) := Finite.of_injective ev hev
  have := Fintype.ofFinite (Set.range φ)
  have hc1 : Nat.card (Set.range φ) ≤ d.factorial ^ n := by
    refine (Nat.card_le_card_of_injective ev hev).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
      ← Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right hd1 hn
  let Ψ : H → (Set.range φ → Equiv.Perm (Fin d)) := fun h F => F.val h
  have hΨ : Function.Injective Ψ := by
    intro h h' hh
    have : ∀ x, (h⁻¹ * h') • x = x := fun x => hφ x _ (by
      have := congrFun hh ⟨φ x, x, rfl⟩
      simp only [Ψ] at this
      rw [map_mul, map_inv, this, inv_mul_cancel])
    have h1 : h⁻¹ * h' = 1 := by
      exact Subtype.ext (Equiv.ext fun x => this x)
    exact (inv_mul_eq_one.1 h1)
  refine (Nat.card_le_card_of_injective Ψ hΨ).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    ← Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right hd1 hc1

/-! ## Length-area -/

lemma sq_lintegral_unit_le {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in Ioo (0 : ℝ) 1, f y) ^ 2 ≤ ∫⁻ y in Ioo (0 : ℝ) 1, f y ^ 2 :=
  by
  have h :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) 1))
      Real.HolderConjugate.two_two hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one] at h
  calc
    _ ≤ ((∫⁻ y in Ioo (0 : ℝ) 1, f y ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = _ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- Cauchy-Schwarz with squares. -/
lemma sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ :=
  by
  have h :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable
      hg.aemeasurable
  calc
    _ ≤
        ((∫⁻ y, f y ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫⁻ y, g y ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^
          2 :=
      by gcongr; exact h
    _ = _ :=
      by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ←
        ENNReal.rpow_mul]
      norm_num

/-- Flat coordinates of a family of pairwise disjoint lifted leaves: `pos (ℓ, y)` is the point at
height
`y ∈ (0,1)` of the lift of `ℓ`, and `speed` the norm of its velocity, 0 where nothing is lifted.
`area_le` is the
change of variables for the inverse branches `ψ` of the `κ`-quasiregular map, with `|∂_y ψ|² ≤ κ
J_ψ`, in
integrated form (Appendix A.6). It is all that Lemma 2.3 uses. `ACCEPTED` (textbook). -/
structure Flow {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y] (μ : Measure Λ)
    (A : Measure Y) (κ : ℝ≥0∞) where
  /-- position of a leaf at a height -/
  pos : Λ × ℝ → Y
  /-- norm of the velocity -/
  speed : Λ × ℝ → ℝ≥0∞
  /-- measurability -/
  pos_meas : Measurable pos
  /-- measurability -/
  speed_meas : Measurable speed
  /-- `∫ |∂_y ψ|² ≤ κ · area`. `ACCEPTED` (change of variables) -/
  area_le : ∀ S, MeasurableSet S →
    ∫⁻ z in pos ⁻¹' S, speed z ^ 2 ∂(μ.prod (volume.restrict (Ioo 0 1))) ≤ κ * A S

namespace Flow
variable {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y] {μ : Measure Λ}
  {A : Measure Y} {κ : ℝ≥0∞} (F : Flow μ A κ)

/-- `ρ`-length of the part of the leaf `ℓ` over the heights `J`. -/
def len (ρ : Y → ℝ≥0∞) (ℓ : Λ) (J : Set ℝ) : ℝ≥0∞ := ∫⁻ y in J, ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)

lemma energy_le {ρ : Y → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ z, ρ (F.pos z) ^ 2 * F.speed z ^ 2 ∂(μ.prod (volume.restrict (Ioo 0 1))) ≤
      κ * ∫⁻ y, ρ y ^ 2 ∂A := by
  set P := μ.prod (volume.restrict (Ioo (0 : ℝ) 1))
  have h1 : Measure.map F.pos (P.withDensity fun z => F.speed z ^ 2) ≤ κ • A := by
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.map_apply F.pos_meas hS, withDensity_apply _ (F.pos_meas hS)]
    exact F.area_le S hS
  calc _ = ∫⁻ z, ρ (F.pos z) ^ 2 ∂(P.withDensity fun z => F.speed z ^ 2) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ (F.speed_meas.pow_const 2)
          (g := fun z => ρ (F.pos z) ^ 2) ((hρ.comp F.pos_meas).pow_const 2)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ y, ρ y ^ 2 ∂(Measure.map F.pos (P.withDensity fun z => F.speed z ^ 2)) := by
        rw [lintegral_map (hρ.pow_const 2) F.pos_meas]
    _ ≤ ∫⁻ y, ρ y ^ 2 ∂(κ • A) := lintegral_mono' h1 le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- **Lemma 2.3**: `L² · mass ≤ κ · area`. The set of leaves need not be measurable (outer
measure). -/
theorem length_area {ρ : Y → ℝ≥0∞} (hρ : Measurable ρ) {S : Set Λ} {L : ℝ≥0∞}
    (h : ∀ ℓ ∈ S, L ≤ F.len ρ ℓ (Ioo 0 1)) : L ^ 2 * μ S ≤ κ * ∫⁻ y, ρ y ^ 2 ∂A := by
  have hm : Measurable fun z => ρ (F.pos z) * F.speed z := (hρ.comp F.pos_meas).mul F.speed_meas
  have hm2 : Measurable fun ℓ => ∫⁻ y in Ioo (0 : ℝ) 1, (ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)) ^ 2 :=
    (hm.pow_const 2).lintegral_prod_right'
  calc L ^ 2 * μ S
      ≤ L ^ 2 * μ {ℓ | L ^ 2 ≤ ∫⁻ y in Ioo (0 : ℝ) 1, (ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)) ^ 2} := by
        gcongr
        intro ℓ hℓ
        exact (pow_le_pow_left (h ℓ hℓ) 2).trans
          (sq_lintegral_unit_le (hm.comp (measurable_const.prodMk measurable_id)))
    _ ≤ ∫⁻ ℓ, (∫⁻ y in Ioo (0 : ℝ) 1, (ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)) ^ 2) ∂μ :=
        mul_meas_ge_le_lintegral hm2 _
    _ = ∫⁻ z, ρ (F.pos z) ^ 2 * F.speed z ^ 2 ∂(μ.prod (volume.restrict (Ioo 0 1))) := by
        simp only [← mul_pow]
        exact (lintegral_prod _ (hm.pow_const 2).aemeasurable).symm
    _ ≤ _ := F.energy_le hρ

lemma len_mono_set {ρ : Y → ℝ≥0∞} {ℓ : Λ} {J J' : Set ℝ} (h : J ⊆ J') :
    F.len ρ ℓ J ≤ F.len ρ ℓ J' :=
  lintegral_mono_set h

lemma len_mono {ρ ρ' : Y → ℝ≥0∞} {ℓ : Λ} {J : Set ℝ} (h : ∀ y, ρ y ≤ ρ' y) :
    F.len ρ ℓ J ≤ F.len ρ' ℓ J :=
  lintegral_mono fun _ => by dsimp only; gcongr; exact h _

/-- Lengths over disjoint pieces add. -/
lemma sum_len_le {ι : Type*} (s : Finset ι) {ρ : Y → ℝ≥0∞} {ℓ : Λ} {J : ι → Set ℝ} {J' : Set ℝ}
    (hJ : ∀ i ∈ s, MeasurableSet (J i)) (hd : (s : Set ι).PairwiseDisjoint J)
    (hs : ∀ i ∈ s, J i ⊆ J') :
    ∑ i ∈ s, F.len ρ ℓ (J i) ≤ F.len ρ ℓ J' := by
  unfold len
  rw [← lintegral_biUnion_finset hd hJ]
  exact lintegral_mono_set (Set.iUnion₂_subset hs)

end Flow

/-! ## Lemma 3.2, the estimate on the annular cover -/

section EndEstimate
open Filter Topology

lemma ofReal_sub_le_lintegral {x x' v : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hx : ∀ u ∈ Icc s t, HasDerivAt x (x' u) u) (hc : ContinuousOn x' (Icc s t))
    (hv : ∀ u, |x' u| ≤ v u) :
    ENNReal.ofReal |x t - x s| ≤ ∫⁻ u in Ioc s t, ENNReal.ofReal (v u) := by
  have h1 : ∫ u in s..t, x' u = x t - x s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hst])
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hst]))
  rw [← h1, intervalIntegral.integral_of_le hst]
  calc _ ≤ ∫⁻ u in Ioc s t, ‖x' u‖ₑ := by
        rw [← Real.norm_eq_abs, ofReal_norm]; exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := lintegral_mono fun u => by
        rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hv u)

/-- **Lemma 3.2, length.** In the strip, let `C` be a set of the real line and put the density 1
over the
closed 1-neighbourhood of `C` (`infDist ≤ 1`). A `C¹` path whose height goes from 0 to 1 and whose
horizontal
distance to `C` tends to 0 at its end has length at least 1. The paper's paths are rectifiable;
`C¹` is assumed
here for simplicity. With `C = J_j` this is also the bound for the width of `Q(I, J_j)`. -/
theorem end_length {C : Set ℝ} {x y x' y' : ℝ → ℝ}
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt x (x' t) t) (hy : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (y'
        t) t)
    (hx' : ContinuousOn x' (Ioo 0 1)) (hy' : ContinuousOn y' (Ioo 0 1))
    (h0 : Tendsto y (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto y (𝓝[<] 1) (𝓝 1))
    (h2 : Tendsto (fun t => Metric.infDist (x t) C) (𝓝[<] 1) (𝓝 0)) :
    1 ≤ ∫⁻ t in Ioo (0 : ℝ) 1 ∩ {t | Metric.infDist (x t) C ≤ 1},
      ENNReal.ofReal (Real.sqrt (x' t ^ 2 + y' t ^ 2)) := by
  classical
  set I := ∫⁻ t in Ioo (0 : ℝ) 1 ∩ {t | Metric.infDist (x t) C ≤ 1},
      ENNReal.ofReal (Real.sqrt (x' t ^ 2 + y' t ^ 2)) with hI
  have hvx : ∀ u, |x' u| ≤ Real.sqrt (x' u ^ 2 + y' u ^ 2) := fun u =>
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (y' u)])
  have hvy : ∀ u, |y' u| ≤ Real.sqrt (x' u ^ 2 + y' u ^ 2) := fun u =>
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (x' u)])
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ENNReal.ofReal (1 - 2 * ε) ≤ I := by
    intro ε he he2
    obtain ⟨s, hs, hsy⟩ : ∃ s ∈ Ioo (0 : ℝ) (1/2), |y s| < ε := by
      have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |y t| < ε := by
        have := h0.abs; rw [abs_zero] at this; exact this.eventually_lt_const he
      have e0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (1/2) := Ioo_mem_nhdsGT (by norm_num)
      exact (e0.and e1).exists
    obtain ⟨t, ht, hty, htC⟩ : ∃ t ∈ Ioo (1/2 : ℝ) 1, 1 - ε < y t ∧ Metric.infDist (x t) C < ε := by
      have e1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 - ε < y t := h1.eventually_const_lt (by linarith)
      have e2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), Metric.infDist (x t) C < ε := h2.eventually_lt_const he
      have e0 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (1/2 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
      exact (e0.and (e1.and e2)).exists
    have hst : s ≤ t := by linarith [hs.2, ht.1]
    have hsub : Icc s t ⊆ Ioo 0 1 := fun u hu => ⟨by linarith [hs.1, hu.1], by linarith [ht.2,
        hu.2]⟩
    have hxc : ContinuousOn x (Icc s t) := fun u hu => (hx u (hsub
        hu)).continuousAt.continuousWithinAt
    have hdc : ContinuousOn (fun u => Metric.infDist (x u) C) (Icc s t) :=
      (Metric.continuous_infDist_pt C).comp_continuousOn hxc
    by_cases hall : ∀ u ∈ Icc s t, Metric.infDist (x u) C ≤ 1
    · calc ENNReal.ofReal (1 - 2 * ε) ≤ ENNReal.ofReal |y t - y s| := by
            refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
            linarith [le_abs_self (y s)]
        _ ≤ _ := ofReal_sub_le_lintegral hst (fun u hu => hy u (hsub hu)) (hy'.mono hsub) hvy
        _ ≤ I := lintegral_mono_set fun u hu =>
            ⟨hsub (Ioc_subset_Icc_self hu), hall u (Ioc_subset_Icc_self hu)⟩
    · push Not at hall
      obtain ⟨u₀, hu₀, hu₀1⟩ := hall
      -- last exit
      set E := {u ∈ Icc s t | 1 ≤ Metric.infDist (x u) C}
      have hEc : IsCompact E := by
        have : E = Icc s t ∩ (fun u => Metric.infDist (x u) C) ⁻¹' Ici 1 := rfl
        rw [this]
        exact isCompact_Icc.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed isClosed_Icc
            isClosed_Ici)
          inter_subset_left
      obtain ⟨u, huE, hmax⟩ := hEc.exists_isGreatest ⟨u₀, hu₀, hu₀1.le⟩
      have h3 : 1 - ε ≤ |x t - x u| := by
        have := Metric.infDist_le_infDist_add_dist (s := C) (x := x u) (y := x t)
        rw [dist_comm, Real.dist_eq] at this
        linarith [huE.2]
      calc ENNReal.ofReal (1 - 2 * ε) ≤ ENNReal.ofReal |x t - x u| :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ _ := ofReal_sub_le_lintegral huE.1.2 (fun v hv => hx v (hsub ⟨huE.1.1.trans hv.1,
            hv.2⟩))
              (hx'.mono fun v hv => hsub ⟨huE.1.1.trans hv.1, hv.2⟩) hvx
        _ ≤ I := lintegral_mono_set fun v hv => by
            have hv' : v ∈ Icc s t := ⟨huE.1.1.trans hv.1.le, hv.2⟩
            refine ⟨hsub hv', ?_⟩
            by_contra hcon
            exact absurd (hmax ⟨hv', (not_le.1 hcon).le⟩) (not_le.2 hv.1)
  refine le_of_tendsto (f := fun ε : ℝ => ENNReal.ofReal (1 - 2 * ε)) (x := 𝓝[>] 0) ?_ ?_
  · have h3 : Continuous fun ε : ℝ => ENNReal.ofReal (1 - 2 * ε) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h4
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)] with ε he using key ε he.1 he.2

/-- **Lemma 3.2, area.** `C` misses the disjoint intervals `J_j = (lo j, hi j)` in one period `[b,
b + a)`.
Then the density of `end_length` has area at most `a - ∑ |J_j| + 2 r` (the strip has height 1);
this is (3.1)
since `|J_j| ≥ u_j`. -/
theorem end_area {a b : ℝ} {r : ℕ} (lo hi : Fin r → ℝ) (hl : ∀ j, lo j ≤ hi j) (hb : ∀ j, b ≤ lo j)
    (ha : ∀ j, hi j ≤ b + a) (hd : Pairwise fun i j => Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j)
        (hi j)))
    (C : Set ℝ) (hC : C.Nonempty) (hCJ : ∀ j, Disjoint C (Ioo (lo j) (hi j))) (hab : 0 ≤ a) :
    volume (Ico b (b + a) ∩ {x | Metric.infDist x C ≤ 1}) ≤
      ENNReal.ofReal (a - ∑ j, (hi j - lo j) + 2 * r) := by
  classical
  have hU : volume (⋃ j, Ioo (lo j) (hi j)) = ENNReal.ofReal (∑ j, (hi j - lo j)) := by
    rw [measure_iUnion hd fun j => measurableSet_Ioo, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun j _ => sub_nonneg.2 (hl j)]
    simp
  have hsub : (⋃ j, Ioo (lo j) (hi j)) ⊆ Ico b (b + a) :=
    iUnion_subset fun j x hx => ⟨(hb j).trans hx.1.le, hx.2.trans_le (ha j)⟩
  have hs0 : 0 ≤ ∑ j, (hi j - lo j) := Finset.sum_nonneg fun j _ => sub_nonneg.2 (hl j)
  have hle : ∑ j, (hi j - lo j) ≤ a := by
    have := measure_mono (μ := volume) hsub
    rw [hU, Real.volume_Ico, add_sub_cancel_left] at this
    exact (ENNReal.ofReal_le_ofReal_iff hab).1 this
  have hcov : Ico b (b + a) ∩ {x | Metric.infDist x C ≤ 1} ⊆
      (Ico b (b + a) \ ⋃ j, Ioo (lo j) (hi j)) ∪ ⋃ j, (Icc (lo j) (lo j + 1) ∪ Icc (hi j - 1)
          (hi j)) := by
    rintro x ⟨hx, hx1⟩
    by_cases hj : x ∈ ⋃ j, Ioo (lo j) (hi j)
    · right
      obtain ⟨j, hj⟩ := mem_iUnion.1 hj
      refine mem_iUnion.2 ⟨j, ?_⟩
      by_contra hcon
      simp only [mem_union, mem_Icc, not_or, not_and, not_le] at hcon
      have h1 := hcon.1 hj.1.le
      have h2 : x < hi j - 1 := by
        by_contra h; exact absurd (hcon.2 (not_lt.1 h)) (not_lt.2 hj.2.le)
      have hδ : 1 < min (x - lo j) (hi j - x) := lt_min (by linarith) (by linarith)
      obtain ⟨c, hc, hcd⟩ := (Metric.infDist_lt_iff hC).1 (lt_of_le_of_lt hx1 hδ)
      rw [Real.dist_eq, abs_lt] at hcd
      refine (hCJ j).le_bot ⟨hc, ?_, ?_⟩
      · linarith [hcd.2, min_le_left (x - lo j) (hi j - x)]
      · linarith [hcd.1, min_le_right (x - lo j) (hi j - x)]
    · exact Or.inl ⟨hx, hj⟩
  calc _ ≤ _ := measure_mono hcov
    _ ≤ volume (Ico b (b + a) \ ⋃ j, Ioo (lo j) (hi j)) +
        ∑ j, volume (Icc (lo j) (lo j + 1) ∪ Icc (hi j - 1) (hi j)) :=
      (measure_union_le _ _).trans (by gcongr; exact measure_iUnion_fintype_le _ _)
    _ ≤ ENNReal.ofReal (a - ∑ j, (hi j - lo j)) + ∑ _j : Fin r, 2 := by
      gcongr with j
      · rw [measure_sdiff hsub (MeasurableSet.iUnion fun j => measurableSet_Ioo).nullMeasurableSet
          (by rw [hU]; exact ENNReal.ofReal_ne_top), hU, Real.volume_Ico, add_sub_cancel_left,
          ENNReal.ofReal_sub _ hs0]
      · refine (measure_union_le _ _).trans ?_
        rw [Real.volume_Icc, Real.volume_Icc]
        ring_nf; norm_num
    _ = _ := by
      rw [ENNReal.ofReal_add (by linarith) (by positivity)]
      simp [mul_comm, ENNReal.ofReal_mul]

end EndEstimate

/-! ## Lemma 3.8: four pairwise disjoint buffer paths -/

lemma exists_mem_lt {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) {B : Set Λ}
    (hB : μ B = 10) {F : Λ → ℝ≥0∞} (hF : Measurable F) (h : ∫⁻ a, F a ∂μ ≤ 40) :
    ∃ a ∈ B, F a < ENNReal.ofReal 4.5 :=
  by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ENNReal.ofReal 4.5 * μ B ≤ 40 :=
    (mul_le_mul_right (measure_mono fun a ha => hcon a ha) _).trans
      ((mul_meas_ge_le_lintegral hF _).trans h)
  rw [hB] at h1
  have : (ENNReal.ofReal 4.5 * 10 : ℝ≥0∞) = ENNReal.ofReal 45 := by
    rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by simp, ← ENNReal.ofReal_mul (by norm_num)];
    norm_num
  rw [this, show (40 : ℝ≥0∞) = ENNReal.ofReal 40 by simp,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

/-- **Lemma 3.8**, choice. If each of four pairs meets with product measure at most `20` out of
`100`, four
pairwise non-meeting elements exist. (The paper has `10 κ ≤ 10.5` in place of `20`.) -/
theorem exists_disjoint_four {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) [SFinite μ]
    (N : Λ → Λ → Prop) (B₁ B₂ B₃ B₄ : Set Λ) (h₁ : μ B₁ = 10) (h₂ : μ B₂ = 10) (h₃ : μ B₃ = 10)
    (h₄ : μ B₄ = 10)
    (h : ∀ B ∈ ({B₁, B₂} : Set (Set Λ)), ∀ B' ∈ ({B₃, B₄} : Set (Set Λ)),
      μ.prod μ {z | z.1 ∈ B ∧ z.2 ∈ B' ∧ N z.1 z.2} ≤ 20) :
    ∃ a ∈ B₁, ∃ b ∈ B₂, ∃ c ∈ B₃, ∃ d ∈ B₄, ¬ N a c ∧ ¬ N a d ∧ ¬ N b c ∧ ¬ N b d := by
  classical
  let H : Set Λ → Set Λ → Set (Λ × Λ) := fun B B' =>
    toMeasurable (μ.prod μ) {z | z.1 ∈ B ∧ z.2 ∈ B' ∧ N z.1 z.2}
  let g : Set Λ → Set Λ → Λ → ℝ≥0∞ := fun B B' a => μ (Prod.mk a ⁻¹' H B B')
  have hg : ∀ B B', Measurable (g B B') := fun B B' =>
    measurable_measure_prodMk_left (measurableSet_toMeasurable _ _)
  have hgi : ∀ B B', ∫⁻ a, g B B' a ∂μ = μ.prod μ {z | z.1 ∈ B ∧ z.2 ∈ B' ∧ N z.1 z.2} :=
      fun B B' => by
    rw [← measure_toMeasurable, Measure.prod_apply (measurableSet_toMeasurable _ _)]
  have hbad : ∀ B B' a, a ∈ B → μ {c ∈ B' | N a c} ≤ g B B' a := fun B B' a ha =>
    measure_mono fun c hc => subset_toMeasurable _ _ ⟨ha, hc.1, hc.2⟩
  have hsum : ∀ B ∈ ({B₁, B₂} : Set (Set Λ)), ∫⁻ a, (g B B₃ a + g B B₄ a) ∂μ ≤ 40 := fun B hB => by
    rw [lintegral_add_left (hg _ _), hgi, hgi]
    calc _ ≤ (20 + 20 : ℝ≥0∞) := add_le_add (h B hB _ (by simp)) (h B hB _ (by simp))
      _ = 40 := by norm_num
  obtain ⟨a, ha, ha'⟩ := exists_mem_lt μ h₁ ((hg _ _).add (hg _ _)) (hsum B₁ (by simp))
  obtain ⟨b, hb, hb'⟩ := exists_mem_lt μ h₂ ((hg _ _).add (hg _ _)) (hsum B₂ (by simp))
  have pick : ∀ B', μ B' = 10 → g B₁ B' a < ENNReal.ofReal 4.5 → g B₂ B' b < ENNReal.ofReal 4.5 →
      ∃ c ∈ B', ¬ N a c ∧ ¬ N b c := by
    intro B' hB' h1 h2
    by_contra hcon
    push Not at hcon
    have hle : μ B' ≤ g B₁ B' a + g B₂ B' b := by
      refine (measure_mono fun c hc => ?_).trans ((measure_union_le {c ∈ B' | N a c}
          {c ∈ B' | N b c}).trans
        (add_le_add (hbad _ _ a ha) (hbad _ _ b hb)))
      by_cases hN : N a c
      · exact Or.inl ⟨hc, hN⟩
      · exact Or.inr ⟨hc, hcon c hc hN⟩
    rw [hB'] at hle
    have := hle.trans_lt (ENNReal.add_lt_add h1 h2)
    refine absurd this (not_lt.2 ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by
        simp]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  obtain ⟨c, hc, hc1, hc2⟩ := pick B₃ h₃ (lt_of_le_of_lt le_self_add ha') (lt_of_le_of_lt
      le_self_add hb')
  obtain ⟨d, hd, hd1, hd2⟩ := pick B₄ h₄ (lt_of_le_of_lt le_add_self ha') (lt_of_le_of_lt
      le_add_self hb')
  exact ⟨a, ha, b, hb, c, hc, d, hd, hc1, hd1, hc2, hd2⟩

/-! ## Combinatorics of walks -/

section Comb
variable {σ V : Type*}

/-- The successive vertices of a walk with segments `f 0, f 1, …`. -/
def vis (src : σ → V) (tgt : σ → Option V) (f : ℕ → σ) : ℕ → Option V
  | 0 => some (src (f 0))
  | n + 1 => tgt (f n)

open scoped Classical in
/-- The distinct vertices met up to time `n`. -/
def met (v : ℕ → Option V) (n : ℕ) : Finset V := by
  classical
  exact ((Finset.range (n + 1)).image v).eraseNone

/-- The time of arrival at the `k`-th distinct vertex other than the start. -/
def hit (v : ℕ → Option V) (k : ℕ) : ℕ := sInf {n | k + 1 ≤ #(met v n)}

lemma mem_met {v : ℕ → Option V} {n : ℕ} {x : V} : x ∈ met v n ↔ ∃ k ≤ n, v k = some x := by
  classical
  simp [met]

lemma met_mono (v : ℕ → Option V) {n n' : ℕ} (h : n ≤ n') : met v n ⊆ met v n' := fun x hx => by
  rw [mem_met] at hx ⊢; obtain ⟨k, hk, h1⟩ := hx; exact ⟨k, hk.trans h, h1⟩

lemma card_met_zero (v : ℕ → Option V) : #(met v 0) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  rw [mem_met] at ha hb
  obtain ⟨k, hk, h1⟩ := ha; obtain ⟨k', hk', h2⟩ := hb
  obtain rfl : k = 0 := by omega
  obtain rfl : k' = 0 := by omega
  exact Option.some.inj (h1.symm.trans h2)

lemma one_le_card_met {v : ℕ → Option V} {x : V} (h : v 0 = some x) (n : ℕ) : 1 ≤ #(met v n) :=
  Finset.card_pos.2 ⟨x, mem_met.2 ⟨0, Nat.zero_le _, h⟩⟩

open scoped Classical in
lemma met_succ (v : ℕ → Option V) (n : ℕ) : (v (n + 1) = none ∧ met v (n + 1) = met v n) ∨
    ∃ x, v (n + 1) = some x ∧ met v (n + 1) = insert x (met v n) := by
  rcases h : v (n + 1) with _ | x
  · refine Or.inl ⟨rfl, ?_⟩
    ext y; rw [mem_met, mem_met]
    constructor
    · rintro ⟨k, hk, h1⟩
      rcases Nat.lt_or_ge k (n + 1) with h2 | h2
      · exact ⟨k, by omega, h1⟩
      · obtain rfl : k = n + 1 := by omega
        rw [h] at h1; cases h1
    · rintro ⟨k, hk, h1⟩; exact ⟨k, by omega, h1⟩
  · refine Or.inr ⟨x, rfl, ?_⟩
    ext y; rw [Finset.mem_insert, mem_met, mem_met]
    constructor
    · rintro ⟨k, hk, h1⟩
      rcases Nat.lt_or_ge k (n + 1) with h2 | h2
      · exact Or.inr ⟨k, by omega, h1⟩
      · obtain rfl : k = n + 1 := by omega
        rw [h] at h1; exact Or.inl (Option.some.inj h1).symm
    · rintro (rfl | ⟨k, hk, h1⟩)
      · exact ⟨n + 1, le_rfl, h⟩
      · exact ⟨k, by omega, h1⟩

lemma card_met_succ_le (v : ℕ → Option V) (n : ℕ) : #(met v (n + 1)) ≤ #(met v n) + 1 := by
  classical
  rcases met_succ v n with ⟨-, h⟩ | ⟨x, -, h⟩ <;> rw [h]
  · omega
  · exact Finset.card_insert_le _ _

variable {v : ℕ → Option V} {k n : ℕ}

lemma le_card_hit (h : ∃ n, k + 1 ≤ #(met v n)) : k + 1 ≤ #(met v (hit v k)) :=
  Nat.sInf_mem (show {n | k + 1 ≤ #(met v n)}.Nonempty from h)

lemma hit_le (h : k + 1 ≤ #(met v n)) : hit v k ≤ n := Nat.sInf_le h

lemma lt_of_lt_hit (h : n < hit v k) : #(met v n) ≤ k := by
  by_contra hc; exact absurd (hit_le (v := v) (k := k) (n := n) (by omega)) (by omega)

lemma hit_pos (hk : 1 ≤ k) (h : ∃ n, k + 1 ≤ #(met v n)) : 0 < hit v k := by
  by_contra h0
  have h1 := le_card_hit h
  rw [show hit v k = 0 by omega] at h1
  have := card_met_zero v; omega

lemma card_hit (h : ∃ n, k + 1 ≤ #(met v n)) : #(met v (hit v k)) = k + 1 := by
  refine le_antisymm ?_ (le_card_hit h)
  rcases Nat.eq_zero_or_pos (hit v k) with h0 | h0
  · rw [h0]; have := card_met_zero v; omega
  · obtain ⟨n, hn⟩ : ∃ n, hit v k = n + 1 := ⟨hit v k - 1, by omega⟩
    have h1 := lt_of_lt_hit (v := v) (k := k) (n := n) (by omega)
    rw [hn]; have := card_met_succ_le v n; omega

lemma hit_new (hk : 1 ≤ k) (h : ∃ n, k + 1 ≤ #(met v n)) :
    ∃ x, v (hit v k) = some x ∧ x ∉ met v (hit v k - 1) := by
  classical
  have h0 := hit_pos hk h
  obtain ⟨n, hn⟩ : ∃ n, hit v k = n + 1 := ⟨hit v k - 1, by omega⟩
  have h1 := lt_of_lt_hit (v := v) (k := k) (n := n) (by omega)
  have h2 := card_hit h
  rw [hn] at h2 ⊢
  rcases met_succ v n with ⟨-, h3⟩ | ⟨x, h3, h4⟩
  · rw [h3] at h2; omega
  · refine ⟨x, h3, fun hx => ?_⟩
    rw [h4, Finset.insert_eq_of_mem (by simpa using hx)] at h2; omega

lemma hit_lt_hit {k' : ℕ} (hkk : k < k') (h : ∃ n, k' + 1 ≤ #(met v n)) : hit v k < hit v k' := by
  have h' : ∃ n, k + 1 ≤ #(met v n) := h.imp fun n hn => by omega
  have h1 := card_hit h'
  have h2 := card_hit h
  have : hit v k ≤ hit v k' := hit_le (by omega)
  refine lt_of_le_of_ne this fun he => ?_
  rw [he] at h1; omega

/-- What the topology says about a path `v` whose `k`-th terminal segment is a vertical side inside
the little rectangle of a bundle with start `R` and first hits `I 1, …, I k`: traced backwards
from its `k`-th hit,
it stays in the big rectangle, which meets no islands but `I 1, …, I k`; or it leaves through the
base on `R`,
and from there it crosses `I 1, …, I k` (p. 23, using [KL09b, Lemma 2.9]). -/
def Trace (v : ℕ → Option V) (R : Option V) (I : ℕ → Option V) (k : ℕ) : Prop :=
  (∀ n ≤ hit v k, ∃ j, 1 ≤ j ∧ j ≤ k ∧ v n = I j) ∨
    ∃ n₀ ≤ hit v k, v n₀ = R ∧ ∀ j, 1 ≤ j → j ≤ k → ∃ n, n₀ < n ∧ n ≤ hit v k ∧ v n = I j

/--
The counting step in the proof of Lemma 3.9: a path as in `Trace` that does not return to its start
starts at `R`. -/
theorem start_eq_of_trace {R : V} {I : ℕ → Option V} (h : ∃ n, k + 1 ≤ #(met v n))
    (hv0 : (v 0).isSome) (hret : ∀ n, 1 ≤ n → n ≤ hit v k → v n ≠ v 0)
    (hI : ∀ j, 1 ≤ j → j ≤ k → (I j).isSome ∧ I j ≠ some R)
    (hinj : ∀ i j, 1 ≤ i → i < j → j ≤ k → I i ≠ I j) (ht : Trace v (some R) I k) :
    v 0 = some R := by
  classical
  have hc := card_hit h
  have himg : #((Finset.Icc 1 k).image I) = k :=
    by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]; · omega
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    rcases Nat.lt_trichotomy i j with h1 | h1 | h1
    · exact absurd hij (hinj i j hi.1 h1 hj.2)
    · exact h1
    · exact absurd hij.symm (hinj j i hj.1 h1 hi.2)
  have hmap : #((met v (hit v k)).image some) = k + 1 := by
    rw [Finset.card_image_of_injective _ (Option.some_injective V), hc]
  rcases ht with h1 | ⟨n₀, hn₀, hR, h2⟩
  · exfalso
    have : (met v (hit v k)).image some ⊆ (Finset.Icc 1 k).image I :=
      by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨n, hn, hnx⟩ := mem_met.1 hx
      obtain ⟨j, hj1, hj2, hj⟩ := h1 n hn
      exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, hj2⟩, by rw [← hj, hnx]⟩
    have := Finset.card_le_card this
    omega
  · have hsub : insert (some R) ((Finset.Icc 1 k).image I) ⊆ (met v (hit v k)).image some :=
      by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Finset.mem_image.2 ⟨R, mem_met.2 ⟨n₀, hn₀, hR⟩, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
        rw [Finset.mem_Icc] at hj
        obtain ⟨n, -, hn, hnj⟩ := h2 j hj.1 hj.2
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hI j hj.1 hj.2).1
        exact Finset.mem_image.2 ⟨x, mem_met.2 ⟨n, hn, hnj.trans hx⟩, hx.symm⟩
    have hnot : some R ∉ (Finset.Icc 1 k).image I := fun hm =>
      by
      obtain ⟨j, hj, he⟩ := Finset.mem_image.1 hm
      rw [Finset.mem_Icc] at hj
      exact (hI j hj.1 hj.2).2 he
    have heq :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_insert_of_notMem hnot, himg, hmap])
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv0
    have hm : some x ∈ (met v (hit v k)).image some :=
      Finset.mem_image.2 ⟨x, mem_met.2 ⟨0, Nat.zero_le _, hx⟩, rfl⟩
    rw [← heq] at hm
    rcases Finset.mem_insert.1 hm with h3 | h3
    · rw [hx, h3]
    · exfalso
      obtain ⟨j, hj, he⟩ := Finset.mem_image.1 h3
      rw [Finset.mem_Icc] at hj
      obtain ⟨n, hn0, hn, hnj⟩ := h2 j hj.1 hj.2
      exact hret n (by omega) hn (by rw [hnj, he, hx])

/-! ### Counting -/

/-- Vertices at the end of a walk of exactly `k` admissible segments from `S`. -/
def Reach (src : σ → V) (tgt : σ → Option V) (ok : σ → Prop) (S : Set V) : ℕ → Set V
  | 0 => S
  | k + 1 => {y | ∃ s, src s ∈ Reach src tgt ok S k ∧ ok s ∧ tgt s = some y}

lemma Reach.mono {src : σ → V} {tgt : σ → Option V} {ok ok' : σ → Prop} {S : Set V}
    (h : ∀ s, ok s → ok' s) : ∀ k, Reach src tgt ok S k ⊆ Reach src tgt ok' S k
  | 0 => subset_rfl
  | k + 1 => fun _ ⟨s, h1, h2, h3⟩ => ⟨s, Reach.mono h k h1, h s h2, h3⟩

/-- In a walk whose segments are admissible for the cutoffs of the times they are used at, all
vertices
met so far lie within `#met - 1` steps of the start, by segments admissible for the last cutoff. -/
lemma met_subset_reach {src : σ → V} {tgt : σ → Option V} {ok : ℕ → σ → Prop}
    (hok : ∀ s s' x, s ≤ s' → ok s x → ok s' x) {f : ℕ → σ} {n : ℕ}
    (hchain : ∀ i < n, vis src tgt f i = some (src (f i)))
    (ha : ∀ i < n, ok #(met (vis src tgt f) i) (f i)) :
    ∀ x ∈ met (vis src tgt f) n, ∃ k ≤ #(met (vis src tgt f) n) - 1,
      x ∈ Reach src tgt (ok (#(met (vis src tgt f) n) - 1)) {src (f 0)} k := by
  classical
  induction n with
  | zero =>
    intro x hx
    obtain ⟨k, hk, h⟩ := mem_met.1 hx
    obtain rfl : k = 0 := by omega
    exact ⟨0, Nat.zero_le _, (Option.some.inj h).symm⟩
  | succ n ih =>
    have ih := ih (fun i hi => hchain i (by omega)) (fun i hi => ha i (by omega))
    rcases met_succ (vis src tgt f) n with ⟨-, h⟩ | ⟨y, hy, h⟩
    · rw [h]; exact ih
    · by_cases hmem : y ∈ met (vis src tgt f) n
      · rw [h, Finset.insert_eq_of_mem hmem]; exact ih
      · have h1 : 1 ≤ #(met (vis src tgt f) n) :=
          one_le_card_met (v := vis src tgt f) (x := src (f 0)) rfl n
        have hc : #(met (vis src tgt f) (n + 1)) = #(met (vis src tgt f) n) + 1 := by
          rw [h, Finset.card_insert_of_notMem hmem]
        have hup : ∀ k, Reach src tgt (ok (#(met (vis src tgt f) n) - 1)) {src (f 0)} k ⊆
            Reach src tgt (ok (#(met (vis src tgt f) (n + 1)) - 1)) {src (f 0)} k :=
          Reach.mono fun s => hok _ _ _ (by omega)
        intro x hx
        rw [h, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · obtain ⟨k, hk, hk'⟩ := ih (src (f n)) (mem_met.2 ⟨n, le_rfl, hchain n (by omega)⟩)
          refine ⟨k + 1, by omega, f n, hup k hk', ?_, hy⟩
          rw [hc, Nat.add_sub_cancel]; exact ha n (by omega)
        · obtain ⟨k, hk, hk'⟩ := ih x hx
          exact ⟨k, by omega, hup k hk'⟩

lemma encard_biUnion_le {α β : Type*} {S : Set α} {f : α → Set β} {a b : ℕ}
    (hS : S.encard ≤ a) (hf : ∀ x ∈ S, (f x).encard ≤ b) :
    (⋃ x ∈ S, f x).encard ≤ (a * b : ℕ) :=
  by
  classical
  obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hS
  have h1 : ∀ x ∈ S, (f x).Finite := fun x hx =>
    (Set.encard_le_coe_iff_finite_ncard_le.1 (hf x hx)).1
  refine Set.encard_le_coe_iff_finite_ncard_le.2 ⟨hfin.biUnion h1, ?_⟩
  let g : α → Finset β := fun x => if h : x ∈ S then (h1 x h).toFinset else ∅
  have h2 : (⋃ x ∈ S, f x) = ↑(hfin.toFinset.biUnion g) :=
    by
    ext y
    simp only [mem_iUnion, Finset.coe_biUnion, Finite.coe_toFinset, exists_prop, g]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    simp [hx]
  rw [h2, Set.ncard_coe_finset]
  refine (Finset.card_biUnion_le_card_mul _ _ b fun x hx => ?_).trans ?_
  · have hx' : x ∈ S := hfin.mem_toFinset.1 hx
    simp only [g, hx', dite_true]
    rw [← Set.ncard_eq_toFinset_card (f x) (h1 x hx')]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 (hf x hx')).2
  · rw [← Set.ncard_eq_toFinset_card S hfin]
    exact Nat.mul_le_mul_right _ hcard

/-- Out-degree at most `q`: at most `a q^k` vertices after `k` steps. -/
lemma encard_reach_le {src : σ → V} {tgt : σ → Option V} {ok : σ → Prop} {S : Set V} {a q : ℕ}
    (hS : S.encard ≤ a) (hq : ∀ x, {s | src s = x ∧ ok s}.encard ≤ q) :
    ∀ k, (Reach src tgt ok S k).encard ≤ (a * q ^ k : ℕ)
  | 0 => by simpa [Reach] using hS
  | k + 1 => by
    have h1 := encard_biUnion_le (encard_reach_le (tgt := tgt) hS hq k) (fun x _ => hq x)
    have h2 : some '' Reach src tgt ok S (k + 1) ⊆
        tgt '' ⋃ x ∈ Reach src tgt ok S k, {s | src s = x ∧ ok s} := by
      rintro _ ⟨y, ⟨s, h1, h2, h3⟩, rfl⟩
      exact ⟨s, mem_iUnion₂.2 ⟨_, h1, rfl, h2⟩, h3⟩
    rw [← (Option.some_injective V).encard_image]
    refine (encard_le_encard h2).trans ((encard_image_le _ _).trans (h1.trans (le_of_eq ?_)))
    rw [pow_succ, mul_assoc]

/-- At most `∑_{k<n} a q^k` vertices in fewer than `n` steps. -/
lemma encard_reach_lt_le {src : σ → V} {tgt : σ → Option V} {ok : σ → Prop} {S : Set V}
    {a q : ℕ} (hS : S.encard ≤ a) (hq : ∀ x, {s | src s = x ∧ ok s}.encard ≤ q) (n : ℕ) :
    (⋃ k ∈ Finset.range n, Reach src tgt ok S k).encard ≤
      (∑ k ∈ Finset.range n, a * q ^ k : ℕ) :=
  by
  induction n with
  | zero => simp
  | succ n
    ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert (by simp),
      Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (encard_reach_le hS hq n) ih)

end Comb

/-! ## Constants -/

/-- `d = 2 ^ 8`. -/
@[no_expose] def dg : ℕ := 2 ^ 8

theorem dg_def : dg = 2 ^ 8 := by
  unfold dg
  rfl

attribute [irreducible] dg

/-- Number of oriented arcs of weight at least `a w` that start at one end: at most `⌊2/a⌋`. -/
def nb (a : ℝ) : ℕ := ⌊2 / a⌋₊

lemma dg_pos : 0 < dg := by rw [dg_def]; norm_num

/-! ## Buffers -/

lemma lintegral_biUnion_le' {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (t : ι → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi
    ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (lintegral_union_le _ _ _).trans (by gcongr)

section Buffers
open Filter Topology

lemma exists_Iio_eq (ν : Measure ℝ) [IsFiniteMeasure ν] (hna : ∀ t, ν { t } = 0) {c : ℝ≥0∞}
    (hc0 : 0 < c) (hc : c < ν univ) : ∃ q, ν (Iio q) = c :=
  by
  set A := {q : ℝ | ν (Iio q) ≤ c}
  obtain ⟨u, hu⟩ : ∃ u, c < ν (Iio u) :=
    by
    have h1 : Tendsto (fun n : ℕ => ν (Iio (n : ℝ))) atTop (𝓝 (ν (⋃ n : ℕ, Iio (n : ℝ)))) :=
      tendsto_measure_iUnion_atTop fun a b h => Iio_subset_Iio (by exact_mod_cast h)
    have h2 : (⋃ n : ℕ, Iio (n : ℝ)) = univ :=
      eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_gt x)
    rw [h2] at h1
    obtain ⟨n, hn⟩ := (h1.eventually_const_lt hc).exists
    exact ⟨n, hn⟩
  have hbdd : BddAbove A :=
    ⟨u, fun q hq => le_of_not_gt fun h =>
      (not_lt_of_ge ((measure_mono (Iio_subset_Iio h.le)).trans hq)) hu⟩
  have hne : A.Nonempty :=
    by
    have h1 :
      Tendsto (fun n : ℕ => ν (Iio (-(n : ℝ)))) atTop (𝓝 (ν (⋂ n : ℕ, Iio (-(n : ℝ))))) :=
      tendsto_measure_iInter_atTop (fun _ => measurableSet_Iio.nullMeasurableSet)
        (fun a b h => Iio_subset_Iio (neg_le_neg (by exact_mod_cast h)))
        ⟨0, measure_ne_top _ _⟩
    have h2 : (⋂ n : ℕ, Iio (-(n : ℝ))) = ∅ :=
      by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      have := mem_iInter.1 hx n
      rw [mem_Iio] at this; linarith
    rw [h2, measure_empty] at h1
    obtain ⟨n, hn⟩ := (h1.eventually_lt_const hc0).exists
    exact ⟨-(n : ℝ), hn.le⟩
  set q := sSup A
  have hlt : ∀ x < q, ν (Iio x) ≤ c := fun x hx =>
    by
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne hx
    exact (measure_mono (Iio_subset_Iio hxy.le)).trans hy
  have hgt : ∀ x > q, c < ν (Iio x) := fun x hx =>
    lt_of_not_ge fun h => (not_le.2 hx) (le_csSup hbdd (h : x ∈ A))
  refine ⟨q, le_antisymm ?_ ?_⟩
  · have h1 :
      Tendsto (fun n : ℕ => ν (Iio (q - 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ν (⋃ n : ℕ, Iio (q - 1 / ((n : ℝ) + 1))))) :=
      tendsto_measure_iUnion_atTop fun a b h =>
        Iio_subset_Iio (sub_le_sub_left (Nat.one_div_le_one_div h) _)
    have h2 : (⋃ n : ℕ, Iio (q - 1 / ((n : ℝ) + 1))) = Iio q :=
      by
      ext x; simp only [mem_iUnion, mem_Iio]
      constructor
      · rintro ⟨n, hn⟩; have : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
        linarith
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
    rw [h2] at h1
    exact le_of_tendsto' h1 fun n => hlt _ (sub_lt_self _ Nat.one_div_pos_of_nat)
  · have h1 :
      Tendsto (fun n : ℕ => ν (Iio (q + 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ν (⋂ n : ℕ, Iio (q + 1 / ((n : ℝ) + 1))))) :=
      tendsto_measure_iInter_atTop (fun _ => measurableSet_Iio.nullMeasurableSet)
        (fun a b h => Iio_subset_Iio (add_le_add_right (Nat.one_div_le_one_div h) _))
        ⟨0, measure_ne_top _ _⟩
    have h2 : (⋂ n : ℕ, Iio (q + 1 / ((n : ℝ) + 1))) = Iic q :=
      by
      ext x; simp only [mem_iInter, mem_Iio, mem_Iic]
      constructor
      · intro hx
        by_contra h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 h))
        have := hx n; linarith
      · intro hx n; have : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
        linarith
    rw [h2] at h1
    have h3 : c ≤ ν (Iic q) :=
      ge_of_tendsto' h1 fun n => (hgt _ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)).le
    refine h3.trans ?_
    rw [← Iio_union_right]
    exact (measure_union_le _ _).trans (by rw [hna, add_zero])

/--
The two buffers of mass 10 at the ends of a bundle, for the order given by the starting points.
-/
theorem exists_buffers {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) [IsFiniteMeasure μ]
    (hna : ∀ ℓ, μ { ℓ } = 0) {S : Set Λ} (hS : MeasurableSet S) {x : Λ → ℝ}
    (hx : Measurable x) (hinj : InjOn x S) :
    ∃ F ⊆ S,
      MeasurableSet F ∧
        μ (S \ F) ≤ 20 ∧
          ∀ f ∈ F,
            ∃ L₁ L₂ : Set Λ,
              L₁ ⊆ S ∧
                L₂ ⊆ S ∧
                  MeasurableSet L₁ ∧
                    MeasurableSet L₂ ∧
                      μ L₁ = 10 ∧ μ L₂ = 10 ∧ (∀ g ∈ L₁, x g < x f) ∧ ∀ g ∈ L₂, x f < x g :=
  by
  classical
  by_cases hm : μ S ≤ 20
  · exact ⟨∅, empty_subset _, MeasurableSet.empty, by simpa using hm, fun f hf => hf.elim⟩
  have hsing : ∀ t, μ (S ∩ x ⁻¹' { t }) = 0 := fun t =>
    by
    rcases (S ∩ x ⁻¹' { t }).eq_empty_or_nonempty with h | ⟨ℓ, h1, h2⟩
    · rw [h, measure_empty]
    · refine measure_mono_null (fun ℓ' h' => ?_) (hna ℓ)
      exact hinj h'.1 h1 (h'.2.trans h2.symm)
  have h10 : (10 : ℝ≥0∞) < μ S := lt_of_lt_of_le (by norm_num) (not_le.1 hm).le
  have hres :
    ∀ {y : Λ → ℝ} (hy : Measurable y) {U : Set ℝ} (_ : MeasurableSet U),
      Measure.map y (μ.restrict S) U = μ (S ∩ y ⁻¹' U) :=
    fun hy U hU => by
    rw [Measure.map_apply hy hU, Measure.restrict_apply (hy hU), inter_comm]
  have hxn : Measurable fun ℓ => -x ℓ := hx.neg
  obtain ⟨q₁, hq₁⟩ :=
    exists_Iio_eq (Measure.map x (μ.restrict S))
      (fun t => by rw [hres hx (measurableSet_singleton t)]; exact hsing t) (c := 10)
      (by norm_num) (by rw [hres hx MeasurableSet.univ]; simpa using h10)
  obtain ⟨q₂, hq₂⟩ :=
    exists_Iio_eq (Measure.map (fun ℓ => -x ℓ) (μ.restrict S))
      (fun t => by
        rw [hres hxn (measurableSet_singleton t)]
        refine Eq.trans (congrArg μ ?_) (hsing (-t))
        ext ℓ;
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, neg_eq_iff_eq_neg])
      (c := 10) (by norm_num) (by rw [hres hxn MeasurableSet.univ]; simpa using h10)
  rw [hres hx measurableSet_Iio] at hq₁
  rw [hres hxn measurableSet_Iio] at hq₂
  refine
    ⟨S \ ((S ∩ x ⁻¹' Iio q₁) ∪ (S ∩ (fun ℓ => -x ℓ) ⁻¹' Iio q₂)), sdiff_subset,
      hS.diff ((hS.inter (hx measurableSet_Iio)).union (hS.inter (hxn measurableSet_Iio))),
      ?_, ?_⟩
  · refine
      (measure_mono (t := (S ∩ x ⁻¹' Iio q₁) ∪ (S ∩ (fun ℓ => -x ℓ) ⁻¹' Iio q₂)) ?_).trans
        ?_
    · rintro ℓ ⟨h1, h2⟩; by_contra h; exact h2 ⟨h1, h⟩
    · refine (measure_union_le _ _).trans ?_
      rw [hq₁, hq₂]; norm_num
  · rintro f ⟨hf, hf'⟩
    refine
      ⟨_, _, inter_subset_left, inter_subset_left, hS.inter (hx measurableSet_Iio),
        hS.inter (hxn measurableSet_Iio), hq₁, hq₂, fun g hg => ?_, fun g hg => ?_⟩
    · by_contra h
      exact hf' (Or.inl ⟨hf, lt_of_le_of_lt (not_lt.1 h) hg.2⟩)
    · by_contra h
      refine hf' (Or.inr ⟨hf, lt_of_le_of_lt (neg_le_neg (not_lt.1 h)) hg.2⟩)

end Buffers

/-! ## The Galois closure -/

section Hits
variable {V W : Type*} {v : ℕ → Option V} {k : ℕ}

open scoped Classical in
lemma met_map {φ : V → W} (v : ℕ → Option V) (n : ℕ) :
    met (fun n => (v n).map φ) n = (met v n).image φ := by
  ext y; simp only [mem_met, Finset.mem_image, Option.map_eq_some_iff]
  constructor
  · rintro ⟨k, hk, x, hx, rfl⟩; exact ⟨x, ⟨k, hk, hx⟩, rfl⟩
  · rintro ⟨x, ⟨k, hk, hx⟩, rfl⟩; exact ⟨k, hk, x, hx, rfl⟩

lemma card_met_map {φ : V → W} (hφ : Function.Injective φ) (v : ℕ → Option V) (n : ℕ) :
    #(met (fun n => (v n).map φ) n) = #(met v n) := by
  classical
  rw [met_map, Finset.card_image_of_injective _ hφ]

lemma hit_map {φ : V → W} (hφ : Function.Injective φ) (v : ℕ → Option V) (k : ℕ) :
    hit (fun n => (v n).map φ) k = hit v k := by
  unfold hit; simp only [card_met_map hφ]

/-- The first hits are vertices, different from the start and from each other. -/
lemma hits_ne_start {R : V} (h : ∃ n, k + 1 ≤ #(met v n)) (h0 : v 0 = some R) (hk : 1 ≤ k) :
    (v (hit v k)).isSome ∧ v (hit v k) ≠ some R := by
  obtain ⟨x, hx, hnot⟩ := hit_new hk h
  refine ⟨by rw [hx]; rfl, fun he => hnot ?_⟩
  rw [hx] at he; obtain rfl := Option.some.inj he
  exact mem_met.2 ⟨0, Nat.zero_le _, h0⟩

lemma hits_ne {i j : ℕ} (h : ∃ n, j + 1 ≤ #(met v n)) (hij : i < j) :
    v (hit v i) ≠ v (hit v j) :=
  by
  obtain ⟨x, hx, hnot⟩ := hit_new (by omega) h
  intro he
  have := hit_lt_hit hij h
  exact hnot (mem_met.2 ⟨hit v i, by omega, he.trans hx⟩)

/-- Up to its `k`-th first hit the path `v` joins different islands: its prefix `C_j` joins the
starting island `R` to
`I_j ≠ R`, and its `j`-th terminal segment joins an island to `I_j`, a different one. This is what
makes the surfaces that
carry these paths admissible in [KL09b, Lemma 2.1], which is stated for a connected surface that
is not an annulus: a
component of `Σ°`, with some islands filled, meets the outer boundary `G⁻¹(∂U)` by [Jas26a, Lemma
3.6], so if it carries a
path between two different islands, it has at least three boundary circles ([Jas26a, end of
Section 3.5]). -/
def JoinsDistinct (v : ℕ → Option V) (k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → (v 0).isSome ∧ (v (hit v j)).isSome ∧ (v (hit v j - 1)).isSome ∧
    v (hit v j) ≠ v 0 ∧ v (hit v j) ≠ v (hit v j - 1)

end Hits

end MLC.Walks
