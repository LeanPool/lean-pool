/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# A martingale of mean one on an infinite product is a density process

On `Ω^ℕ` with the product measure `P^⊗ℕ`, let `D n ≥ 0` depend on the first `n + 1` coordinates and
have mean one, with `E[D (n + 1) | y_0, …, y_n] = D n`. Then there is a probability `Q` on `Ω^ℕ`
with `Q = D n · P^⊗ℕ` on the events of the first `n + 1` coordinates, for every `n`
(`exists_measure_eq_setLIntegral_of_martingale`). No topology is put on `Ω`: `Q` is given by the
theorem of Ionescu-Tulcea, with the kernels of densities `D (n + 1) / D n`. On an arbitrary filtered
space there may be no such `Q`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  doi:10.1007/978-3-030-61871-1 (the theorem of Ionescu-Tulcea, of which this is an application).
-/

@[expose] public section

open MeasureTheory Set Finset ProbabilityTheory ProbabilityTheory.Kernel Preorder
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The events of the first `n + 1` coordinates. -/
abbrev firstCoordinates (Ω : Type*) [mΩ : MeasurableSpace Ω] (n : ℕ) : MeasurableSpace (ℕ → Ω) :=
  MeasurableSpace.comap (frestrictLe (π := fun _ => Ω) n) inferInstance

theorem firstCoordinates_le (n : ℕ) : firstCoordinates Ω n ≤ MeasurableSpace.pi :=
  (measurable_frestrictLe (X := fun _ : ℕ => Ω) n).comap_le

theorem measurable_eval_firstCoordinates {n i : ℕ} (h : i ≤ n) :
    Measurable[firstCoordinates Ω n] fun y : ℕ → Ω => y i :=
  (measurable_pi_apply (⟨i, Finset.mem_Iic.2 h⟩ : Finset.Iic n)).comp
    (comap_measurable (frestrictLe (π := fun _ => Ω) n))

/-- The first `n + 1` coordinates and the next one are independent. -/
theorem indepFun_frestrictLe_succ (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    IndepFun (frestrictLe (π := fun _ => Ω) n) (fun y : ℕ → Ω => y (n + 1))
      (Measure.infinitePi fun _ : ℕ => P) := by
  have h := (iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => id)
    fun _ => measurable_id).indepFun_finset (Finset.Iic n) {n + 1}
    (by simp) fun i => measurable_pi_apply i
  exact h.comp (φ := id) (ψ := fun z : (({n + 1} : Finset ℕ) → Ω) => z ⟨n + 1, by simp⟩)
    measurable_id (measurable_pi_apply (⟨n + 1, by simp⟩ : ({n + 1} : Finset ℕ)))

/-- The law of the first `n + 1` coordinates and of the next one. -/
theorem map_frestrictLe_succ (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).map
        (fun y => (frestrictLe (π := fun _ => Ω) n y, y (n + 1))) =
      ((Measure.infinitePi fun _ : ℕ => P).map (frestrictLe (π := fun _ => Ω) n)).prod P := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_frestrictLe n).aemeasurable
    (measurable_pi_apply _).aemeasurable).1 (indepFun_frestrictLe_succ P n),
    Measure.infinitePi_map_eval]

theorem measurable_comap_prodMk_succ (n : ℕ) :
    @Measurable _ _ (MeasurableSpace.comap
      (fun y : ℕ → Ω => (frestrictLe (π := fun _ => Ω) n y, y (n + 1))) inferInstance) _
      (frestrictLe (π := fun _ => Ω) (n + 1)) := by
  have hc : @Measurable _ _ (MeasurableSpace.comap
      (fun y : ℕ → Ω => (frestrictLe (π := fun _ => Ω) n y, y (n + 1))) inferInstance) _
      (fun y : ℕ → Ω => (frestrictLe (π := fun _ => Ω) n y, y (n + 1))) := comap_measurable _
  refine @measurable_pi_iff _ _ _ (_) _ _ |>.2 fun i => ?_
  rcases Nat.le_succ_iff.1 (Finset.mem_Iic.1 i.property) with h | h
  · exact ((measurable_pi_apply (⟨i.val, Finset.mem_Iic.2 h⟩ : Finset.Iic n)).comp
      measurable_fst).comp hc
  · have e : (fun y : ℕ → Ω => frestrictLe (π := fun _ => Ω) (n + 1) y i) =
        Prod.snd ∘ fun y : ℕ → Ω => (frestrictLe (π := fun _ => Ω) n y, y (n + 1)) := by
      funext y
      simp [h]
    rw [e]
    exact measurable_snd.comp hc

theorem firstCoordinates_succ_le (n : ℕ) :
    firstCoordinates Ω (n + 1) ≤ MeasurableSpace.comap
      (fun y : ℕ → Ω => (frestrictLe (π := fun _ => Ω) n y, y (n + 1))) inferInstance :=
  (measurable_comap_prodMk_succ n).comap_le

/-- The coordinate `n + 1` is integrated out, with the first `n + 1` coordinates fixed. -/
theorem lintegral_eval_succ (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    {F : (ℕ → Ω) × Ω → ℝ≥0∞} (hF : Measurable[(firstCoordinates Ω n).prod mΩ] F) :
    ∫⁻ y, F (y, y (n + 1)) ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫⁻ y, ∫⁻ ω, F (y, ω) ∂P ∂(Measure.infinitePi fun _ : ℕ => P) := by
  have hle : (firstCoordinates Ω n).prod mΩ ≤ MeasurableSpace.comap
      (Prod.map (frestrictLe (π := fun _ => Ω) n) (id : Ω → Ω)) inferInstance := by
    refine sup_le ?_ ?_
    · rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨Prod.fst ⁻¹' B, measurable_fst hB, rfl⟩
    · rintro _ ⟨B, hB, rfl⟩
      exact ⟨Prod.snd ⁻¹' B, measurable_snd hB, rfl⟩
  obtain ⟨g, hg, rfl⟩ := (hF.mono hle le_rfl).exists_eq_measurable_comp
  have h1 := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => P) hg
    ((measurable_frestrictLe (X := fun _ => Ω) n).prodMk (measurable_pi_apply (n + 1)))
  have h2 := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => P)
    (f := fun x => ∫⁻ ω, g (x, ω) ∂P) hg.lintegral_prod_right'
    (measurable_frestrictLe (X := fun _ => Ω) n)
  rw [map_frestrictLe_succ, lintegral_prod _ hg.aemeasurable, h2] at h1
  exact h1.symm

/-- **A martingale of mean one on an infinite product is a density process.** If `D n` depends on
the first `n + 1` coordinates, `E D 0 = 1` and `E[D (n + 1) | y_0, …, y_n] = D n` under `P^⊗ℕ`, some
probability `Q` on `Ω^ℕ` is `D n · P^⊗ℕ` on the events of the first `n + 1` coordinates, for
every `n`. -/
theorem exists_measure_eq_setLIntegral_of_martingale (P : Measure Ω) [IsProbabilityMeasure P]
    {D : ℕ → (ℕ → Ω) → ℝ≥0∞} (hD : ∀ n, Measurable[firstCoordinates Ω n] (D n))
    (h1 : ∫⁻ y, D 0 y ∂(Measure.infinitePi fun _ : ℕ => P) = 1)
    (hmart : ∀ n A, MeasurableSet[firstCoordinates Ω n] A →
      ∫⁻ y in A, D (n + 1) y ∂(Measure.infinitePi fun _ : ℕ => P) =
        ∫⁻ y in A, D n y ∂(Measure.infinitePi fun _ : ℕ => P)) :
    ∃ Q : Measure (ℕ → Ω), IsProbabilityMeasure Q ∧ ∀ n A,
      MeasurableSet[firstCoordinates Ω n] A →
        Q A = ∫⁻ y in A, D n y ∂(Measure.infinitePi fun _ : ℕ => P) := by
  set PP := Measure.infinitePi fun _ : ℕ => P with hPP
  set r := fun n => frestrictLe (π := fun _ : ℕ => Ω) n with hr
  have hrm : ∀ n, Measurable (r n) := fun n => measurable_frestrictLe n
  have hpm : ∀ n, Measurable fun y : ℕ → Ω => (r n y, y (n + 1)) := fun n =>
    (hrm n).prodMk (measurable_pi_apply _)
  have hone : ∀ n, ∫⁻ y, D n y ∂PP = 1 := fun n => by
    induction n with
    | zero => exact h1
    | succ n ih =>
      have := hmart n univ (@MeasurableSet.univ _ (firstCoordinates Ω n))
      rwa [setLIntegral_univ, setLIntegral_univ, ih] at this
  choose d hd hdD using fun n => (hD n).exists_eq_measurable_comp
  choose e he heD using fun n =>
    ((hD (n + 1)).mono (firstCoordinates_succ_le n) le_rfl).exists_eq_measurable_comp
  set I : ∀ n, (Finset.Iic n → Ω) → ℝ≥0∞ := fun n x => ∫⁻ ω, e n (x, ω) ∂P with hI
  have hIm : ∀ n, Measurable (I n) := fun n => (he n).lintegral_prod_right'
  -- the conditional mean
  have hdI : ∀ n, d n =ᵐ[PP.map (r n)] I n := fun n => by
    have hf : ∫⁻ x, d n x ∂PP.map (r n) ≠ ∞ := by
      rw [lintegral_map (hd n) (hrm n)]
      have := hone n
      rw [hdD n] at this
      exact this ▸ ENNReal.one_ne_top
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hd n) (hIm n) fun B hB _ => ?_
    have h := hmart n (r n ⁻¹' B) ⟨B, hB, rfl⟩
    rw [hdD n, heD n] at h
    rw [setLIntegral_map hB (hd n) (hrm n)]
    refine h.symm.trans ?_
    have e1 : r n ⁻¹' B = (fun y : ℕ → Ω => (r n y, y (n + 1))) ⁻¹' (B ×ˢ univ) := by
      ext y; simp
    rw [e1]
    refine (setLIntegral_map (hB.prod MeasurableSet.univ) (he n) (hpm n)).symm.trans ?_
    rw [hPP, map_frestrictLe_succ, setLIntegral_prod _ (he n).aemeasurable]
    simp [hI]
    rfl
  set G : ∀ n, Set (Finset.Iic n → Ω) := fun n => {x | d n x = I n x ∧ d n x ≠ 0 ∧ d n x ≠ ∞}
    with hG
  have hGm : ∀ n, MeasurableSet (G n) := fun n =>
    (measurableSet_eq_fun (hd n) (hIm n)).inter
      (((hd n) (measurableSet_singleton 0)).compl.inter
        ((hd n) (measurableSet_singleton ∞)).compl)
  classical
  set f : ∀ n, (Finset.Iic n → Ω) → Ω → ℝ≥0∞ := fun n x ω =>
    if x ∈ G n then e n (x, ω) / d n x else 1 with hf
  have hfm : ∀ n, Measurable (Function.uncurry (f n)) := fun n =>
    Measurable.ite (measurable_fst (hGm n)) ((he n).div ((hd n).comp measurable_fst))
      measurable_const
  let κ : ∀ n, Kernel (Finset.Iic n → Ω) Ω := fun n =>
    (Kernel.const (Finset.Iic n → Ω) P).withDensity (f n)
  have hκ : ∀ n x, κ n x = P.withDensity (f n x) := fun n x => by
    simp only [κ]
    rw [Kernel.withDensity_apply _ (hfm n), Kernel.const_apply]
  have hκM : ∀ n, IsMarkovKernel (κ n) := fun n => ⟨fun x => ⟨by
    rw [hκ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    by_cases hx : x ∈ G n
    · simp only [hf, hx, ite_true, div_eq_mul_inv]
      have hex : Measurable fun ω => e n (x, ω) := (he n).comp measurable_prodMk_left
      rw [lintegral_mul_const _ hex]
      change I n x * _ = 1
      rw [← hx.1]
      exact ENNReal.mul_inv_cancel hx.2.1 hx.2.2
    · simp [hf, hx]⟩⟩
  set μ₀ : Measure Ω := P.withDensity fun ω => d 0 fun _ => ω with hμ₀
  have hc : Measurable fun (ω : Ω) (_ : Finset.Iic 0) => ω :=
    measurable_pi_iff.2 fun _ => measurable_id
  have hd0 : Measurable fun ω => d 0 fun _ => ω := (hd 0).comp hc
  have h0 : (fun y : ℕ → Ω => d 0 (r 0 y)) = fun y => (fun ω => d 0 fun _ => ω) (y 0) := by
    funext y
    refine congrArg (d 0) (funext fun i => ?_)
    have : i.val = 0 := Nat.le_zero.1 (Finset.mem_Iic.1 i.property)
    simp [hr, this]
  have hμP : IsProbabilityMeasure μ₀ := ⟨by
    have := h1
    rw [hdD 0] at this
    change ∫⁻ y, d 0 (r 0 y) ∂PP = 1 at this
    rw [h0, ← lintegral_map hd0 (measurable_pi_apply 0), hPP, Measure.infinitePi_map_eval] at this
    rw [hμ₀, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, this]⟩
  set Q : Measure (ℕ → Ω) := trajMeasure (X := fun _ => Ω) μ₀ κ with hQ
  have key : ∀ n, Q.map (r n) = (PP.map (r n)).withDensity (d n) := fun n => by
    induction n with
    | zero =>
      have e0 : Q.map (r 0) = μ₀.map fun ω _ => ω := by
        rw [hQ, trajMeasure, hr, Measure.map_comp _ _ (measurable_frestrictLe _),
          traj_map_frestrictLe, partialTraj_self, Measure.id_comp]
        rfl
      ext B hB
      rw [e0, Measure.map_apply hc hB, withDensity_apply _ hB, setLIntegral_map hB (hd 0) (hrm 0),
        hμ₀, withDensity_apply _ (hc hB), h0]
      have e1 : r 0 ⁻¹' B = (fun y : ℕ → Ω => y 0) ⁻¹' ((fun (ω : Ω) (_ : Finset.Iic 0) => ω) ⁻¹' B)
          := by
        ext y
        have : r 0 y = fun _ => y 0 := funext fun i => by
          simp [hr, Nat.le_zero.1 (Finset.mem_Iic.1 i.property)]
        simp [this]
      rw [e1]
      refine Eq.trans ?_ (setLIntegral_map (hc hB) hd0 (measurable_pi_apply 0))
      rw [hPP, Measure.infinitePi_map_eval]
    | succ n ih =>
      ext B hB
      obtain ⟨C, hC, hCB⟩ := measurable_comap_prodMk_succ n hB
      have e1 : Q.map (r (n + 1)) B = Q.map (fun y => (r n y, y (n + 1))) C := by
        rw [Measure.map_apply (hrm _) hB, Measure.map_apply (hpm n) hC, hCB]
      rw [e1, hQ, ← map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, ← hQ]
      change (Q.map (r n) ⊗ₘ κ n) C = _
      rw [ih, Measure.compProd_apply hC, withDensity_apply _ hB,
        setLIntegral_map hB (hd _) (hrm _)]
      have e2 : ∫⁻ y in r (n + 1) ⁻¹' B, d (n + 1) (r (n + 1) y) ∂PP =
          ∫⁻ x, ∫⁻ ω, C.indicator (e n) (x, ω) ∂P ∂PP.map (r n) := by
        have h := congrFun (heD n)
        rw [hdD (n + 1)] at h
        change ∀ y, d (n + 1) (r (n + 1) y) = e n (r n y, y (n + 1)) at h
        simp only [h]
        change ∫⁻ y in r (n + 1) ⁻¹' B, _ ∂PP = _
        rw [show r (n + 1) ⁻¹' B = _ from hCB.symm,
          ← setLIntegral_map (g := fun y => (r n y, y (n + 1))) hC (he n) (hpm n), hPP,
          map_frestrictLe_succ, ← lintegral_indicator hC,
          lintegral_prod _ ((he n).indicator hC).aemeasurable]
      rw [e2, lintegral_withDensity_eq_lintegral_mul _ (hd n)
        (Kernel.measurable_kernel_prodMk_left hC)]
      refine lintegral_congr_ae ?_
      have hfin : ∀ᵐ x ∂PP.map (r n), d n x < ∞ := by
        refine ae_lt_top (hd n) ?_
        rw [lintegral_map (hd n) (hrm n)]
        have := hone n
        rw [hdD n] at this
        exact this ▸ ENNReal.one_ne_top
      filter_upwards [hdI n, hfin] with x hx hx'
      have hCx : MeasurableSet (Prod.mk x ⁻¹' C) := measurable_prodMk_left hC
      have hex : Measurable fun ω => e n (x, ω) := (he n).comp measurable_prodMk_left
      have e3 : ∫⁻ ω, C.indicator (e n) (x, ω) ∂P = ∫⁻ ω in Prod.mk x ⁻¹' C, e n (x, ω) ∂P := by
        rw [← lintegral_indicator hCx]
        rfl
      change d n x * κ n x (Prod.mk x ⁻¹' C) = _
      rw [e3, hκ, withDensity_apply _ hCx]
      by_cases h0 : d n x = 0
      · have h2 : ∫⁻ ω, e n (x, ω) ∂P = 0 := hx.symm.trans h0
        rw [h0, zero_mul]
        exact (le_antisymm ((setLIntegral_le_lintegral _ _).trans h2.le) zero_le).symm
      · have hxG : x ∈ G n := ⟨hx, h0, hx'.ne⟩
        simp only [hf, hxG, ite_true, div_eq_mul_inv]
        rw [lintegral_mul_const _ hex, mul_comm, mul_assoc, ENNReal.inv_mul_cancel h0 hx'.ne,
          mul_one]
  refine ⟨Q, inferInstance, fun n A hA => ?_⟩
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply (hrm n) hB]
  rw [key, withDensity_apply _ hB, setLIntegral_map hB (hd n) (hrm n), hdD n]
  rfl

end ProbabilityTheory
