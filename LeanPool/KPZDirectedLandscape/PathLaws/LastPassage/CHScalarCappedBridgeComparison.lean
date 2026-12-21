/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditioningLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCappedWalkCoupling

/-! Rounded scalar walk comparisons for Corwin–Hammond Lemma 5.2. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace PathLaws.DL

open BrownianBridgeGibbs

/-- The strict lower-wall event of Corwin–Hammond Definition 2.3 is open on a
compact interval, by `ContinuousMap.isOpen_setOfPred_range_subset`. -/
theorem isOpen_strict_wall {J : Type*} [TopologicalSpace J] [CompactSpace J]
    (f : C(J, ℝ)) : IsOpen {p : C(J, ℝ) | ∀ t, f t < p t} := by
  have h := ContinuousMap.isOpen_setOfPred_range_subset (X := J)
    (show IsOpen (Ioi (0 : ℝ)) from isOpen_Ioi)
  simpa only [range_subset_iff, mem_Ioi, preimage_ofPred_eq, Pi.sub_apply, id_eq,
    ContinuousMap.sub_apply, sub_pos]
    using h.preimage (continuous_id.sub (continuous_const : Continuous (fun _ : C(J, ℝ) => f)))

/-- The clock `bridgeUnitTime` covers the full closed interval, as used for
the unit-time comparison in Corwin–Hammond §6. -/
theorem unitTime_surjective {L R : ℝ} (h : L < R) :
    Function.Surjective (bridgeUnitTime h) := by
  intro t
  have hd : 0 < R - L := sub_pos.mpr h
  let u : Icc (0 : ℝ) 1 := ⟨(t.val - L) / (R - L),
    div_nonneg (sub_nonneg.mpr t.2.1) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right t.2.2 L)⟩
  refine ⟨u, Subtype.ext ?_⟩
  change L + (R - L) * ((t.val - L) / (R - L)) = t.val
  field_simp [hd.ne']
  ring

open AvoidingWalk RandomWalk LastPassage.AiryBridgeGraph LastPassage.AiryBridgeCellGluing

private theorem ceiling_interpolant_iff (T : ℝ) (hT : 0 < T) (m : ℕ)
    (g : ℝ → ℝ) (a : ℤ) (e : Fin (m + 1) → Bool) :
    (∀ k : Fin (m + 2), a + walkPosition e k.val < barrierSite T m k.val g) ↔
      ∀ t, walkInterpolant T hT (m + 1) (Nat.succ_pos m)
        (Real.sqrt (T / (m + 1)) * (a : ℝ)) e t < barrierInterpolant T hT m g t := by
  let d := T / (m + 1 : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have mesh (k : ℕ) (hk : k ≤ m + 1) :
      walkInterpolant T hT (m + 1) (Nat.succ_pos m) (Real.sqrt d * (a : ℝ)) e
          (walkMeshTime T hT (m + 1) (Nat.succ_pos m) k hk) <
        (barrierSite T m k g : ℝ) * Real.sqrt d ↔
      a + walkPosition e k < barrierSite T m k g := by
    rw [walkInterpolant_mesh]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← mul_add, mul_comm (barrierSite T m k g : ℝ), mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 hd)]
    exact_mod_cast (Iff.rfl : a + walkPosition e k < barrierSite T m k g ↔ _)
  constructor
  · intro h t
    -- The walk and cap use the same convex interpolation weights.
    have hc : t ∈ ⋃ r, cell T (m + 1) r := by rw [cell_cover T (m + 1) (by omega)]; trivial
    obtain ⟨r, hr⟩ := mem_iUnion.mp hc
    let θ := ((t : ℝ) - meshTime T (m + 1) r.castSucc) / d
    have hl : meshTime T (m + 1) r.castSucc = r.val * d := by
      simp only [meshTime, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, d]; ring
    have hu : meshTime T (m + 1) r.succ = (r.val + 1 : ℝ) * d := by
      simp only [meshTime, Fin.val_succ, Nat.cast_add, Nat.cast_one, d]; ring
    have h₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hr.1) hd.le
    have h₁ : θ ≤ 1 := (div_le_one hd).mpr (by
      have hb : (t : ℝ) ≤ meshTime T (m + 1) r.succ := hr.2
      rw [hu] at hb
      rw [hl]
      linarith only [hb])
    have ht : (t : ℝ) / (T / ((m + 1 : ℕ) : ℝ)) = (r.val : ℝ) + θ := by
      rw [Nat.cast_add, Nat.cast_one]
      change (t : ℝ) / d = _
      dsimp only [θ]
      rw [hl]
      field_simp [hd.ne']
      ring
    rw [barrierInterpolant_cell T hT m g r t hr, walkInterpolant_cell_convex T hT
      (m + 1) (Nat.succ_pos m) _ e t r.val r.isLt θ h₀ h₁ ht]
    have hleft := (mesh r.val (by omega)).2 (h r.castSucc)
    have hright := (mesh (r.val + 1) (by omega)).2 (h r.succ)
    simpa [AffineMap.lineMap_apply_module, smul_eq_mul, θ, d] using
      lineMap_strict_mono_endpoints hleft hright h₀ h₁
  · intro h k
    have hk : k.val ≤ m + 1 := by omega
    apply (mesh k.val hk).1
    simpa only [barrierInterpolant_mesh_value, d] using
      h (walkMeshTime T hT (m + 1) (Nat.succ_pos m) k.val hk)

private theorem map_uniformOn_image {A B : Type*} [Countable A] [Countable B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (S : Set A) (hS : S.Finite) (u : A → B)
    (hu : InjOn u S) : (uniformOn S).map u = uniformOn (u '' S) := by
  ext D hD
  have hpre := hS.inter_of_left (t := u ⁻¹' D)
  have he : u '' (S ∩ u ⁻¹' D) = u '' S ∩ D := image_inter_preimage u S D
  rw [Measure.map_apply (measurable_of_countable u) hD, uniformOn,
    cond_apply hS.measurableSet, uniformOn, cond_apply (hS.image u).measurableSet,
    Measure.count_apply hS.measurableSet, Measure.count_apply (hS.image u).measurableSet,
    Measure.count_apply hpre.measurableSet, ← he, Measure.count_apply (hpre.image u).measurableSet,
    hu.encard_image, (hu.mono inter_subset_left).encard_image]

/-- The pathwise order of Corwin–Hammond Lemma 5.2 is closed under uniform
convergence, by continuity of both evaluation maps at each time. -/
theorem order_closed {J : Type*} [TopologicalSpace J] [CompactSpace J] :
    IsClosed {z : C(J, ℝ) × C(J, ℝ) | ∀ t, z.1 t ≤ z.2 t} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun t => isClosed_le ((continuous_eval_const t).comp continuous_fst)
    ((continuous_eval_const t).comp continuous_snd)

private theorem capped_interpolated_coupling (T : ℝ) (hT : 0 < T) {m : ℕ}
    (d c g p : Fin (m + 2) → ℤ) (l r : Fin 1 → ℤ) (hdc : ∀ t, d t ≤ c t)
    (hp : {z : Heights 1 m | Admissible univ c l r p z ∧ ∀ t, z 0 t < g t}.Nonempty) :
    let A := {z : Heights 1 m | Admissible univ d l r p z ∧ ∀ t, z 0 t < g t}
    let B := {z : Heights 1 m | Admissible univ c l r p z ∧ ∀ t, z 0 t < g t}
    let I := fun z : Heights 1 m => bridgeTimeChange hT (rowInterpolants T hT z 0)
    ∃ Q : ProbabilityMeasure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)),
      (Q.map Prod.fst : Measure _) = (uniformOn A).map I ∧
      (Q.map Prod.snd : Measure _) = (uniformOn B).map I ∧
      (Q : Measure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))) {z | ∀ t, z.1 t ≤ z.2 t} = 1 := by
  intro A B I
  obtain ⟨Q, h1, h2, ho⟩ := exists_uniform_ordered_coupling_under_ceiling d c g p l r hdc hp
  let J := fun z : Heights 1 m × Heights 1 m => (I z.1, I z.2)
  have hI : Measurable I := measurable_of_countable I
  have hJ : Measurable J := measurable_of_countable J
  refine ⟨Q.map J, ?_, ?_, ?_⟩
  · change ((Q : Measure _).map J).map Prod.fst = _
    rw [Measure.map_map measurable_fst hJ]
    change Measure.map (I ∘ Prod.fst) (Q : Measure (Heights 1 m × Heights 1 m)) = _
    rw [← Measure.map_map hI measurable_fst]
    exact congrArg (Measure.map I) h1
  · change ((Q : Measure (Heights 1 m × Heights 1 m)).map J).map Prod.snd = _
    rw [Measure.map_map measurable_snd hJ]
    change Measure.map (I ∘ Prod.snd) (Q : Measure (Heights 1 m × Heights 1 m)) = _
    rw [← Measure.map_map hI measurable_snd]
    exact congrArg (Measure.map I) h2
  · -- Both finite marginals concentrate on admissible arrays, where interpolation preserves order.
    have hfa : A.Finite := finite_coe_iff.mp (finite_capped_state d g p l r)
    have hfb : B.Finite := finite_coe_iff.mp (finite_capped_state c g p l r)
    have ha : A.Nonempty := by
      obtain ⟨z, hz⟩ := hp
      change Admissible univ c l r p z ∧ (∀ t, z 0 t < g t) at hz
      refine ⟨z, ?_⟩
      change Admissible univ d l r p z ∧ (∀ t, z 0 t < g t)
      exact ⟨⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2.1, hz.1.2.2.2.2.1,
        fun i t ht => (hdc t).trans_lt (hz.1.2.2.2.2.2 i t ht)⟩, hz.2⟩
    have he₁ : ∀ᵐ z ∂(Q : Measure (Heights 1 m × Heights 1 m)), z.1 ∈ A := by
      have hh := h1.symm ▸ uniformOn_self hfa ha
      change Measure.map Prod.fst (Q : Measure (Heights 1 m × Heights 1 m)) A = 1 at hh
      rw [Measure.map_apply measurable_fst hfa.measurableSet] at hh
      exact (mem_ae_iff_prob_eq_one (hfa.measurableSet.preimage measurable_fst)).mpr hh
    have he₂ : ∀ᵐ z ∂(Q : Measure (Heights 1 m × Heights 1 m)), z.2 ∈ B := by
      have hh := h2.symm ▸ uniformOn_self hfb hp
      change Measure.map Prod.snd (Q : Measure (Heights 1 m × Heights 1 m)) B = 1 at hh
      rw [Measure.map_apply measurable_snd hfb.measurableSet] at hh
      exact (mem_ae_iff_prob_eq_one (hfb.measurableSet.preimage measurable_snd)).mpr hh
    change ((Q : Measure (Heights 1 m × Heights 1 m)).map J) _ = 1
    rw [Measure.map_apply hJ order_closed.measurableSet]
    apply (mem_ae_iff_prob_eq_one (order_closed.measurableSet.preimage hJ)).mp
    have heo := (mem_ae_iff_prob_eq_one ((Set.to_countable _).measurableSet)).mpr ho
    filter_upwards [he₁, he₂, heo] with z hz₁ hz₂ hzo
    intro t
    exact rowInterpolants_order hz₁.1 hz₂.1 (fun i s => Fin.fin_one_eq_zero i ▸ hzo s)
      T hT 0 (bridgeUnitTime hT t)

private theorem deterministic_floor {m : ℕ} (a : ℤ) (e : Fin (m + 1) → Bool)
    (k : Fin (m + 2)) : a - (m + 1 : ℤ) - 1 < a + walkPosition e k.val := by
  have h (j : ℕ) (hj : j ≤ m + 1) : -(j : ℤ) ≤ walkPosition e j := by
    induction j with
    | zero => simp [walkPosition]
    | succ j ih =>
      rw [position_succ _ e j (by omega)]
      have := ih (by omega)
      push_cast
      split <;> omega
  have hbound := h k.val (by omega)
  omega

private theorem capped_word_image {m : ℕ} (a b : ℤ)
    (d g : Fin (m + 2) → ℤ) (ha : Even a) :
    let A := {z : Heights 1 m | Admissible univ d (fun _ => a) (fun _ => b)
      (fun t => (t.val : ℤ)) z ∧ ∀ t, z 0 t < g t}
    let W := {e : Fin (m + 1) → Bool | e ∈ walkBridgeCarrier (m + 1) (b - a) ∧
      ∀ t : Fin (m + 2), d t < a + walkPosition e t.val ∧ a + walkPosition e t.val < g t}
    (rowSteps · 0) '' A = W ∧ InjOn (rowSteps · 0) A := by
  intro A W
  let l : Fin 1 → ℤ := fun _ => a
  let r : Fin 1 → ℤ := fun _ => b
  let p : Fin (m + 2) → ℤ := fun t => t.val
  let E := admissibleEquivAvoidingWalkCarrier univ d l r p
  refine ⟨?_, ?_⟩
  · ext e
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz₁ : Admissible univ d l r p z := hz.1
      have he := (E ⟨z, hz₁⟩).property.1 0
      refine ⟨he, fun t => ?_⟩
      have hval := rowSteps_position hz₁ 0 t.val (by omega)
      rw [hz₁.1 0] at hval
      rw [← hval]
      exact ⟨hz₁.2.2.2.2.2 0 t (mem_univ _), hz.2 t⟩
    · intro he
      have he' : (fun _ : Fin 1 => e) ∈ avoidingWalkCarrier univ d l r p := by
        apply (avoidingWalkCarrier_full_mesh_iff d l r p (fun i t => ?_) _).mpr
        · exact ⟨fun _ => he.1, fun i j _ hij => by
            have hi := Fin.fin_one_eq_zero i
            have hj := Fin.fin_one_eq_zero j
            simp [hi, hj] at hij, fun _ t => (he.2 t).1⟩
        · obtain ⟨k, hk⟩ := ha
          change (a + (t.val : ℤ)) % 2 = (t.val : ℤ) % 2
          omega
      let z := E.symm ⟨fun _ => e, he'⟩
      have hz : rowSteps z.val 0 = e :=
        congrArg (fun q => q.val 0) (E.apply_symm_apply ⟨fun _ => e, he'⟩)
      refine ⟨z.val, ⟨z.property, fun t => ?_⟩, hz⟩
      have hval := rowSteps_position z.property 0 t.val (by omega)
      rw [z.property.1 0, hz] at hval
      exact hval.trans_lt (he.2 t).2
  · intro x hx y hy he
    have hrows : rowSteps x = rowSteps y := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact he
    exact congrArg Subtype.val (E.injective (Subtype.ext hrows :
      E ⟨x, hx.1⟩ = E ⟨y, hy.1⟩))

private theorem capped_word_floor_inactive {m : ℕ} (a : ℤ)
    (c g : Fin (m + 2) → ℤ) (e : Fin (m + 1) → Bool) :
    (∀ t : Fin (m + 2), min (a - (m + 1 : ℤ) - 1) (c t) < a + walkPosition e t.val ∧
      a + walkPosition e t.val < g t) ↔
      ∀ t : Fin (m + 2), a + walkPosition e t.val < g t := by
  constructor
  · exact fun h t => (h t).2
  · exact fun h t => ⟨(min_le_left _ _).trans_lt (deterministic_floor a e t), h t⟩

/-- The strict ceiling event in Corwin–Hammond Lemma 5.2 is open by applying
`isOpen_strict_wall` after height reflection. -/
theorem isOpen_strict_ceiling {J : Type*} [TopologicalSpace J] [CompactSpace J]
    (g : C(J, ℝ)) : IsOpen {p : C(J, ℝ) | ∀ t, p t < g t} := by
  convert (isOpen_strict_wall (-g)).preimage
    (continuous_id.neg : Continuous (fun p : C(J, ℝ) => -p)) using 1
  ext p
  change (∀ t, p t < g t) ↔ ∀ t, -g t < -p t
  exact forall_congr' fun _ => neg_lt_neg_iff.symm

private theorem capped_carriers_eq_endpoint_inter_preimage
    (T : ℝ) (hT : 0 < T) (m : ℕ) (a b : ℤ) (f g : ℝ → ℝ) :
    let S := (walkBridgeCarrier (m + 1) (b - a) : Set (Fin (m + 1) → Bool))
    let I := fun e => bridgeTimeChange hT (walkInterpolant T hT (m + 1) (Nat.succ_pos m)
      (Real.sqrt (T / (m + 1)) * (a : ℝ)) e)
    let F := bridgeTimeChange hT (barrierInterpolant T hT m f)
    let G := bridgeTimeChange hT (barrierInterpolant T hT m g)
    (S ∩ I ⁻¹' {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, p t < G t} =
      {e ∈ S | ∀ t : Fin (m + 2),
        min (a - (m + 1 : ℤ) - 1) (barrierSite T m t.val f) < a + walkPosition e t.val ∧
          a + walkPosition e t.val < barrierSite T m t.val g}) ∧
    (S ∩ I ⁻¹' {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, F t < p t ∧ p t < G t} =
      {e ∈ S | ∀ t : Fin (m + 2), barrierSite T m t.val f < a + walkPosition e t.val ∧
        a + walkPosition e t.val < barrierSite T m t.val g}) := by
  intro S I F G
  -- The strict path tests pull back to the full mesh, including its endpoints.
  have hf (e : Fin (m + 1) → Bool) :
      (∀ t, F t < I e t) ↔ ∀ k : Fin (m + 2),
        barrierSite T m k.val f < a + walkPosition e k.val := by
    have hclock := (unitTime_surjective hT).forall (p := fun t =>
      barrierInterpolant T hT m f t < walkInterpolant T hT (m + 1) (Nat.succ_pos m)
        (Real.sqrt (T / (m + 1)) * (a : ℝ)) e t)
    refine hclock.symm.trans ((barrierInterpolant_integer_order_iff T hT m f a e).symm.trans ?_)
    exact ⟨fun h k => h k.val (by omega), fun h k hk => h ⟨k, by omega⟩⟩
  have hg (e : Fin (m + 1) → Bool) :
      (∀ t, I e t < G t) ↔ ∀ k : Fin (m + 2),
        a + walkPosition e k.val < barrierSite T m k.val g := by
    have hclock := (unitTime_surjective hT).forall (p := fun t =>
      walkInterpolant T hT (m + 1) (Nat.succ_pos m)
        (Real.sqrt (T / (m + 1)) * (a : ℝ)) e t < barrierInterpolant T hT m g t)
    exact hclock.symm.trans (ceiling_interpolant_iff T hT m g a e).symm
  constructor
  · ext e
    change (e ∈ S ∧ _) ↔ (e ∈ S ∧ _)
    exact and_congr_right fun _ => (hg e).trans
      (capped_word_floor_inactive a (fun t => barrierSite T m t.val f)
        (fun t => barrierSite T m t.val g) e).symm
  · ext e
    change (e ∈ S ∧ ∀ t, F t < I e t ∧ I e t < G t) ↔ (e ∈ S ∧ _)
    simp only [forall_and, hf e, hg e]

private theorem map_uniform_capped_eq_cond {m : ℕ} (T : ℝ) (hT : 0 < T)
    (a b : ℤ) (d g : Fin (m + 2) → ℤ) (ha : Even a)
    (E : Set C(Icc (0 : ℝ) 1, ℝ)) (hE : MeasurableSet E) :
    let A := {z : Heights 1 m | Admissible univ d (fun _ => a) (fun _ => b)
      (fun t => (t.val : ℤ)) z ∧ ∀ t, z 0 t < g t}
    let S := (walkBridgeCarrier (m + 1) (b - a) : Set (Fin (m + 1) → Bool))
    let I := fun e => bridgeTimeChange hT (walkInterpolant T hT (m + 1) (Nat.succ_pos m)
      (Real.sqrt (T / (m + 1)) * (a : ℝ)) e)
    (rowSteps · 0) '' A = S ∩ I ⁻¹' E →
    (uniformOn A).map (fun z => bridgeTimeChange hT (rowInterpolants T hT z 0)) =
      cond ((uniformOn S).map I) E := by
  intro A S I hcarrier
  let J := fun z : Heights 1 m => bridgeTimeChange hT (rowInterpolants T hT z 0)
  have hfinite : {z : Heights 1 m | Admissible univ d (fun _ => a) (fun _ => b)
      (fun t => (t.val : ℤ)) z}.Finite :=
    finite_coe_iff.mp (finite_admissible univ d (fun _ => a) (fun _ => b) (fun t => (t.val : ℤ)))
  have hA : A.Finite := hfinite.subset fun _ hz => hz.1
  have hS : S.Finite := Set.toFinite _
  have hI : Measurable I := measurable_of_countable I
  -- Restrict the free uniform word law by the exact preimage, then interpolate.
  have hcond : cond (uniformOn S) (I ⁻¹' E) = uniformOn (S ∩ I ⁻¹' E) := by
    simp only [uniformOn]
    exact cond_cond_eq_cond_inter' hS.measurableSet (hE.preimage hI)
      (Measure.count_apply_lt_top.2 hS).ne
  rw [← map_cond_preimage _ I hI E hE, hcond, ← hcarrier,
    ← map_uniformOn_image A hA (rowSteps · 0) (capped_word_image a b d g ha).2,
    Measure.map_map hI (measurable_of_countable (rowSteps · 0))]
  -- Row interpolation and word interpolation agree on the uniform row carrier.
  apply Measure.map_congr
  have hmem : ∀ᵐ z ∂uniformOn A, z ∈ A := by
    rw [ae_iff, uniformOn_eq_zero_iff hA]
    exact inter_compl_self A
  filter_upwards [hmem] with z hz
  change J z = I (rowSteps z 0)
  have hstart : z 0 0 = a := hz.1.1 0
  simp only [J, I, rowInterpolants, hstart]

/-- Lean's rounded common-ceiling walk comparison for the first comparison in
Corwin–Hammond Lemma 5.2 (citing Lemma 2.6), adapting §6. It uses the accepted
finite coupling `exists_uniform_ordered_coupling_under_ceiling` and
`map_cond_preimage` to identify the literal normalized path restrictions. -/
theorem rounded_scalar_capped_coupling (T : ℝ) (hT : 0 < T) (m : ℕ)
    (a b : ℤ) (ha : Even a) (f g : ℝ → ℝ) :
    let μ := (walkBridgeInterpolantLaw T hT (m + 1) (Nat.succ_pos m)
      (Real.sqrt (T / (m + 1)) * (a : ℝ)) (b - a)).map (bridgeTimeChange hT)
    let F := bridgeTimeChange hT (barrierInterpolant T hT m f)
    let G := bridgeTimeChange hT (barrierInterpolant T hT m g)
    let E := {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, F t < p t ∧ p t < G t}
    let D := {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, p t < G t}
    0 < μ E →
    ∃ Q : ProbabilityMeasure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)),
      (Q.map Prod.fst : Measure C(Icc (0 : ℝ) 1, ℝ)) = cond μ D ∧
      (Q.map Prod.snd : Measure C(Icc (0 : ℝ) 1, ℝ)) = cond μ E ∧
      (Q : Measure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))) {z | ∀ t, z.1 t ≤ z.2 t} = 1 := by
  intro μ F G E D hp
  let c := fun t : Fin (m + 2) => barrierSite T m t.val f
  let d := fun t : Fin (m + 2) => min (a - (m + 1 : ℤ) - 1) (c t)
  let cap := fun t : Fin (m + 2) => barrierSite T m t.val g
  let S := (walkBridgeCarrier (m + 1) (b - a) : Set (Fin (m + 1) → Bool))
  let I := fun e => bridgeTimeChange hT (walkInterpolant T hT (m + 1) (Nat.succ_pos m)
    (Real.sqrt (T / (m + 1)) * (a : ℝ)) e)
  let A := fun wall => {z : Heights 1 m | Admissible univ wall (fun _ => a) (fun _ => b)
    (fun t => (t.val : ℤ)) z ∧ ∀ t, z 0 t < cap t}
  have hμ : μ = (uniformOn S).map I := by
    dsimp only [μ, walkBridgeInterpolantLaw]
    rw [Measure.map_map (continuous_bridgeTimeChange hT).measurable (measurable_of_countable _)]
    rfl
  have hD : MeasurableSet D := (isOpen_strict_ceiling G).measurableSet
  have hE : MeasurableSet E := by
    rw [show E = {p | ∀ t, F t < p t} ∩ {p | ∀ t, p t < G t} by
      ext p
      exact forall_and]
    exact ((isOpen_strict_wall F).inter (isOpen_strict_ceiling G)).measurableSet
  have hc := capped_carriers_eq_endpoint_inter_preimage T hT m a b f g
  have hd_image : (rowSteps · 0) '' A d = S ∩ I ⁻¹' D :=
    (capped_word_image a b d cap ha).1.trans hc.1.symm
  have hc_image : (rowSteps · 0) '' A c = S ∩ I ⁻¹' E :=
    (capped_word_image a b c cap ha).1.trans hc.2.symm
  -- Positive acceptance supplies an admissible capped row on this mesh.
  have hB : (A c).Nonempty := by
    rw [hμ, Measure.map_apply (measurable_of_countable I) hE] at hp
    have hne : (S ∩ I ⁻¹' E).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun he => hp.ne'
        ((uniformOn_eq_zero_iff (Set.toFinite S)).mpr he)
    rw [← hc_image] at hne
    exact hne.of_image
  -- Couple the height arrays using the same cap, then identify both interpolated laws.
  obtain ⟨Q, hQ₁, hQ₂, horder⟩ := capped_interpolated_coupling T hT d c cap
    (fun t => (t.val : ℤ)) (fun _ => a) (fun _ => b) (fun _ => min_le_right _ _) hB
  rw [hμ]
  exact ⟨Q, hQ₁.trans (map_uniform_capped_eq_cond T hT a b d cap ha D hD hd_image),
    hQ₂.trans (map_uniform_capped_eq_cond T hT a b c cap ha E hE hc_image), horder⟩

/-- The free bridges of the rounded scalar comparison converge on the feasible
mesh tail by `eventually_endpoint_cone`, `endpoint_displacement_parity` and
`tendsto_walkBridgeInterpolantLaw` (Corwin–Hammond §6). -/
theorem rounded_scalar_free_bridge_tendsto (T : ℝ) (hT : 0 < T) (a b : ℝ) :
    let l := fun m => endpointSite T m 0 a
    let r := fun m => endpointSite T m (m + 1) b
    let μ := fun m => (walkBridgeInterpolantLaw T hT (m + 1) (Nat.succ_pos m)
      (Real.sqrt (T / (m + 1)) * (l m : ℝ)) (r m - l m)).map (bridgeTimeChange hT)
    ∃ M : ℕ, ∃ Q : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ),
      (∀ k, (Q k : Measure _) = μ (k + M)) ∧
      Tendsto Q atTop (𝓝 ((brownianBridgeLaw hT a b standardWienerPathLaw :
        ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ)).map (bridgeTimeChange hT))) := by
  intro l r μ
  -- Cut off the meshes for which the endpoint displacement may be unreachable.
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_endpoint_cone T hT a b)
  let m := fun k : ℕ => k + M
  let z := fun k => r (m k) - l (m k)
  let x := fun k => Real.sqrt (T / (m k + 1)) * (l (m k) : ℝ)
  have hfeas (k : ℕ) : (walkBridgeCarrier (m k + 1) (z k)).Nonempty := by
    have he := endpoint_displacement_parity T (m k) a b
    change Even (z k - (m k + 1 : ℤ)) at he
    have he' : Even (((m k + 1 : ℕ) : ℤ) + z k) := by
      obtain ⟨j, hj⟩ := he
      refine ⟨j + (m k + 1 : ℤ), ?_⟩
      push_cast
      omega
    have hz := walkProbability_pos (by
      simpa only [Nat.cast_add, Nat.cast_one] using hM (m k) (Nat.le_add_left _ _)) he'
    rw [walkProbability] at hz
    apply Finset.card_pos.mp
    change 0 < (Finset.univ.filter (fun e => walkPosition e (m k + 1) = z k)).card
    by_contra hn
    rw [Nat.eq_zero_of_not_pos hn] at hz
    simp at hz
  let B (k : ℕ) : ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ) :=
    ⟨walkBridgeInterpolantLaw T hT (m k + 1) (Nat.succ_pos (m k)) (x k) (z k),
      walkBridgeInterpolantLaw_isProbabilityMeasure T hT _ _ _ _ (hfeas k)⟩
  refine ⟨M, fun k => (B k).map (bridgeTimeChange hT), fun _ => ?_, ?_⟩
  · simp only [B, m, μ, x, z, Nat.cast_add]
    rfl
  -- The two endpoint limits give the starting height and limiting displacement.
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat M
  have ha := (tendsto_endpointSite T hT (fun _ => 0) a).comp hm
  have hb := (tendsto_endpointSite T hT (fun k => k + 1) b).comp hm
  have hx : Tendsto x atTop (𝓝 a) := by
    simpa only [x, l, Function.comp_def, mul_comm] using ha
  have hz : Tendsto (fun k => (z k : ℝ) * Real.sqrt (T / ((m k + 1 : ℕ) : ℝ)))
      atTop (𝓝 (b - a)) := by
    simpa only [Function.comp_def, z, r, l, Int.cast_sub, Nat.cast_add, Nat.cast_one,
      sub_mul] using hb.sub ha
  have hB := tendsto_walkBridgeInterpolantLaw T hT (fun k => m k + 1)
    (fun k => Nat.succ_pos (m k)) z x a (b - a) hfeas ((tendsto_add_atTop_nat 1).comp hm) hx hz
  rw [add_sub_cancel] at hB
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous B _ hB
    (continuous_bridgeTimeChange hT)

/-- The rounded wall of Corwin–Hammond §6 converges in the uniform metric after
the same time change as the rounded bridge, by `barrierInterpolant_uniform`. -/
theorem rounded_scalar_wall_tendsto (T : ℝ) (hT : 0 < T) (f : C(Icc (0 : ℝ) T, ℝ)) :
    Tendsto (fun m => bridgeTimeChange hT
      (barrierInterpolant T hT m (f ∘ projIcc 0 T hT.le))) atTop
      (𝓝 (bridgeTimeChange hT f)) := by
  have hf := f.continuous.comp (continuous_projIcc (h := hT.le))
  apply (continuous_bridgeTimeChange hT).continuousAt.tendsto.comp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (barrierInterpolant_uniform T hT _ hf.continuousOn (ε / 2) (by positivity))
  refine ⟨N, fun m hm => ((ContinuousMap.dist_le (by positivity : 0 ≤ ε / 2)).2 ?_).trans_lt
    (by linarith)⟩
  intro t
  rw [Real.dist_eq]
  simpa only [Function.comp_apply, projIcc_val] using (hN m hm t).le

/-- The inverse of `bridgeUnitTime` carries the conditioned marginals and the
pointwise order of Corwin–Hammond Lemma 5.2 back to physical time, using
`map_cond_preimage` for both events. -/
theorem scalar_ordered_coupling_of_unit_time {L R : ℝ} (hLR : L < R)
    (μ : Measure C(Icc L R, ℝ)) (A B : Set C(Icc (0 : ℝ) 1, ℝ))
    (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (Q : ProbabilityMeasure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)))
    (h₁ : (Q.map Prod.fst : Measure C(Icc (0 : ℝ) 1, ℝ)) =
      ProbabilityTheory.cond (μ.map (bridgeTimeChange hLR)) B)
    (h₂ : (Q.map Prod.snd : Measure C(Icc (0 : ℝ) 1, ℝ)) =
      ProbabilityTheory.cond (μ.map (bridgeTimeChange hLR)) A)
    (ho : (Q : Measure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))) {z | ∀ t, z.1 t ≤ z.2 t} = 1) :
    ∃ Q' : ProbabilityMeasure (C(Icc L R, ℝ) × C(Icc L R, ℝ)),
      (Q'.map Prod.fst : Measure _) = ProbabilityTheory.cond μ (bridgeTimeChange hLR ⁻¹' B) ∧
      (Q'.map Prod.snd : Measure _) = ProbabilityTheory.cond μ (bridgeTimeChange hLR ⁻¹' A) ∧
      (Q' : Measure (C(Icc L R, ℝ) × C(Icc L R, ℝ))) {z | ∀ t, z.1 t ≤ z.2 t} = 1 := by
  let U := bridgeTimeChange hLR
  have hUm := (continuous_bridgeTimeChange hLR).measurable
  -- Read both coupled paths back along the inverse clock on the requested interval.
  let τ : C(Icc L R, Icc (0 : ℝ) 1) := ⟨fun t => ⟨(t.val - L) / (R - L),
    div_nonneg (sub_nonneg.mpr t.2.1) (sub_nonneg.mpr hLR.le),
    (div_le_one (sub_pos.mpr hLR)).mpr (sub_le_sub_right t.2.2 L)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  let back := fun q : C(Icc (0 : ℝ) 1, ℝ) => q.comp τ
  have hback : Measurable back := (ContinuousMap.continuous_precomp τ).measurable
  have hinv : back ∘ U = id := by
    funext q
    ext t
    change q (bridgeUnitTime hLR (τ t)) = q t
    congr 1
    apply Subtype.ext
    change L + (R - L) * ((t.val - L) / (R - L)) = t.val
    field_simp [sub_ne_zero.mpr hLR.ne']
    ring
  have hcond (S : Set C(Icc (0 : ℝ) 1, ℝ)) (hS : MeasurableSet S) :
      (ProbabilityTheory.cond (μ.map U) S).map back =
        ProbabilityTheory.cond μ (U ⁻¹' S) := by
    rw [← map_cond_preimage μ U hUm S hS, Measure.map_map hback hUm, hinv, Measure.map_id]
  let H := fun z : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) => (back z.1, back z.2)
  have hH : Measurable H := (hback.comp measurable_fst).prodMk (hback.comp measurable_snd)
  refine ⟨Q.map H, ?_, ?_, ?_⟩
  · change ((Q : Measure _).map H).map Prod.fst = _
    rw [Measure.map_map measurable_fst hH, show Prod.fst ∘ H = back ∘ Prod.fst by rfl,
      ← Measure.map_map hback measurable_fst]
    change ((Q.map Prod.fst : Measure _).map back) = _
    rw [h₁, hcond B hBm]
  · change ((Q : Measure _).map H).map Prod.snd = _
    rw [Measure.map_map measurable_snd hH, show Prod.snd ∘ H = back ∘ Prod.snd by rfl,
      ← Measure.map_map hback measurable_snd]
    change ((Q.map Prod.snd : Measure _).map back) = _
    rw [h₂, hcond A hAm]
  · change ((Q : Measure _).map H) _ = 1
    rw [Measure.map_apply hH order_closed.measurableSet]
    apply le_antisymm prob_le_one
    rw [← ho]
    exact measure_mono fun _ hz t => hz (τ t)

end PathLaws.DL
