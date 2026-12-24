/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Clusters.Uniform
public import LeanPool.OrdinaryChowla.Lift.Failures
public import LeanPool.OrdinaryChowla.Lift.Spread
public import LeanPool.OrdinaryChowla.Paths.Stage

/-! # Keeping the total integer multiplier through the lifting process -/

@[expose] public section

/-! ## Simultaneous transport and regularity over all radii -/

section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Clusters.Frame
noncomputable section

variable {α : Type*} {F : Frame α} {E G : Edges α} {σ θ ξ : ℝ} {r i : ℕ}

/-- Initial cluster radius obtained by enlarging one tenth. -/
def baseRadius (F : Frame α) := F.grow (1 / 10)

/-- The terminal radius bounds every constant used through a lifting round. -/
structure Sized (F : Frame α) (σ θ : ℝ) : Prop where
  ready : F.Ready (baseRadius F) σ θ
  packing : (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N ^ ((9 : ℝ) / 10)
  movement : 2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) ≤ F.N ^ ((9 : ℝ) / 10)

theorem Sized.lift (h : Sized F σ θ) (hr : r ∈ F.P) (ψ : α → ℝ) :
    Sized (F.lifted r hr ψ) σ θ := by
  refine ⟨h.ready.lift hr ψ, ?_, ?_⟩
  · change ((F.lifted r hr ψ).packConst ((F.lifted r hr ψ).radii (baseRadius F) 11) : ℝ) ≤ _
    rw [lifted_radii]
    exact h.packing
  · change 2 * (moveConst ((F.lifted r hr ψ).outer
      ((F.lifted r hr ψ).radii (baseRadius F) 11)) : ℝ) ≤ _
    rw [lifted_radii]
    exact h.movement

theorem Sized.pack (h : Sized F σ θ) :
    (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N ^ ((96 : ℝ) / 100) :=
  h.packing.trans (Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num))

theorem Sized.small (h : Sized F σ θ) : F.Small (1 / 10) := by
  have hc := h.ready.nonneg
  have hle : 1 / 10 ≤ F.radii (baseRadius F) 11 := h.ready.hC.trans (F.radii_ge hc 11)
  have h0 : 0 ≤ F.radii (baseRadius F) 11 := hc.trans (F.radii_ge hc 11)
  exact F.small_mono ((hle.trans (F.le_outer h0)).trans (F.le_grow (h0.trans (F.le_outer h0))))
    h.ready.hsmall

theorem Sized.pack_error (h : Sized F σ θ) :
    (F.packConst (F.radii (baseRadius F) 11) : ℝ) * F.N ^ ((4 : ℝ) / 100) ≤ F.weak * F.N := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.packing (Real.rpow_nonneg hp.le _)).trans
  unfold Frame.weak
  rw [← Real.rpow_add hp, show F.N ^ ((-1 : ℝ) / 10000) * F.N =
    F.N ^ ((-1 : ℝ) / 10000 + 1) by rw [Real.rpow_add hp, Real.rpow_one]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

theorem Sized.movement_error (h : Sized F σ θ) :
    2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) * F.N ^ ((105 : ℝ) / 100) ≤
      F.weak * F.N ^ 2 := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.movement (Real.rpow_nonneg hp.le _)).trans
  unfold Frame.weak
  rw [← Real.rpow_add hp, show F.N ^ ((-1 : ℝ) / 10000) * F.N ^ 2 =
    F.N ^ ((-1 : ℝ) / 10000 + 2) by rw [Real.rpow_add hp, Real.rpow_two]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem Sized.exception_sum (h : Sized F σ θ) (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∑ r ∈ F.P, ((F.exceptional (F.outer (F.radii (baseRadius F) i)) r F.cutoff).card : ℝ) ≤
      ξ * Fintype.card α * F.N ^ 3 := by
  classical
  calc
    _ ≤ ∑ _ ∈ F.P, (ξ * F.N ^ 2 * Fintype.card α) := by
      refine sum_le_sum fun r hr => (h.ready.exceptions hr (show i ≤ 11 by omega)).trans ?_
      rw [mul_right_comm _ (Fintype.card α : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (h.movement_error.trans (mul_le_mul_of_nonneg_right hξ (sq_nonneg _))) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; unfold Frame.N; ring

omit [DecidableEq α] in
theorem Sized.regular_set (h : Sized F σ θ) :
    ∃ B : ℕ → Finset α,
      (∀ r, ∀ x ∉ B r, F.Regular (F.radii (baseRadius F) 11) F.threshold (x, r)) ∧
      ∑ r ∈ F.P, ((B r).card : ℝ) ≤ F.weak * Fintype.card α * F.N := by
  classical
  obtain ⟨_, bad, _, _, hr, _, hb⟩ := h.ready.cover h.pack (i := 11) le_rfl
  let B := fun r => univ.filter fun x => (x, r) ∈ bad
  refine ⟨B, fun r x hx => hr _ (fun hz => hx (mem_filter.mpr ⟨mem_univ _, hz⟩)), ?_⟩
  have hle : ∑ r ∈ F.P, (B r).card ≤ bad.card := by
    calc
      _ ≤ ∑ r ∈ F.P, (bad.filter (fun z => z.2 = r)).card := by
        refine sum_le_sum fun r _ => card_le_card_of_injOn (fun x => (x, r)) ?_ ?_
        · exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
        · exact (Prod.mk_left_injective r).injOn
      _ ≤ _ := by
        rw [sum_card_fiberwise_eq_card_filter _ _ Prod.snd]
        exact card_filter_le _ _
  have hle' : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ bad.card := by exact_mod_cast hle
  apply (hle'.trans hb).trans
  rw [mul_right_comm _ (Fintype.card α : ℝ), mul_right_comm F.weak]
  exact mul_le_mul_of_nonneg_right h.pack_error (Nat.cast_nonneg _)

theorem Sized.one_gate (h : Sized F σ θ) (he : F.Respects E)
    (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ E' ≤ remove E (D r), ∀ V, F.Gate E E' V r ξ (F.radii (baseRadius F) i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 4 * ξ * Fintype.card α * F.N ^ 3 := by
  obtain ⟨K, _, hc, _, _, hk, _⟩ := h.ready.cover h.pack (i := i) (by omega)
  let A := fun r => F.exceptional (F.outer (F.radii (baseRadius F) i)) r F.cutoff
  let B := failed E F.P K ξ
  refine ⟨fun r => A r ∪ B r, ?_, ?_⟩
  · intro r E' hle V
    refine ⟨K, hc, ?_⟩
    intro x y p q _ _ hp
    obtain ⟨hpq, hn, _⟩ := mem_remove.mp (hle x y hp)
    exact ⟨hpq, fun h => hn (mem_union_left _ h),
      useful_of_not_failed (F.labelling he) hpq (fun h => hn (mem_union_right _ h))⟩
  calc
    _ ≤ ∑ r ∈ F.P, (((A r).card : ℝ) + (B r).card) :=
      sum_le_sum fun r _ => by exact_mod_cast card_union_le (A r) (B r)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add (h.exception_sum hi hξ)
        (failed_count (F.labelling he) (h.ready.weak_pos.le.trans hξ) K hk)).trans
        (le_of_eq (by unfold Frame.N; ring))

theorem Sized.all_gates (h : Sized F σ θ) (he : F.Respects E) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ i ≤ 10, ∀ V, F.Gate E (remove E (D r)) V r ξ (F.radii (baseRadius F) i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 44 * ξ * Fintype.card α * F.N ^ 3 := by
  choose D hg hs using fun i : Fin 11 => h.one_gate he (i := i.val) (by omega) hξ
  let T := fun r => univ.biUnion (fun i => D i r)
  refine ⟨T, ?_, ?_⟩
  · intro r i hi
    let j : Fin 11 := ⟨i, by omega⟩
    apply hg j r
    rintro x y ⟨p, q⟩ hp
    obtain ⟨h1, h2, h3⟩ := mem_remove.mp hp
    have sub : D j r ⊆ T r := subset_biUnion_of_mem (fun k => D k r) (mem_univ j)
    exact mem_remove.mpr ⟨h1, fun h => h2 (sub h), fun h => h3 (sub h)⟩
  calc
    _ ≤ ∑ i : Fin 11, ∑ r ∈ F.P, ((D i r).card : ℝ) :=
      sum_biUnion_card F.P univ (fun r i => D i r)
    _ ≤ ∑ _ : Fin 11, 4 * ξ * Fintype.card α * F.N ^ 3 := sum_le_sum fun i _ => hs i
    _ = _ := by simp; ring

end
end Chowla.Lift

end

/-! ## A single scalar frequency lift -/

section

namespace Chowla.Lift

open Finset Chowla.Paths Chowla.Clusters
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : Frame α} {E : Edges α} {σ θ a Y t d β C ε : ℝ}
  {U W : Finset α} {V : ℕ → Finset α}

theorem Sized.choice (h : Sized F σ θ) (he : F.Respects E)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (ha : 0 < a)
    (hA : a * F.N ≤ (available F U σ Y).card) :
    ∃ (r : ℕ) (Ds Dw : Finset (Arc α)) (B : Finset α),
      r ∈ available F U σ Y ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Ds) V r θ (F.radii (baseRadius F) i)) ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Dw) V r F.weak (F.radii (baseRadius F) i)) ∧
      (∀ x ∉ B, F.Regular (F.radii (baseRadius F) 11) F.threshold (x, r)) ∧
      2 * (Ds.card : ℝ) ≤ (600 * θ / a) * (Y * F.N ^ 2) ∧
      2 * (Dw.card : ℝ) ≤ (600 * F.weak / a) * (Y * F.N ^ 2) ∧
      2 * (B.card : ℝ) ≤ (600 * F.weak / a) * Y := by
  obtain ⟨Ds, hs, hs'⟩ := h.all_gates he h.ready.hθ
  obtain ⟨Dw, hw, hw'⟩ := h.all_gates he le_rfl
  obtain ⟨B, hb, hb'⟩ := h.regular_set
  have ht := h.ready.theta_pos
  have hw0 := h.ready.weak_pos
  have hN := h.ready.pos
  have hA' : available F U σ Y ⊆ F.P := filter_subset _ _
  have hbb : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ 50 * F.weak * Fintype.card α * F.N := by
    exact hb'.trans (by
      rw [mul_assoc (50 : ℝ), mul_assoc (50 : ℝ)]
      exact le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨r, hr, h1, h2, h3⟩ := choose_label Ds Dw B hA' ha hN ht hw0
    (by norm_num : (0 : ℝ) ≤ 50) hY hA
    (hs'.trans (by gcongr; norm_num)) (hw'.trans (by gcongr; norm_num)) hbb
  norm_num only [show (12 : ℝ) * 50=600 by norm_num] at h1 h2 h3
  exact ⟨r, Ds r, Dw r, B r, hr, hs r, hw r, hb r, h1, h2, h3⟩

/-- Lift at one of the primes. A small exceptional set of irregular vertices
is deleted at the end of the round. Regularity is used only when choosing
the final roots, so the starting set may include irregular vertices. -/
theorem Sized.single (h : Sized F σ θ) (he : F.Respects E) (hsym : Balanced E)
    (hpos : Positions E F.X F.P Y F.Q)
    (hd : Design (1 / Y) (kernel Y F.P E) U W V t d σ β)
    (hmaj : Majorant (1 / Y) C ε (kernel Y F.P E))
    (hσ : C * σ ≤ t / 2) (hsmall : 24 * σ ≤ t ^ 3) (hlarge : 8 ≤ t ^ 3 * F.N)
    (hs : 600 * θ / (t ^ 3 / 4) < β / 4) (hw : ε ≤ 600 * F.weak / (t ^ 3 / 4)) :
    ∃ (H : Edges α), H ≤ E ∧ Balanced H ∧
      countEdges E univ univ - countEdges H univ univ ≤
        (2 + 20 * (2 / d) ^ 6) * (600 * F.weak / (t ^ 3 / 4)) * (Y * F.N ^ 2) ∧
      ∃ (r : ℕ) (hr : r ∈ F.P) (ψ : α → ℝ),
        (∀ x, Near ((r : ℝ) ^ F.d * ψ x - F.φ x) 0) ∧ (F.lifted r hr ψ).Respects H := by
  classical
  have hY := hpos.ypos
  have hN := h.ready.pos
  have hP : 0 < F.P.card := Nat.cast_pos.mp hN
  have hY' : (Fintype.card α : ℝ) ≤ 2 * Y := by simpa using hpos.card_bound univ
  have ht := hd.dpos.trans_le hd.small
  have hdeg (u) (hu : u ∈ U) : t * F.N ^ 2 ≤ (row E W u).card := by
    have h' := hd.toRight u hu
    rwa [kernel_degree hY, le_div_iff₀ (by positivity)] at h'
  have hs0 := h.ready.weak_pos.le.trans h.ready.hσ
  have hav := many_starts F he h.small hY' hY hN hs0 ht.le ((mass_ge hY).mp hd.left)
    W hdeg hsmall hlarge
  obtain ⟨r, Ds, Dw, B, hr, hgs, hgw, hreg, h1, h2, h3⟩ := h.choice he hY' (by positivity) hav
  obtain ⟨hr, hseed⟩ := mem_filter.mp hr
  have hseed' : σ * Y ≤ (seeds F U σ r).card := by
    linarith only [hseed, mul_nonneg hs0 hY.le]
  have hsub : seeds F U σ r ⊆ U := filter_subset _ _
  have h1' := h1.trans_lt (mul_lt_mul_of_pos_right hs (show 0 < Y * F.N ^ 2 by positivity))
  obtain ⟨H, Z, hH, hHb, hZ, hB, hz, hcost, hpath⟩ := spread_labels hpos hsym hP hd hmaj hsub hseed'
    Ds Dw B hw hσ h1' h2 h3
  refine ⟨H, hH.trans (remove_le _ _), hHb, hcost, r, hr, ?_⟩
  apply F.respects_lift h.ready he hr (hgw 10 le_rfl (V 4)) hZ
    (fun x hx => hreg x (hB x hx))
  · intro x hx
    exact F.propagate h.ready he (fun i hi => hgs i (by omega) (V 4))
      (fun i hi => hgw (4 + i) (by omega) (V 4))
      (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
      (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
      (fun _ hy => (mem_filter.mp hy).2) (hpath x hx)
  intro x y p q hp
  have hv := hz hp
  exact ⟨hv.1, hv.2, hH x y hp⟩

end
end Chowla.Lift

end

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Paths
noncomputable section

variable {α : Type*} {F : Frame α} {E G : Edges α} {σ θ H Y Q t d β C : ℝ}
  {X φ : α → ℝ} {P : Finset ℕ} {k n : ℕ}

/-- Cluster frame with the given length, primes, positions and phases. -/
def frame (h : Positions E X P Y Q) (k : ℕ) (hH : 0 < H) (φ : α → ℝ) : Frame α :=
  ⟨k, Q, H, P, X, φ, h.hQ, hH, h.primes, h.band, h.sep⟩

theorem frame_respects (h : Positions E X P Y Q) (hH : 0 < H)
    (hφ : Phase E φ k (1 / (10 * H))) : (frame h k hH φ).Respects E := by
  intro x y p q hp
  refine ⟨(h.labels hp).1, (h.labels hp).2, ?_, ?_⟩
  · exact (h.loc hp).trans (le_of_eq (show Q / 10 = 1 / 10 * Q by ring))
  exact (hφ hp).mono (le_of_eq (show 1 / (10 * H) = 1 / 10 / H by ring))

/-- Update the length and phase data while retaining the original positions and primes. -/
def shifted (F : Frame α) (H : ℝ) (hH : 0 < H) (ψ : α → ℝ) : Frame α :=
  { F with H := H, hH := hH, φ := ψ }

/-- The lift multiplier is carried integrally. Only a lower bound for its
growth and exact equality modulo one are needed after the last round. -/
def Progress (F : Frame α) (σ θ : ℝ) (n : ℕ) (E : Edges α) : Prop :=
  ∃ (m : ℕ) (H : ℝ) (hH : 0 < H) (ψ : α → ℝ),
    F.Q ^ n ≤ m ∧ H = m * F.H ∧ (∀ x, Near (m * ψ x - F.φ x) 0) ∧
    Sized (shifted F H hH ψ) σ θ ∧ (shifted F H hH ψ).Respects E

theorem Progress.initial (h : Sized F σ θ) (he : F.Respects E) : Progress F σ θ 0 E := by
  refine ⟨1, F.H, F.hH, F.φ, by simp, by simp, ?_, h, he⟩
  exact fun x => Near.of_abs (by simp)

theorem Progress.sub (h : Progress F σ θ n E) (hle : G ≤ E) : Progress F σ θ n G := by
  obtain ⟨m, H, hH, ψ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨m, H, hH, ψ, h1, h2, h3, h4, fun {x y _ _} hp => h5 (hle x y hp)⟩

theorem Progress.final (h : Progress F σ θ n E) :
    ∃ (m : ℕ) (ψ : α → ℝ), F.Q ^ n ≤ m ∧ (∀ x, Near (m * ψ x - F.φ x) 0) ∧
      Phase E ψ F.d (1 / (10 * (m * F.H))) := by
  obtain ⟨m, H, hH, ψ, h1, h2, h3, _, h5⟩ := h
  refine ⟨m, ψ, h1, h3, ?_⟩
  intro x y p q hp
  exact (h5 hp).2.2.2.mono (le_of_eq (show 1 / 10 / H = 1 / (10 * (m * F.H)) by rw [h2]; ring))

theorem progress_lift {m r : ℕ} {ψ ψ' : α → ℝ}
    (hd : 0 < F.d) (hH : 0 < H)
    (h₁ : F.Q ^ n ≤ m) (h₂ : H = m * F.H) (h₃ : ∀ x, Near (m * ψ x - F.φ x) 0)
    (hs : Sized (shifted F H hH ψ) σ θ)
    (hr : r ∈ F.P) (hp : ∀ x, Near ((r : ℝ) ^ F.d * ψ' x - ψ x) 0)
    (he : ((shifted F H hH ψ).lifted r hr ψ').Respects E) :
    Progress F σ θ (n + 1) E := by
  have hQ := F.Qpos
  have hpow : F.Q ≤ (r : ℝ) ^ F.d := (F.band _ hr).1.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (F.hQ.trans (F.band _ hr).1)
      (show 1 ≤ F.d from hd))
  refine ⟨m * r ^ F.d, (r : ℝ) ^ F.d * H, mul_pos (hQ.trans_le hpow) hH, ψ', ?_, ?_, ?_,
    hs.lift hr ψ', he⟩
  · rw [Nat.cast_mul, Nat.cast_pow, pow_succ]
    exact mul_le_mul h₁ hpow hQ.le (Nat.cast_nonneg _)
  · rw [h₂, Nat.cast_mul, Nat.cast_pow]
    ring
  intro x
  have h := ((hp x).nat_mul m).add (h₃ x)
  rw [mul_zero, zero_add, mul_sub, sub_add_sub_cancel, ← mul_assoc] at h
  simpa only [Nat.cast_mul, Nat.cast_pow] using h

/-- Lower bound on the supply of points for a strong step. -/
def supply (t β : ℝ) := (t ^ 3 / 4) * β / 3000

/-- Stage inequalities specialized to the losses of one lifting round. -/
def Round (N t d σ β : ℝ) : Prop :=
  StageParams N t d σ (t ^ 3 / 4) (supply t β)
    (N ^ (-(1 : ℝ) / 10000)) (600 * N ^ (-(1 : ℝ) / 10000) / (t ^ 3 / 4))

theorem strong_gap (ht : 0 < t) (hβ : 0 < β) : 600 * supply t β / (t ^ 3 / 4) < β / 4 := by
  rw [show 600 * supply t β / (t ^ 3 / 4) = β / 5 by unfold supply; field_simp; norm_num]
  linarith

theorem Progress.advance [Fintype α] [DecidableEq α]
    {U W : Finset α} {V : ℕ → Finset α}
    (hp : Progress F σ (supply t β) n E) (hk : 0 < F.d)
    (hsym : Balanced E) (hpos : Positions E F.X F.P Y F.Q)
    (hd : Design (1 / Y) (kernel Y F.P E) U W V t d σ β) (hβ : 0 < β)
    (hmaj : Majorant (1 / Y) C (spectralError F.N) (kernel Y F.P E))
    (hσ : C * σ ≤ t / 2) (hround : Round F.N t d σ β) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧
      countEdges E univ univ - countEdges G univ univ ≤ stageLoss F.N * (Y * F.N ^ 2) ∧
      Progress F σ (supply t β) (n + 1) G := by
  obtain ⟨m, H, hH, ψ, h1, h2, h3, hs, he⟩ := hp
  unfold Round at hround
  obtain ⟨G, hG, hb, hl, r, hr, ψ', hψ', he'⟩ := hs.single he hsym hpos hd hmaj hσ
    hround.small hround.large (strong_gap (hd.dpos.trans_le hd.small) hβ) hround.major
  exact ⟨G, hG, hb, hl.trans (mul_le_mul_of_nonneg_right hround.loss
    (mul_nonneg hpos.ypos.le (sq_nonneg _))), progress_lift hk hH h1 h2 h3 hs hr hψ' he'⟩

end
end Chowla.Lift
