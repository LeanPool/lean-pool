/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call11StoppedHeights
public import LeanPool.C173.C173Call11PrefixExact
public import LeanPool.C173.C173Call12NativeQV
public import Mathlib.Topology.Semicontinuity.Basic

/-! Bind the native centered quadratic variation to the literal radius stop. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace C173

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
variable {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

/-- The first physical radius exit within the window, stopped at its endpoint. -/
def radiusStop (path : GibbsQuarticPath P K g h T) (R τ : ℝ) (w : Ω) : ℝ :=
  sInf (insert τ (Icc 0 τ ∩ {s | R ≤ ‖path.state s w‖}))

/-- On a continuous path, the actual left-endpoint information records exactly
whether the first radius exit has yet occurred. -/
theorem alive_iff_before_radiusStop (path : GibbsQuarticPath P K g h T)
    {R τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc (0 : ℝ) τ) {w : Ω}
    (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ)) :
    w ∈ Call11.alive path R τ t ht.1 ↔ t < radiusStop path R τ w := by
  let S := insert τ (Icc 0 τ ∩ {s | R ≤ ‖path.state s w‖})
  have hcomp : IsCompact S := by
    have hs : IsCompact (Icc 0 τ ∩ (fun s ↦ ‖path.state s w‖) ⁻¹' Ici R) :=
      hc.norm.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc R
    exact hs.insert τ
  have hne : S.Nonempty := ⟨τ, mem_insert _ _⟩
  have hmin : sInf S ∈ S := hcomp.sInf_mem hne
  have hb : BddBelow S := ⟨0, fun s hs ↦ by
    rcases mem_insert_iff.mp hs with rfl | hmem
    · exact hτ
    · exact hmem.1.1⟩
  have hsubset : Icc (0 : ℝ) t ⊆ Icc 0 τ := Icc_subset_Icc_right ht.2
  rw [Call11.mem_alive_iff_prefix path ht.1 (hc.mono hsubset)]
  change (_ ∧ _) ↔ t < sInf S
  constructor
  · rintro ⟨hlt, hsafe⟩
    by_contra! htoo
    rcases mem_insert_iff.mp hmin with hEnd | hHit
    · exact (not_le_of_gt hlt) (hEnd ▸ htoo)
    · exact (not_le_of_gt (hsafe _ ⟨hHit.1.1, htoo⟩)) hHit.2
  · intro hlt
    refine ⟨hlt.trans_le (csInf_le hb (mem_insert _ _)), ?_⟩
    intro u hu
    by_contra! hbad
    have hmem : u ∈ S := mem_insert_of_mem _ ⟨hsubset hu, hbad⟩
    exact (not_le_of_gt (lt_of_le_of_lt hu.2 hlt)) (csInf_le hb hmem)

/-- The radius stop lies in the physical window, also on exceptional paths. -/
theorem radiusStop_mem_Icc (path : GibbsQuarticPath P K g h T)
    {R τ : ℝ} (hτ : 0 ≤ τ) (w : Ω) : radiusStop path R τ w ∈ Icc (0 : ℝ) τ := by
  let S := insert τ (Icc 0 τ ∩ {s | R ≤ ‖path.state s w‖})
  have hτmem : τ ∈ S := mem_insert _ _
  have hbelow : ∀ s ∈ S, 0 ≤ s := by
    intro s hs
    rcases mem_insert_iff.mp hs with rfl | hs
    · exact hτ
    · exact hs.1.1
  exact ⟨le_csInf ⟨τ, hτmem⟩ hbelow, csInf_le ⟨0, hbelow⟩ hτmem⟩

/-- The active cells are an initial prefix. Its right endpoint reaches the
actual stop, with overshoot bounded by the physical mesh. -/
theorem radius_stop_grid_prefix (path : GibbsQuarticPath P K g h T)
    {R τ δ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (w : Ω)
    (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ))
    {n : ℕ} {t : ℕ → ℝ≥0} (ht : Monotone t) (h0 : (t 0 : ℝ) = 0) (hend : (t n : ℝ) = τ)
    (hmesh : ∀ j < n, (t (j + 1) : ℝ) - t j ≤ δ) :
    ∃ k ≤ n, (∀ j ≤ n,
      w ∈ Call11.alive path R τ (t j) (t j).coe_nonneg ↔ j < k) ∧
      radiusStop path R τ w ≤ (t k : ℝ) ∧ (t k : ℝ) - radiusStop path R τ w ≤ δ := by
  let stop := radiusStop path R τ w
  have hb := radiusStop_mem_Icc path hτ (R := R) w
  let active := fun j : ℕ ↦ (t j : ℝ) < stop
  have hback (i j : ℕ) (hij : i ≤ j) (hj : active j) : active i :=
    lt_of_le_of_lt (by exact_mod_cast ht hij) hj
  have hterminal : ¬ active n := by
    change ¬ (t n : ℝ) < stop
    rw [hend]
    exact not_lt_of_ge hb.2
  obtain ⟨k, hk, hcut⟩ := Call11.strict_active_cutoff active hback n hterminal
  have hreach : stop ≤ (t k : ℝ) :=
    le_of_not_gt (fun hbad ↦ (Nat.lt_irrefl k) ((hcut k).1 hbad))
  refine ⟨k, hk, ?_, hreach, ?_⟩
  · intro j hj
    have hjt : (t j : ℝ) ∈ Icc 0 τ := ⟨(t j).coe_nonneg, by
      rw [← hend]
      exact_mod_cast ht hj⟩
    exact (alive_iff_before_radiusStop path hτ hjt hc).trans (hcut j)
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [h0]
      linarith only [hb.1, hδ]
    · have hp : k - 1 < k := by omega
      have hprev : (t (k - 1) : ℝ) < stop := (hcut (k - 1)).2 hp
      have hle := hmesh (k - 1) (lt_of_lt_of_le hp hk)
      rw [show k - 1 + 1 = k by omega] at hle
      linarith only [hprev, hle]

/-- The coefficient multiplying the Brownian centered square at a physical left endpoint. -/
def stoppedQuadraticWeight (path : GibbsQuarticPath P K g h T)
    (R τ t : ℝ) (ht : 0 ≤ t) (i : ι) (w : Ω) : ℝ := by
  classical
  exact if w ∈ Call11.alive path R τ t ht then (path.state t w i) ^ 2 else 0

theorem stoppedQuadraticWeight_measurable (path : GibbsQuarticPath P K g h T)
    {R τ t : ℝ} (ht : 0 ≤ t) (i : ι) :
    Measurable[path.past t] (stoppedQuadraticWeight path R τ t ht i) := by
  classical
  have hstate := path.adapted t ht
  have halive := Call11.measurable_alive path (R := R) (τ := τ) ht
  let _ : MeasurableSpace Ω := path.past t
  exact (((measurable_pi_apply i).comp hstate).pow_const 2).piecewise halive measurable_const

theorem stoppedQuadraticWeight_bound (path : GibbsQuarticPath P K g h T)
    {R τ t : ℝ} (ht : 0 ≤ t) (i : ι) (w : Ω) :
    |stoppedQuadraticWeight path R τ t ht i w| ≤ R ^ 2 := by
  classical
  by_cases hw : w ∈ Call11.alive path R τ t ht
  · have hb : ‖path.state t w‖ ≤ R := by
      unfold Call11.alive at hw
      split at hw
      · obtain ⟨m, hm⟩ := mem_iUnion.mp hw
        exact hm.1.trans (sub_le_self _ (by positivity))
      · simp at hw
    have hxi : |path.state t w i| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (path.state t w) i).trans hb
    simp only [stoppedQuadraticWeight, ite_eq_left hw, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hxi 2
  · simp [stoppedQuadraticWeight, hw, sq_nonneg]

/-- The actual stopped weighted centered Brownian term vanishes in measure
for shrinking deterministic grids on the window. -/
theorem stopped_native_qv_tendsto (path : GibbsQuarticPath P K g h T)
    (hT : 0 < T) (i : ι) {A : Type*} {l : Filter A}
    {n : A → ℕ} {t : A → ℕ → ℝ≥0} {R τ : ℝ} {δ : A → ℝ}
    (hR : 0 ≤ R) (ht : ∀ a, MonotoneOn (t a) (Iic (n a)))
    (hτ : ∀ a, (t a (n a) : ℝ) - t a 0 ≤ τ)
    (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun a ↦ Call12.rawQV path i (t a)
      (fun j ↦ stoppedQuadraticWeight path R τ (t a j) (t a j).coe_nonneg i) (n a))
      l (fun _ ↦ 0) := by
  refine Call12.native_weighted_qv_tendsto path hT i (pow_nonneg hR 2) ht
    (fun a j _ ↦ stoppedQuadraticWeight_measurable path (t a j).coe_nonneg i)
    (fun a j _ ↦ Eventually.of_forall
      (stoppedQuadraticWeight_bound path (t a j).coe_nonneg i)) hτ hδ hm hlim

end C173
