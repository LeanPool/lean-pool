/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbG
public import LeanPool.MandelbrotLocalConnectivity.ParaJE
public import LeanPool.MandelbrotLocalConnectivity.ModelFactsA

/-!
# Empty interior of the filled Julia set, II: wandering components and their coefficients

Paper proof: `notes-review/PartB-proof-2.md`, Lemma 3, steps 1 to 3.
* `cp_sub_Kf`: a component of the interior of the filled Julia set that meets a little filled
  Julia set lies in it;
* `wander`: for a parameter in small copies of arbitrarily large period (and not the root of these
  copies) all components of the interior wander;
* `spread`: a component that wanders, with an orbit that avoids `0`, carries invariant Beltrami
  coefficients that are any constant on a given disk and `0` on the rest of the component.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Pc
open MLC.HC MLC.Lit MLC.LitRen MLC.CoverFacts MLC.Centers MLC.Delay MLC.FinOrb
open MLC.Tun (Po Co Kn)

variable {c z u a : ℂ} {n : ℕ} {U V : Set ℂ}

lemma iter_intK_iff (i : ℕ) : (f c)^[i] z ∈ intK c ↔ z ∈ intK c := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', f_intK_iff, ih]

/-! ## 1. Little filled Julia sets absorb components -/

lemma kf_int (h : QL (f c)^[n] U V) (hz : z ∈ Kf (f c)^[n] U) (hi : z ∈ intK c) :
    z ∈ interior (Kf (f c)^[n] U) :=
  by
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 (isOpen_intK c) z hi
  obtain ⟨ε, hε, hεU⟩ :=
    h.isCompact_Kf.exists_thickening_subset_open h.isOpen (fun w hw => hw 0)
  set R : ℝ := 1 + ‖c‖ with hR
  have hR0 : 0 < R := by positivity
  have hb : ∀ m, ∀ w ∈ ball z r, ‖(f c)^[m] w‖ ≤ R := fun m w hw =>
    norm_le_of_Gr' (interior_subset (iter_intK (hrK hw) m) : Gr c _ = 0)
  have hzr : z ∈ ball z r := mem_ball_self hr
  refine
    mem_interior_iff_mem_nhds.2
      (mem_of_superset (ball_mem_nhds z (show 0 < min r (ε * r / (2 * R)) by positivity))
        fun w hw j => ?_)
  have hwr : w ∈ ball z r := ball_subset_ball (min_le_left _ _) hw
  have hwd : dist w z < ε * r / (2 * R) := (mem_ball.1 hw).trans_le (min_le_right _ _)
  refine
    hεU
      (mem_thickening_iff.2
        ⟨((f c)^[n])^[j] z, fun i => by rw [← iterate_add_apply]; exact hz _, ?_⟩)
  rw [← iterate_mul]
  have h1 :=
    Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := (f c)^[n * j]) (c := z) (R₁ := r)
      (R₂ := 2 * R) (z := w) (Pseudo.f_iter_diff c _).differentiableOn
      (fun v hv => by
        rw [mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hb (n * j) v hv, hb (n * j) z hzr]))
      hwr
  refine h1.trans_lt ?_
  calc
    _ < 2 * R / r * (ε * r / (2 * R)) := mul_lt_mul_of_pos_left hwd (by positivity)
    _ = ε := by field_simp

/-- **a component that meets a little filled Julia set lies in it** -/
theorem cp_sub_Kf (h : QL (f c)^[n] U V) (hu : u ∈ Kf (f c)^[n] U) (hi : u ∈ intK c) :
    cp c u ⊆ Kf (f c)^[n] U :=
  by
  refine
    (cp_conn.subset_of_closure_inter_subset isOpen_interior ⟨u, mem_cp hi, kf_int h hu hi⟩
          fun w hw => ?_).trans
      interior_subset
  exact
    kf_int h (closure_minimal interior_subset h.isCompact_Kf.isClosed hw.1) (cp_sub hw.2)

/-! ## 2. The components wander -/

/-- `c` is in small copies of arbitrarily large period and is not the root of these copies
-/
def Deep (c : ℂ) : Prop :=
  ∀ N : ℕ, ∃ (n : ℕ) (t t' : ℝ) (r : ℂ), N ≤ n ∧ Po n t t' r ∧ c ∈ Co n t t' r ∧ c ≠ r

lemma touch {t t' : ℝ} {r : ℂ} (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) :
    ∃ U V β,
      QL (f c)^[n] U V ∧ Kn c n = Kf (f c)^[n] U ∧ Fbr.Touch c n (Kf (f c)^[n] U) β :=
  by
  obtain ⟨U, V, β, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := Tn.resOff n t t' r P c hc hr
  refine ⟨U, V, β, h1, Tn.kn_of (Tn.npos P) h1 h2 h3, ?_⟩
  by_cases hs : SameOrb t t'
  · exact fun i k hik hk y hy => (h9 hs).meet i k hik hk y hy
  · exact fun i k hik hk y hy => absurd hy.2 (Set.disjoint_left.1 (h8 hs i k hik hk) hy.1)

/-- **the components of the interior wander** -/
theorem wander (hd : Deep c) (hz : z ∈ intK c) {i j : ℕ} (hij : i < j) : Disjoint (cp c ((f c)^[i]
    z)) (cp c ((f c)^[j] z)) := by
  rw [disjoint_left]
  intro y h1 h2
  have he : cp c ((f c)^[i] z) = cp c ((f c)^[j] z) := by rw [cp_eq h1, cp_eq h2]
  obtain ⟨n, t, t', r, hn, P, hc, hr⟩ := hd (j + 1)
  obtain ⟨U, V, β, hQ, hK, hT⟩ := touch P hc hr
  have hn0 := Tn.npos P
  obtain ⟨w, hw, k, i', -, u, hu, e⟩ := Pb.dense_co P hc hr (O := cp c ((f c)^[i] z)) cp_open ⟨y,
      h1⟩ (by rw [MFacts.fill_eq]; exact cp_sub.trans interior_subset)
  rw [hK] at hu
  have hui : u ∈ intK c := (iter_intK_iff i').1 (by rw [e]; exact iter_intK (cp_sub hw) k)
  have hiz := iter_intK hz i
  -- the component `V₁` in a little set, invariant under `f^(j-i)`
  have a1 : (f c)^[k] '' cp c ((f c)^[i] z) = (f c)^[i'] '' cp c u := by
    rw [iter_cp hiz, iter_cp hui, e]
    exact cp_eq (by rw [← iter_cp hiz]; exact mem_image_of_mem _ hw)
  have a2 : (f c)^[j - i] '' ((f c)^[k] '' cp c ((f c)^[i] z)) = (f c)^[k] '' cp c ((f c)^[i] z)
      := by
    rw [← image_comp, ← iterate_add, add_comm, iterate_add, image_comp, iter_cp hiz,
        ← iterate_add_apply, Nat.sub_add_cancel hij.le, ← he]
  have s1 := image_mono (f := (f c)^[i']) (cp_sub_Kf hQ hu hui)
  rw [← a1] at s1
  have s2 : (f c)^[k] '' cp c ((f c)^[i] z) ⊆ (f c)^[(j - i) + i'] '' Kf (f c)^[n] U := by
    rw [← a2, iterate_add, image_comp]; exact image_mono s1
  have hm : i' % n ≠ ((j - i) + i') % n := fun h => by
    have h3 : (0 + i') ≡ (j - i) + i' [MOD n] := by rw [zero_add]; exact h
    have h4 := (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' i' h3).symm)
    have := Nat.le_of_dvd (by omega) h4
    omega
  have s3 : (f c)^[k] '' cp c ((f c)^[i] z) ⊆ {(f c)^[i' % n] β} := fun v hv => hT.eq hn0 (topQL
      hQ) hm (s1 hv) (s2 hv)
  rw [iter_cp hiz] at s3
  have h5 := (cp_open (c := c)).mem_nhds (mem_cp (iter_intK hiz k))
  exact (infinite_of_mem_nhds _ h5) ((finite_singleton _).subset s3)

/-! ## 3. Invariant coefficients -/

/-- the derivative of the iterates, by recursion -/
def dl (c : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | k + 1, z => dl c k (f c z) * (2 * z)

lemma dl_succ (k : ℕ) (z : ℂ) : dl c (k + 1) z = 2 * (f c)^[k] z * dl c k z := by
  induction k generalizing z with
  | zero => simp [dl]
  | succ k ih => rw [dl, ih, iterate_succ_apply, dl]; ring

lemma dl_cont (k : ℕ) : Continuous (dl c k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact (ih.comp (f_cont c)).mul (by fun_prop)

lemma turn_le (e : ℂ) {b : ℂ} {κ : ℝ} (h : ‖b‖ ≤ κ) : ‖b * conj e / e‖ ≤ κ :=
  by
  by_cases he : e = 0
  · rw [he, div_zero, norm_zero]; exact (norm_nonneg _).trans h
  · rw [norm_div, norm_mul, RCLike.norm_conj,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 he)];
    exact h

lemma turn_le' (e : ℂ) {b : ℂ} {κ : ℝ} (h : ‖b‖ ≤ κ) : ‖b * e / conj e‖ ≤ κ := by
  have := turn_le (conj e) h; rwa [conj_conj] at this

open Classical in
/-- **Spreading a coefficient by first entry** into a forward invariant set `Ω`. -/
theorem entry {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (hf : ∀ z ∈ Ω, f c z ∈ Ω) {ν : ℂ → ℂ}
    (hν : Measurable ν) {κ : ℝ} (hκ : ∀ z, ‖ν z‖ ≤ κ) (h0 : ∀ z ∉ Ω, ν z = 0)
    (hinv : ∀ z ∈ Ω, ν (f c z) * conj (2 * z) = ν z * (2 * z)) :
    ∃ μ : ℂ → ℂ,
      Measurable μ ∧
        (∀ z, ‖μ z‖ ≤ κ) ∧
          (∀ z ∈ Ω, μ z = ν z) ∧
            (∀ z, (∀ m, (f c)^[m] z ∉ Ω) → μ z = 0) ∧
              ∀ z, μ (f c z) * conj (2 * z) = μ z * (2 * z) :=
  by
  have hic : ∀ k, Measurable (f c)^[k] := fun k =>
    (Pseudo.f_iter_diff c k).continuous.measurable
  set q : ℕ → ℂ → Prop := fun k z => (f c)^[k] z ∈ Ω ∨ ∀ m, (f c)^[m] z ∉ Ω with hq
  have hex : ∀ z, ∃ k, q k z := fun z =>
    by
    by_cases h : ∃ m, (f c)^[m] z ∈ Ω
    · exact h.imp fun _ => Or.inl
    · push Not at h; exact ⟨0, .inr h⟩
  set m : ℕ → ℂ → ℂ := fun k z => ν ((f c)^[k] z) * conj (dl c k z) / dl c k z with hm
  have first :
    ∀ z k, (f c)^[k] z ∈ Ω → (∀ i < k, (f c)^[i] z ∉ Ω) → m (Nat.find (hex z)) z = m k z :=
    fun z k h1 h2 => by
    congr 1
    refine (Nat.find_eq_iff _).2 ⟨.inl h1, fun i hi h => ?_⟩
    rcases h with h | h
    · exact h2 i hi h
    · exact h k h1
  have never : ∀ z, (∀ i, (f c)^[i] z ∉ Ω) → m (Nat.find (hex z)) z = 0 := fun z h => by
    simp only [hm]; rw [h0 _ (h _), zero_mul, zero_div]
  have onΩ : ∀ z ∈ Ω, m (Nat.find (hex z)) z = ν z := fun z hz => by
    rw [first z 0 hz (fun i hi => absurd hi (Nat.not_lt_zero _))]; simp [hm, dl]
  refine
    ⟨fun z => m (Nat.find (hex z)) z, Measurable.find (fun k => ?_) (fun k => ?_) hex,
      fun z => turn_le _ (hκ _), onΩ, never, fun z => ?_⟩
  · exact
      ((hν.comp (hic k)).mul (continuous_conj.measurable.comp (dl_cont k).measurable)).div
        (dl_cont k).measurable
  · have : {z | q k z} = (f c)^[k] ⁻¹' Ω ∪ ⋂ m, ((f c)^[m] ⁻¹' Ω)ᶜ := by ext z; simp [hq]
    rw [this]
    exact (hic k hΩ).union (MeasurableSet.iInter fun m => (hic m hΩ).compl)
  · by_cases hz : z ∈ Ω
    · simp only; rw [onΩ z hz, onΩ _ (hf z hz)]; exact hinv z hz
    by_cases h : ∃ k, (f c)^[k] (f c z) ∈ Ω
    · have h1 := Nat.find_spec h
      have h2 := fun i (hi : i < Nat.find h) => Nat.find_min h hi
      set k := Nat.find h
      simp only
      rw [first (f c z) k h1 h2,
        first z (k + 1) h1 fun i hi => by
          rcases i with _ | i
          · exact hz
          · exact h2 i (by omega)]
      simp only [hm, dl, iterate_succ_apply]
      by_cases e1 : z = 0
      · simp [e1]
      by_cases e2 : dl c k (f c z) = 0
      · simp [e2]
      simp only [map_mul]; field_simp
    · push Not at h
      simp only
      rw [never _ h,
        never z fun i => by
          rcases i with _ | i
          · exact hz
          · exact h i]
      simp

open Classical in
/-- **Invariant coefficients on a wandering component** -/
theorem spread {z₀ : ℂ} (hz : z₀ ∈ intK c)
    (hw : ∀ i j, i ≠ j → Disjoint (cp c ((f c)^[i] z₀)) (cp c ((f c)^[j] z₀)))
    (h0 : ∀ i, (0 : ℂ) ∉ cp c ((f c)^[i] z₀)) {D : Set ℂ} (hD : IsCompact D)
    (hDW : D ⊆ cp c z₀) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ μ : ℂ → ℂ,
      Measurable μ ∧
        (∀ z, ‖μ z‖ ≤ κ) ∧
          (∀ z ∉ intK c, μ z = 0) ∧
            (∀ z, μ (f c z) * conj (2 * z) = μ z * (2 * z)) ∧
              (∀ z ∈ D, μ z = κ) ∧ ∀ z ∈ cp c z₀, z ∉ D → μ z = 0 :=
  by
  have hcont : ∀ j, Continuous (f c)^[j] := fun j => (Pseudo.f_iter_diff c j).continuous
  have hinj : ∀ j, InjOn (f c)^[j] (cp c z₀) := fun j =>
    iter_inj ParaJ.riemann hz j fun i _ => h0 i
  have himg : ∀ j, ∀ d ∈ cp c z₀, (f c)^[j] d ∈ cp c ((f c)^[j] z₀) := fun j d hd => by
    rw [← iter_cp hz]; exact mem_image_of_mem _ hd
  have uniq : ∀ i j, ∀ d ∈ cp c z₀, ∀ d' ∈ cp c z₀, (f c)^[i] d = (f c)^[j] d' → i = j :=
    fun i j d hd d' hd' e => by
    by_contra hij
    exact disjoint_left.1 (hw i j hij) (himg i d hd) (e ▸ himg j d' hd')
  choose ψ hψc hψ using fun j =>
    Prim.exists_inv hD (hcont j).continuousOn ((hinj j).mono hDW)
  set S : ℕ → Set ℂ := fun j => (f c)^[j] '' D with hS
  have hSm : ∀ j, MeasurableSet (S j) := fun j => (hD.image (hcont j)).measurableSet
  set Ω : Set ℂ := ⋃ j, S j with hΩ
  have hΩm : MeasurableSet Ω := MeasurableSet.iUnion hSm
  set h : ℕ → ℂ → ℂ := fun j =>
    (S j).indicator fun w => (κ : ℂ) * dl c j (ψ j w) / conj (dl c j (ψ j w)) with hh
  have hex : ∀ w, ∃ j, w ∈ S j ∨ w ∉ Ω := fun w =>
    by
    by_cases hx : w ∈ Ω
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx; exact ⟨j, .inl hj⟩
    · exact ⟨0, .inr hx⟩
  have hκ' : ‖(κ : ℂ)‖ ≤ κ := by rw [Complex.norm_real, Real.norm_of_nonneg hκ]
  have hν :
    ∀ j,
      ∀ d ∈ D,
        h (Nat.find (hex ((f c)^[j] d))) ((f c)^[j] d) =
          (κ : ℂ) * dl c j d / conj (dl c j d) :=
    fun j d hd => by
    have hm : (f c)^[j] d ∈ S j := mem_image_of_mem _ hd
    have e : Nat.find (hex ((f c)^[j] d)) = j :=
      by
      rcases Nat.find_spec (hex ((f c)^[j] d)) with h1 | h1
      · obtain ⟨d', hd', e'⟩ := h1
        exact uniq _ _ d' (hDW hd') d (hDW hd) e'
      · exact absurd (mem_iUnion.2 ⟨j, hm⟩) h1
    rw [e, hh]; simp only; rw [indicator_of_mem hm, hψ j d hd]
  obtain ⟨μ, m1, m2, m3, m4, m5⟩ :=
    entry (c := c) (Ω := Ω) (κ := κ) hΩm
      (fun w hw => by
        obtain ⟨j, d, hd, rfl⟩ := mem_iUnion.1 hw
        exact mem_iUnion.2 ⟨j + 1, d, hd, iterate_succ_apply' _ _ _⟩)
      (ν := fun w => h (Nat.find (hex w)) w)
      (Measurable.find
        (fun j =>
          by
          have h2 : Measurable ((S j).indicator (ψ j)) :=
            by
            have :=
              ContinuousOn.measurable_piecewise (f := ψ j) (g := (0 : ℂ → ℂ)) (hψc j)
                continuous_zero.continuousOn (hSm j)
            rwa [piecewise_eq_indicator] at this
          have h3 :
            h j =
              (S j).indicator fun w =>
                (κ : ℂ) * dl c j ((S j).indicator (ψ j) w) /
                  conj (dl c j ((S j).indicator (ψ j) w)) :=
            by
            funext w
            by_cases hx : w ∈ S j
            · rw [hh]; simp only [indicator_of_mem hx]
            · rw [hh]; simp only [indicator_of_notMem hx]
          rw [h3]
          have h4 := (dl_cont (c := c) j).measurable.comp h2
          exact
            ((h4.const_mul _).div (continuous_conj.measurable.comp h4)).indicator (hSm j))
        (fun j => (hSm j).union hΩm.compl) hex)
      (fun w => by
        simp only [hh]
        by_cases hx : w ∈ S (Nat.find (hex w))
        · rw [indicator_of_mem hx]; exact turn_le' _ hκ'
        · rw [indicator_of_notMem hx, norm_zero]; exact hκ)
      (fun w hx => indicator_of_notMem (fun h1 => hx (mem_iUnion.2 ⟨_, h1⟩)) _)
      (fun w hx => by
        obtain ⟨j, d, hd, rfl⟩ := mem_iUnion.1 hx
        have e1 := hν (j + 1) d hd
        rw [iterate_succ_apply'] at e1
        rw [e1, hν j d hd, dl_succ]
        set w := (f c)^[j] d
        by_cases e2 : w = 0
        · simp [e2]
        by_cases e3 : dl c j d = 0
        · simp [e3]
        have e4 : conj w ≠ 0 := (map_ne_zero _).2 e2
        have e5 : conj (dl c j d) ≠ 0 := (map_ne_zero _).2 e3
        simp only [map_mul, map_ofNat]; field_simp)
  have hΩi : ∀ w ∈ Ω, w ∈ intK c := fun w hx => by
    obtain ⟨j, d, hd, rfl⟩ := mem_iUnion.1 hx; exact iter_intK (cp_sub (hDW hd)) j
  refine
    ⟨μ, m1, m2, fun z hz' => m4 z fun m hm => hz' ((iter_intK_iff m).1 (hΩi _ hm)), m5,
      fun d hd => ?_, fun z hzW hzD => m4 z fun m hm => ?_⟩
  · rw [m3 d (mem_iUnion.2 ⟨0, d, hd, rfl⟩)]
    have := hν 0 d hd
    simpa [dl] using this
  · obtain ⟨j, d, hd, e⟩ := mem_iUnion.1 hm
    obtain rfl := uniq _ _ d (hDW hd) z hzW e
    exact hzD (hinj _ (hDW hd) hzW e ▸ hd)

end MLC.Pc
