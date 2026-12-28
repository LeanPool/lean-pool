/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbCB
public import LeanPool.MandelbrotLocalConnectivity.McLC

/-! # Tools for the pull-back argument (`Tun.PullBack`), XVI: the map outside `K`

Proof: `notes-review/PullBack-proof.md`, section 3. A homeomorphism `M` carries the rays of the
construction for `c₁` to those for `c₂`, and is the Böttcher conjugacy at large potentials. The
map `F` on `SBar₁ ∖ K₁` is `M` on the region `L₁` and on the points of large potential, and `F ∘
h₁ⁱ = h₂ⁱ ∘ F` for the inverse branches (`Hv`).
* `Gl`: the data; `Fm k`: the map after `k` steps; `Qm k`: the points on which it does not change
  any more;
* `Gl.exists_F`: `F` with its properties. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

/-- the data for the map outside `K` -/
structure Gl (c₁ c₂ : ℂ) (n : ℕ) (y₁ y₂ : ℂ) (t t' : ℝ) (y₁' y₂' : ℂ) (K₁ K₂ : Set ℂ)
    (h₁ h₂ : Bool → ℂ → ℂ) (M : ℂ → ℂ) (δ : ℝ) : Prop where
  A₁ : SD c₁ n y₁ t t' y₁'
  A₂ : SD c₂ n y₂ t t' y₂'
  V₁ : Hv c₁ n y₁ t t' y₁' K₁ h₁
  V₂ : Hv c₂ n y₂ t t' y₂' K₂ h₂
  fil₁ : K₁ ⊆ fill c₁
  fil₂ : K₂ ⊆ fill c₂
  four₁ :
    ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'),
      z ∈ Sec' (Rb c₁) n y₁ y₁' t t' ∨ z ∈ G4 c₁ n y₁ y₁' t t'
  yK : y₁ ∈ K₁
  yK' : y₁' ∈ K₁
  LK₁ : Disjoint (Lc c₁ n y₁' t t') K₁
  LK₂ : Disjoint (Lc c₂ n y₂' t t') K₂
  esc :
    ∀ z ∈ closure (Sec (Rb c₁) y₁ t t') \ K₁,
      ∀ δ : ℝ,
        ∃ m : ℕ,
          (∀ k < m, ((f c₁)^[n])^[k] z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t')) ∧
            (((f c₁)^[n])^[m] z ∈ Lc c₁ n y₁' t t' ∨ δ < Gr c₁ (((f c₁)^[n])^[m] z))
  pos : 0 < δ
  cont : Continuous M
  far : ∀ θ u, δ < u → M (Rb c₁ θ u) = Rb c₂ θ u
  ray :
    ∀ θ ∈ ({t, t', t + (t' - t) / 2 ^ n, t' - (t' - t) / 2 ^ n} : Set ℝ),
      ∀ u, 0 < u → M (Rb c₁ θ u) = Rb c₂ θ u
  mapsL : MapsTo M (Lc c₁ n y₁' t t') (Lc c₂ n y₂' t t')

open Classical in
/-- the branch of a point -/
def idx (h : Bool → ℂ → ℂ) (g : ℂ → ℂ) (z : ℂ) : Bool := if z = h false (g z) then false else true

lemma Hv.idx_eq {c : ℂ} {n : ℕ} {y : ℂ} {t t' : ℝ} {y' : ℂ} {K : Set ℂ} {h : Bool → ℂ → ℂ}
    (V : Hv c n y t t' y' K h) {z : ℂ} {i : Bool}
    (hz : z ∈ closure (Sec' (Rb c) n y y' t t') \ K) (hi : z = h i ((f c)^[n] z)) :
    idx h (f c)^[n] z = i := by
  unfold idx
  split_ifs with h1
  · exact V.uniq _ _ _ (V.img z hz) (h1.symm.trans hi)
  · cases i
    · exact absurd hi h1
    · rfl

/-- a point of the closed sector outside the filled Julia set is a point of a ray -/
lemma box_pt {c : ℂ} {n : ℕ} {y : ℂ} {t t' : ℝ} {y' : ℂ} (A : SD c n y t t' y') {z : ℂ}
    (hz : z ∈ closure (Sec (Rb c) y t t')) (h : z ∉ fill c) :
    ∃ θ ∈ Icc t t', ∃ u, 0 < u ∧ z = Rb c θ u :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  rcases A.clos hz with h1 | (h1 | ⟨u, hu, rfl⟩) | h1 | ⟨u, hu, rfl⟩
  · obtain ⟨θ, u, hu, rfl⟩ := A.sur z h
    obtain ⟨k, hk⟩ := A.X.angle_sec A.hJ A.C.mem n2 (by linarith) A.C.land A.C.land' hu h1
    exact ⟨θ + k, ⟨hk.1.le, hk.2.le⟩, u, hu, (A.X.add _ _ hu).symm⟩
  · exact absurd (h1 ▸ A.C.mem) h
  · exact ⟨t, ⟨le_rfl, n2.le⟩, u, hu, rfl⟩
  · exact absurd (h1 ▸ A.C.mem) h
  · exact ⟨t', ⟨n2.le, le_rfl⟩, u, hu, rfl⟩

/-- equal points of rays for `c₁` give equal points for `c₂` -/
lemma ray_tr {c₁ c₂ : ℂ} {n : ℕ} {y₁ y₂ : ℂ} {t t' : ℝ} {y₁' y₂' : ℂ}
    (A₁ : SD c₁ n y₁ t t' y₁') (A₂ : SD c₂ n y₂ t t' y₂') {θ θ' u u' : ℝ} (hu : 0 < u)
    (hu' : 0 < u') (h : Rb c₁ θ u = Rb c₁ θ' u') : Rb c₂ θ u = Rb c₂ θ' u' :=
  by
  obtain ⟨e1, j, e2⟩ := (A₁.X.inj _ _ _ _ hu hu').1 h
  rw [e1, e2, A₂.X.add _ _ hu']

lemma sec_box {c : ℂ} {n : ℕ} {y : ℂ} {t t' : ℝ} {y' : ℂ} (A : SD c n y t t' y') {θ u : ℝ}
    (hθ : θ ∈ Icc t t') (hu : 0 < u) : Rb c θ u ∈ closure (Sec (Rb c) y t t') :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  exact
    map_mem_closure (x := θ) (arc_cont A hu) (by rw [closure_Ioo n2.ne]; exact hθ)
      fun x hx => A.X.mem_sec A.C.mem n2 (by linarith) hx hu

namespace Gl
variable {c₁ c₂ : ℂ} {n : ℕ} {y₁ y₂ : ℂ} {t t' : ℝ} {y₁' y₂' : ℂ} {K₁ K₂ : Set ℂ}
  {h₁ h₂ : Bool → ℂ → ℂ} {M : ℂ → ℂ} {δ : ℝ}

variable (c₁ n y₁ t t' y₁' h₁ h₂ M) in
open Classical in
/-- the map after `k` steps -/
def Fm : ℕ → ℂ → ℂ
  | 0 => M
  | k + 1 => fun z =>
    if z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t') then
      h₂ (idx h₁ (f c₁)^[n] z) (Fm k ((f c₁)^[n] z))
    else M z

variable (c₁ n y₁ t t' y₁' K₁ δ) in
/-- the points where the map does not change after `k` steps -/
def Qm : ℕ → Set ℂ
  | 0 => {z | z ∈ closure (Sec (Rb c₁) y₁ t t') \ K₁ ∧ (z ∈ Lc c₁ n y₁' t t' ∨ δ < Gr c₁ z)}
  | k + 1 => Qm k ∪ {z | z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t') \ K₁ ∧ (f c₁)^[n] z ∈ Qm k}

variable (G : Gl c₁ c₂ n y₁ y₂ t t' y₁' y₂' K₁ K₂ h₁ h₂ M δ)
include G

local notation "FF" => Fm c₁ n y₁ t t' y₁' h₁ h₂ M
local notation "QQ" => Qm c₁ n y₁ t t' y₁' K₁ δ
local notation "B₁" => closure (Sec (Rb c₁) y₁ t t') \ K₁
local notation "B₂" => closure (Sec (Rb c₂) y₂ t t') \ K₂
local notation "D₁" => closure (Sec' (Rb c₁) n y₁ y₁' t t') \ K₁
local notation "D₂" => closure (Sec' (Rb c₂) n y₂ y₂' t t') \ K₂

lemma DB : D₁ ⊆ B₁ := fun _ hz => ⟨closure_mono G.A₁.sec'_sub hz.1, hz.2⟩

lemma DB₂ : D₂ ⊆ B₂ := fun _ hz => ⟨closure_mono G.A₂.sec'_sub hz.1, hz.2⟩

lemma dec {z : ℂ} (hz : z ∈ B₁) : z ∈ D₁ ∨ z ∈ Lc c₁ n y₁' t t' :=
  (clos_dec G.A₁ hz.1).imp (fun h => ⟨h, hz.2⟩) id

lemma L_not {z : ℂ} (hz : z ∈ Lc c₁ n y₁' t t') :
    z ∉ closure (Sec' (Rb c₁) n y₁ y₁' t t') :=
  disjoint_left.1 (lc_clos' G.A₁) hz

lemma L_B₂ : Lc c₂ n y₂' t t' ⊆ B₂ := fun _ hz =>
  ⟨subset_closure (lc_sub G.A₂ hz), disjoint_left.1 G.LK₂ hz⟩

lemma box₁ {θ u : ℝ} (hθ : θ ∈ Icc t t') (hu : 0 < u) : Rb c₁ θ u ∈ B₁ :=
  ⟨sec_box G.A₁ hθ hu, fun h => G.A₁.X.esc _ _ hu (G.fil₁ h)⟩

lemma box₂ {θ u : ℝ} (hθ : θ ∈ Icc t t') (hu : 0 < u) : Rb c₂ θ u ∈ B₂ :=
  ⟨sec_box G.A₂ hθ hu, fun h => G.A₂.X.esc _ _ hu (G.fil₂ h)⟩

lemma Fm_L {z : ℂ} (hz : z ∈ Lc c₁ n y₁' t t') : ∀ k, FF k z = M z
  | 0 => rfl
  | k + 1 => by unfold Fm; exact ite_eq_right (G.L_not hz)

lemma Fm_D {z : ℂ} {i : Bool} (hz : z ∈ D₁) (hi : z = h₁ i ((f c₁)^[n] z)) (k : ℕ) :
    FF (k + 1) z = h₂ i (FF k ((f c₁)^[n] z)) :=
  by
  conv_lhs => unfold Fm
  rw [ite_eq_left hz.1, G.V₁.idx_eq hz hi]

lemma Fm_h {w : ℂ} (hw : w ∈ B₁) (i : Bool) (k : ℕ) : FF (k + 1) (h₁ i w) = h₂ i (FF k w) := by
  have h1 := G.V₁.inv i w hw
  rw [G.Fm_D (i := i) (G.V₁.mem i w hw) (by rw [h1]), h1]

/-- at large potentials the map is the Böttcher conjugacy -/
lemma Fm_far : ∀ (k : ℕ) {θ u : ℝ}, δ < u → Rb c₁ θ u ∈ B₁ → FF k (Rb c₁ θ u) = Rb c₂ θ u
  | 0, θ, u, hu, _ => G.far θ u hu
  | k + 1, θ, u, hu, hz => by
    have hu0 := G.pos.trans hu
    rcases G.dec hz with h | h
    · obtain ⟨i, hi⟩ := G.V₁.dec _ h
      have p1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
      have hB := G.V₁.img _ h
      have hu' : 0 < 2 ^ n * u := by positivity
      rw [G.Fm_D h hi]
      rw [G.A₁.X.step_iter _ _ _ hu0] at hi hB ⊢
      obtain ⟨θ', hθ', v, hv, e⟩ := box_pt G.A₁ hB.1 fun h => G.A₁.X.esc _ _ hu' h
      have hv' : v = 2 ^ n * u := ((G.A₁.X.inj _ _ _ _ hu' hv).1 e).1.symm
      rw [Fm_far k (by nlinarith) hB, ray_tr G.A₁ G.A₂ hu' hv e, G.V₂.ray i θ' hθ' v hv]
      rw [e, G.V₁.ray i θ' hθ' v hv] at hi
      exact (ray_tr G.A₁ G.A₂ hu0 (by positivity) hi).symm
    · rw [G.Fm_L h, G.far θ u hu]

/-- the map on the four rays -/
lemma Fm_ray :
    ∀ (k : ℕ),
      ∀ θ ∈ ({t, t', t + (t' - t) / 2 ^ n, t' - (t' - t) / 2 ^ n} : Set ℝ),
        ∀ u, 0 < u → FF k (Rb c₁ θ u) = Rb c₂ θ u
  | 0, θ, hθ, u, hu => G.ray θ hθ u hu
  | k + 1, θ, hθ, u, hu => by
    obtain ⟨n1, n2, n3, n4, n5⟩ := num G.A₁
    have p0 : (0 : ℝ) < 2 ^ n := by positivity
    obtain ⟨i, x, hx, hx', e⟩ :
      ∃ i,
        ∃ x ∈ Icc t t',
          x ∈ ({t, t', t + (t' - t) / 2 ^ n, t' - (t' - t) / 2 ^ n} : Set ℝ) ∧
            θ = ha n t t' i x :=
      by
      rcases hθ with rfl | rfl | rfl | rfl
      · exact ⟨false, θ, ⟨le_rfl, n2.le⟩, by simp, by simp [ha]⟩
      · exact ⟨true, θ, ⟨n2.le, le_rfl⟩, by simp, by simp [ha]⟩
      · exact ⟨false, t', ⟨n2.le, le_rfl⟩, by simp, by simp [ha]⟩
      · exact ⟨true, t, ⟨le_rfl, n2.le⟩, by simp, by simp [ha]⟩
    have hv : 0 < 2 ^ n * u := by positivity
    have e1 := G.V₁.ray i x hx _ hv
    have e2 := G.V₂.ray i x hx _ hv
    rw [mul_div_cancel_left₀ _ p0.ne', ← e] at e1 e2
    rw [← e1, G.Fm_h (G.box₁ hx hv), Fm_ray k x hx' _ hv, e2]

omit G in
lemma Qm_mono : Monotone QQ := monotone_nat_of_le_succ fun k => by
  change QQ k ⊆ QQ k ∪ _
  exact subset_union_left

/-- a point of the first set -/
lemma Qm_zero {z : ℂ} (hz : z ∈ QQ 0) :
    z ∈ Lc c₁ n y₁' t t' ∨ ∃ θ ∈ Icc t t', ∃ u, δ < u ∧ z = Rb c₁ θ u :=
  by
  refine hz.2.imp id fun h => ?_
  have h1 : z ∉ fill c₁ := fun h1 => by
    rw [G.A₁.X.gK z h1] at h
    exact absurd h (not_lt.2 G.pos.le)
  obtain ⟨θ, hθ, u, hu, rfl⟩ := box_pt G.A₁ hz.1.1 h1
  exact ⟨θ, hθ, u, by rwa [G.A₁.X.gr _ _ hu] at h, rfl⟩

lemma Qm_open : ∀ (k : ℕ) {z : ℂ}, z ∈ QQ k → QQ k ∈ 𝓝[B₁] z
  | 0, z, hz =>
    by
    have h1 : IsOpen (Lc c₁ n y₁' t t' ∪ {z | δ < Gr c₁ z}) :=
      (lc_op G.A₁).union (isOpen_lt continuous_const G.A₁.X.gc)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h1.mem_nhds hz.2)] with
      w h2 h3 using ⟨h2, h3⟩
  | k + 1, z, hz => by
    rcases hz with hz | hz
    · exact mem_of_superset (Qm_open k hz) subset_union_left
    · have h1 : (f c₁)^[n] ⁻¹' QQ k ∈ 𝓝[D₁] z :=
        by
        have h2 : Tendsto (f c₁)^[n] (𝓝[D₁] z) (𝓝[B₁] ((f c₁)^[n] z)) :=
          (f_cont c₁ n).continuousWithinAt.tendsto_nhdsWithin G.V₁.img
        exact h2 (Qm_open k hz.2)
      rw [mem_nhdsWithin_iff_eventually] at h1 ⊢
      filter_upwards [h1] with w h2 h3
      rcases G.dec h3 with h4 | h4
      · exact Or.inr ⟨h4, h2 h4⟩
      · exact Qm_mono (Nat.zero_le k) |>.trans subset_union_left ⟨h3, Or.inl h4⟩

/-- the map does not change after `k` steps, and has its values outside `K₂` -/
lemma Fm_Q : ∀ (k : ℕ) {z : ℂ}, z ∈ QQ k → (∀ j, k ≤ j → FF j z = FF k z) ∧ FF k z ∈ B₂
  | 0, z, hz => by
    rcases G.Qm_zero hz with h | ⟨θ, hθ, u, hu, rfl⟩
    · exact
        ⟨fun j _ => by rw [G.Fm_L h, G.Fm_L h], by rw [G.Fm_L h]; exact G.L_B₂ (G.mapsL h)⟩
    · exact
        ⟨fun j _ => by rw [G.Fm_far j hu hz.1, G.Fm_far 0 hu hz.1], by
          rw [G.Fm_far 0 hu hz.1]; exact G.box₂ hθ (G.pos.trans hu)⟩
  | k + 1, z, hz => by
    rcases hz with hz | hz
    · obtain ⟨h1, h2⟩ := Fm_Q k hz
      refine ⟨fun j hj => ?_, by rw [h1 _ k.le_succ]; exact h2⟩
      rw [h1 _ k.le_succ, h1 j (by omega)]
    · obtain ⟨h1, h2⟩ := Fm_Q k hz.2
      obtain ⟨i, hi⟩ := G.V₁.dec z hz.1
      refine ⟨fun j hj => ?_, by rw [G.Fm_D hz.1 hi]; exact G.DB₂ (G.V₂.mem i _ h2)⟩
      obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [G.Fm_D hz.1 hi, G.Fm_D hz.1 hi, h1 j (by omega)]

/-- every point is reached -/
lemma Qm_ex {z : ℂ} (hz : z ∈ B₁) : ∃ k, z ∈ QQ k :=
  by
  obtain ⟨m, h1, h2⟩ := G.esc z hz δ
  have key :
    ∀ m z,
      z ∈ B₁ →
        (∀ k < m, ((f c₁)^[n])^[k] z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t')) →
          (((f c₁)^[n])^[m] z ∈ Lc c₁ n y₁' t t' ∨ δ < Gr c₁ (((f c₁)^[n])^[m] z)) →
            z ∈ QQ m :=
    fun m => by
    induction m with
    | zero => exact fun z hz _ h => ⟨hz, h⟩
    | succ m ih =>
      intro z hz h1 h2
      have h3 : z ∈ D₁ := ⟨h1 0 m.succ_pos, hz.2⟩
      exact
        Or.inr
          ⟨h3,
            ih _ (G.V₁.img z h3)
              (fun k hk => by have := h1 (k + 1) (by omega); rwa [Function.iterate_succ_apply]
                  at this)
              (by rwa [Function.iterate_succ_apply] at h2)⟩
  exact ⟨m, key m z hz h1 h2⟩

/-- the points of the closed region that are limits of points of `L` -/
lemma lim_L {z : ℂ} (hz : z ∈ D₁) (h : z ∈ closure (Lc c₁ n y₁' t t')) :
    ∃ θ ∈ ({t, t', t + (t' - t) / 2 ^ n, t' - (t' - t) / 2 ^ n} : Set ℝ),
      ∃ u, 0 < u ∧ z = Rb c₁ θ u :=
  by
  rcases G.four₁ z hz.1 with h1 | (h1 | h1) | h1 | h1
  · exact absurd h1 (disjoint_left.1 ((lc_sec' G.A₁).closure_left (sec'_op G.A₁)) h)
  all_goals
    rcases h1 with h1 | ⟨u, hu, rfl⟩
    · rw [h1] at hz
      first
      | exact absurd G.yK hz.2
      | exact absurd G.yK' hz.2
    · exact ⟨_, by simp, u, hu, rfl⟩

lemma Fm_cont : ∀ (k : ℕ) {z : ℂ}, z ∈ QQ k → ∀ j, k ≤ j → ContinuousWithinAt (FF j) B₁ z
  | 0, z, hz, j, _ => by
    rcases G.Qm_zero hz with h | ⟨θ, hθ, u, hu, rfl⟩
    · refine (G.cont.continuousWithinAt (s := B₁)).congr_of_eventuallyEq ?_ (G.Fm_L h j)
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((lc_op G.A₁).mem_nhds h)] with w hw using
        G.Fm_L hw j
    · refine
        (G.cont.continuousWithinAt (s := B₁)).congr_of_eventuallyEq ?_
          (by rw [G.Fm_far j hu hz.1, G.far θ u hu])
      have h1 : IsOpen {z | δ < Gr c₁ z} := isOpen_lt continuous_const G.A₁.X.gc
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds
          (h1.mem_nhds (show δ < Gr c₁ (Rb c₁ θ u) by
            rw [G.A₁.X.gr _ _ (G.pos.trans hu)]
            exact hu))] with
        w h2 h3
      have h4 : w ∈ QQ 0 := ⟨h2, Or.inr h3⟩
      have h5 : w ∉ fill c₁ := fun h1 =>
        by
        have h3 : δ < Gr c₁ w := h3
        rw [G.A₁.X.gK w h1] at h3; exact absurd h3 (not_lt.2 G.pos.le)
      obtain ⟨θ', hθ', u', hu', rfl⟩ := box_pt G.A₁ h2.1 h5
      have h3 : δ < Gr c₁ (Rb c₁ θ' u') := h3
      rw [G.A₁.X.gr _ _ hu'] at h3
      rw [G.Fm_far j h3 h2, G.far _ _ h3]
  | k + 1, z, hz, j, hj => by
    rcases hz with hz | hz
    · exact Fm_cont k hz j (by omega)
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    obtain ⟨i, hi⟩ := G.V₁.dec z hz.1
    have hB := G.Fm_Q k hz.2
    have t1 : Tendsto (f c₁)^[n] (𝓝[D₁] z) (𝓝[B₁] ((f c₁)^[n] z)) :=
      (f_cont c₁ n).continuousWithinAt.tendsto_nhdsWithin G.V₁.img
    have hv : FF j ((f c₁)^[n] z) ∈ B₂ := by rw [hB.1 j (by omega)]; exact hB.2
    have t2 : Tendsto (FF j) (𝓝[B₁] ((f c₁)^[n] z)) (𝓝[B₂] (FF j ((f c₁)^[n] z))) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨Fm_cont k hz.2 j (by omega), ?_⟩
      filter_upwards [G.Qm_open k hz.2] with w hw
      obtain ⟨h1, h2⟩ := G.Fm_Q k hw
      rw [h1 j (by omega)]; exact h2
    have c1 : ContinuousWithinAt (FF (j + 1)) D₁ z :=
      by
      have h1 :
        Tendsto (fun w => h₂ i (FF j ((f c₁)^[n] w))) (𝓝[D₁] z)
          (𝓝 (h₂ i (FF j ((f c₁)^[n] z)))) :=
        (G.V₂.cont i _ hv).tendsto.comp (t2.comp t1)
      refine ContinuousWithinAt.congr_of_eventuallyEq h1 ?_ (G.Fm_D hz.1 hi j)
      filter_upwards [self_mem_nhdsWithin, G.V₁.near hz.1 hi] with w h2 h3 using
        G.Fm_D h2 h3 j
    have c2 : ContinuousWithinAt (FF (j + 1)) (Lc c₁ n y₁' t t') z :=
      by
      by_cases h : z ∈ closure (Lc c₁ n y₁' t t')
      · obtain ⟨θ, hθ, u, hu, rfl⟩ := G.lim_L hz.1 h
        exact
          (G.cont.continuousWithinAt).congr (fun w hw => G.Fm_L hw _)
            (by rw [G.Fm_ray _ θ hθ u hu, G.ray θ hθ u hu])
      · rw [ContinuousWithinAt, notMem_closure_iff_nhdsWithin_eq_bot.1 h]; exact tendsto_bot
    exact (c1.union c2).mono fun w hw => G.dec hw

/-- **The map outside `K`** -/
theorem exists_F :
    ∃ F : ℂ → ℂ,
      ContinuousOn F B₁ ∧
        MapsTo F B₁ B₂ ∧
          EqOn F M (Lc c₁ n y₁' t t') ∧
            (∀ i, ∀ w ∈ B₁, F (h₁ i w) = h₂ i (F w)) ∧
              (∀ θ u, δ < u → Rb c₁ θ u ∈ B₁ → F (Rb c₁ θ u) = Rb c₂ θ u) ∧
                ∀ θ ∈ ({t, t', t + (t' - t) / 2 ^ n, t' - (t' - t) / 2 ^ n} : Set ℝ),
                  ∀ u, 0 < u → F (Rb c₁ θ u) = Rb c₂ θ u :=
  by
  classical
  have h0 : ∀ z, ∃ k, z ∈ B₁ → z ∈ QQ k := fun z =>
    by
    by_cases hz : z ∈ B₁
    · obtain ⟨k, hk⟩ := G.Qm_ex hz; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose κ hκ using h0
  have e : ∀ {z k}, z ∈ B₁ → z ∈ QQ k → FF (κ z) z = FF k z := fun {z k} hz hk => by
    rw [← (G.Fm_Q _ (hκ z hz)).1 (max (κ z) k) (le_max_left _ _),
      (G.Fm_Q _ hk).1 (max (κ z) k) (le_max_right _ _)]
  have e' : ∀ {z}, z ∈ B₁ → ∀ k, κ z ≤ k → FF (κ z) z = FF k z := fun {z} hz k hk =>
    ((G.Fm_Q _ (hκ z hz)).1 k hk).symm
  refine
    ⟨fun z => FF (κ z) z, fun z hz => ?_, fun z hz => (G.Fm_Q _ (hκ z hz)).2, fun z hz =>
      G.Fm_L hz _, fun i w hw => ?_, fun θ u hu h => G.Fm_far _ hu h, fun θ hθ u hu =>
      G.Fm_ray _ θ hθ u hu⟩
  · refine (G.Fm_cont _ (hκ z hz) _ le_rfl).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, G.Qm_open _ (hκ z hz)] with w h1 h2 using e h1 h2
  · have h1 := G.DB (G.V₁.mem i w hw)
    simp only
    rw [e' h1 (max (κ (h₁ i w)) (κ w) + 1) ((le_max_left _ _).trans (Nat.le_succ _)),
      e' hw (max (κ (h₁ i w)) (κ w)) (le_max_right _ _), G.Fm_h hw]

end Gl
end MLC.Pb
