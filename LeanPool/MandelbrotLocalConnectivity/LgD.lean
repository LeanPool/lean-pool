/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LgB
public import LeanPool.MandelbrotLocalConnectivity.LgC
public import LeanPool.MandelbrotLocalConnectivity.LyItf

/-! # Graphs of hybrid classes in a slice, IV: `Graphs` from `Mating` and `UniqLine`

Paper proof: `notes-review/Lyubich99-plan.md`, section 3, P9.
* `centers`: a point of `∂M` is a limit of centers (the proof is that of `Tn.dense`, whose
  statement gives attracting parameters only);
* `exists_dir`: a direction in which the equation `(fn h)^n (0) = 0` has a nonzero derivative;
* `mate`: the maps of `Mating` are in the slice;
* `ends`: near `h₀` a class near `y₀` does not come near the ends of the vertical segments `|l| ≤
  r`, uniformly in the class. So one `r` and one ball serve all centers, whatever their periods;
* `graphs`: **P9**. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Lg
open MLC.HC MLC.Ly

lemma shift {E : Type*} [AddCommGroup E] [Module ℂ E] (h e : E) (l m : ℂ) :
    h + l • e = h + m • e + (l - m) • e := by rw [sub_smul]; abel

/-! ## Centers -/

lemma per_mem {c : ℂ} {n : ℕ} (hn : 0 < n) (h : (f c)^[n] 0 = 0) : c ∈ M := by
  change Bornology.IsBounded (range fun n : ℕ => (f c)^[n] 0)
  have h1 : Function.IsPeriodicPt (f c) n 0 := h
  refine (((Finset.range n).finite_toSet.image fun i => (f c)^[i] 0).subset ?_).isBounded
  rintro _ ⟨i, rfl⟩
  exact ⟨i % n, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hn)), h1.iterate_mod_apply i⟩

theorem centers_dense : frontier M ⊆ closure {c : ℂ | ∃ n, 0 < n ∧ Thurston.z c n = 0} :=
  fun c₀ hc₀ => by
  have hS := Near.schottky Uz.planeUnif
  have hM : c₀ ∈ M := isClosed_M.frontier_subset hc₀
  by_contra hcl
  obtain ⟨ρ, hρ, hA⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl c₀ hcl
  have hno : ∀ c ∈ ball c₀ ρ, ∀ n, 0 < n → Thurston.z c n ≠ 0 := fun c hc n hn h =>
    hA hc (subset_closure ⟨n, hn, h⟩)
  have h0 : ∀ c ∈ ball c₀ ρ, c ≠ 0 := fun c hc e =>
    hno c hc 1 one_pos (by simp [Thurston.z, f, e])
  set κ : ℂ → ℂ := fun w => c₀ + ρ * w
  have hκ : ∀ w ∈ ball (0 : ℂ) 1, κ w ∈ ball c₀ ρ := fun w hw =>
    by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hw)
  have hκd : Differentiable ℂ κ := by fun_prop
  obtain ⟨s, s1, s2⟩ :=
    LitRen.Mod.sqrt_ball (h := fun w => -κ w) hκd.neg.differentiableOn fun w hw =>
      neg_ne_zero.2 (h0 _ (hκ w hw))
  have s0 : ∀ w ∈ ball (0 : ℂ) 1, s w ≠ 0 := fun w hw e =>
    h0 _ (hκ w hw) (by
      have hs := s2 w hw
      rw [e, zero_pow two_ne_zero] at hs
      exact neg_eq_zero.1 hs.symm)
  obtain ⟨S, hSb⟩ := hS (2 / ‖s 0‖)
  have hzd : ∀ n, Differentiable ℂ fun c => Thurston.z c n := fun n => by
    induction n with
    | zero => simp [Thurston.z]
    | succ n
      ih =>
      have : (fun c => Thurston.z c (n + 1)) = fun c => Thurston.z c n ^ 2 + c := by
        funext c; simp only [Thurston.z, Function.iterate_succ_apply']; rfl
      rw [this]; exact (ih.pow 2).add differentiable_id
  have key : ∀ n, 0 < n → ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖Thurston.z (κ w) n‖ ≤ S * ‖s w‖ :=
    fun n hn w hw =>
    by
    have hwb : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
    have h1 :=
      hSb (fun w => Thurston.z (κ w) n / s w)
        (((hzd n).comp hκd).differentiableOn.div s1 s0) (fun x hx => ?_) ?_ w hw
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (s0 w hwb))] at h1; exact h1
    · refine ⟨div_ne_zero (hno _ (hκ x hx) n hn) (s0 x hx), fun e => ?_⟩
      rw [div_eq_one_iff_eq (s0 x hx)] at e
      refine hno _ (hκ x hx) (n + 1) n.succ_pos ?_
      change (f (κ x))^[n + 1] 0 = 0
      rw [Function.iterate_succ_apply']
      change Thurston.z (κ x) n ^ 2 + κ x = 0
      rw [e, s2 x hx]; ring
    · have h2 : κ 0 = c₀ := by simp [κ]
      rw [norm_div, h2]
      exact div_le_div_of_nonneg_right (mem_M_iff.1 hM n) (norm_nonneg _)
  refine
    hc₀.2
      (mem_interior_iff_mem_nhds.2
        (mem_of_superset (ball_mem_nhds c₀ (half_pos hρ)) fun c hc => ?_))
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  set w := (c - c₀) / ρ
  have e : κ w = c := by simp only [κ, w]; rw [mul_div_cancel₀ _ hρ']; ring
  have hw : ‖w‖ ≤ 1 / 2 :=
    by
    rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]
    have := mem_ball_iff_norm.1 hc; linarith
  change Bornology.IsBounded (range fun n : ℕ => (f c)^[n] 0)
  refine isBounded_iff_forall_norm_le.2 ⟨max 0 (S * ‖s w‖), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have := key n hn w hw; rw [e] at this; exact this.trans (le_max_right _ _)

/-- **centers converge to every boundary point**; `n j` is the exact period -/
theorem centers {y₀ : M} (hy : (y₀ : ℂ) ∈ frontier M) :
    ∃ (y : ℕ → M) (n : ℕ → ℕ),
      Tendsto y atTop (𝓝 y₀) ∧
        ∀ j, 1 ≤ n j ∧ (f (y j))^[n j] 0 = 0 ∧ ∀ i, 0 < i → i < n j → (f (y j))^[i] 0 ≠ 0 :=
  by
  classical
  obtain ⟨c, hc, hl⟩ := mem_closure_iff_seq_limit.1 (centers_dense hy)
  have h1 : ∀ j, ∃ n, 0 < n ∧ (f (c j))^[n] 0 = 0 := hc
  refine
    ⟨fun j => ⟨c j, by obtain ⟨n, a, b⟩ := h1 j; exact per_mem a b⟩, fun j =>
      Nat.find (h1 j), tendsto_subtype_rng.2 hl, fun j =>
      ⟨(Nat.find_spec (h1 j)).1, (Nat.find_spec (h1 j)).2, fun i hi hin h =>
        Nat.find_min (h1 j) hin ⟨hi, h⟩⟩⟩

/-! ## A direction transverse to the class of a center -/

variable {U Q T : Set ℂ}

theorem exists_dir (hU : IsOpen U) (hb : Bornology.IsBounded U) {m : Tan U} {n : ℕ}
    (hn : 1 ≤ n) (horb : ∀ i, (fn m)^[i] 0 ∈ U) (hper : (fn m)^[n] 0 = 0) (hmin : ∀ i,
    0 < i → i < n → (fn m)^[i] 0 ≠ 0) :
    ∃ v, fderiv ℂ (fun h : Tan U => (fn h)^[n] 0) m v ≠ 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  set c : ℕ → ℂ := fun i => (fn m)^[i] 0 with hc
  -- a function that vanishes on the critical orbit except at its last point
  obtain ⟨F, F1, F2, F3, F4⟩ : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (fun z => F z - F 0) =O[𝓝 0]
      (fun z : ℂ => z ^ 3) ∧ (∀ i < p, F (c i) = 0) ∧ F (c p) ≠ 0 := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨fun _ => 1, by fun_prop, by simpa using Asymptotics.isBigO_zero _ _,
        fun i hi => absurd hi (Nat.not_lt_zero _), one_ne_zero⟩
    · let q : ℂ → ℂ := fun z => ∏ i ∈ Finset.Ico 1 p, (z - c i)
      have hq : Differentiable ℂ q := by fun_prop
      refine ⟨fun z => z ^ 3 * q z, by fun_prop, ?_, fun i hi => ?_, mul_ne_zero (pow_ne_zero
          3 (hmin p hp p.lt_succ_self)) (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2
          fun e => ?_)⟩
      · have h1 : (fun z : ℂ => z ^ 3 * q z) =O[𝓝 0] fun z : ℂ => z ^ 3 := by
          simpa using (Asymptotics.isBigO_refl (fun t : ℂ => t ^ 3) (𝓝 0)).mul
              ((hq.continuous.tendsto 0).isBigO_one ℂ)
        exact h1.congr_left fun z => by ring
      · rcases Nat.eq_zero_or_pos i with rfl | h0
        · simp [hc]
        · change c i ^ 3 * q (c i) = 0
          rw [show q (c i) = 0 from Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨h0, hi⟩)
              (sub_self _), mul_zero]
      · -- the points of the orbit are distinct
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
        refine hmin (1 + i) (by omega) (by omega) ?_
        have h3 : (fn m)^[1] (c p) = 0 := by rw [hc]; simp only; rw [←
            Function.iterate_add_apply, add_comm]; exact hper
        rw [e, hc] at h3
        simpa only [← Function.iterate_add_apply] using h3
  obtain ⟨v, hv⟩ := exists_tan hb F1.diffContOnCl F2
  have hline : ∀ (l : ℂ) z, z ∈ U → fn (m + l • v) z = fn m z + l * F z := fun l z hz => by
    rw [fn_line m v l (subset_closure hz), fn_of v (subset_closure hz), hv, add_sub_cancel_right]
  have hit : ∀ (l : ℂ), ∀ i ≤ p, (fn (m + l • v))^[i] 0 = c i := fun l i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), hline l _ (horb i), F3 i (by omega),
          mul_zero, add_zero]
      simp only [hc, Function.iterate_succ_apply']
  have hval : ∀ l : ℂ, (fn (m + l • v))^[p + 1] 0 = l * F (c p) := fun l => by
    rw [Function.iterate_succ_apply', hit l p le_rfl, hline l _ (horb p)]
    have : fn m (c p) = 0 := by rw [← hper, Function.iterate_succ_apply']
    rw [this, zero_add]
  refine ⟨v, fun h0 => F4 ?_⟩
  have d1 : HasDerivAt (fun l : ℂ => m + l • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add m; simpa using this
  have d2 : HasDerivAt (fun l : ℂ => (fn (m + l • v))^[p + 1] 0) (fderiv ℂ (fun h : Tan U =>
      (fn h)^[p + 1] 0) m v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℂ) (l := fun h : Tan U => (fn h)^[p + 1] 0) ?_ d1
    rw [zero_smul, add_zero]
    exact (psi_an hU m 0 (p + 1) fun i _ => horb i).differentiableAt.hasFDerivAt
  have d3 : HasDerivAt (fun l : ℂ => (fn (m + l • v))^[p + 1] 0) (F (c p)) 0 := by
    simp only [hval]; simpa using (hasDerivAt_id (0 : ℂ)).mul_const (F (c p))
  rw [d3.unique d2, h0]

/-! ## Mating, in the slice -/

/-- the maps of `Mating` are points of the slice, near its base point -/
theorem mate {y₀ : M} {g : ℂ → ℂ} {V' V U₀ U₁ : Set ℂ} {y : ℕ → M} {G : ℕ → ℂ → ℂ}
    (hg : QL g V' V) (hU₁ : U₁ ⊆ U₀) (hU₀ : U₀ ⊆ V') (hG : TendstoUniformlyOn G g atTop U₀)
    (hGj :
      ∀ᶠ j in atTop,
        DifferentiableOn ℂ (G j) U₀ ∧
          Nrm (G j) ∧ ∃ E P, QL (G j) E P ∧ U₁ ⊆ E ∧ Cls (y j) (G j) E)
    {h₀ : Tan U} (S : Slice y₀ U Q h₀) (hUo₀ : IsOpen U₀) (hcl : closure U ⊆ U₁)
    (he : EqOn (fn h₀) g U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ m ∈ ball h₀ ε, Cls (y j) (fn m) (cs (fn m) U Q) :=
  by
  obtain ⟨W, hW⟩ := S.src
  have hU := hW.isOpen
  have hbd : Bornology.IsBounded U := hW.2.1.isBounded.subset subset_closure
  obtain ⟨T, -, -, hT⟩ := good_near S
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 hT
  have he' : EqOn (fn h₀) g (closure U) := by
    refine
      he.of_subset_closure (fn_diff h₀).2
        (hg.diff.continuousOn.mono (hcl.trans (hU₁.trans hU₀))) subset_closure le_rfl
  have hη : 0 < min ε δ / 2 := by positivity
  filter_upwards [hGj, Metric.tendstoUniformlyOn_iff.1 hG _ hη] with j
    ⟨g1, g2, E, P, g3, g4, g5⟩ g6
  obtain ⟨m, hm⟩ :=
    exists_tan (U := U) (F := fun z => G j z - z ^ 2) hbd
      (DifferentiableOn.diffContOnCl fun z hz =>
        (((g1.differentiableAt (hUo₀.mem_nhds (hU₁ (hcl hz)))).sub
            (by fun_prop))).differentiableWithinAt)
      (g2.congr_left fun z => by ring)
  have hmG : ∀ z ∈ closure U, fn m z = G j z := fun z hz => by
    rw [fn_of m hz, hm ⟨z, hz⟩]
    ring
  have hd : ‖m - h₀‖ ≤ min ε δ / 2 :=
    tan_dist_le hη.le fun z hz => by
      rw [hmG z hz, he' hz, ← dist_eq_norm, dist_comm]
      exact (g6 z (hU₁ (hcl hz))).le
  have hlt : ‖m - h₀‖ < min ε δ := hd.trans_lt (half_lt_self (by positivity))
  have hgood := hδ' m (mem_ball_iff_norm.2 (hlt.trans_le (min_le_right _ _)))
  refine ⟨m, mem_ball_iff_norm.2 (hlt.trans_le (min_le_left _ _)), ?_⟩
  have hcsU : cs (fn m) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have e1 : EqOn (fn m) (G j) (cs (fn m) U Q) := fun z hz =>
    hmG z (subset_closure (hcsU hz))
  have hK : Kf (fn m) (cs (fn m) U Q) = Kf (G j) E :=
    by
    rw [Kf_congr e1]
    exact
      McM.mcm511 _ _ _ _ _ g3 (hgood.ql.congr e1) fun z hz =>
        g4 (hcl (subset_closure (hcsU hz)))
  exact
    g5.transfer hK hU (by rw [← hK]; exact Kf_subset.trans hcsU) fun z hz =>
      (hmG z (subset_closure hz)).symm

/-! ## The ends of the vertical segments -/

/-- **One `r` and one ball for all classes near `y₀`.** -/
theorem ends (hU : IsOpen U) (hQU : Q ⊆ U) (hT : IsCompact T) (hTQ : T ⊆ Q) {y₀ : M}
    {h₀ e : Tan U} {W : Set (Tan U)} (hG : ∀ h ∈ W, Good U Q T h) {r : ℝ} (hr : 0 < r)
    (huniq : ∀ l : ℂ, ‖l‖ ≤ r → Cls y₀ (fn (h₀ + l • e)) (cs (fn (h₀ + l • e)) U Q) → l = 0)
    (hrW : ∀ᶠ h in 𝓝 h₀, ∀ l : ℂ, ‖l‖ ≤ r → h + l • e ∈ W) :
    ∀ᶠ p : Tan U × M in 𝓝 (h₀, y₀),
      ∀ l : ℂ,
        ‖l‖ ≤ r → Cls p.2 (fn (p.1 + l • e)) (cs (fn (p.1 + l • e)) U Q) → ‖l‖ < r / 2 :=
  by
  by_contra hcon
  have h1 := (continuous_fst.tendsto (h₀, y₀)).eventually hrW
  obtain ⟨p, hp, hs⟩ :=
    exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually h1)
  have h2 :
    ∀ j,
      ∃ l : ℂ,
        ‖l‖ ≤ r ∧
          Cls (p j).2 (fn ((p j).1 + l • e)) (cs (fn ((p j).1 + l • e)) U Q) ∧
            r / 2 ≤ ‖l‖ :=
    fun j => by have := (hs j).1; push Not at this; exact this
  choose l l1 l2 l3 using h2
  obtain ⟨l₀, hl₀, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : ℂ) r).tendsto_subseq fun n =>
      mem_closedBall_zero_iff.2 (l1 n)
  have hl₀' := mem_closedBall_zero_iff.1 hl₀
  have a1 : Tendsto (fun j => (p (φ j)).1 + l (φ j) • e) atTop (𝓝 (h₀ + l₀ • e)) :=
    (((continuous_fst.tendsto _).comp hp).comp hφ.tendsto_atTop).add (hlim.smul_const e)
  have a2 : Tendsto (fun j => (p (φ j)).2) atTop (𝓝 y₀) :=
    ((continuous_snd.tendsto _).comp hp).comp hφ.tendsto_atTop
  have h3 :=
    Good.cls_lim hU hQU hT hTQ (hG _ (hrW.self_of_nhds l₀ hl₀'))
      (fun j => hG _ ((hs (φ j)).2 _ (l1 _))) a1 a2 fun j => l2 _
  have h4 : r / 2 ≤ ‖l₀‖ := ge_of_tendsto' hlim.norm fun j => l3 _
  rw [huniq l₀ hl₀' h3, norm_zero] at h4
  linarith

/-! ## The theorem -/

/-- **P9: near `h₀` the class `y₀` and the classes of centers `y j → y₀` are graphs over one
ball.** -/
theorem graphs (hMat : Mating) (hUn : UniqLine) : Graphs := by
  intro y₀ g V' V hy₀ hg hgn hgc
  obtain ⟨y, n, hyl, hyn⟩ := centers hy₀
  obtain ⟨U₀, U₁, G, I, u1, u2, u3, u4, u5, u6, -, u7⟩ := hMat y₀ g V' V y hy₀ hg hgn hgc hyl
  obtain ⟨N₁, o1, o2, o3⟩ := hUn y₀ g V' V hy₀ hg hgn hgc
  obtain ⟨N₂, p1, p2, p3, -⟩ := exists_open_between_and_isCompact_closure hg.isCompact_Kf u2 u3
  refine ⟨N₁ ∩ N₂, o1.inter p1, subset_inter o2 p2, fun U Q h₀ hUN he S => ?_⟩
  obtain ⟨e, ρ₁, hρ₁, huniq⟩ := o3 U Q h₀ (fun z hz => ⟨(hUN hz).1.1, (hUN hz).2⟩) he S
  obtain ⟨T, hT, hTQ, hgood⟩ := good_near S
  obtain ⟨ρ₂, hρ₂, hgood⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  obtain ⟨X, hX⟩ := S.src
  have hU := hX.isOpen
  have hbd : Bornology.IsBounded U := hX.2.1.isBounded.subset subset_closure
  have hQU : Q ⊆ U := subset_closure.trans S.subQ
  have h0U : (0 : ℂ) ∈ U := hX.zero_mem
  have : CompleteSpace (Tan U) := complete hU h0U
  have hcl : closure U ⊆ U₁ := (closure_mono fun z hz => (hUN hz).1.2).trans p3
  -- the open set and the length of the segments
  set ρ := min ρ₁ ρ₂ with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ hρ₂
  set W := ball h₀ ρ with hW
  have hWG : ∀ h ∈ W, Good U Q T h := fun h hh => hgood h (ball_subset_ball (min_le_right _ _) hh)
  have hWu : ∀ x : M, ∀ h ∈ W, ∀ l : ℂ, h + l • e ∈ W → Cls x (fn h) (cs (fn h) U Q)
      → Cls x (fn (h + l • e)) (cs (fn (h + l • e)) U Q) → l = 0 := fun x h hh l hl =>
    huniq h (ball_subset_ball (min_le_left _ _) hh) l (ball_subset_ball (min_le_left _ _) hl) x
  set r := ρ / (2 * (‖e‖ + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hre : r * ‖e‖ ≤ ρ / 2 := by
    have h1 : r * (‖e‖ + 1) = ρ / 2 := by rw [hr]; field_simp
    nlinarith [norm_nonneg e]
  have hseg : ∀ h ∈ ball h₀ (ρ / 2), ∀ l : ℂ, ‖l‖ ≤ r → h + l • e ∈ W := fun h hh l hl => by
    rw [mem_ball_iff_norm] at hh ⊢
    have h1 : ‖l • e‖ ≤ ρ / 2 := by rw [norm_smul]; exact
        (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans hre
    calc ‖h + l • e - h₀‖ = ‖(h - h₀) + l • e‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < ρ := by linarith
  -- the ball
  have hend := ends (e := e) hU hQU hT hTQ hWG hr0 (fun l hl c => hWu y₀ h₀ (mem_ball_self hρ0)
      l (hseg _ (mem_ball_self (half_pos hρ0)) l hl) S.cls c)
    (by filter_upwards [ball_mem_nhds h₀ (half_pos hρ0)] with h hh using hseg h hh)
  rw [nhds_prod_eq] at hend
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hend
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 hA
  set ρ₀ := min δ (ρ / 2) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min hδ (half_pos hρ0)
  have b1 : ball h₀ ρ₀ ⊆ ball h₀ δ := ball_subset_ball (min_le_left _ _)
  have b2 : ball h₀ ρ₀ ⊆ ball h₀ (ρ / 2) := ball_subset_ball (min_le_right _ _)
  have hB0 : B y₀ := hB.self_of_nhds
  -- the graphs of the centers
  have hmate := mate hg u4 u5 u6 (u7.mono fun j hj => ⟨hj.1, hj.2.1,
      by obtain ⟨E, P, h1, h2, -, h3, -⟩ := hj.2.2.1; exact ⟨E, P, h1, h2, h3⟩⟩) S u1 hcl he hρ₀0
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((hyl.eventually hB).and hmate)
  have hgr : ∀ j, ∃ Λ : Tan U → ℂ, AnalyticOnNhd ℂ Λ (ball h₀ ρ₀) ∧ ∀ h ∈ ball h₀ ρ₀,
      ‖Λ h‖ < r / 2 ∧ ∀ l : ℂ, ‖l‖ ≤ r → (Cls (y (j + J)) (fn (h + l • e)) (cs (fn (h + l • e))
      U Q) ↔ l = Λ h) := fun j => by
    obtain ⟨j1, j2⟩ := hJ (j + J) (Nat.le_add_left _ _)
    obtain ⟨n1, n2, n3⟩ := hyn (j + J)
    refine graph (C := fun h => Cls (y (j + J)) (fn h) (cs (fn h) U Q)) isOpen_ball (hWu _)
        (fun m hm c => ?_) (fun h k hh hk hl c => Good.cls_lim hU hQU hT hTQ (hWG k hk)
        (fun i => hWG _ (hh i)) hl tendsto_const_nhds c)
      hr0 (fun h hh => hseg h (b2 hh)) (fun h hh l hl => hAB (hδ' h (b1 hh)) j1 l hl) j2
    have hql := (hWG m hm).ql
    have horb : ∀ i, (fn m)^[i] 0 ∈ U := fun i => (cs_subset _ _ _ (c.1 i)).1
    exact ⟨fun h => (fn h)^[n (j + J)] 0, psi_an hU m 0 _ fun i _ => horb i, Good.local_eq hU hQU
        hT hTQ (by filter_upwards [isOpen_ball.mem_nhds hm] with h hh using hWG h hh) c n1 n2,
      exists_dir hU hbd n1 horb ((cls_per hql c _).2 n2) fun i hi hin h => n3 i hi hin ((cls_per
          hql c i).1 h)⟩
  choose Λ hΛa hΛ using hgr
  have hyl' : Tendsto (fun j => y (j + J)) atTop (𝓝 y₀) := hyl.comp (tendsto_add_atTop_nat J)
  -- limits of the graphs
  have hsub : ∀ h ∈ ball h₀ ρ₀, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∃ l : ℂ, ‖l‖ ≤ r / 2 ∧ Cls y₀
      (fn (h + l • e)) (cs (fn (h + l • e)) U Q) ∧ ∃ ψ : ℕ → ℕ, Tendsto (fun i => Λ (φ (ψ i)) h)
      atTop (𝓝 l) := fun h hh φ hφ => by
    obtain ⟨l, hl, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).tendsto_subseq fun i =>
        mem_closedBall_zero_iff.2 ((hΛ (φ i) h hh).1.le)
    have hl' := mem_closedBall_zero_iff.1 hl
    have hin : ∀ i, ‖Λ (φ (ψ i)) h‖ ≤ r := fun i => by have := (hΛ (φ (ψ i)) h hh).1; linarith
    exact ⟨l, hl', Good.cls_lim hU hQU hT hTQ (hWG _ (hseg h (b2 hh) l (by linarith)))
        (fun i => hWG _ (hseg h (b2 hh) _ (hin i))) (tendsto_const_nhds.add (hlim.smul_const e))
        (hyl'.comp (hφ.comp hψ.tendsto_atTop)) fun i => ((hΛ (φ (ψ i)) h hh).2 _ (hin i)).2 rfl,
        ψ, hlim⟩
  have hex : ∀ h ∈ ball h₀ ρ₀, ∃ l : ℂ, ‖l‖ ≤ r / 2 ∧ Cls y₀ (fn (h + l • e)) (cs (fn (h + l • e))
      U Q) := fun h hh => by
    obtain ⟨l, h1, h2, -⟩ := hsub h hh id tendsto_id; exact ⟨l, h1, h2⟩
  choose! Λ₀ hΛ₀ hΛ₀c using hex
  have hun : ∀ h ∈ ball h₀ ρ₀, ∀ l : ℂ, ‖l‖ ≤ r → Cls y₀ (fn (h + l • e)) (cs (fn (h + l • e))
      U Q) → l = Λ₀ h := fun h hh l hl c => by
    have h1 : h + l • e = h + Λ₀ h • e + (l - Λ₀ h) • e := shift h e l (Λ₀ h)
    have h2 := hseg h (b2 hh) l hl
    rw [h1] at h2 c
    exact sub_eq_zero.1 (hWu y₀ _ (hseg h (b2 hh) _ (by have := hΛ₀ h hh; linarith))
        _ h2 (hΛ₀c h hh) c)
  have hlim : ∀ h ∈ ball h₀ ρ₀, Tendsto (fun j => Λ j h) atTop (𝓝 (Λ₀ h)) := fun h hh =>
      tendsto_of_subseq_tendsto fun φ hφ => by
    obtain ⟨l, h1, h2, ψ, h3⟩ := hsub h hh φ hφ
    exact ⟨ψ, hun h hh l (by linarith) h2 ▸ h3⟩
  have hbΛ : ∀ j, ∀ h ∈ ball h₀ ρ₀, ‖Λ j h‖ < r := fun j h hh => (hΛ j h hh).1.trans (half_lt_self
      hr0)
  exact ⟨e, ρ₀, r, fun j => y (j + J), fun j => n (j + J), Λ, Λ₀, hρ₀0, hr0, hyl',
      fun j => ⟨(hyn _).1, (hyn _).2.1⟩, hΛa, Ly.analytic_lim hΛa (fun j h hh => (hbΛ j h hh).le)
      hlim, hlim,
    fun j h hh => ⟨hbΛ j h hh, fun l hl => (hΛ j h hh).2 l hl.le⟩,
    fun h hh => ⟨(hΛ₀ h hh).trans_lt (half_lt_self hr0), fun l hl => ⟨hun h hh l hl.le,
        fun h1 => h1 ▸ hΛ₀c h hh⟩⟩⟩

end MLC.Lg
