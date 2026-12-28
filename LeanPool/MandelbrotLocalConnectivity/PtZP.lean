/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReJ
public import LeanPool.MandelbrotLocalConnectivity.NcG
public import LeanPool.MandelbrotLocalConnectivity.RgG
public import LeanPool.MandelbrotLocalConnectivity.LitRenA
public import LeanPool.MandelbrotLocalConnectivity.LevA
public import LeanPool.MandelbrotLocalConnectivity.SdH

/-! # The comparison map (`Re.Cmp`), III: paths to a point of a strip

`notes-review/PartB-blueprint.md`, 8.5 (last legs).
* `lnd_sc`: two paths in a simply connected open set `V` from one point to `a ∈ V`, that do not
  meet `a` before the end, are homotopic in `V \ {a}`; there is no condition on the number of
  turns around `a`, since the homotopy is allowed to turn at the end;
* `lnd_tail`: a common part at the beginning can be added;
* `strip_sc`: the strips are simply connected. -/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Pt
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.PBw (Lnd)

/-! ## 1. Paths into a point -/

/-- a logarithm of a path before the end -/
lemma log_path {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (h0 : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ 0) {l : ℂ} (hl : exp l = γ 0) :
    ∃ L : ℝ → ℂ,
      ContinuousOn L (Ico 0 1) ∧ L 0 = l ∧ ∀ t ∈ Ico (0 : ℝ) 1, exp (L t) = γ t :=
  by
  have hG : IsCoveringMapOn exp ({0}ᶜ : Set ℂ) := isCoveringMapOn_exp
  exact KahnTreeB.plift hG (hγ.mono Ico_subset_Icc_self) h0 hl

/-- the case of the disk -/
lemma lnd_disk {α β : ℝ → ℂ} (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (mα : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ ball (0 : ℂ) 1)
    (mβ : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ ball (0 : ℂ) 1) (nα : ∀ t ∈ Ico (0 : ℝ) 1, α t ≠ 0)
    (nβ : ∀ t ∈ Ico (0 : ℝ) 1, β t ≠ 0) (e0 : α 0 = β 0) (e1 : α 1 = 0) (e1' : β 1 = 0) :
    ∃ k : ℝ × ℝ → ℂ,
      ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, k (0, t) = α t ∧ k (1, t) = β t) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, k (s, 0) = α 0 ∧ k (s, 1) = 0) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, k (s, t) ∈ ball (0 : ℂ) 1) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, k (s, t) ≠ 0 :=
  by
  have z0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  obtain ⟨A, A1, A2, A3⟩ := log_path hα nα (exp_log (nα 0 z0))
  obtain ⟨B, B1, B2, B3⟩ := log_path hβ nβ (l := log (α 0)) ((exp_log (nα 0 z0)).trans e0)
  let k : ℝ × ℝ → ℂ := fun q =>
    if q.2 < 1 then exp ((1 - q.1 : ℝ) * A q.2 + (q.1 : ℝ) * B q.2) else 0
  have k1 : ∀ s t, t < 1 → k (s, t) = exp ((1 - s : ℝ) * A t + (s : ℝ) * B t) :=
    fun s t ht => by simp only [k, ht, ite_true]
  have k2 : ∀ s, k (s, 1) = 0 := fun s => by simp [k]
  have bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖k (s, t)‖ ≤ max ‖α t‖ ‖β t‖ :=
    fun s hs t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · have a0 : 0 < ‖α t‖ := norm_pos_iff.2 (nα t ⟨ht.1, h⟩)
      have b0 : 0 < ‖β t‖ := norm_pos_iff.2 (nβ t ⟨ht.1, h⟩)
      have hA : (A t).re = Real.log ‖α t‖ := by
        rw [← A3 t ⟨ht.1, h⟩, norm_exp, Real.log_exp]
      have hB : (B t).re = Real.log ‖β t‖ := by
        rw [← B3 t ⟨ht.1, h⟩, norm_exp, Real.log_exp]
      have m0 : 0 < max ‖α t‖ ‖β t‖ := lt_max_of_lt_left a0
      rw [k1 _ _ h, norm_exp, ← Real.exp_log m0, Real.exp_le_exp, add_re, re_ofReal_mul,
        re_ofReal_mul, hA, hB]
      have h1 := Real.log_le_log a0 (le_max_left ‖α t‖ ‖β t‖)
      have h2 := Real.log_le_log b0 (le_max_right ‖α t‖ ‖β t‖)
      have h3 := hs.1; have h4 := hs.2
      nlinarith
    · rw [k2, norm_zero]; exact (norm_nonneg _).trans (le_max_left _ _)
  refine
    ⟨k, fun q hq => ?_, fun t ht => ?_, fun s hs => ⟨?_, k2 s⟩, fun s hs t ht => ?_,
      fun s hs t ht => ?_⟩
  · obtain ⟨s, t⟩ := q
    rcases hq.2.2.lt_or_eq with h | h
    · have h : t < 1 := h
      have h1 :
        ContinuousWithinAt
          (fun q : ℝ × ℝ => exp ((1 - q.1 : ℝ) * A q.2 + (q.1 : ℝ) * B q.2))
          (Icc 0 1 ×ˢ Ico 0 1) (s, t) :=
        by
        have a1 : ContinuousWithinAt (fun q : ℝ × ℝ => A q.2) (Icc 0 1 ×ˢ Ico 0 1) (s, t) :=
          (A1 t ⟨hq.2.1, h⟩).comp (f := Prod.snd) (s := Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
            continuousWithinAt_snd fun q hq => hq.2
        have a2 : ContinuousWithinAt (fun q : ℝ × ℝ => B q.2) (Icc 0 1 ×ˢ Ico 0 1) (s, t) :=
          (B1 t ⟨hq.2.1, h⟩).comp (f := Prod.snd) (s := Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
            continuousWithinAt_snd fun q hq => hq.2
        have a3 :
          ContinuousWithinAt (fun q : ℝ × ℝ => ((1 - q.1 : ℝ) : ℂ)) (Icc 0 1 ×ˢ Ico 0 1)
            (s, t) :=
          by fun_prop
        have a4 :
          ContinuousWithinAt (fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ)) (Icc 0 1 ×ˢ Ico 0 1)
            (s, t) :=
          by fun_prop
        exact ((a3.mul a1).add (a4.mul a2)).cexp
      have hn : {q : ℝ × ℝ | q.2 < 1} ∈ 𝓝 (s, t) :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds h
      have h2 : ContinuousWithinAt k (Icc 0 1 ×ˢ Ico 0 1) (s, t) :=
        h1.congr (fun q hq => k1 q.1 q.2 hq.2.2) (k1 s t h)
      exact
        h2.mono_of_mem_nhdsWithin
          (by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with q h3 h4 using
              ⟨h3.1, h3.2.1, h4⟩)
    · have h : t = 1 := h
      subst h
      rw [ContinuousWithinAt, k2, tendsto_zero_iff_norm_tendsto_zero]
      have h1 :
        Tendsto (fun q : ℝ × ℝ => max ‖α q.2‖ ‖β q.2‖) (𝓝[Icc 0 1 ×ˢ Icc 0 1] (s, 1))
          (𝓝 0) :=
        by
        have a1 : ContinuousWithinAt (fun q : ℝ × ℝ => α q.2) (Icc 0 1 ×ˢ Icc 0 1) (s, 1) :=
          (hα 1 Re.i1).comp (f := Prod.snd) (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
            continuousWithinAt_snd fun q hq => hq.2
        have a2 : ContinuousWithinAt (fun q : ℝ × ℝ => β q.2) (Icc 0 1 ×ˢ Icc 0 1) (s, 1) :=
          (hβ 1 Re.i1).comp (f := Prod.snd) (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
            continuousWithinAt_snd fun q hq => hq.2
        have := (a1.norm.sup a2.norm).tendsto
        simpa [e1, e1'] using this
      exact
        squeeze_zero' (.of_forall fun _ => norm_nonneg _)
          (by filter_upwards [self_mem_nhdsWithin] with q hq using bd q.1 hq.1 q.2 hq.2) h1
  · rcases ht.2.lt_or_eq with h | rfl
    · rw [k1 _ _ h, k1 _ _ h]
      simp only [sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, sub_self,
        zero_add]
      exact ⟨A3 t ⟨ht.1, h⟩, B3 t ⟨ht.1, h⟩⟩
    · rw [k2, k2, e1, e1']; exact ⟨rfl, rfl⟩
  · rw [k1 _ _ one_pos, A2, B2, ← add_mul, ← ofReal_add, sub_add_cancel, ofReal_one,
      one_mul, exp_log (nα 0 z0)]
  · rw [mem_ball_zero_iff]
    exact
      (bd s hs t ht).trans_lt
        (max_lt (mem_ball_zero_iff.1 (mα t ht)) (mem_ball_zero_iff.1 (mβ t ht)))
  · rw [k1 _ _ ht.2]; exact exp_ne_zero _

/-- **Two paths into a point of a simply connected open set** -/
theorem lnd_sc {V : Set ℂ} (hV : IsOpen V) (hs : IsSimplyConnected V) (hn : V ≠ univ)
    {α β : ℝ → ℂ} (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (mα : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ V) (mβ : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ V)
    (nα : ∀ t ∈ Ico (0 : ℝ) 1, α t ≠ α 1) (nβ : ∀ t ∈ Ico (0 : ℝ) 1, β t ≠ α 1)
    (e0 : α 0 = β 0) (e1 : β 1 = α 1) : Lnd (V \ {α 1}) α β :=
  by
  obtain ⟨φ, χ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    Sd.riemannMapping V hV hs.isPathConnected.isConnected.isPreconnected hn
      (fun K hK hKc x hx hb => TwoRiemann.no_holes hV hs hK hKc hx hb) (α 1) (mα 1 Re.i1)
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 : χ (α 1) = 0 := by rw [← h7, h5 0 z0]
  have hne : ∀ z ∈ V, z ≠ α 1 → χ z ≠ 0 := fun z hz h h' => h (by rw [← h6 z hz, h', h7])
  obtain ⟨k, k1, k2, k3, k4, k5⟩ :=
    lnd_disk (α := χ ∘ α) (β := χ ∘ β) (h3.continuousOn.comp hα mα)
      (h3.continuousOn.comp hβ mβ) (fun t ht => h4 (mα t ht)) (fun t ht => h4 (mβ t ht))
      (fun t ht => hne _ (mα t (Ico_subset_Icc_self ht)) (nα t ht))
      (fun t ht => hne _ (mβ t (Ico_subset_Icc_self ht)) (nβ t ht)) (congrArg χ e0) x0
      (by simp only [Function.comp]; rw [e1, x0])
  refine
    ⟨fun q => φ (k q), h1.continuousOn.comp k1 fun q hq => k4 q.1 hq.1 q.2 hq.2, fun t ht =>
      ?_, fun s hs => ?_, fun s hs t ht => ?_⟩
  · simp only [k2 t ht, Function.comp]; exact ⟨h6 _ (mα t ht), h6 _ (mβ t ht)⟩
  · simp only [k3 s hs, Function.comp]; exact ⟨h6 _ (mα 0 Re.i0), h7⟩
  · have h8 := k4 s hs t (Ico_subset_Icc_self ht)
    refine ⟨h2 h8, fun h9 => k5 s hs t ht ?_⟩
    have h9 : φ (k (s, t)) = α 1 := h9
    rw [← h5 _ h8, h9, x0]

/-- **a common part at the beginning** -/
theorem lnd_tail {P : Set ℂ} {α β : ℝ → ℂ} {s₀ : ℝ} (h0 : 0 ≤ s₀) (h1 : s₀ < 1)
    (hα : ContinuousOn α (Icc 0 1)) (he : EqOn α β (Icc 0 s₀))
    (hP : ∀ t ∈ Icc 0 s₀, α t ∈ P)
    (h : Lnd P (fun u => α (s₀ + (1 - s₀) * u)) (fun u => β (s₀ + (1 - s₀) * u))) :
    Lnd P α β := by
  obtain ⟨k, k1, k2, k3, k4⟩ := h
  have hd : 0 < 1 - s₀ := by linarith
  let v : ℝ → ℝ := fun t => (t - s₀) / (1 - s₀)
  have v1 : ∀ t, s₀ + (1 - s₀) * v t = t := fun t => by simp only [v]; field_simp; ring
  have v2 : ∀ t, s₀ ≤ t → t ≤ 1 → v t ∈ Icc (0 : ℝ) 1 := fun t h2 h3 =>
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have v3 : ∀ t, s₀ ≤ t → t < 1 → v t ∈ Ico (0 : ℝ) 1 := fun t h2 h3 =>
    ⟨div_nonneg (by linarith) hd.le, (div_lt_one hd).2 (by linarith)⟩
  have v4 : v s₀ = 0 := by simp [v]
  have v5 : v 1 = 1 := div_self hd.ne'
  have vc : Continuous v := by simp only [v]; fun_prop
  have hσ : ∀ x : ℝ, x - s₀ + 1 / 2 ≤ 1 / 2 ↔ x ≤ s₀ := fun x => by
    constructor <;> intro h <;> linarith
  have hσ' : ∀ x : ℝ, 1 / 2 ≤ x - s₀ + 1 / 2 ↔ s₀ ≤ x := fun x => by
    constructor <;> intro h <;> linarith
  refine
    ⟨fun q => if q.2 - s₀ + 1 / 2 ≤ 1 / 2 then α q.2 else k (q.1, v q.2),
      Re.cut_cont (σ := fun q => q.2 - s₀ + 1 / 2) (by fun_prop)
        (hα.comp continuousOn_snd fun q hq => hq.1.2)
        (k1.comp (by fun_prop) fun q hq => ⟨hq.1.1, v2 _ ((hσ' q.2).1 hq.2) hq.1.2.2⟩)
        (fun q hq e => ?_),
      fun t ht => ?_, fun s hs => ⟨?_, ?_⟩, fun s hs t ht => ?_⟩
  · have e : q.2 = s₀ := by linarith
    rw [e, v4, (k3 _ hq.1).1]; simp
  · simp only [hσ t]
    split_ifs with h
    · exact ⟨rfl, he ⟨ht.1, h⟩⟩
    · have h2 := k2 _ (v2 t (not_le.1 h).le ht.2)
      simp only [v1] at h2; exact h2
  · simp only [hσ 0]; rw [ite_eq_left h0]
  · simp only [hσ 1]; rw [ite_eq_right (not_le.2 h1), v5, (k3 s hs).2]; simp
  · simp only [hσ t]
    split_ifs with h
    · exact hP t ⟨ht.1, h⟩
    · exact k4 s hs _ (v3 t (not_le.1 h).le ht.2)

/-! ## 2. The strips are simply connected -/

variable {n : ℕ} {t t' : ℝ} {c y y' : ℂ} {K : Set ℂ}

theorem strip_sc (L : Lv c n t t' y y' K) {i : ℕ} (hi : i < n) :
    IsSimplyConnected (Sp c n t t' y y' i) :=
  by
  have X := L.dyn
  have h0 : IsSimplyConnected (Sec' (Rb c) n y y' t t') :=
    by
    have hcl :
      IsClosed
        (ry (Rb c) y t ∪ ry (Rb c) y t' ∪
          (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n))) :=
      ((X.ry_closed L.A.C.land).union (X.ry_closed L.A.C.land')).union
        ((X.ry_closed L.A.l₃).union (X.ry_closed L.A.l₄))
    have unb : ∀ {θ p}, ¬Bornology.IsBounded (ry (Rb c) p θ) := fun {θ p} hb =>
      by
      obtain ⟨T, hT⟩ := X.inf _ hb
      have h1 : 0 < max T 1 := lt_max_of_lt_right one_pos
      exact hT θ _ (le_max_left T 1) h1 (Or.inr ⟨_, h1, rfl⟩)
    have hz :
      Rb c (t + (t' - t) / 2 ^ (n + 1)) 1 ∈
        (ry (Rb c) y t ∪ ry (Rb c) y t' ∪
            (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪
              ry (Rb c) y' (t' - (t' - t) / 2 ^ n)))ᶜ :=
      by
      by_contra h
      have h1 :=
        L.near (i := 0) (x := (t' - t) / 2 ^ n / 2) (s := 1)
          (by have := L.δ_pos 0; rw [pow_zero, one_mul] at this; linarith)
          (by have := L.δ_pos 0; rw [pow_zero, one_mul] at this ⊢; linarith) one_pos
      rw [Sp, Function.iterate_zero, image_id, Sec', connectedComponentIn_eq_empty h] at h1
      exact h1
    refine Nc.sc_comp hcl (fun x hx => ?_) hz
    rcases hx with (h | h) | h | h
    · exact ⟨_, fun w hw => Or.inl (Or.inl hw), h, X.ry_conn L.A.C.land, unb⟩
    · exact ⟨_, fun w hw => Or.inl (Or.inr hw), h, X.ry_conn L.A.C.land', unb⟩
    · exact ⟨_, fun w hw => Or.inr (Or.inl hw), h, X.ry_conn L.A.l₃, unb⟩
    · exact ⟨_, fun w hw => Or.inr (Or.inr hw), h, X.ry_conn L.A.l₄, unb⟩
  have hinj : InjOn (f c)^[i] (Sec' (Rb c) n y y' t t') :=
    by
    obtain ⟨Φ, b, ε, N, Z⟩ := L.X
    exact (Z.inj_i hi).mono subset_closure
  have hop : IsOpen (Sec' (Rb c) n y y' t t') := by have := L.strip_open 0; rwa [Sp,
      Function.iterate_zero, image_id] at this
  refine
    Lev.sc_img (ψ := Function.invFunOn (f c)^[i] (Sec' (Rb c) n y y' t t')) h0
      (Pseudo.f_iter_diff c i).continuous.continuousOn ?_ fun z hz =>
      hinj.leftInvOn_invFunOn hz
  rintro _ ⟨z, hz, rfl⟩
  rw [ContinuousWithinAt, hinj.leftInvOn_invFunOn hz]
  intro W hW
  obtain ⟨W', w1, w2, w3⟩ := _root_.mem_nhds_iff.1 hW
  refine
    mem_nhdsWithin_of_mem_nhds
      (mem_of_superset
        ((Pseudo.isOpenMap_iter c i _ (hop.inter w2)).mem_nhds ⟨z, ⟨hz, w3⟩, rfl⟩) ?_)
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  change Function.invFunOn _ _ _ ∈ W
  rw [hinj.leftInvOn_invFunOn hx]; exact w1 hx'

end MLC.Pt
