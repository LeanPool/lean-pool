/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbA
public import LeanPool.MandelbrotLocalConnectivity.TnAC

/-! # Tools for the pull-back argument (`Tun.PullBack`), II: the map `M`

Proof: `notes-review/PullBack-proof.md`, 2 (Lemma 2).
* `dyr_diff`: the points of a dynamic ray move holomorphically with the parameter, also below the
  potential of the critical point, as long as the ray exists;
* `dyr_inj`: different angles or potentials give different points;
* `dat`: the data of `LitRen.Dat`, `LitRen.Data` for a parameter of the copy;
* `def_ang`: over the wake the rays `2^i t`, `2^i t'`, `2^i (t + ℓ/2^n)`, `2^i (t' - ℓ/2^n)` exist
  down to potential `0`;
* `exists_M`: **for two parameters of the copy there is a quasiconformal homeomorphism of the
  plane that maps the points of these rays, and all points of large potential, to the points with
  the same angle and potential.**
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open NoWanderingDomains
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.DynR MLC.FinOrb MLC.WakeD
  MLC.ParamFacts MLC.RecordWire MLC.MilS
open MLC.Tun (Po Co)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (rayG cut)
open MLC.Btt (Phi Yb Rb)

section
variable {Y : ℂ → ℂ → ℂ} {c c₀ : ℂ} {θ θ' s s' u u' : ℝ}

lemma gr_cont : Continuous fun c => Gr c 0 := by
  have h2 : Continuous fun c : ℂ => (c, (0 : ℂ)) := by fun_prop
  refine Continuous.congr (LitRen.Gr_joint.comp h2) fun c => ?_
  simp only [Function.comp]

lemma dyr_diff_aux (hY : Boe Y) (k : ℕ) :
    ∀ (θ s u : ℝ),
      0 ≤ s →
        s < u →
          Def Y c₀ θ s →
            Gr c₀ 0 < 2 ^ k * u → DifferentiableAt ℂ (fun c => dyr Y c θ u) c₀ :=
  by
  induction k with
  | zero =>
    intro θ s u hs hu h hG
    rw [pow_zero, one_mul] at hG
    have h1 : ∀ᶠ c in 𝓝 c₀, Gr c 0 < u := gr_cont.continuousAt.eventually (gt_mem_nhds hG)
    obtain ⟨a1, a2⟩ := one_lt_exp (c := c₀) (ζ := u + 2 * π * I * θ) (by rwa [arg_re])
    have h2 : AnalyticAt ℂ (fun c : ℂ => (exp (u + 2 * π * I * θ), c)) c₀ :=
      analyticAt_const.prod analyticAt_id
    refine
      ((AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun c : ℂ =>
              (exp (u + 2 * π * I * θ), c)) (hY.an _ _ a1 a2)
              h2).differentiableAt).congr_of_eventuallyEq
        ?_
    filter_upwards [h1] with c hc using dyr_top hY hc
  | succ k ih =>
    intro θ s u hs hu h hG
    have h1 :=
      ih (2 * θ) (2 * s) (2 * u) (by linarith) (by linarith) h.map
        (by rw [pow_succ, mul_assoc] at hG; exact hG)
    have h2 : ContinuousAt (fun c => dyr Y c θ u) c₀ :=
      ContinuousAt.comp (g := fun p : ℂ × ℝ => dyr Y p.1 θ p.2) (f := fun c : ℂ => (c, u))
        (dyr_joint hY h hs hu) (by fun_prop)
    have h3 := DynR.near hY h hs (s' := (s + u) / 2) (by linarith) u one_pos
    refine
      Str.lift_diff (P := fun z => z ^ 2) (τ := fun c => dyr Y c θ u)
        (Eventually.of_forall fun z => by fun_prop) ?_ h2 ?_
    · have h4 := (h.ray hs).ne u hu 0
      have h5 :
        HasDerivAt (fun z : ℂ => z ^ 2) (((2 : ℕ) : ℂ) * dyr Y c₀ θ u ^ (2 - 1))
          (dyr Y c₀ θ u) :=
        hasDerivAt_pow 2 _
      rw [h5.deriv]
      simpa using h4
    · refine (h1.sub differentiableAt_id).congr_of_eventuallyEq ?_
      filter_upwards [h3] with c hc
      have h6 := dyr_step hc.1 (by linarith) (show (s + u) / 2 < u by linarith)
      change (dyr Y c θ u) ^ 2 + c = _ at h6
      simp only [Pi.sub_apply, id]
      rw [← h6, add_sub_cancel_right]

/-- **The points of a ray are holomorphic in the parameter.** -/
theorem dyr_diff (hY : Boe Y) (h : Def Y c₀ θ s) (hs : 0 ≤ s) (hu : s < u) :
    DifferentiableAt ℂ (fun c => dyr Y c θ u) c₀ :=
  by
  obtain ⟨k, hk⟩ := exists_pow (hs.trans_lt hu) (Gr c₀ 0)
  exact dyr_diff_aux hY k θ s u hs hu h hk

/-- **Different angles or potentials give different points.** -/
theorem dyr_inj (hY : Boe Y) (h : Def Y c θ s) (h' : Def Y c θ' s) (hs : 0 ≤ s) (hu : s < u)
    (hu' : s < u') (e : dyr Y c θ u = dyr Y c θ' u') : u = u' ∧ ∃ m : ℤ, θ' = θ + m :=
  by
  have e1 : u = u' := by rw [← dyr_gr hY h hs hu, e, dyr_gr hY h' hs hu']
  subst e1
  refine ⟨rfl, ?_⟩
  have hu0 := hs.trans_lt hu
  obtain ⟨k, hk⟩ := exists_pow hu0 (Gr c 0)
  have H := h.ray hs
  have H' := h'.ray hs
  have h2 : ∀ t, u ≤ t → ∀ k', k ≤ k' → Gr c 0 < 2 ^ k' * t := fun t ht k' hk' =>
    hk.trans_le (mul_le_mul (pow_le_pow_right₀ one_le_two hk') ht hu0.le (by positivity))
  obtain ⟨-, m, hm⟩ :=
    top_inj (θ := 2 ^ k * θ) (θ' := 2 ^ k * θ') hY hk hk
      (by rw [← H.dyn u hu k hk, e, H'.dyn u hu k hk])
  have h3 : EqOn (dyr Y c θ) (dyr Y c θ') (Ici u) :=
    by
    refine
      lift_unique (c := c) isPreconnected_Ici (H.cont.mono fun t ht => hu.trans_le ht)
        (H'.cont.mono fun t ht => hu.trans_le ht)
        (fun t ht => ⟨k, fun i _ => H.ne t (hu.trans_le ht) i, ?_⟩) self_mem_Ici e
    filter_upwards [self_mem_nhdsWithin] with t' ht'
    rw [H.dyn t' (hu.trans_le ht') k (h2 t' ht' k le_rfl),
      H'.dyn t' (hu.trans_le ht') k (h2 t' ht' k le_rfl), hm, DynR.top_add]
  have hT : Gr c 0 < max u (Gr c 0) + 1 := (le_max_right _ _).trans_lt (lt_add_one _)
  have h4 := h3 (show u ≤ max u (Gr c 0) + 1 from (le_max_left _ _).trans (lt_add_one _).le)
  rw [dyr_top hY hT, dyr_top hY hT] at h4
  exact (top_inj hY hT hT h4).2

end

variable {n : ℕ} {t t' : ℝ} {r c c₁ c₂ : ℂ}

/-- the points of the copy other than the root are in the wake -/
lemma co_wp (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) : c ∈ WP Phi t t' r :=
  Tn.copy_wake P hc hr

/-- **The data of the critical value sector**, for a parameter of the copy -/
theorem dat (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) :
    ∃ y y' α U' U e,
      Data Rb c n y t t' y' α U' U e ∧
        Dat (Rb c) (fill c) (Gr c) c n y t t' y' y' ∧ c ∈ Kf (f c)^[n] U' :=
  by
  have I := itf
  obtain ⟨y, y', α, U', W, e, β, Z⟩ := Tn.exists_zero P hc hr
  obtain ⟨U, D⟩ := Z.D
  have hcM : c ∈ M := hc.1
  have X := I.dyn hcM
  have hcK : c ∈ fill c := by have := X.PK 0 (zero_fill hcM); simpa [f] using this
  refine
    ⟨y, y', α, U', U, e, D,
      ⟨X, I.jan, orb_same I.jan I.rays I.boe I.eq I.land hcM D.crit, D.crit, hcK,
        fun w hw => ?_, MFacts.fill_cpt c, Gr_far c, D.pull.land, D.pull.land'⟩,
      Z.val⟩
  obtain ⟨x, s, hs, e⟩ :=
    RayL.boe_sur
      (ArmTen.ext_boettcher (ParamFacts.ext_of_boe I.boe) (Gr_fill (zero_fill hcM))) w
      (Gr_pos hw).ne'
  exact ⟨x, s, hs, by rw [I.eq c hcM _ _ hs]; exact e⟩

/-- the angles of the construction -/
def Th (n : ℕ) (t t' : ℝ) : Set ℝ :=
  {θ |
    ∃ i : ℕ,
      θ = 2 ^ i * t ∨
        θ = 2 ^ i * t' ∨
          θ = 2 ^ i * (t + (t' - t) / 2 ^ n) ∨ θ = 2 ^ i * (t' - (t' - t) / 2 ^ n)}

/-- no angle `2^i (t + ℓ/2^n)`, `i ≥ 1`, is between `t` and `t'` -/
lemma off_ang (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) {i : ℕ} (hi : 0 < i)
    (m : ℤ) :
    2 ^ i * (t + (t' - t) / 2 ^ n) + m ∉ Ioo t t' ∧
      2 ^ i * (t' - (t' - t) / 2 ^ n) + m ∉ Ioo t t' :=
  by
  obtain ⟨y, y', α, U', U, e, D, A, -⟩ := dat P hc hr
  have Q := Tn.pair P
  have hsec : ∀ {θ : ℝ} {m : ℤ}, θ + m ∈ Ioo t t' → Rb c θ 1 ∈ Sec (Rb c) y t t' :=
    fun {θ m} h =>
    by
    have := A.X.mem_sec A.C.mem A.C.lt (by linarith [A.C.pos, A.C.lt_one]) h one_pos
    rwa [A.X.add _ _ one_pos] at this
  have p : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hell := A.ell
  rcases lt_or_ge i n with h | h
  · have hin : i + (n - i) = n := by omega
    have h0 : 0 < (t' - t) / 2 ^ (n - i) := by
      have := A.C.lt
      exact div_pos (by linarith) (by positivity)
    refine
      ⟨fun h1 => A.off₃ hin hi (by omega) h0 le_rfl one_pos (s := 1) ?_, fun h1 =>
        A.off₄ hin hi (by omega) h0 le_rfl one_pos (s := 1) ?_⟩
    · rw [← Dat.ang₃ hin]; exact hsec h1
    · rw [← Dat.ang₄ hin]; exact hsec h1
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨a, ha⟩ := P.per; obtain ⟨b, hb⟩ := P.per'
    refine ⟨fun h1 => Q.no' j (2 ^ j * a + m) ?_, fun h1 => Q.no j (2 ^ j * b + m) ?_⟩
    · convert h1 using 1
      have e : (2 : ℝ) ^ n * (t + (t' - t) / 2 ^ n) = t' + a := by
        rw [mul_add, ha, mul_div_cancel₀ _ p]; ring
      rw [add_comm n j, pow_add, mul_assoc, e]; push_cast; ring
    · convert h1 using 1
      have e : (2 : ℝ) ^ n * (t' - (t' - t) / 2 ^ n) = t + b := by
        rw [mul_sub, hb, mul_div_cancel₀ _ p]; ring
      rw [add_comm n j, pow_add, mul_assoc, e]; push_cast; ring

/-- **Over the wake the rays of the construction exist down to potential `0`.** -/
theorem def_ang (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) {b : ℂ}
    (hb : b ∈ WP Phi t t' r) {θ : ℝ} (hθ : θ ∈ Th n t t') : Def Yb b θ 0 :=
  by
  have I := itf
  have hT := Tn.wp_sub P hb
  by_cases hM : b ∈ M
  · exact def_conn I.boe (Gr_eq_zero hM) θ
  obtain ⟨τ, g, hg, rfl⟩ := exists_param I.ext hM
  obtain ⟨m, hm⟩ := to_angle I.boe I.ext I.dh I.jan (Tn.pair P) hg hT
  have key :
    ∀ x : ℝ,
      (∀ (i : ℕ) (m : ℤ), 0 < i → 2 ^ i * x + m ∉ Ioo t t') → Def Yb (rayG Phi τ g) x 0 :=
    fun x h =>
    by
    refine (param_def I.ext I.boe I.dh hg).2 fun k m' e => h (k + 1) (m - m') k.succ_pos ?_
    rw [e]; push_cast; convert hm using 1; ring
  have h2 :
    ∀ {x : ℝ} (i : ℕ), Def Yb (rayG Phi τ g) x 0 → Def Yb (rayG Phi τ g) (2 ^ i * x) 0 :=
    fun i h => by simpa using h.iter i
  obtain ⟨i, rfl | rfl | rfl | rfl⟩ := hθ
  · exact h2 i hT.1
  · exact h2 i hT.2.1
  · exact h2 i (key _ fun i m hi => (off_ang P hc hr hi m).1)
  · exact h2 i (key _ fun i m hi => (off_ang P hc hr hi m).2)

/-- **The map `M`** (Lemma 2) -/
theorem exists_M (P : Po n t t' r) (h₁ : c₁ ∈ Co n t t' r) (hr₁ : c₁ ≠ r)
    (h₂ : c₂ ∈ Co n t t' r) (hr₂ : c₂ ≠ r) :
    ∃ δ > 0,
      ∃ H : ℂ ≃ₜ ℂ,
        (∃ K, IsQCGeometric H K) ∧
          (∀ θ u, δ < u → H (Rb c₁ θ u) = Rb c₂ θ u) ∧
            ∀ θ ∈ Th n t t', ∀ u, 0 < u → H (Rb c₁ θ u) = Rb c₂ θ u :=
  by
  have I := itf
  set W := WP Phi t t' r with hW
  have hWo : IsOpen W := Tn.wp_open P
  have w₁ : c₁ ∈ W := co_wp P h₁ hr₁
  have w₂ : c₂ ∈ W := co_wp P h₂ hr₂
  have hWc : IsConnected W :=
    ⟨⟨_, w₁⟩, isPreconnected_connectedComponentIn⟩
      -- a path, and a bound for the potential of the critical point along it
  obtain ⟨γ, hγ⟩ := (hWo.isConnected_iff_isPathConnected.1 hWc).joinedIn c₁ w₁ c₂ w₂
  obtain ⟨δ₀, hδ₀⟩ := (isCompact_range (gr_cont.comp γ.continuous)).isBounded.exists_norm_le
  set δ := max δ₀ 0 + 1 with hδ
  have hδ0 : 0 < δ := by have := le_max_right δ₀ 0; linarith
  have hγδ : ∀ s, γ s ∈ W ∩ {b | Gr b 0 < δ} := fun s =>
    ⟨hγ s, by
      have h1 := (le_abs_self _).trans (hδ₀ _ ⟨s, rfl⟩)
      change Gr (γ s) 0 ≤ δ₀ at h1
      change Gr (γ s) 0 < δ
      linarith [le_max_left δ₀ 0]⟩
  set W' := connectedComponentIn (W ∩ {b | Gr b 0 < δ}) c₁ with hW'
  have hWδ : IsOpen (W ∩ {b | Gr b 0 < δ}) := hWo.inter (isOpen_lt gr_cont continuous_const)
  have hsub : W' ⊆ W ∩ {b | Gr b 0 < δ} := connectedComponentIn_subset _ _
  have m₁ : c₁ ∈ W' := mem_connectedComponentIn (by simpa using hγδ 0)
  have m₂ : c₂ ∈ W' :=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
      (by rintro _ ⟨s, rfl⟩; exact hγδ s)
      ⟨1, γ.target⟩
        -- the family
  let ι :=
    { p : ℝ × ℝ //
      p.1 ∈ Ico (0 : ℝ) 1 ∧ 0 < p.2 ∧ (δ < p.2 ∨ ∃ θ ∈ Th n t t', ∃ m : ℤ, θ = p.1 + m) }
  have hdef : ∀ b ∈ W', ∀ i : ι, ∃ s, 0 ≤ s ∧ s < i.val.2 ∧ Def Yb b i.val.1 s := fun b hb i =>
    by
    obtain ⟨⟨θ, u⟩, h1, h2, h3 | ⟨θ', h3, m, rfl⟩⟩ := i
    · exact ⟨δ, hδ0.le, h3, Def.above I.boe (hsub hb).2.le⟩
    · refine ⟨0, le_rfl, h2, ?_⟩
      have := (def_ang P h₁ hr₁ (hsub hb).1 h3).add (-m)
      simpa using this
  obtain ⟨H, hH, he⟩ :=
    transfer (P := fun b (i : ι) => dyr Yb b i.val.1 i.val.2) (W := W') hWδ.connectedComponentIn
      isPreconnected_connectedComponentIn
      (fun i b hb => by
        obtain ⟨s, a1, a2, a3⟩ := hdef b hb i
        exact (dyr_diff I.boe a3 a1 a2).differentiableWithinAt)
      (fun b hb i j e => by
        obtain ⟨s, a1, a2, a3⟩ := hdef b hb i
        obtain ⟨s', b1, b2, b3⟩ := hdef b hb j
        have e1 : i.val.2 = j.val.2 :=
          by
          have h1 := dyr_gr I.boe a3 a1 a2
          rw [show dyr Yb b i.val.1 i.val.2 = dyr Yb b j.val.1 j.val.2 from e,
            dyr_gr I.boe b3 b1 b2] at h1
          exact h1.symm
        obtain ⟨-, m, hm⟩ :=
          dyr_inj I.boe (a3.mono (le_max_left s s')) (b3.mono (le_max_right s s'))
            (a1.trans (le_max_left _ _)) (max_lt a2 (e1 ▸ b2)) (max_lt (e1 ▸ a2) b2) e
        have hi := i.property.1; have hj := j.property.1
        have h1 : (-1 : ℝ) < m := by linarith [hi.2, hj.1]
        have h2 : (m : ℝ) < 1 := by linarith [hi.1, hj.2]
        have h3 : m = 0 :=
          by
          have h1 : (-1 : ℤ) < m := by exact_mod_cast h1
          have h2 : m < (1 : ℤ) := by exact_mod_cast h2
          omega
        rw [h3, Int.cast_zero, add_zero] at hm
        exact Subtype.ext (Prod.ext hm.symm e1))
      m₁ m₂
  have hR : ∀ b ∈ M, ∀ (θ : ℝ) u, 0 < u → dyr Yb b (Int.fract θ) u = Rb b θ u :=
    fun b hb θ u hu => by
    rw [dyr_M I.boe I.eq hb hu, ← (I.dyn hb).add _ ⌊θ⌋ hu, Int.fract_add_floor]
  have key : ∀ θ u, 0 < u → (δ < u ∨ θ ∈ Th n t t') → H (Rb c₁ θ u) = Rb c₂ θ u :=
    fun θ u hu h =>
    by
    have h1 :=
      he
        ⟨(Int.fract θ, u), ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩, hu,
          h.imp id fun h => ⟨θ, h, ⌊θ⌋, (Int.fract_add_floor θ).symm⟩⟩
    change H (dyr Yb c₁ (Int.fract θ) u) = dyr Yb c₂ (Int.fract θ) u at h1
    rwa [hR c₁ h₁.1 θ u hu, hR c₂ h₂.1 θ u hu] at h1
  exact
    ⟨δ, hδ0, H, hH, fun θ u hu => key θ u (hδ0.trans hu) (Or.inl hu), fun θ hθ u hu =>
      key θ u hu (Or.inr hθ)⟩

end MLC.Pb
