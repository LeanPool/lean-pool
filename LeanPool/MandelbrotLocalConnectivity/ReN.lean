/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReM
public import LeanPool.MandelbrotLocalConnectivity.ReL

/-! # The end of Part B, XIV: the maps of the pieces

`mid_map`: from the comparison map of one depth, maps between the pieces of the two parameters,
with **one constant for all depths**, that take the paths `τ` to `τ'`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Cusp MLC.PBw
open MLC.ArmLoop (dd)

noncomputable section
namespace MLC.Re
open MLC.HC MLC.FinOrb MLC.Rd MLC.Gehr
open MLC.Btt (Rb)

variable {c c' : ℂ} {n : ℕ → ℕ} {l b : ℕ} {Q : Cmb} {r Λ R C δ₀ : ℝ}

/-- `F` is a comparison map for the depth `J` -/
def Cm (S : Side c n l Q r Λ R C δ₀) (S' : Side c' n l Q r Λ R C δ₀) (J : ℕ) (F : ℂ ≃ₜ ℂ) :
    Prop :=
  QcH F ∧
    (∀ θ u, δ₀ ≤ u → F (Rb c θ u) = Rb c' θ u) ∧
      (∀ κ ∈ Icc 1 (n (l * J + 1)), F (pt c κ) = pt c' κ) ∧
        ∀ j ≤ J,
          ∀ κ ∈ Icc 1 (n (l * j + 1)),
            Lnd (Pts c' (n (l * j + 1)))ᶜ (F ∘ S.E j κ) (S'.E j κ) ∧
              ∀ κ' ∈ Icc 1 (n (l * j + 1)),
                κ % n (l * j) = κ' % n (l * j) →
                  Lnd (Pts c' (n (l * J + 1)))ᶜ (F ∘ S.w j κ κ') (S'.w j κ κ')

lemma pts_sub (c : ℂ) (m : ℕ) : Pts c m ⊆ Orb c := image_mono fun _ h => h.1
lemma pts_mono (c : ℂ) {m m' : ℕ} (h : m ≤ m') : Pts c m ⊆ Pts c m' :=
  image_mono fun _ h' => ⟨h'.1, h'.2.trans h⟩

/-! ## 1. The path from far away -/

/-- down the ray `q.1` from the potential `U` to `q.2` -/
def ea (c : ℂ) (q : ℝ × ℝ) (U t : ℝ) : ℂ := far c (q.1, U + t * (q.2 - U))

/-- from far away to the outer curve of the piece `(j, i)` -/
def hat (S : Side c n l Q r Λ R C δ₀) (U : ℝ) (j i : ℕ) : ℝ → ℂ :=
  cat (ea c (Q.st j (mk (n (l * j)) i)) U) (cat (S.ω j (mk (n (l * j)) i)) (rg Λ (S.χ j i)))

lemma lin_ge {δ₀ u U t : ℝ} (h1 : δ₀ ≤ u) (h2 : δ₀ ≤ U) (ht : t ∈ Icc (0 : ℝ) 1) :
    δ₀ ≤ U + t * (u - U) := by
  nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h2)]

lemma far_cont (hc : c ∈ M) {q : ℝ → ℝ × ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (q t).2) :
    ContinuousOn (fun t => far c (q t)) (Icc 0 1) :=
  Btt.Rb_cont.comp (f := fun t => (c, (q t).1, (q t).2))
    (continuousOn_const.prodMk (hq.fst.prodMk hq.snd)) fun t ht => ⟨hc, mem_univ _, h t ht⟩

lemma rg_fac (hΛ : 1 < Λ) (χ : ℂ ≃ₜ ℂ) :
    Continuous (rg Λ χ) ∧
      rg Λ χ 0 = χ.symm 1 ∧
        rg Λ χ 1 = χ.symm (1 / Λ) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ Λ * ‖χ (rg Λ χ t)‖ ∧ ‖χ (rg Λ χ t)‖ ≤ 1 :=
  by
  have L0 : 0 < Λ := by linarith
  have h1 : 1 / Λ < 1 := by rw [div_lt_one L0]; exact hΛ
  have h2 := one_div_pos.2 L0
  refine ⟨χ.symm.continuous.comp (by fun_prop), by simp [rg], by simp [rg], fun t ht => ?_⟩
  have h3 : 1 / Λ ≤ 1 - t * (1 - 1 / Λ) := by nlinarith [ht.1, ht.2]
  rw [rg, Homeomorph.apply_symm_apply, norm_real, Real.norm_of_nonneg (h2.le.trans h3)]
  refine ⟨?_, by nlinarith [ht.1, ht.2]⟩
  have := mul_le_mul_of_nonneg_left h3 L0.le
  rwa [mul_one_div_cancel L0.ne'] at this

section
variable (hc : c ∈ M) (S : Side c n l Q r Λ R C δ₀) (hQ : Q.Ok n l b δ₀) (hr : 1 < r) (hΛ : r ≤ Λ)
include hQ

lemma mk_mem {j i : ℕ} (hi : i < n (l * j)) : mk (n (l * j)) i ∈ Icc 1 (n (l * j + 1)) :=
  ⟨(mk_facts hi).1.1, (mk_facts hi).1.2.trans (hQ.mono.monotone (Nat.le_succ _))⟩

include S hr hΛ in
lemma far_orb {z : ℂ} (hz : δ₀ ≤ Gr c z) : z ∉ Orb c := by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  rintro ⟨κ, hκ, rfl⟩
  have h1 := S.orb 0 κ hκ
  have h2 := far_out S hQ hr hΛ hz 0 _ (Nat.mod_lt κ (hQ.pos (l * 0)))
  nlinarith

include hc

lemma ea_fac {q : ℝ × ℝ} {U : ℝ} (hq : δ₀ ≤ q.2) (hU : δ₀ ≤ U) :
    ContinuousOn (ea c q U) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, δ₀ ≤ Gr c (ea c q U t) :=
  by
  have h := hQ.δ_pos
  refine
    ⟨far_cont hc (q := fun t => (q.1, U + t * (q.2 - U))) (by fun_prop) fun t ht =>
        h.trans_le (lin_ge hq hU ht),
      fun t ht => ?_⟩
  rw [ea, far, Btt.Rb_gr hc _ (h.trans_le (lin_ge hq hU ht))]; exact lin_ge hq hU ht

/-- far enough -/
lemma exists_U (χ₀ χ₀' F : ℂ ≃ₜ ℂ) (θ s : ℝ) :
    ∃ U, δ₀ ≤ U ∧ ∀ z, ‖χ₀ (far c (θ, U))‖ ≤ ‖χ₀ z‖ → s < ‖χ₀' (F z)‖ :=
  by
  have k1 : IsCompact ((F.trans χ₀') ⁻¹' closedBall 0 s) :=
    (F.trans χ₀').isCompact_preimage.2 (isCompact_closedBall _ _)
  obtain ⟨A, hA⟩ := (k1.image χ₀.continuous).isBounded.exists_norm_le
  have k2 : IsCompact (χ₀ ⁻¹' closedBall 0 A) :=
    χ₀.isCompact_preimage.2 (isCompact_closedBall _ _)
  obtain ⟨V, hV⟩ := (k2.image (Delay.Gr_continuous c)).bddAbove
  refine ⟨max δ₀ (V + 1), le_max_left _ _, fun z hz => ?_⟩
  by_contra h
  have h1 := hA _ ⟨z, by rw [mem_preimage, mem_closedBall_zero_iff]; exact not_lt.1 h, rfl⟩
  have h2 := hV ⟨_, by rw [mem_preimage, mem_closedBall_zero_iff]; exact hz.trans h1, rfl⟩
  rw [far, Btt.Rb_gr hc _ (hQ.δ_pos.trans_le (le_max_left _ _))] at h2
  linarith [le_max_right δ₀ (V + 1)]

include hr hΛ

lemma hat_fac {j i : ℕ} (hi : i < n (l * j)) {U : ℝ} (hU : δ₀ ≤ U) :
    ContinuousOn (hat S U j i) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, hat S U j i t ∈ (Orb c)ᶜ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, hat S U j i t ∈ {z | 1 ≤ Λ * ‖S.χ j i z‖}) ∧
          ea c (Q.st j (mk (n (l * j)) i)) U 1 = S.ω j (mk (n (l * j)) i) 0 ∧
            S.ω j (mk (n (l * j)) i) 1 = rg Λ (S.χ j i) 0 :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  have km := mk_mem hQ hi
  obtain ⟨w1, w2, w3, w4⟩ := S.ω_pth j _ km
  rw [(mk_facts hi).2] at w2 w4
  obtain ⟨g1, g2, g3, g4⟩ := rg_fac L1 (S.χ j i)
  obtain ⟨e1, e2⟩ := ea_fac hc hQ (hQ.st j _ km) hU
  have m1 : ea c (Q.st j (mk (n (l * j)) i)) U 1 = S.ω j (mk (n (l * j)) i) 0 := by
    rw [w3, ea]; simp
  have m2 : S.ω j (mk (n (l * j)) i) 1 = rg Λ (S.χ j i) 0 := by rw [w4, g2]
  refine
    ⟨catOn e1 (catOn w1 g1.continuousOn m2) (by rw [cat0, m1]),
      cat_mem (fun t ht => far_orb S hQ hr hΛ (e2 t ht))
        (cat_mem (fun t ht => (w2 ht).2) fun t ht =>
          ring_orb S hQ hr hΛ hi (g4 t ht).1 (g4 t ht).2),
      cat_mem (fun t ht => ?_) (cat_mem (fun t ht => ?_) fun t ht => (g4 t ht).1), m1, m2⟩
  · have := far_out S hQ hr hΛ (e2 t ht) j i hi
    change 1 ≤ Λ * _; nlinarith
  · have : 1 ≤ ‖S.χ j i (S.ω j (mk (n (l * j)) i) t)‖ := (w2 ht).1
    change 1 ≤ Λ * _; nlinarith

lemma hat_pth {j i : ℕ} (hi : i < n (l * j)) {U : ℝ} (hU : δ₀ ≤ U) (hL : Λ ≠ 0) :
    Pth {z | 1 / r < ‖scl Λ hL (S.χ j i) z‖} (far c ((Q.st j (mk (n (l * j)) i)).1, U))
      ((scl Λ hL (S.χ j i)).symm 1) (hat S U j i) :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  obtain ⟨h1, h2, h3, h4, h5⟩ := hat_fac hc S hQ hr hΛ hi hU
  refine ⟨h1, fun t ht => ?_, ?_, ?_⟩
  · have : 1 ≤ Λ * ‖S.χ j i (hat S U j i t)‖ := h3 t ht
    rw [mem_ofPred_eq, scl_norm (by linarith)]; linarith
  · rw [hat, cat0, ea]; simp
  · rw [hat, cat1, cat1, (rg_fac L1 _).2.2.1, scl_symm]

lemma mid_path {j i κ : ℕ} (hi : i < n (l * j)) {U : ℝ} (hU : δ₀ ≤ U)
    (hκ : κ ∈ Icc 1 (n (l * (j + 1) + 1))) (hκi : κ % n (l * j) = i) :
    ContinuousOn (cat (hat S U j i) (S.τ j κ)) (Icc 0 1) ∧
      MapsTo (cat (hat S U j i) (S.τ j κ)) (Icc 0 1) (Orb c)ᶜ ∧
        cat (hat S U j i) (S.τ j κ) 0 = far c ((Q.st j (mk (n (l * j)) i)).1, U) ∧
          cat (hat S U j i) (S.τ j κ) 1 = (S.χ (j + 1) (κ % n (l * (j + 1)))).symm 1 :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  obtain ⟨h1, h2, -, -, -⟩ := hat_fac hc S hQ hr hΛ hi hU
  have h3 := hat_pth hc S hQ hr hΛ hi hU (by linarith : Λ ≠ 0)
  obtain ⟨t1, t2, t3, t4⟩ := S.τ_pth j κ hκ
  rw [hκi] at t2 t3
  exact
    ⟨catOn h1 t1 (by rw [h3.2.2.2, scl_symm, t3]),
      cat_mem h2 fun t ht => om_orb S hQ hr hΛ hi (t2 ht), by rw [cat0, h3.2.2.1], by
      rw [cat1, t4]⟩

end

/-! ## 2. The middle pieces -/

lemma ea_map {S : Side c n l Q r Λ R C δ₀} {S' : Side c' n l Q r Λ R C δ₀} {F : ℂ ≃ₜ ℂ}
    {J : ℕ} (hF : Cm S S' J F) {q : ℝ × ℝ} {U : ℝ} (hq : δ₀ ≤ q.2) (hU : δ₀ ≤ U) :
    EqOn (F ∘ ea c q U) (ea c' q U) (Icc 0 1) := fun _ ht => hF.2.1 _ _ (lin_ge hq hU ht)

section
variable {B B' X X' : Set ℂ} {p p' T : ℂ → ℂ} {F : ℂ ≃ₜ ℂ} {S : Side c n l Q r Λ R C δ₀}
  {S' : Side c' n l Q r Λ R C δ₀}
variable (hc : c ∈ M) (hc' : c' ∈ M) (hQ : Q.Ok n l b δ₀) (hr : 1 < r) (hΛ : r ≤ Λ)
  (h : Cv B X p) (h' : Cv B' X' p') (hX : IsOpen X) (hX' : IsOpen X')
  (hT : Lft B B' p p' F T)
include hc hc' hQ hr hΛ h h' hX hX' hT

/-- the ends of `ω̂·τ κ` and the starts of `ω κ` -/
lemma acc_map {j i κ : ℕ} (hXO : (Orb c)ᶜ ⊆ X) (hXO' : (Orb c')ᶜ ⊆ X')
    (hXP : (Pts c' (n (l * (j + 1) + 1)))ᶜ ⊆ X') (hF : Cm S S' (j + 1) F)
    (hi : i < n (l * j)) {U : ℝ} (hU : δ₀ ≤ U) (hκ : κ ∈ Icc 1 (n (l * (j + 1) + 1)))
    (hκi : κ % n (l * j) = i) {z y z' y' : ℂ} (H : En B p (cat (hat S U j i) (S.τ j κ)) z y)
    (H' : En B' p' (cat (hat S' U j i) (S'.τ j κ)) z' y') :
    ∃ x x',
      En B p (S.ω (j + 1) κ) x y ∧
        En B' p' (S'.ω (j + 1) κ) x' y' ∧ (T z = z' ↔ T x = x') :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  obtain ⟨-, -, -, a1, a2⟩ := hat_fac hc S hQ hr hΛ hi hU
  obtain ⟨-, -, -, a1', a2'⟩ := hat_fac hc' S' hQ hr hΛ hi hU
  obtain ⟨p1, p2⟩ := hQ.par j κ hκ
  rw [hκi] at p2
  have km := mk_mem hQ hi
  have kr := (mk_facts hi).2
  obtain ⟨g1, g2, g3, g4⟩ := hQ.g j κ hκ
  have t1 := (S.τ_pth j κ hκ).2.2.1
  have t1' := (S'.τ_pth j κ hκ).2.2.1
  have o1 := (S.ω_pth j _ p1).2.2
  have o1' := (S'.ω_pth j _ p1).2.2
  have s1 := S.step j κ hκ
  have s1' := S'.step j κ hκ
  rw [p2] at o1 o1'
  rw [hκi] at t1 t1' s1 s1'
  have q1 := S.ω_pth (j + 1) κ hκ
  have q1' := S'.ω_pth (j + 1) κ hκ
  obtain ⟨x, b1, b2, c1, c2, c3, c4⟩ :=
    acc_mid h hX a1 a2 ((rg_fac L1 _).2.2.1.trans t1.symm)
      (o1.2.trans (rg_fac L1 _).2.1.symm) (by simp only [g3]; exact o1.1.symm)
      (Lnd.mono (S.loop j _ km _ p1 (kr.trans p2.symm)) hXO) (Lnd.mono s1 hXO) q1.1
      (fun t ht => hXO (q1.2.1 ht).2) H
  obtain ⟨x', b1', b2', c1', c2', c3', c4'⟩ :=
    acc_mid h' hX' a1' a2' ((rg_fac L1 _).2.2.1.trans t1'.symm)
      (o1'.2.trans (rg_fac L1 _).2.1.symm) (by simp only [g3]; exact o1'.1.symm)
      (Lnd.mono (S'.loop j _ km _ p1 (kr.trans p2.symm)) hXO') (Lnd.mono s1' hXO') q1'.1
      (fun t ht => hXO' (q1'.2.1 ht).2) H'
  have m1 :
    EqOn (F ∘ ea c (Q.st j (mk (n (l * j)) i)) U) (ea c' (Q.st j (mk (n (l * j)) i)) U)
      (Icc 0 1) :=
    ea_map hF (hQ.st j _ km) hU
  have m2 :
    Lnd X' (F ∘ S.w j (mk (n (l * j)) i) (Q.par j κ))
      (S'.w j (mk (n (l * j)) i) (Q.par j κ)) :=
    Lnd.mono ((hF.2.2.2 j (Nat.le_succ j) _ km).2 _ p1 (kr.trans p2.symm)) hXP
  have m3 : EqOn (F ∘ fun t => far c (Q.g j κ t)) (fun t => far c' (Q.g j κ t)) (Icc 0 1) :=
    fun t ht => hF.2.1 _ _ (g4 t ht)
  refine ⟨x, x', c1, c1', fun e => ?_, fun e => ?_⟩
  · subst e
    obtain rfl := c2.fwd' h' hT c2' m1
    obtain rfl := c3.fwd h' hX' hT c3' m2
    exact c4.bwd' h' hT c4' rfl m3
  · subst e
    obtain rfl := c4.fwd' h' hT c4' m3
    obtain rfl := c3.bwd h' hX' hT c3' rfl m2
    exact c2.bwd' h' hT c2' rfl m1

end

theorem mid_map (l b : ℕ) (r Λ R C : ℝ) (hr : 1 < r) (hΛ : r ≤ Λ) : ∃ K : ℝ, ∀ (c c' : ℂ)
    (n : ℕ → ℕ) (Q : Cmb) (δ₀ : ℝ), c ∈ M → c' ∈ M → Q.Ok n l b δ₀ → ∀ (S : Side c n l Q r Λ R C
    δ₀) (S' : Side c' n l Q r Λ R C δ₀) (j i : ℕ), i < n (l * j) → (∃ F, Cm S S' (j + 1) F) →
    ∃ H : ℂ → ℂ, MQc (Om S j i) H K ∧ InjOn H (Om S j i) ∧ H '' Om S j i = Om S' j i ∧ (∀ z,
        1 ≤ Λ * ‖S.χ j i z‖ → Λ * ‖S.χ j i z‖ < r → H z = (S'.χ j i).symm (S.χ j i z)) ∧
      (∀ i' < n (l * (j + 1)), i' % n (l * j) = i → ∀ z, 1 / r < ‖S.χ (j + 1) i' z‖ → ‖S.χ (j + 1)
          i' z‖ ≤ 1 → H z = (S'.χ (j + 1) i').symm (S.χ (j + 1) i' z)) ∧
      ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)), κ % n (l * j) = i → Lnd (Om S' j i) (H ∘ S.τ j κ)
          (S'.τ j κ) := by
  obtain ⟨K, hK⟩ := pce_map (b ^ l) (b ^ (l + 1) + 1) r R C hr
  refine ⟨K, fun c c' n Q δ₀ hc hc' hQ S S' j i hi ⟨F, hF⟩ => ?_⟩
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  have L0 : 0 < Λ := by linarith
  obtain ⟨q, q1, q2⟩ := hQ.fac (l * j) l
  obtain ⟨q', q1', q2'⟩ := hQ.fac (l * j) (l + 1)
  obtain ⟨k, k1, ⟨e⟩⟩ := enum1 (n (l * j)) q i (hQ.pos _)
  obtain ⟨N, N1, ⟨e'⟩⟩ := enum2 (n (l * j)) q' i (hQ.pos _)
  rw [← q2] at e
  rw [← q2'] at e'
  change Fin k ≃ {x : ℕ // x < n (l * (j + 1)) ∧ x % n (l * j) = i} at e
  change Fin N ≃ {x : ℕ // x ∈ Icc 1 (n (l * (j + 1) + 1)) ∧ x % n (l * j) = i} at e'
  have dv := dv1 hQ j
  -- marks and holes
  obtain ⟨hm, hm1⟩ : ∃ hm : Fin N → Fin k, ∀ m, (e (hm m)).val = (e' m).val % n (l * (j + 1)) :=
    ⟨fun m => e.symm ⟨(e' m).val % n (l * (j + 1)), Nat.mod_lt _ (hQ.pos _),
        by rw [Nat.mod_mod_of_dvd _ dv]; exact (e' m).property.2⟩, fun m => by simp only
        [Equiv.apply_symm_apply]⟩
  have mkm : ∀ x, mk (n (l * (j + 1))) (e x) ∈ Icc 1 (n (l * (j + 1) + 1)) ∧ mk (n (l * (j + 1)))
      (e x) % n (l * j) = i := fun x =>
    ⟨mk_mem hQ (e x).property.1, by rw [← Nat.mod_mod_of_dvd _ dv,
                                      (mk_facts (e x).property.1).2]; exact (e
        x).property.2⟩
  obtain ⟨bs, bs1⟩ : ∃ bs : Fin k → Fin N, ∀ x, (e' (bs x)).val = mk (n (l * (j + 1))) (e x) :=
      ⟨fun x => e'.symm ⟨mk (n (l * (j + 1))) (e x), mkm x⟩, fun x => by simp only
      [Equiv.apply_symm_apply]⟩
  have hb : ∀ x, hm (bs x) = x := fun x => e.injective (Subtype.ext (by rw [hm1, bs1,
      (mk_facts (e x).property.1).2]))
  have P := pce_mid S hr hΛ hi e e' hm1 L0.ne'
  have P' := pce_mid S' hr hΛ hi e e' hm1 L0.ne'
  -- the coverings
  set a : Fin k → ℂ := fun x => pt c (mk (n (l * (j + 1))) (e x)) with ha
  set a' : Fin k → ℂ := fun x => pt c' (mk (n (l * (j + 1))) (e x)) with ha'
  have aP : range a ⊆ Pts c (n (l * (j + 1) + 1)) := by rintro _ ⟨x, rfl⟩; exact ⟨_, (mkm x).1, rfl⟩
  have aP' : range a' ⊆ Pts c' (n (l * (j + 1) + 1)) := by rintro _ ⟨x, rfl⟩; exact ⟨_, (mkm x).1,
      rfl⟩
  have hXO : (Orb c)ᶜ ⊆ (range a)ᶜ := compl_subset_compl.2 (aP.trans (pts_sub _ _))
  have hXO' : (Orb c')ᶜ ⊆ (range a')ᶜ := compl_subset_compl.2 (aP'.trans (pts_sub _ _))
  have hXP' : (Pts c' (n (l * (j + 1) + 1)))ᶜ ⊆ (range a')ᶜ := compl_subset_compl.2 aP'
  have hX : IsOpen (range a)ᶜ := (finite_range a).isClosed.isOpen_compl
  have hX' : IsOpen (range a')ᶜ := (finite_range a').isClosed.isOpen_compl
  obtain ⟨B, p, h, hs⟩ := Rd.exists_cv (finite_range a)
  obtain ⟨B', p', h', hs'⟩ := Rd.exists_cv (finite_range a')
  have Fa : ∀ x, F (a x) = a' x := fun x => hF.2.2.1 _ (mkm x).1
  have Fm : MapsTo F (range a)ᶜ (range a')ᶜ := fun z hz ⟨x, hx⟩ => hz ⟨x, F.injective ((Fa
      x).trans hx)⟩
  -- the base point
  obtain ⟨U, U2, U3⟩ := exists_U hc hQ (scl Λ L0.ne' (S.χ j i)) (scl Λ L0.ne' (S'.χ j i))
      F (Q.st j (mk (n (l * j)) i)).1 (1 / r)
  set o := far c ((Q.st j (mk (n (l * j)) i)).1, U) with ho
  have Fo : F o = far c' ((Q.st j (mk (n (l * j)) i)).1, U) := hF.2.1 _ _ U2
  have oO : o ∈ (Orb c)ᶜ := far_orb S hQ hr hΛ (by
    rw [ho, far, Btt.Rb_gr hc _ (hQ.δ_pos.trans_le U2)]
    exact U2)
  obtain ⟨s, sB, sp⟩ := hs o (hXO oO)
  obtain ⟨s', sB', sp'⟩ := hs' (F o) (Fm (hXO oO))
  obtain ⟨T, hT, Ts⟩ := exists_lft h h' hX' F.continuous.continuousOn Fm sB sB' (sp'.trans (by rw
      [sp]))
  have pa := fun κ hκ hκi => mid_path hc S hQ hr hΛ (κ := κ) hi U2 hκ hκi
  have pa' := fun κ hκ hκi => mid_path hc' S' hQ hr hΛ (κ := κ) hi U2 hκ hκi
  have am := fun κ hκ hκi z y z' y' => acc_map (z := z) (y := y) (z' := z') (y' := y') (κ := κ)
      hc hc' hQ hr hΛ h h' hX hX' hT hXO hXO' hXP' hF hi U2 hκ hκi
  obtain ⟨H, H1, H2, H3, H4, H5, H6⟩ := hK k (k1.trans q1) N (N1.trans (by omega))
      hm bs hb _ _ _ _ _ _ _ _ _ _ P P' B B' p p' F T o s (hat S U j i)
      (hat S' U j i) h h' hT sB sp hF.1 Fa U3 (hat_pth hc S hQ hr hΛ hi U2 L0.ne')
      (by rw [Fo]; exact hat_pth hc' S' hQ hr hΛ hi U2 L0.ne')
    (fun x => by
      obtain ⟨m1, m2⟩ := mkm x
      rw [bs1]
      obtain ⟨u1, u2, u3, u4⟩ := pa _ m1 m2
      obtain ⟨u1', u2', u3', u4'⟩ := pa' _ m1 m2
      obtain ⟨y, hy⟩ := En.ex h hX u1 (u2.mono_right hXO) sB (sp.trans u3.symm)
      obtain ⟨y', hy'⟩ := En.ex h' hX' u1' (u2'.mono_right hXO') sB' (by rw [sp', Fo, u3'])
      obtain ⟨v, v', v1, v2, v3⟩ := am _ m1 m2 _ _ _ _ hy hy'
      have tl := S.tail (j + 1) _ (e x).property.1
      have tl' := S'.tail (j + 1) _ (e x).property.1
      refine ⟨_, _, v, y, v', y', hy, v1, by rw [Ts]; exact hy', v2, v3.1 Ts, ?_⟩
      have w1 : Lnd (range a')ᶜ (F ∘ cat (S.ω (j + 1) (mk (n (l * (j + 1))) (e x)))
          (rad (S.χ (j + 1) (e x)))) (F ∘ S.E (j + 1) (mk (n (l * (j + 1))) (e x))) :=
        Lnd.map tl F.continuous fun z hz ⟨x', hx'⟩ => hz ⟨(e x').val, (e x').property.1,
            F.injective ((Fa
            x').trans hx')⟩
      exact (Lnd.trans w1 (Lnd.mono (hF.2.2.2 (j + 1) le_rfl _ m1).1 hXP')).trans (Lnd.mono
          (Lnd.symm tl') (compl_subset_compl.2 (by rintro _ ⟨x', rfl⟩; exact ⟨_, (e x').property.1,
          rfl⟩))))
    (fun m => by
      obtain ⟨m1, m2⟩ := (e' m).property
      obtain ⟨n1, n2⟩ := mkm (hm m)
      have rr := (mk_facts (e (hm m)).property.1).2
      rw [hm1] at n1 n2 rr
      rw [bs1, hm1]
      obtain ⟨u1, u2, u3, u4⟩ := pa _ m1 m2
      obtain ⟨u1', u2', u3', u4'⟩ := pa' _ m1 m2
      obtain ⟨t1, t2, t3, t4⟩ := pa _ n1 n2
      obtain ⟨t1', t2', t3', t4'⟩ := pa' _ n1 n2
      rw [rr] at t4 t4'
      obtain ⟨y, hy⟩ := En.ex h hX u1 (u2.mono_right hXO) sB (sp.trans u3.symm)
      obtain ⟨y', hy'⟩ := En.ex h' hX' u1' (u2'.mono_right hXO') sB' (by rw [sp', Fo, u3'])
      obtain ⟨z, hz⟩ := En.ex' h hX t1 (t2.mono_right hXO) hy.mem.2.1 (by rw [hy.mem.2.2.2, u4, t4])
      obtain ⟨z', hz'⟩ := En.ex' h' hX' t1' (t2'.mono_right hXO') hy'.mem.2.1 (by rw
          [hy'.mem.2.2.2, u4', t4'])
      obtain ⟨v, v', v1, v2, v3⟩ := am _ m1 m2 _ _ _ _ hy hy'
      obtain ⟨w, w', w1, w2, w3⟩ := am _ n1 n2 _ _ _ _ hz hz'
      refine ⟨z, y, z', y', hy, hz, by rw [Ts]; exact hy', hz', w3.2 ?_⟩
      have l1 := (v1.cat w1.rev).lnd h hX (Lnd.mono (S.loop (j + 1) _ m1 _ n1 rr.symm) hXO)
      have l2 := (v2.cat w2.rev).lnd h' hX' (Lnd.mono (S'.loop (j + 1) _ m1 _ n1 rr.symm) hXO')
      rw [← v3.1 Ts] at l2
      exact l1.fwd h' hX' hT l2 (Lnd.mono ((hF.2.2.2 (j + 1) le_rfl _ m1).2 _ n1 rr.symm) hXP'))
  refine ⟨H, H1, H2, H3, fun z z1 z2 => ?_, fun i' i1 i2 z z1 z2 => ?_, fun κ κ1 κ2 => ?_⟩
  · rw [H4 z (by rw [scl_norm L0]; exact z1) (by rw [scl_norm L0]; exact z2), scl_symm]
    exact congrArg _ (mul_div_cancel_left₀ _ (ofReal_ne_zero.2 L0.ne'))
  · have := H5 (e.symm ⟨i', i1, i2⟩) z
    simp only [Equiv.apply_symm_apply] at this
    exact this z1 z2
  · have := H6 (e'.symm ⟨κ, κ1, κ2⟩)
    simp only [Equiv.apply_symm_apply] at this
    exact this

end MLC.Re
