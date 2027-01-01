/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReN

/-! # The end of Part B, XV: the maps of the last pieces

`last_map`: as `mid_map`, for the pieces with the round holes. -/

public section

open Set Filter Topology Metric Complex
open MLC.Cusp MLC.PBw
open MLC.ArmLoop (dd)

noncomputable section
namespace MLC.Re
open MLC.HC MLC.FinOrb MLC.Rd MLC.Gehr
open MLC.Btt (Rb)

variable {c c' : ℂ} {n : ℕ → ℕ} {l b : ℕ} {Q : Cmb} {r Λ R C δ₀ : ℝ}

section
variable (hc : c ∈ M) (S : Side c n l Q r Λ R C δ₀) (hQ : Q.Ok n l b δ₀) (hr : 1 < r) (hΛ : r ≤ Λ)
include hQ hr hΛ

/-- the paths to the round holes -/
lemma arm_fac {j κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * j + 1))) :
    ContinuousOn (cat (S.ω j κ) (cat (rg Λ (S.χ j (κ % n (l * j)))) (S.σ j κ))) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
          cat (S.ω j κ) (cat (rg Λ (S.χ j (κ % n (l * j)))) (S.σ j κ)) t ∈
            (Pts c (n (l * j + 1)))ᶜ) ∧
        S.ω j κ 1 = rg Λ (S.χ j (κ % n (l * j))) 0 ∧
          rg Λ (S.χ j (κ % n (l * j))) 1 = S.σ j κ 0 :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  have hi := Nat.mod_lt κ (hQ.pos (l * j))
  obtain ⟨w1, w2, w3, w4⟩ := S.ω_pth j _ hκ
  obtain ⟨s1, s2, s3, s4⟩ := S.σ_pth j _ hκ
  obtain ⟨g1, g2, g3, g4⟩ := rg_fac L1 (S.χ j (κ % n (l * j)))
  have m2 : S.ω j κ 1 = rg Λ (S.χ j (κ % n (l * j))) 0 := by rw [w4, g2]
  have m3 : rg Λ (S.χ j (κ % n (l * j))) 1 = S.σ j κ 0 := by rw [s3, g3]
  have sub : ∀ z, z ∉ Orb c → z ∈ (Pts c (n (l * j + 1)))ᶜ := fun z hz h =>
    hz (pts_sub _ _ h)
  exact
    ⟨catOn w1 (catOn g1.continuousOn s1 m3) (by rw [cat0, m2]),
      cat_mem (fun t ht => sub _ (w2 ht).2)
        (cat_mem (fun t ht => sub _ (ring_orb S hQ hr hΛ hi (g4 t ht).1 (g4 t ht).2))
          fun t ht => ol_orb S hQ hr hΛ hi (s2 ht)),
      m2, m3⟩

omit hQ hΛ in
lemma seg_mem {j κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * j + 1))) (hρ : S.ρ j κ ≠ 0) :
    ∀ t ∈ Ico (0 : ℝ) 1, PBw.rad (rd (pt c κ) (S.ρ j κ) hρ) t ∈ (Pts c (n (l * j + 1)))ᶜ :=
  by
  have ρ0 := S.ρ_pos j κ hκ
  rintro t ht ⟨κ', hκ', e⟩
  have e1 : PBw.rad (rd (pt c κ) (S.ρ j κ) hρ) t - pt c κ = S.ρ j κ * ((1 - t : ℝ) : ℂ) :=
    by rw [PBw.rad, rd_symm, add_sub_cancel_left]
  have t1 : 0 < 1 - t := by linarith [ht.2]
  have e2 : ‖PBw.rad (rd (pt c κ) (S.ρ j κ) hρ) t - pt c κ‖ = S.ρ j κ * (1 - t) := by
    rw [e1, norm_mul, norm_real, norm_real, Real.norm_of_nonneg ρ0.le,
      Real.norm_of_nonneg t1.le]
  by_cases h : κ = κ'
  · rw [← e, h, sub_self, norm_zero] at e2
    exact absurd e2 (mul_pos (S.ρ_pos j κ' hκ') t1).ne
  · have :=
      S.ρ_sib j κ hκ κ' hκ' h _
        (by rw [e2]; nlinarith [ht.1, ht.2] :
          ‖PBw.rad (rd (pt c κ) (S.ρ j κ) hρ) t - pt c κ‖ < r * S.ρ j κ)
    rw [← e, sub_self, norm_zero] at this
    exact absurd this (not_le.2 (mul_pos (by linarith) (S.ρ_pos j κ' hκ')))

/-- the field `last` with other brackets -/
lemma last1 {j κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * j + 1))) (hρ : S.ρ j κ ≠ 0) :
    Lnd (Pts c (n (l * j + 1)))ᶜ
      (cat (cat (S.ω j κ) (cat (rg Λ (S.χ j (κ % n (l * j)))) (S.σ j κ)))
        (PBw.rad (rd (pt c κ) (S.ρ j κ) hρ)))
      (S.E j κ) :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  have hi := Nat.mod_lt κ (hQ.pos (l * j))
  obtain ⟨w1, w2, w3, w4⟩ := S.ω_pth j _ hκ
  obtain ⟨s1, s2, s3, s4⟩ := S.σ_pth j _ hκ
  obtain ⟨g1, g2, g3, g4⟩ := rg_fac L1 (S.χ j (κ % n (l * j)))
  obtain ⟨-, -, m2, m3⟩ := arm_fac S hQ hr hΛ hκ
  have sub : ∀ z, z ∉ Orb c → z ∈ (Pts c (n (l * j + 1)))ᶜ := fun z hz h =>
    hz (pts_sub _ _ h)
  have cr : ContinuousOn (PBw.rad (rd (pt c κ) (S.ρ j κ) hρ)) (Icc 0 1) :=
    ((rd (pt c κ) (S.ρ j κ) hρ).symm.continuous.comp (by fun_prop)).continuousOn
  have mr := seg_mem S hr hκ hρ
  have m4 : S.σ j κ 1 = PBw.rad (rd (pt c κ) (S.ρ j κ) hρ) 0 := by
    rw [s4, PBw.rad, rd_symm]; simp
  have mw : ∀ t ∈ Icc (0 : ℝ) 1, S.ω j κ t ∈ (Pts c (n (l * j + 1)))ᶜ := fun t ht =>
    sub _ (w2 ht).2
  have mg :
    ∀ t ∈ Icc (0 : ℝ) 1, rg Λ (S.χ j (κ % n (l * j))) t ∈ (Pts c (n (l * j + 1)))ᶜ :=
    fun t ht => sub _ (ring_orb S hQ hr hΛ hi (g4 t ht).1 (g4 t ht).2)
  have ms : ∀ t ∈ Icc (0 : ℝ) 1, S.σ j κ t ∈ (Pts c (n (l * j + 1)))ᶜ := fun t ht =>
    ol_orb S hQ hr hΛ hi (s2 ht)
  have a1 :=
    assoc (P := (Pts c (n (l * j + 1)))ᶜ) w1 (catOn g1.continuousOn s1 m3) cr
      (by rw [cat0, m2]) (by rw [cat1, m4]) mw (cat_mem mg ms) mr
  have a2 := assoc (P := (Pts c (n (l * j + 1)))ᶜ) g1.continuousOn s1 cr m3 m4 mg ms mr
  have a3 :=
    Lnd.cat (lnd_refl w1 fun t ht => mw t (Ico_subset_Icc_self ht)) a2
      (by rw [cat0, cat0, m2]) (mw 1 i1)
  refine
    (Lnd.trans a1 a3).trans
      ((S.last j κ hκ).congr (fun _ _ => rfl) (fun _ _ => rfl) |> fun h =>
        Lnd.congr h (fun t _ => ?_) fun _ _ => rfl)
  have :
    (fun t : ℝ => pt c κ + (1 - t : ℝ) * (S.ρ j κ : ℂ)) =
      PBw.rad (rd (pt c κ) (S.ρ j κ) hρ) :=
    by funext t; rw [PBw.rad, rd_symm, mul_comm]
  rw [this]

include hc in
lemma last_path {j i κ : ℕ} (hi : i < n (l * j)) {U : ℝ} (hU : δ₀ ≤ U)
    (hκ : κ ∈ Icc 1 (n (l * j + 1))) (hκi : κ % n (l * j) = i) :
    ContinuousOn (cat (hat S U j i) (S.σ j κ)) (Icc 0 1) ∧
      MapsTo (cat (hat S U j i) (S.σ j κ)) (Icc 0 1) (Pts c (n (l * j + 1)))ᶜ ∧
        cat (hat S U j i) (S.σ j κ) 0 = far c ((Q.st j (mk (n (l * j)) i)).1, U) :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  obtain ⟨h1, h2, -, -, -⟩ := hat_fac hc S hQ hr hΛ hi hU
  have h3 := hat_pth hc S hQ hr hΛ hi hU (by linarith : Λ ≠ 0)
  obtain ⟨t1, t2, t3, t4⟩ := S.σ_pth j κ hκ
  rw [hκi] at t2 t3
  exact
    ⟨catOn h1 t1 (by rw [h3.2.2.2, scl_symm, t3]),
      cat_mem (fun t ht h => h2 t ht (pts_sub _ _ h)) fun t ht =>
        ol_orb S hQ hr hΛ hi (t2 ht),
      by rw [cat0, h3.2.2.1]⟩

end

theorem last_map (l b : ℕ) (r Λ R C : ℝ) (hr : 1 < r) (hΛ : r ≤ Λ) :
    ∃ K : ℝ,
      ∀ (c c' : ℂ) (n : ℕ → ℕ) (Q : Cmb) (δ₀ : ℝ),
        c ∈ M →
          c' ∈ M →
            Q.Ok n l b δ₀ →
              ∀ (S : Side c n l Q r Λ R C δ₀) (S' : Side c' n l Q r Λ R C δ₀) (j i : ℕ),
                i < n (l * j) →
                  (∃ F, Cm S S' j F) →
                    ∃ H : ℂ → ℂ,
                      MQc (Ol S j i) H K ∧
                        InjOn H (Ol S j i) ∧
                          H '' Ol S j i = Ol S' j i ∧
                            (∀ z,
                                1 ≤ Λ * ‖S.χ j i z‖ →
                                  Λ * ‖S.χ j i z‖ < r → H z = (S'.χ j i).symm (S.χ j i z)) ∧
                              (∀ κ ∈ Icc 1 (n (l * j + 1)),
                                  κ % n (l * j) = i →
                                    ∀ z,
                                      S.ρ j κ / r < ‖z - pt c κ‖ →
                                        ‖z - pt c κ‖ ≤ S.ρ j κ →
                                          H z =
                                            pt c' κ +
                                              S'.ρ j κ * ((S.ρ j κ : ℂ)⁻¹ * (z - pt c κ))) ∧
                                ∀ κ ∈ Icc 1 (n (l * j + 1)),
                                  κ % n (l * j) = i →
                                    Lnd (Ol S' j i) (H ∘ S.σ j κ) (S'.σ j κ) :=
  by
  obtain ⟨K, hK⟩ := pce_map (b + 1) (b + 1) r R C hr
  refine ⟨K, fun c c' n Q δ₀ hc hc' hQ S S' j i hi ⟨F, hF⟩ => ?_⟩
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  have L0 : 0 < Λ := by linarith
  obtain ⟨q, q1, q2⟩ := hQ.fac (l * j) 1
  rw [pow_one] at q1
  obtain ⟨k, k1, ⟨e⟩⟩ := enum2 (n (l * j)) q i (hQ.pos _)
  rw [← q2] at e
  have hρ : ∀ x, S.ρ j (e x) ≠ 0 := fun x => (S.ρ_pos j _ (e x).property.1).ne'
  have hρ' : ∀ x, S'.ρ j (e x) ≠ 0 := fun x => (S'.ρ_pos j _ (e x).property.1).ne'
  have P := pce_last S hr hΛ hi e L0.ne' hρ
  have P' := pce_last S' hr hΛ hi e L0.ne' hρ'
  set a : Fin k → ℂ := fun x => pt c (e x) with ha
  set a' : Fin k → ℂ := fun x => pt c' (e x) with ha'
  have aP : range a ⊆ Pts c (n (l * j + 1)) := by rintro _ ⟨x, rfl⟩; exact ⟨_, (e x).property.1,
                                                    rfl⟩
  have aP' : range a' ⊆ Pts c' (n (l * j + 1)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (e x).property.1, rfl⟩
  have hXP : (Pts c (n (l * j + 1)))ᶜ ⊆ (range a)ᶜ := compl_subset_compl.2 aP
  have hXP' : (Pts c' (n (l * j + 1)))ᶜ ⊆ (range a')ᶜ := compl_subset_compl.2 aP'
  have hXO : (Orb c)ᶜ ⊆ (range a)ᶜ := compl_subset_compl.2 (aP.trans (pts_sub _ _))
  have hXO' : (Orb c')ᶜ ⊆ (range a')ᶜ := compl_subset_compl.2 (aP'.trans (pts_sub _ _))
  have hX : IsOpen (range a)ᶜ := (finite_range a).isClosed.isOpen_compl
  have hX' : IsOpen (range a')ᶜ := (finite_range a').isClosed.isOpen_compl
  obtain ⟨B, p, h, hs⟩ := Rd.exists_cv (finite_range a)
  obtain ⟨B', p', h', hs'⟩ := Rd.exists_cv (finite_range a')
  have Fa : ∀ x, F (a x) = a' x := fun x => hF.2.2.1 _ (e x).property.1
  have Fm : MapsTo F (range a)ᶜ (range a')ᶜ := fun z hz ⟨x, hx⟩ =>
    hz ⟨x, F.injective ((Fa x).trans hx)⟩
  obtain ⟨U, U2, U3⟩ :=
    exists_U hc hQ (scl Λ L0.ne' (S.χ j i)) (scl Λ L0.ne' (S'.χ j i)) F
      (Q.st j (mk (n (l * j)) i)).1 (1 / r)
  set o := far c ((Q.st j (mk (n (l * j)) i)).1, U) with ho
  have Fo : F o = far c' ((Q.st j (mk (n (l * j)) i)).1, U) := hF.2.1 _ _ U2
  have oO : o ∈ (Orb c)ᶜ :=
    far_orb S hQ hr hΛ (by rw [ho, far, Btt.Rb_gr hc _ (hQ.δ_pos.trans_le U2)]; exact U2)
  obtain ⟨s, sB, sp⟩ := hs o (hXO oO)
  obtain ⟨s', sB', sp'⟩ := hs' (F o) (Fm (hXO oO))
  obtain ⟨T, hT, Ts⟩ :=
    exists_lft h h' hX' F.continuous.continuousOn Fm sB sB' (sp'.trans (by rw [sp]))
  have pa := fun κ hκ hκi => last_path hc S hQ hr hΛ (κ := κ) hi U2 hκ hκi
  have pa' := fun κ hκ hκi => last_path hc' S' hQ hr hΛ (κ := κ) hi U2 hκ hκi
  have en :
    ∀ x : Fin k,
      ∃ y y',
        En B p (cat (hat S U j i) (S.σ j (e x))) s y ∧
          En B' p' (cat (hat S' U j i) (S'.σ j (e x))) (T s) y' :=
    fun x => by
    obtain ⟨m1, m2⟩ := (e x).property
    obtain ⟨u1, u2, u3⟩ := pa _ m1 m2
    obtain ⟨u1', u2', u3'⟩ := pa' _ m1 m2
    obtain ⟨y, hy⟩ := En.ex h hX u1 (u2.mono_right hXP) sB (sp.trans u3.symm)
    obtain ⟨y', hy'⟩ := En.ex h' hX' u1' (u2'.mono_right hXP') sB' (by rw [sp', Fo, u3'])
    exact ⟨y, y', hy, by rw [Ts]; exact hy'⟩
  obtain ⟨H, H1, H2, H3, H4, H5, H6⟩ :=
    hK k (k1.trans (by omega)) k (k1.trans (by omega)) (fun x => x) (fun x => x)
      (fun _ => rfl) _ _ _ _ _ _ _ _ _ _ P P' B B' p p' F T o s (hat S U j i) (hat S' U j i)
      h h' hT sB sp hF.1 Fa U3 (hat_pth hc S hQ hr hΛ hi U2 L0.ne')
      (by rw [Fo]; exact hat_pth hc' S' hQ hr hΛ hi U2 L0.ne')
      (fun x => by
        obtain ⟨m1, m2⟩ := (e x).property
        obtain ⟨y, y', hy, hy'⟩ := en x
        obtain ⟨-, -, -, a1, a2⟩ := hat_fac hc S hQ hr hΛ hi U2
        obtain ⟨-, -, -, a1', a2'⟩ := hat_fac hc' S' hQ hr hΛ hi U2
        have km := mk_mem hQ hi
        have kr := (mk_facts hi).2
        have w := S.ω_pth j _ m1
        have w' := S'.ω_pth j _ m1
        obtain ⟨-, -, b1, b2⟩ := arm_fac S hQ hr hΛ m1
        obtain ⟨-, -, b1', b2'⟩ := arm_fac S' hQ hr hΛ m1
        have tl := last1 S hQ hr hΛ m1 (hρ x)
        have tl' := last1 S' hQ hr hΛ m1 (hρ' x)
        rw [m2] at b1 b2 b1' b2' tl tl'
        obtain ⟨v, u, v1, v2, v3⟩ :=
          acc_last h hX a1 a2 b2 b1 (Lnd.mono (S.loop j _ km _ m1 (kr.trans m2.symm)) hXO)
            w.1 (fun t ht => hXO (w.2.1 ht).2) hy
        obtain ⟨v', u', v1', v2', v3'⟩ :=
          acc_last h' hX' a1' a2' b2' b1'
            (Lnd.mono (S'.loop j _ km _ m1 (kr.trans m2.symm)) hXO') w'.1
            (fun t ht => hXO' (w'.2.1 ht).2) hy'
        obtain rfl := v2.fwd' h' hT v2' (ea_map hF (hQ.st j _ km) U2)
        have ev :=
          v3.fwd h' hX' hT v3'
            (Lnd.mono ((hF.2.2.2 j le_rfl _ km).2 _ m1 (kr.trans m2.symm)) hXP')
        refine ⟨_, _, v, y, v', y', hy, v1, hy', v1', ev, ?_⟩
        have w1 :=
          Lnd.map (F := F) (P' := (range a')ᶜ) tl F.continuous fun z hz ⟨x', hx'⟩ =>
            hz ⟨(e x').val, (e x').property.1, F.injective ((Fa x').trans hx')⟩
        exact
          (Lnd.trans w1 (Lnd.mono (hF.2.2.2 j le_rfl _ m1).1 hXP')).trans
            (Lnd.mono (Lnd.symm tl') hXP'))
      (fun m => by
        obtain ⟨y, y', hy, hy'⟩ := en m
        exact ⟨s, y, T s, y', hy, hy, hy', hy', rfl⟩)
  refine ⟨H, H1, H2, H3, fun z z1 z2 => ?_, fun κ i1 i2 z z1 z2 => ?_, fun κ κ1 κ2 => ?_⟩
  · rw [H4 z (by rw [scl_norm L0]; exact z1) (by rw [scl_norm L0]; exact z2), scl_symm]
    exact congrArg _ (mul_div_cancel_left₀ _ (ofReal_ne_zero.2 L0.ne'))
  · have ρ0 := S.ρ_pos j κ i1
    have := H5 (e.symm ⟨κ, i1, i2⟩) z
    simp only [Equiv.apply_symm_apply] at this
    rw [rd_norm _ ρ0, rd_symm, rd_apply] at this
    exact
      this (by rw [div_lt_div_iff₀ r0 ρ0, one_mul]; rwa [div_lt_iff₀ r0] at z1)
        (by rw [div_le_one ρ0]; exact z2)
  · have := H6 (e.symm ⟨κ, κ1, κ2⟩)
    simp only [Equiv.apply_symm_apply] at this
    exact this

end MLC.Re
