/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnCB
public import LeanPool.MandelbrotLocalConnectivity.TnDA
public import LeanPool.MandelbrotLocalConnectivity.TnAD
public import LeanPool.MandelbrotLocalConnectivity.TnEE
public import LeanPool.MandelbrotLocalConnectivity.TnEF

/-! # Continuity of the straightening, X: the theorems

Paper proof: `notes-review/TunCont-proof.md`, section 7.
* `clsLim`: a limit of quadratic-like maps with classes `y n → y₀`, whose critical point does not
  escape, has class `y₀`;
* `lyu413 : HC.Lyu413` [Lyu99, Theorem 4.13; DH85], which was an accepted citation;
* `chiCont : Tun.ChiCont`: the straightening is continuous along a copy of `M`. No hypotheses. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnE
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.Tun NoWanderingDomains

/-- **The closing argument**: pairs that converge, with classes that converge. No case distinction
between hyperbolic and other components. -/
theorem main {q : ℕ → ℂ → ℂ} {p : ℂ → ℂ} {R ρ : ℝ} (hq : ∀ n, Pair (q n) R ρ) (hp : Pair p R ρ)
    (hv : Cv q p R) (h0 : p 0 ∈ Kp p) (h0' : ∀ n, q n 0 ∈ Kp (q n)) {y : ℕ → M} {y₀ : M}
    (hy : Tendsto y atTop (𝓝 y₀))
    (hyc : ∀ n, ∃ K h, Cj (q n) ρ K h (y n) ∧ Hl (q n) h) : ∃ K h, Cj p ρ K h y₀ ∧ Hl p h := by
  -- room for the family
  set R' := (1 + R) / 2 with hR'
  set ρ' := (1 + ρ) / 2 with hρ'
  have r1 := hp.one_lt; have r2 := hp.lt_one
  have pp : ∀ {k : ℂ → ℂ}, Pair k R ρ → Pair k R' ρ' := fun P => P.mono (by linarith)
      (by linarith) (by linarith) (by linarith)
  have hv' : Cv q p R' := hv.mono (ball_subset_ball (by linarith))
  obtain ⟨K, hK⟩ := e1 (ρ := ρ') (by linarith)
  have hh : ∀ n, ∃ h : ℂ ≃ₜ ℂ, Cj (q n) ρ' K h (y n) ∧ Hl (q n) h := fun n => by
    obtain ⟨h, y', a1, a2⟩ := hK (q n) R' (pp (hq n)) (h0' n)
    obtain ⟨K', h', b1, b2⟩ := hyc n
    have := Subtype.ext (uniq (hq n) y'.property (y n).property (a1.mono (by linarith)) a2 b1 b2)
    exact ⟨h, this ▸ a1, a2⟩
  choose h hc hl using hh
  obtain ⟨h₀, x, c0, l0⟩ := hK p R' (pp hp) h0
  obtain ⟨φ, h', hφ, c', hloc⟩ := lim (y := fun n => (y n : ℂ)) (fun n => pp (hq n)) (pp hp)
      hv' hc c0 (fun n => (y n).property) ((continuous_subtypeVal.tendsto y₀).comp hy)
  rcases disc_int (pp hp) x.property y₀.property c0 c' with e | ⟨hxi, -⟩
  · obtain rfl := Subtype.ext e
    exact ⟨K, h₀, c0.mono (by linarith), l0⟩
  -- the class of the limit is in the interior
  obtain ⟨b, hb, hb1⟩ := fixed x fun h => quart (h ▸ hxi)
  obtain ⟨w₀, k1, k2, k3, k4, k5⟩ := rep (pp hp) c0 hb hb1
  obtain ⟨r, β, f4, f5, f6⟩ := fam hq hp hv (by nlinarith [norm_nonneg w₀]) k2 k5
  -- no hits
  have hno : ∀ᶠ n in atTop, ∀ l ∈ ball (0 : ℂ) (r n), ¬ Hit (Li p (q n) l) (β n l ^ 2) := by
    by_contra hcon
    have hfr := (not_eventually.1 hcon).and_eventually f5
    obtain ⟨σ, hσ, hs⟩ := extraction_of_frequently_atTop hfr
    have hl : ∀ m, ∃ l ∈ ball (0 : ℂ) (r (σ m)), Hit (Li p (q (σ m)) l) (β (σ m) l ^ 2) :=
        fun m => by
      have := (hs m).1; push Not at this; exact this
    choose l hl1 H using hl
    obtain ⟨g1, g2⟩ := f6 σ l hσ hl1
    set Q : ℕ → ℂ → ℂ := fun m => Li p (q (σ m)) (l m) with hQ
    have P : ∀ m, Pair (Q m) R' ρ' := fun m => ((hs m).2.1 _ (hl1 _)).1
    have fx : ∀ m, Q m (β (σ m) (l m)) = β (σ m) (l m) ^ 2 := fun m => ((hs m).2.1 _ (hl1 _)).2.2
    have h00 : ∀ m, Q m 0 ∈ Kp (Q m) := fun m => by
      obtain ⟨j, w, w1, w2, w3, w4⟩ := H m
      have hbb := ((hs m).2.1 _ (hl1 _)).2.1
      refine ⟨fun i => if i ≤ j then w i else β (σ m) (l m), fun i => ⟨?_, ?_⟩, by simp [w2]⟩
      · dsimp only; split_ifs with h
        · exact w1 i h
        · exact hbb
      · dsimp only
        rcases lt_trichotomy i j with h | h | h
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact w3 i h
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), h, w4]; exact fx m
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact fx m
    have hE := fun m => hK (Q m) R' (P m) (h00 m)
    choose k z ck lk using hE
    have hMc : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
    obtain ⟨z', τ, hτ, hz⟩ := CompactSpace.tendsto_subseq z
    have hvQ : Cv (fun m => Q (τ m)) p R' := fun u hu => hτ.tendsto_atTop.eventually (g1 u hu)
    obtain ⟨φ', k', hφ', ck', hkl⟩ := lim (q := fun m => Q (τ m)) (h := fun m => k (τ m)) (y :=
        fun m => (z (τ m) : ℂ)) (y' := z') (fun m => P _) (pp hp) hvQ (fun m => ck _)
        c0 (fun m => (z _).property) ((continuous_subtypeVal.tendsto z').comp hz)
    have hni := noHit (q := fun m => Q (τ (φ' m))) (h := fun m => k (τ (φ' m))) (y :=
        fun m => (z (τ (φ' m)) : ℂ)) (w := fun m => β (σ (τ (φ' m))) (l (τ (φ' m))))
        (fun m => P _) (pp hp) (fun m => ck _) c0 ck' hkl
      (((continuous_subtypeVal.tendsto z').comp hz).comp hφ'.tendsto_atTop)
          k1 k2 (by rw [k3]; exact hb1) (g2.comp (hτ.comp hφ').tendsto_atTop) (fun m => fx _)
          (fun m => H _)
    rcases disc_int (pp hp) x.property z'.property c0 ck' with e | ⟨-, e⟩
    · exact hni (e ▸ hxi)
    · exact hni e
  -- the motion
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hno.and (f5.and (f4.eventually_gt_atTop 1)))
  have hH : ∀ m, ∃ (H : ℂ ≃ₜ ℂ) (b : BeltramiCoeff), IsQCAnalytic H b ∧ b.normInf ≤ 1 / r (m + N)
      ∧ (∀ z, 1 ≤ ‖z‖ → H z = z) ∧ H '' Kp p ⊆ Kp (q (m + N)) := fun m => by
    obtain ⟨n1, ⟨n2, n3, n4⟩, n5⟩ := hN (m + N) (by omega)
    exact Mh.mot ⟨n5, fun l hl => (n2 l hl).1, fun l hl => (n2 l hl).2.1, fun l hl => (n2 l
        hl).2.2, n3, n1⟩ (by rw [n4]; exact k4) c0 (hc _)
  choose H b m1 m2 m3 m4 using hH
  have hφN : ∀ m, φ (m + N) = (φ (m + N) - N) + N :=
    fun m => by have := hφ.id_le (m + N); simp only [id] at this; omega
  have hsub : Tendsto (fun m => φ (m + N) - N) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_id
    have := hφ.id_le (m + N); simp only [id] at this ⊢; omega
  refine ⟨K, h', c'.mono (by linarith), weak (S := Kp p) (T := fun m => Kp (q (φ (m + N)))) (h :=
      fun m => h (φ (m + N))) (H := fun m => H (φ (m + N) - N)) (b := fun m => b (φ (m + N) - N))
      c0.compact (fun m => (hc _).qc) c'.qc ?_ (fun m => hl _) (fun m => m1 _) ?_ (fun m => m3 _)
      fun m => ?_⟩
  · exact fun u hu x => (hloc u hu x).imp fun t ht => ⟨ht.1, (tendsto_add_atTop_nat N).eventually
      ht.2⟩
  · have h1 : Tendsto (fun m => 1 / r (φ (m + N) - N + N)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop f4).comp ((tendsto_add_atTop_nat N).comp hsub)
    exact squeeze_zero (fun m => BeltramiCoeff.normInf_nonneg _) (fun m => m2 _) h1
  · have := m4 (φ (m + N) - N); rwa [← hφN] at this

/-- `Lyu413` without the normalization -/
def ClsLim : Prop :=
  ∀ (y : ℕ → M) (y₀ : M) (g : ℕ → ℂ → ℂ) (g₀ : ℂ → ℂ) (U' U : ℕ → Set ℂ) (V' V : Set ℂ),
    Tendsto y atTop (𝓝 y₀) →
      (∀ n, QL (g n) (U' n) (U n)) →
        (∀ n, Cls (y n) (g n) (U' n)) →
          QL g₀ V' V →
            0 ∈ Kf g₀ V' →
              (∀ C ⊆ V',
                  IsCompact C →
                    (∀ᶠ n in atTop, C ⊆ U' n) ∧ TendstoUniformlyOn g g₀ atTop C) →
                Cls y₀ g₀ V'

/-- **continuity of the straightening** -/
theorem clsLim : ClsLim :=
  by
  intro y y₀ g g₀ U' U V' V hy hQ hc hQ₀ h0 hC
  obtain ⟨p, R, ρ, q, P, p0, hcl, hv, hev⟩ := pairs hQ (fun n => (hc n).1) hQ₀ h0 hC
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨K, hK⟩ := e1 P.lt_one
  have hs := tendsto_add_atTop_nat N
  obtain ⟨K', h, C, L⟩ :=
    main (q := fun n => q (n + N)) (fun n => (hN _ (Nat.le_add_left _ _)).1) P
      (fun u hu => hs.eventually (hv u hu)) p0 (fun n => (hN _ (Nat.le_add_left _ _)).2.1)
      (hy.comp hs) fun n =>
      by
      obtain ⟨a1, a2, a3⟩ := hN (n + N) (Nat.le_add_left _ _)
      obtain ⟨h, y', C, L⟩ := hK _ _ a1 a2
      have e : y' = y (n + N) := Str.strUnique _ _ _ _ _ (hQ _) (a3 y' K h C L) (hc _)
      exact ⟨K, h, by change Cj _ _ _ _ (y (n + N) : ℂ); rw [← e]; exact C, L⟩
  exact hcl y₀ K' h C L

/-- **[Lyu99, Theorem 4.13] is a theorem** -/
theorem lyu413 : HC.Lyu413 := fun y y₀ g g₀ U' U V' V hy hQ _ hc hQ₀ _ h0 hC =>
  clsLim y y₀ g g₀ U' U V' V hy hQ hc hQ₀ h0 hC

/-- **the straightening is continuous along a copy of `M`** -/
theorem chiCont : Tun.ChiCont :=
  by
  intro n t t' r P c y c₀ y₀ hc hc₀ hne hcl hyl
  have hn : 0 < n := by have := P.two_le; omega
  obtain ⟨U, V, β, hQ, h0, hK, -⟩ := Tn.resOff n t t' r P c₀ hc₀ hne
  obtain ⟨U', V', W, hU, hQ', hW, hWc, -⟩ := Tn.persist c₀ n U V hn hQ h0 hK
  have eK : Kf (f c₀)^[n] U' = Kf (f c₀)^[n] U := McM.mcm511 _ _ _ _ _ hQ hQ' hU
  have h0' : (0 : ℂ) ∈ Kf (f c₀)^[n] U' := by rw [eK]; exact h0
  have hKn : Kn c₀ n ⊆ U' := by
    rintro z ⟨A, B, a1, a2, a3, a4⟩
    rw [McL.mcM71 n c₀ A B U' V' hn a1 hQ' a2 a3 h0'] at a4
    exact a4 0
  have hKc : IsCompact (Kn c₀ n) :=
    by
    have : Kn c₀ n = Kf (f c₀)^[n] U' := by
      ext z; constructor
      · rintro ⟨A, B, a1, a2, a3, a4⟩
        rwa [McL.mcM71 n c₀ A B U' V' hn a1 hQ' a2 a3 h0'] at a4
      · exact fun hz => ⟨U', V', hQ', h0', by rw [eK]; exact hK, hz⟩
    rw [this]; exact hQ'.isCompact_Kf
  obtain ⟨O, hO, hKO, hOU, hOc⟩ :=
    exists_open_between_and_isCompact_closure hKc hQ'.isOpen hKn
  have hin : Tendsto c atTop (𝓝[Tun.Co n t t' r] c₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hcl, .of_forall fun k => (hc k).1⟩
  have e1 := hin.eventually (Tn.semi n t t' r P c₀ hc₀ hne O hO hKO)
  have e2 := hcl.eventually hW
  have e3 := hcl.eventually (hWc _ hOU hOc)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and (e2.and e3))
  have hcs : Tendsto (fun k => c (k + N)) atTop (𝓝 c₀) := hcl.comp (tendsto_add_atTop_nat N)
  refine
    ⟨U', V', hQ',
      clsLim (fun k => y (k + N)) y₀ (fun k => (f (c (k + N)))^[n]) _
        (fun k => W (c (k + N))) (fun _ => V') U' V' (hyl.comp (tendsto_add_atTop_nat N))
        (fun k => (hN _ (by omega)).2.1) (fun k => ?_) hQ' h0' fun C hC hCc => ⟨?_, ?_⟩⟩
  · obtain ⟨b1, b2, b3⟩ := hN (k + N) (by omega)
    obtain ⟨A, B, a1, a2, a3, a4⟩ := (hc (k + N)).2.2
    have hz : (0 : ℂ) ∈ Kf (f (c (k + N)))^[n] (W (c (k + N))) := fun j =>
      b3
        (subset_closure
          (b1
            ⟨A, B, a1, a2, a3, by
              intro i
              rw [← Function.iterate_add_apply]
              exact a2 (i + j)⟩))
    have e := McL.mcM71 n _ A B _ V' hn a1 b2 a2 a3 hz
    exact ⟨hz, by rw [← e]; exact a3, by rw [← e]; exact a4⟩
  · exact hcs.eventually (hWc C hC hCc)
  · have hj : Continuous fun q : ℂ × ℂ => (f q.1)^[n] q.2 := Tn.joint n
    have := hj.continuousOn (s := univ ×ˢ C)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine
      HC.tube (l := atTop) (P := fun k z => dist ((f c₀)^[n] z) ((f (c (k + N)))^[n] z) < ε)
        hCc fun z hz => ?_
    have h1 :
      Tendsto (fun q : ℕ × ℂ => ((c (q.1 + N), q.2) : ℂ × ℂ)) (atTop ×ˢ 𝓝 z) (𝓝 (c₀, z)) :=
      by rw [nhds_prod_eq]; exact (hcs.comp tendsto_fst).prodMk tendsto_snd
    have h2 : Tendsto (fun q : ℕ × ℂ => ((c₀, q.2) : ℂ × ℂ)) (atTop ×ˢ 𝓝 z) (𝓝 (c₀, z)) :=
      by rw [nhds_prod_eq]; exact tendsto_const_nhds.prodMk tendsto_snd
    have h3 := ((hj.tendsto _).comp h2).dist ((hj.tendsto _).comp h1)
    rw [dist_self] at h3
    exact h3.eventually_lt_const hε

end MLC.TnE
