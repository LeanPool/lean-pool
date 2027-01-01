/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnIE
public import LeanPool.MandelbrotLocalConnectivity.SiblingRayG
public import LeanPool.MandelbrotLocalConnectivity.TnID
public import LeanPool.MandelbrotLocalConnectivity.TnMC

/-!
# `SibRay.DouadyFact`, conclusion

Paper proof: `notes-review/TunRays-proof.md`, section D.
* `gap_eq`: two pairs of neighbours at one point whose sectors both contain `c` are equal;
* `psi_beta`: `ψ ∘ β₁ = id` on the closed disk;
* **`douadyFact`**.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnI
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.FinOrb MLC.MilS MLC.ParamFacts MLC.Centers
open MLC.Tun (Po Co HRes)
open MLC.Prim (fill)
open MLC.Btt (Rb Phi Yb)

variable {n : ℕ} {t t' : ℝ} {c y : ℂ}

/-! ## 1. Sectors -/

/-- **Two pairs of neighbours at `y` whose sectors contain `c` are equal.** -/
theorem gap_eq (hc : c ∈ M) (C : Crit (Rb c) (fill c) (f c) n c y t t') {a b : ℝ}
    (h0 : 0 < a) (hab : a < b) (h1 : b < 1) (la : Ld (Rb c) a y) (lb : Ld (Rb c) b y)
    (hnone : ∀ θ ∈ Ioo a b, ¬Ld (Rb c) θ y) (hcS : c ∈ Sec (Rb c) y a b) : a = t ∧ b = t' :=
  by
  have X := itf.dyn hc
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have n1 : ¬(t < a ∧ a < t') := fun h => C.none _ h la
  have n2 : ¬(t < b ∧ b < t') := fun h => C.none _ h lb
  have n3 : ¬(a < t ∧ t < b) := fun h => hnone _ h C.land
  have n4 : ¬(a < t' ∧ t' < b) := fun h => hnone _ h C.land'
  have hdis : ¬(b ≤ t ∨ t' ≤ a) := fun hd =>
    by
    have key :
      ∀ s, 0 < s → s < 1 → s ∉ Ioo a b → ∀ z ∈ Sec (Rb c) y a b, z ∉ ry (Rb c) y s :=
      fun s s0 s1 hs z hz hz' =>
      by
      rcases hz' with h | ⟨u, hu, rfl⟩
      · exact connectedComponentIn_subset _ _ hz (Or.inl (Or.inl h))
      · obtain ⟨k, hk⟩ := X.angle_sec RayL.janiszewski C.mem hab (by linarith) la lb hu hz
        have h3 : k = 0 := Pb.int_abs (by linarith [hk.1]) (by linarith [hk.2])
        rw [h3, Int.cast_zero, add_zero] at hk; exact hs hk
    have hsub : Sec (Rb c) y a b ⊆ Sec (Rb c) y t t' :=
      comp_sub (X.avoid C.mem (by linarith) ⟨by linarith, by linarith⟩ one_pos)
        isPreconnected_connectedComponentIn
        (fun z hz h => by
          rcases h with h | h
          · exact
              key t p1 (by linarith)
                (fun h => by rcases hd with hd | hd <;> linarith [h.1, h.2]) z hz h
          · exact
              key t' (by linarith) p3
                (fun h => by rcases hd with hd | hd <;> linarith [h.1, h.2]) z hz h)
        hcS C.crit
    have hm :=
      hsub
        (X.mem_sec C.mem hab (by linarith) (θ := (a + b) / 2) ⟨by linarith, by linarith⟩
          one_pos)
    obtain ⟨k, hk⟩ :=
      X.angle_sec RayL.janiszewski C.mem p2 (by linarith) C.land C.land' one_pos hm
    have h3 : k = 0 := Pb.int_abs (by linarith [hk.1]) (by linarith [hk.2])
    rw [h3, Int.cast_zero, add_zero] at hk
    rcases hd with hd | hd <;> linarith [hk.1, hk.2]
  obtain ⟨g1, g2⟩ := not_or.1 hdis
  rw [not_le] at g1 g2
  constructor
  · rcases lt_trichotomy a t with h | h | h
    · exact absurd ⟨h, g1⟩ n3
    · exact h
    · exact absurd ⟨h, g2⟩ n1
  · rcases lt_trichotomy b t' with h | h | h
    · exact absurd ⟨g1, h⟩ n2
    · exact h
    · exact absurd ⟨g2, h⟩ n4

/-- the points of the rays -/
lemma phi_rb (hc : c ∈ M) {φ : ℂ → ℂ} (hφ : ArcOrder.Boettcher c φ) (x : ℝ) {s : ℝ}
    (hs : 1 < s) : φ (s * SibRays.e x) = Rb c x (Real.log s) :=
  by
  have h1 : (s : ℂ) * SibRays.e x = exp (Real.log s + 2 * Real.pi * I * x) := by
    rw [SibRays.e, exp_add, ← ofReal_exp, Real.exp_log (one_pos.trans hs)]
  have h2 : 1 < ‖exp (Real.log s + 2 * Real.pi * I * x)‖ :=
    by rw [norm_exp]; simpa using Real.log_pos hs
  rw [h1]; exact ArmWire.boettcher_unique hφ (Btt.boett hc) h2

lemma ray_rb (hc : c ∈ M) {φ : ℂ → ℂ} (hφ : ArcOrder.Boettcher c φ) (x : ℝ) :
    SibRays.ray φ x = Rb c x '' Ioi 0 :=
  by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨Real.log s, Real.log_pos hs, (phi_rb hc hφ x hs).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    have h1 : 1 < Real.exp u := Real.one_lt_exp_iff.2 hu
    have h2 := phi_rb hc hφ x h1
    rw [Real.log_exp] at h2
    exact ⟨Real.exp u, h1, h2⟩

lemma cut_rb {A B : Set ℂ} (y : ℂ) : A ∪ B ∪ {y} = ({y} ∪ A) ∪ ({y} ∪ B) := by
  ext z; simp only [mem_union]; tauto

/-- the two definitions of the sector agree -/
lemma sector_eq (hc : c ∈ M) {φ : ℂ → ℂ} (hφ : ArcOrder.Boettcher c φ) (hy : y ∈ fill c)
    {a b : ℝ} (hab : a < b) (h1 : b < a + 1) : SibRays.sector φ a b y = Sec (Rb c) y a b :=
  by
  have hm :=
    (itf.dyn hc).mem_sec hy hab h1 (θ := (a + b) / 2) ⟨by linarith, by linarith⟩
      (Real.log_pos one_lt_two)
  rw [SibRays.sector, phi_rb hc hφ _ one_lt_two, SibRays.cut, ray_rb hc hφ, ray_rb hc hφ,
    cut_rb]
  exact (connectedComponentIn_eq hm).symm

/-! ## 2. The component of the critical value -/

lemma center_iter {φ : ℂ → ℂ} {β : ℕ → ℂ → ℂ} (Cen : SibRays.Center c n φ β) (hn : 2 ≤ n)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (f c)^[n] (β 1 z) = β 1 (z ^ 2) :=
  by
  have h1 : ∀ j < n, (f c)^[j] (β 1 z) = β ((1 + j) % n) z := fun j => by
    induction j with
    | zero => intro _; rw [add_zero, Nat.mod_eq_of_lt (by omega)]; rfl
    | succ j ih =>
      intro hj
      have h2 : (1 + j) % n = 1 + j := Nat.mod_eq_of_lt (by omega)
      rw [Function.iterate_succ_apply', ih (by omega), h2, Cen.β_step _ (by omega) z hz,
        ite_eq_right (by omega)]
      congr 2
  have h2 : (f c)^[n] (β 1 z) = f c ((f c)^[n - 1] (β 1 z)) := by
    rw [← Function.iterate_succ_apply' (f c), show (n - 1).succ = n by omega]
  rw [h2, h1 _ (by omega), show 1 + (n - 1) = n by omega, Nat.mod_self,
    Cen.β_step 0 (by omega) z hz, ite_eq_left rfl, zero_add, Nat.mod_eq_of_lt (by omega)]

section
variable {y₀ y' α e : ℂ} {K N₀ U' U Nb : Set ℂ} {Φ bb ψ₀ : ℂ → ℂ} {ε H : ℝ} {y₁ : M}
  (Q : Pb.Act n t t' c y₁ y₀ y' K Φ bb ε Nb α U' U e ψ₀ N₀ H)
include Q

/-- the class of a center is `0` -/
lemma class_zero (hy₁ : HRes c n y₁) (hper : (f c)^[n] c = c) : (y₁ : ℂ) = 0 := by
  have h1 := (psi_conj Q Q.val 1).2
  rw [mul_one, hper, psi_val Q hy₁, Function.iterate_one] at h1
  unfold f at h1
  have h2 : (y₁ : ℂ) ^ 2 = 0 := by linear_combination h1
  exact pow_eq_zero_iff two_ne_zero |>.1 h2

/-- **The closed component of the critical value is in the little set.** -/
lemma beta_mem (hc : c ∈ M) {φ : ℂ → ℂ} {β : ℕ → ℂ → ℂ} (Cen : SibRays.Center c n φ β)
    (hn : 2 ≤ n) : ∀ z ∈ closedBall (0 : ℂ) 1, β 1 z ∈ K :=
  by
  have A := Q.X.A
  have X := A.X
  set D := β 1 '' ball 0 1 with hD
  have hf0 : (f c)^[1] 0 = c := by rw [Function.iterate_one]; simp [f]
  have hDb : D = connectedComponentIn (intK c) c :=
    by
    rw [hD, Cen.β_image 1 (by omega), SibRays.basin, hf0]
    rw [show intK c = interior (SibRays.K c) from by rw [← RootActual.int_Kf]; rfl]
  have hconn : IsPreconnected D := by rw [hDb]; exact isPreconnected_connectedComponentIn
  have hint : D ⊆ intK c := by rw [hDb]; exact connectedComponentIn_subset _ _
  have hcD : c ∈ D := ⟨0, mem_ball_self one_pos, by rw [Cen.β_zero 1 (by omega), hf0]⟩
  have hav : ∀ z ∈ D, z ∈ fill c ∧ z ≠ y₀ ∧ z ≠ y' := fun z hz =>
    ⟨Tn.int_fill (hint hz), fun h => Tn.not_int hc A.C.land (h ▸ hint hz), fun h =>
      Tn.not_int hc A.l₃ (h ▸ hint hz)⟩
  have hcS := sec'_of A (Q.X.cl Q.val) (hav c hcD).1 (hav c hcD).2.1 (hav c hcD).2.2
  have hsub : D ⊆ Sec' (Rb c) n y₀ y' t t' :=
    comp_sub A.mid_mem hconn
      (fun z hz h => by
        obtain ⟨g1, g2, g3⟩ := hav z hz
        rcases h with (h | h) | (h | h)
        · exact g2 (X.mem_K_ry g1 h)
        · exact g2 (X.mem_K_ry g1 h)
        · exact g3 (X.mem_K_ry g1 h)
        · exact g3 (X.mem_K_ry g1 h))
      hcD hcS
  have hmap : MapsTo (f c)^[n] D D :=
    by
    rintro _ ⟨z, hz, rfl⟩
    rw [center_iter Cen hn hz]
    refine mem_image_of_mem _ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have hball : ∀ z ∈ ball (0 : ℂ) 1, β 1 z ∈ K := fun z hz =>
    K_of Q (hav _ (mem_image_of_mem _ hz)).1 fun k => by
      rw [Function.iterate_mul]
      exact subset_closure (hsub (hmap.iterate k (mem_image_of_mem _ hz)))
  have hcl : MapsTo (β 1) (closure (ball 0 1)) (closure K) :=
    by
    have h1 := Cen.β_cont 1 (by omega)
    rw [← closure_ball (0 : ℂ) one_ne_zero] at h1
    exact MapsTo.closure_of_continuousOn hball h1
  rw [closure_ball (0 : ℂ) one_ne_zero, Q.cpt.isClosed.closure_eq] at hcl
  exact hcl

/-- **`ψ ∘ β₁` is the identity of the closed disk.** -/
theorem psi_beta (hc : c ∈ M) (hy₁ : HRes c n y₁) {φ : ℂ → ℂ} {β : ℕ → ℂ → ℂ}
    (Cen : SibRays.Center c n φ β) (hn : 2 ≤ n) (hβ : DifferentiableOn ℂ (β 1) (ball 0 1))
    (h0 : (y₁ : ℂ) = 0) : ∀ z ∈ closedBall (0 : ℂ) 1, ψ₀ ((f c)^[n - 1] (β 1 z)) = z :=
  by
  have hK := beta_mem Q hc Cen hn
  have hb : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hf0 : (f c)^[1] 0 = c := by rw [Function.iterate_one]; simp [f]
      -- `ψ₀` is holomorphic in the interior of the little set
  have hol : DifferentiableOn ℂ ψ₀ (interior (Tun.Kn c n)) :=
    Q.qc.holomorphic' isOpen_interior (interior_subset.trans Q.sub₀)
      (ae_restrict_of_ae_restrict_of_subset interior_subset Q.hol)
  have hDo : IsOpen (β 1 '' ball 0 1) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_ball hβ.continuousOn
      ((Cen.β_inj 1 (by omega)).mono hb) rfl
  have hin : ∀ z ∈ ball (0 : ℂ) 1, (f c)^[n - 1] (β 1 z) ∈ interior (Tun.Kn c n) :=
    fun z hz =>
    by
    refine
      interior_maximal ?_ (Pseudo.isOpenMap_iter c (n - 1) _ hDo)
        (mem_image_of_mem _ (mem_image_of_mem _ hz))
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [Q.kn]; exact mem_image_of_mem _ (hK x (hb hx))
  have hd : DifferentiableOn ℂ (fun z => ψ₀ ((f c)^[n - 1] (β 1 z))) (ball 0 1) :=
    fun z hz =>
    by
    have h1 : DifferentiableAt ℂ ψ₀ ((f c)^[n - 1] (β 1 z)) :=
      hol.differentiableAt (isOpen_interior.mem_nhds (hin z hz))
    have h2 : DifferentiableAt ℂ (fun z => (f c)^[n - 1] (β 1 z)) z :=
      (Pseudo.f_iter_diff c _ _).comp z (hβ.differentiableAt (isOpen_ball.mem_nhds hz))
    exact (h1.comp z h2).differentiableWithinAt
  have hsq :
    ∀ z ∈ ball (0 : ℂ) 1,
      ψ₀ ((f c)^[n - 1] (β 1 (z ^ 2))) = ψ₀ ((f c)^[n - 1] (β 1 z)) ^ 2 :=
    fun z hz => by
    have h1 := (psi_conj Q (hK z (hb hz)) 1).2
    rw [mul_one, center_iter Cen hn hz, Function.iterate_one, h0] at h1
    rw [← h1]; simp [f]
  have hm : MapsTo (fun z => ψ₀ ((f c)^[n - 1] (β 1 z))) (ball 0 1) (closedBall 0 1) :=
    fun z hz =>
    by
    have h1 : ψ₀ ((f c)^[n - 1] (β 1 z)) ∈ FJ y₁ := by
      rw [← Q.img₀]
      exact mem_image_of_mem _ (interior_subset (hin z hz))
    rw [h0] at h1
    rw [← MLC.Prim.fill0]; exact h1
  have h00 : ψ₀ ((f c)^[n - 1] (β 1 0)) = 0 := by
    rw [Cen.β_zero 1 (by omega), hf0, psi_val Q hy₁, h0]
  have key :=
    disk_id hd
      (fun z hz x hx h =>
        Cen.β_inj 1 (by omega) (hb hz) (hb hx) (psi_inj Q (hK z (hb hz)) (hK x (hb hx)) h))
      hm h00 hsq
  have hct : ContinuousOn (fun z => ψ₀ ((f c)^[n - 1] (β 1 z))) (closedBall 0 1) :=
    fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := fun x => ψ₀ ((f c)^[n - 1] x)) (f := β 1)
      (psi_cont Q (hK z hz)) (Cen.β_cont 1 (by omega) z hz)
  have h9 : EqOn (fun z => ψ₀ ((f c)^[n - 1] (β 1 z))) id (closedBall 0 1) :=
    EqOn.of_subset_closure (s := ball 0 1) (fun z hz => key z hz) hct continuousOn_id hb
      (by rw [closure_ball (0 : ℂ) one_ne_zero])
  exact h9

end

/-- a ray of `z^2` lands at `e(θ)` -/
lemma land_zero {θ : ℝ} {v : ℂ} (h : Ld (Rb 0) θ v) : v = SibRays.e θ :=
  by
  have hB : ArcOrder.Boettcher 0 id := ⟨differentiableOn_id, injOn_id _, fun w _ => by simp [f],
      tendsto_const_nhds.congr' (by
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with w hw;
          simp [div_self hw])⟩
  have h1 := (lands_iff zero_mem_M hB).2 h
  refine tendsto_nhds_unique h1 ?_
  have h2 : Continuous fun s : ℝ => id ((s : ℂ) * SibRays.e θ) := by unfold id; fun_prop
  have h3 := h2.tendsto 1
  simp only [id, ofReal_one, one_mul] at h3
  exact h3.mono_left nhdsWithin_le_nhds

/-! ## 3. The theorem -/

/-- **[Dou86, §7, Proposition 1]**: tuning of the angles of the rays at the boundary of the
component of the critical value of a center. -/
theorem douadyFact : SibRay.DouadyFact := fun c n φ β Cen hφ hβ A B hA hB hCo hsub d hd1 hd0 => by
  obtain ⟨hab, la, lb, hnone⟩ := hCo
  -- the period
  have hn : 2 ≤ n := by
    by_contra h
    have hQ : (0 : ℝ) ≤ 2 ^ n - 1 := sub_nonneg.2 (one_le_pow₀ one_le_two)
    have h1 : A < B := by
      by_contra h2
      exact absurd hab (not_lt.2 (div_le_div_of_nonneg_right (by exact_mod_cast not_lt.1 h2) hQ))
    have h3 : 2 ^ n ≤ 2 := by simpa using Nat.pow_le_pow_right two_pos (show n ≤ 1 by omega)
    omega
  have hQ : (0 : ℝ) < 2 ^ n - 1 := sub_pos.2 (one_lt_pow₀ one_lt_two (by omega))
  obtain ⟨t, t', r, P, hC, hr⟩ := Tn.inCopy c n Cen.per hn
  have hc : c ∈ M := hC.1
  have hcφ := boett_of Cen hφ
  have hper0 : (f c)^[n] 0 = 0 := by have :=
        Function.iterate_minimalPeriod (f := f c) (x := 0); rwa [Cen.per] at this
  have hper : (f c)^[n] c = c := by
    have h1 : f c 0 = c := by simp [f]
    have h2 : (f c)^[n] (f c 0) = f c ((f c)^[n] 0) := by rw [← Function.iterate_succ_apply,
        Function.iterate_succ_apply']
    rwa [hper0, h1] at h2
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : M, HRes c n y₁ := by
    obtain ⟨y, y', α, U', W, e, β, Z⟩ := Tn.exists_zero P hC hr
    obtain ⟨V, hV⟩ := Z.ql
    obtain ⟨y₁, h⟩ := Str.strExists _ W V hV Z.zero Z.conn
    exact ⟨y₁, W, V, hV, Z.zero, Z.conn, h⟩
  obtain ⟨y, y', K, Φ, bb, ε, Nb, α, U', U, e, ψ₀, N₀, H, Q⟩ := Pb.exists_act P hC hr hy₁
  have hz0 := class_zero Q hy₁ hper
  have hK := beta_mem Q hc Cen hn
  have hψ := psi_beta Q hc hy₁ Cen hn (hβ 1 (by omega)) hz0
  have hsph : ∀ x : ℝ, SibRays.e x ∈ closedBall (0 : ℂ) 1 := fun x => by rw
      [mem_closedBall_zero_iff, SibRays.norm_e]
  have h1b : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, norm_one]
  -- the base point
  have hyK : y ∈ K := by rw [Q.K_eq]; exact QE.fix_mem Q.D.ymem Q.D.crit.fix
  have hy : y = β 1 1 := by
    refine psi_inj Q hyK (hK 1 h1b) ?_
    have h1 := Q.land
    rw [hz0] at h1
    rw [land_zero h1, hψ 1 h1b, SibRays.e]; simp
  -- the two angles
  rw [lands_iff hc hcφ] at la lb
  have hA0 : 0 < SibRays.th n A := div_pos (by exact_mod_cast hA) hQ
  have hB1 : SibRays.th n B < 1 := by
    rw [SibRays.th, div_lt_one hQ]
    have h2 : (B : ℝ) + 1 < 2 ^ n := by exact_mod_cast (by omega : B + 1 < 2 ^ n)
    linarith
  have hcS : c ∈ Sec (Rb c) y (SibRays.th n A) (SibRays.th n B) := by
    rw [← sector_eq hc hcφ Q.D.crit.mem hab (by linarith), hy]
    refine hsub ⟨0, mem_ball_self one_pos, ?_⟩
    rw [Cen.β_zero 1 (by omega), Function.iterate_one]; simp [f]
  obtain ⟨e1, e2⟩ := gap_eq hc Q.D.crit hA0 hab hB1 (by rw [hy]; exact la) (by rw [hy]; exact lb)
      (fun θ hθ h => hnone θ hθ ((lands_iff hc hcφ).2 (by rw [← hy]; exact h))) hcS
  have E : Ends n A B t t' := ends_of P (by rw [← e1, SibRays.th]; field_simp)
      (by rw [← e2, SibRays.th]; field_simp)
  -- the word
  set x : List ℕ := d.map fun b => if b then 1 else 0 with hx
  have hx1 : (1 : ℕ) ∈ x := List.mem_map.2 ⟨true, hd1, by simp⟩
  have hx0 : (0 : ℕ) ∈ x := List.mem_map.2 ⟨false, hd0, by simp⟩
  have hbit : ∀ b ∈ x, b = 0 ∨ b = 1 := fun b hb => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    cases i <;> simp
  have hxne : x ≠ [] := List.ne_nil_of_mem hx1
  have ha := seq_dg hxne hbit
  have hget : ∀ b ∈ x, ∃ i, seq x i = b := fun b hb => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hb
    exact ⟨i, by simp only [seq]; rw [Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi, e]⟩
  have h0 : ¬ ∀ i, seq x i = 0 := fun h => by
    obtain ⟨i, hi⟩ := hget 1 hx1
    rw [h i] at hi
    exact zero_ne_one hi
  have h1 : ¬ ∀ i, seq x i = 1 := fun h => by
    obtain ⟨i, hi⟩ := hget 0 hx0
    rw [h i] at hi
    exact one_ne_zero hi
  have w1 : T 1 0 1 (seq x) x.length = Sib.ang 1 x := by
    rw [T_word]; congr 1
    conv_rhs => rw [← List.map_id x]
    exact List.map_congr_left fun b hb' => by rcases hbit b hb' with rfl | rfl <;> simp
  have w2 : T n A B (seq x) x.length = Sib.ang n (d.map fun b => if b then B else A) := by
    rw [T_word, hx, List.map_map]; congr 1
    exact List.map_congr_left fun b _ => by cases b <;> simp
  -- the landing point
  obtain ⟨z, hz⟩ := per_land hc (Nat.mul_pos E.hn ha.pos) (T_per E ha)
  have hzK : z ∈ K := K_of Q (Q.X.A.land_K hz) (orb_in hc Q.X.A E ha h0 h1 hz)
  have h2 := angle_T Q E ha hzK hz
  rw [hz0] at h2
  have h3 := land_zero h2
  have h4 : z = β 1 (SibRays.e (Sib.ang 1 x)) := psi_inj Q hzK (hK _ (hsph _)) (by rw [h3,
      hψ _ (hsph _), w1])
  rw [lands_iff hc hcφ, ← w2, ← h4]; exact hz

end MLC.TnI
