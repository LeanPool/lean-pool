/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AnnulE
public import LeanPool.MandelbrotLocalConnectivity.PrimModel

/-! # The loop length of `f_c` itself is `0` [Jas26b, after Definition 3.2]

"For the main cardioid `Y = ℂ \ K_c` contains arbitrarily short such loops near `∞`, and `L = 0`."
The loops are the circles `|w| = e^r` in the exterior coordinate, of length at most `4π/r`.
-/

@[expose] public section

open Set Filter Topology Complex Metric MeasureTheory
open scoped Real ENNReal
namespace MLC.Annul
open MLC.Harnack MLC.ArmLoop MLC.Cusp

variable {K : Set ℂ} {φ Θ : ℂ → ℂ}

lemma core_hasDeriv (X : Ext K φ Θ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (core φ r)
      (deriv φ (exp (r + t * (2 * π * I))) * (exp (r + t * (2 * π * I)) * (2 * π * I))) t :=
  by
  have hw : 1 < ‖exp (r + t * (2 * π * I))‖ := by rw [norm_core_exp]; exact Real.one_lt_exp_iff.2 hr
  have h1 :
    HasDerivAt φ (deriv φ (exp (r + (t : ℂ) * (2 * π * I))))
      (exp (r + (t : ℂ) * (2 * π * I))) :=
    (X.φ_diff.differentiableAt (Ext.isOpen_ext.mem_nhds hw)).hasDerivAt
  have h2 :
    HasDerivAt (fun z : ℂ => exp (r + z * (2 * π * I)))
      (exp (r + (t : ℂ) * (2 * π * I)) * (2 * π * I)) (t : ℂ) :=
    by simpa using (((hasDerivAt_id (t : ℂ)).mul_const (2 * π * I)).const_add (r : ℂ)).cexp
  exact (h1.comp (t : ℂ) h2).comp_ofReal

/-- the hyperbolic speed of the circle `|w| = e^r` is at most `4π/r` -/
lemma core_speed (X : Ext K φ Θ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    lam (K ∪ ∅)ᶜ (core φ r t) * ‖deriv (core φ r) t‖ ≤ 4 * π / r :=
  by
  set s : ℂ := r + t * (2 * π * I) with hs
  have hre : s.re = r := by simp [hs]
  have hb : ∀ z ∈ ball (0 : ℂ) 1, 1 < ‖exp (s + r * z)‖ := fun z hz =>
    by
    rw [Complex.norm_exp, Real.one_lt_exp_iff, add_re, hre, re_ofReal_mul]
    have := (abs_lt.1 ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))).1
    nlinarith
  have hd :
    ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun z => φ (exp (s + r * z)))
        (deriv φ (exp (s + r * z)) * (exp (s + r * z) * r)) z :=
    fun z hz =>
    by
    have h2 : HasDerivAt (fun z : ℂ => exp (s + r * z)) (exp (s + r * z) * r) z := by
      simpa using (((hasDerivAt_id z).const_mul (r : ℂ)).const_add s).cexp
    exact
      (X.φ_diff.differentiableAt (Ext.isOpen_ext.mem_nhds (hb z hz))).hasDerivAt.comp z h2
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 := (hd 0 h0).deriv
  simp only [mul_zero, add_zero] at hd0
  have hw : 1 < ‖exp s‖ := by simpa using hb 0 h0
  have hφ : deriv φ (exp s) ≠ 0 :=
    MLC.Koebe.deriv_ne_zero_of_injOn Ext.isOpen_ext X.φ_diff X.inj hw
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hne : deriv φ (exp s) * (exp s * r) ≠ 0 :=
    mul_ne_zero hφ (mul_ne_zero (exp_ne_zero _) hr0)
  have hl : lam (K ∪ ∅)ᶜ (core φ r t) ≤ 2 / ‖deriv φ (exp s) * (exp s * r)‖ :=
    csInf_le (lam_bdd _ _)
      ⟨fun z => φ (exp (s + r * z)), fun z hz =>
        (hd z hz).differentiableAt.differentiableWithinAt, fun z hz => by
        rw [union_empty]
        exact X.φ_notMem _ (hb z hz), by simp [core, hs], by rw [hd0]; exact hne, by
        rw [hd0]⟩
  have hD : ‖deriv (core φ r) t‖ = ‖deriv φ (exp s) * (exp s * r)‖ * (2 * π / r) :=
    by
    rw [(core_hasDeriv X hr t).deriv, ← hs]
    simp only [norm_mul, Complex.norm_I, Complex.norm_two, norm_real, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_pos Real.pi_pos]
    field_simp
  have hp : 0 < ‖deriv φ (exp s) * (exp s * r)‖ := norm_pos_iff.2 hne
  rw [hD]
  calc
    _ ≤
        2 / ‖deriv φ (exp s) * (exp s * r)‖ *
          (‖deriv φ (exp s) * (exp s * r)‖ * (2 * π / r)) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by field_simp; ring

theorem loopLen_empty (hR : ExtRiemann) (hKc : IsCompact K) (hKn : IsConnected K)
    (hKf : IsPreconnected Kᶜ) (hK : K.Nontrivial) : loopLen K ∅ = 0 :=
  by
  obtain ⟨φ, Θ, X⟩ := hR K hKc hKn hKf hK
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (loopLen_nonneg _ _)
  rw [zero_add]
  have hπ := Real.pi_pos
  have hr : 0 < 4 * π / ε := by positivity
  have hE : Encl K ∅ (core φ (4 * π / ε)) :=
    ⟨(core_cont X hr).continuousOn, core_closed _, core_inj X hr, fun t _ => by
      rw [union_empty]; exact core_notMem X hr t, fun x hx => .inl (core_wind X hr hx),
      fun x hx => absurd hx (notMem_empty x)⟩
  refine loopLen_le hE (core_pw X hr) hε.le ?_
  calc
    len (K ∪ ∅)ᶜ (core φ (4 * π / ε)) ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ε :=
      lintegral_mono fun t =>
        ENNReal.ofReal_le_ofReal ((core_speed X hr t).trans_eq (by field_simp))
    _ = ENNReal.ofReal ε := by simp

end MLC.Annul

namespace MLC
open MLC.Annul

/-- the filled Julia set of `f_c` -/
def FJ (c : ℂ) : Set ℂ := {z | Bornology.IsBounded (range fun n : ℕ => (f c)^[n] z)}

lemma FJ_nontrivial (c : ℂ) : (FJ c).Nontrivial :=
  by
  have hfix : ∀ z, f c z = z → z ∈ FJ c := fun z hz =>
    by
    have h : (fun n : ℕ => (f c)^[n] z) = fun _ => z :=
      funext fun n => Function.iterate_fixed hz n
    simp [FJ, h]
  have hpre : ∀ z, f c (-z) = z → f c z = z → -z ∈ FJ c := fun z h1 h2 =>
    by
    refine (Bornology.isBounded_insert (x := -z)).2 (hfix z h2) |>.subset ?_
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr ⟨n, by simp only [Function.iterate_succ_apply, h1]⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * c) two_pos
  have hz : f c ((1 + s) / 2) = (1 + s) / 2 := by simp only [f]; linear_combination hs / 4
  by_cases h0 : (1 + s) / 2 = 0
  · have hc : c = 0 := by rw [h0] at hz; simpa [f] using hz
    exact ⟨0, hfix 0 (by simp [f, hc]), 1, hfix 1 (by simp [f, hc]), zero_ne_one⟩
  · exact
      ⟨_, hfix _ hz, _,
        hpre _ (by rw [show f c (-((1 + s) / 2)) = f c ((1 + s) / 2) by simp [f]]; exact hz)
          hz,
        fun h => h0 (by linear_combination h / 2)⟩

open Classical in
/--
**The loop length `L(c)` of the renormalization of `f_c` that belongs to the word `w`** [Jas26b,
Definition 3.2]: `K = f_c(𝒦)` is the small filled Julia set that contains the critical value `z_1
= c`,
`E = {z_2, …, z_n}`, `z_j = f_c^j(0)`, `n` the period of the word. (`0` if `c` is not in the copy.)
-/
noncomputable def ell (T : TuningData) (𝒦 : List T.P → M → Set ℂ) (w : List T.P) (c : ℂ) :
    ℝ :=
  if h : ∃ y : M, (T.comp w y : ℂ) = c then
    loopLen (f c '' 𝒦 w h.choose) ((fun j => (f c)^[j] 0) '' Icc 2 (T.wordPeriod w))
  else 0

/-- the point `y` of `M` is determined by the parameter -/
lemma ell_eq (T : TuningData) (𝒦 : List T.P → M → Set ℂ) (w : List T.P) (y : M) :
    ell T 𝒦 w (T.comp w y) =
      loopLen (f (T.comp w y : M) '' 𝒦 w y)
        ((fun j => (f (T.comp w y : M))^[j] 0) '' Icc 2 (T.wordPeriod w)) :=
  by
  have h : ∃ y' : M, (T.comp w y' : ℂ) = T.comp w y := ⟨y, rfl⟩
  have h1 : h.choose = y := T.comp_injective w (Subtype.ext h.choose_spec)
  rw [ell, dite_eq_left h, h1]

/--
**`L = 0` for `f_c` itself.** `hJ`: `𝒦 [] y` is the filled Julia set of `f_y` (a definition).
-/
theorem ell_nil {T : TuningData} {𝒦 : List T.P → M → Set ℂ} (hR : ExtRiemann)
    (S : Prim.SmallJuliaSets T 𝒦) (hJ : ∀ y : M, 𝒦 [] y = FJ y) :
    ∀ c ∈ M, ell T 𝒦 [] c = 0 := by
  intro c hc
  have hw : T.wordPeriod [] = 1 := by simp [TuningData.wordPeriod]
  have ho : Prim.OffRoot T [] (⟨c, hc⟩ : M) := .inl rfl
  have h1 := ell_eq T 𝒦 [] ⟨c, hc⟩
  have h2 : ((T.comp [] ⟨c, hc⟩ : M) : ℂ) = c := rfl
  have h3 := S.cyc [] ⟨c, hc⟩ ho
  rw [h2, hw, Function.iterate_one] at h3
  rw [h2, hw, h3, show Icc 2 1 = (∅ : Set ℕ) by simp, image_empty] at h1
  rw [h1]
  exact
    loopLen_empty hR (S.compact _ _ ho) (S.conn _ _ ho) (S.full _ _ ho)
      (by rw [hJ]; exact FJ_nontrivial c)

/--
**[Jas26b, Proposition 3.1(a), (c)] with Lemma 3.4's input**, for the actual loop length `ell`: at
the parameters of the copy `w ++ [i]` other than the root, the renormalization of the word `w`,
and that
of its parent, has a small Julia set with the rays of the cycle and with loop length `ell`. NEW,
PROVED where used (`Annul.smallReturns`).
-/
structure SmallReturns (T : TuningData) (rot : T.P → ℝ) (𝒦 : List T.P → M → Set ℂ)
    (μ : List T.P → T.P → ℂ → ℂ) : Prop where
  self :
    ∀ w i,
      (∀ j ∈ w, T.satellite j) →
        T.satellite i →
          ∀ a : ℤ,
            rot i = a / T.period i →
              ∀ c ∈ Subtype.val '' T.copy (w ++ [i]),
                c ≠ T.root (w ++ [i]) →
                  Bound.SmallJulia (Bound.quad c (T.wordPeriod w)) 1 (T.period i) a
                    (μ w i c) (ell T 𝒦 w c)
  parent :
    ∀ v j i,
      (∀ h ∈ v, T.satellite h) →
        T.satellite j →
          T.satellite i →
            ∀ a : ℤ,
              rot i = a / T.period i →
                ∀ c ∈ Subtype.val '' T.copy (v ++ [j] ++ [i]),
                  c ≠ T.root (v ++ [j] ++ [i]) →
                    Bound.SmallJulia (Bound.quad c (T.wordPeriod v)) (T.period j)
                      (T.period i) a (μ (v ++ [j]) i c) (ell T 𝒦 v c)

end MLC
