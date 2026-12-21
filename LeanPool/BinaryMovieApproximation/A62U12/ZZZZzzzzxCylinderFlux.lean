/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzwFirstSplit

/-! Supports the binary-movie formalization, beginning with `mix`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)
/-- Apply the killed transition kernel to the observable over the elapsed time since `a`. -/
def mix (a s : ℝ) (x : Inside d) (v : X → ℝ) := ∑ j : Inside d,liveK C d (s-a) x j*v j
theorem mix_zero (a : ℝ) (x : Inside d) (v : X → ℝ) : mix C d a a x v=v x := by
  simp [mix,liveK,propM,Matrix.one_apply,ite_mul]
theorem mix_nn {a s : ℝ} (hs : a ≤ s) (x : Inside d) (v : X → ℝ) (hv : ∀ j, 0 ≤ v j) :
    0≤mix C d a s x v := Finset.sum_nonneg fun j _ => mul_nonneg (killed_kernel_nonneg _
      (sub_nonneg.mpr hs) ..) (hv j)
/-- Integrate a continuation payoff against the time-and-destination law of the first exit. -/
def fluxInt (a p t : ℝ) (x : Inside d) (v : ℝ → X → ℝ≥0∞) :=
  ∫⁻ s in Ioc p t,∑ e,ENNReal.ofReal (escapeK C d (s-a) x e)*v s e
theorem flux_cut (a p t T : ℝ) (pt : p ≤ t) (tT : t ≤ T) (x : Inside d) (v : ℝ → X → ℝ≥0∞) :
    fluxInt C d a p T x v=fluxInt C d a p t x v+fluxInt C d a t T x v := by
  unfold fluxInt;rw [←Ioc_union_Ioc_eq_Ioc pt tT,lintegral_union measurableSet_Ioc]
  exact Set.disjoint_left.mpr (fun _ h g => g.1.not_ge h.2)
theorem flux_congr (a p t : ℝ) (x : Inside d) {v w : ℝ → X → ℝ≥0∞} (h : ∀ s ∈ Ioc p t, ∀ e,
    v s e = w s e) :
    fluxInt C d a p t x v=fluxInt C d a p t x w := by
  apply setLIntegral_congr_fun measurableSet_Ioc;intro s hs;dsimp; simp_rw [h s hs]
theorem splice_block {a p t : ℝ} (ap : a ≤ p) (pt : p ≤ t) (x : Inside d) (w : X → ℝ) (hw : ∀ e,
    0 ≤ w e) :
    ENNReal.ofReal (mix C d a p x (walk C w (t-p))) = ENNReal.ofReal (mix C d a t x w)+
      fluxInt C d a p t x (fun s e => ENNReal.ofReal (walk C w (t-s) e)) := by
  let f (s : ℝ):=∑ e,escapeK C d (s-a) x e*walk C w (t-s) e
  have cont : Continuous f := continuous_finsetSum _ fun e _ => ((escape_cont C d x e).comp
    (continuous_id.sub continuous_const)).mul
      ((walk_cont C w e).comp (continuous_const.sub continuous_id))
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=p) (b:=t) (fun s _ => splice_deriv C d
    w a t s x) (cont.neg.intervalIntegrable ..)
  simp only [intervalIntegral.integral_neg,sub_self,walk_zero] at eq
  have h : mix C d a p x (walk C w (t-p))=mix C d a t x w+∫ s in p..t,f s := by
    dsimp [mix,f];linarith
  have nn (s : ℝ) (hs : s∈Icc p t) (e : X) :=
    mul_nonneg (escape_nn C d (sub_nonneg.mpr (ap.trans hs.1)) x e) (walk_nn C hw
      (sub_nonneg.mpr hs.2) e)
  have nf (s : ℝ) (hs : s∈Icc p t) : 0≤f s:=Finset.sum_nonneg fun e _ => nn s hs e
  rw [h,ENNReal.ofReal_add (mix_nn C d
    (ap.trans pt) ..) (intervalIntegral.integral_nonneg pt nf),intervalIntegral.integral_of_le pt,
    ofReal_integral_eq_lintegral_ofReal (cont.intervalIntegrable p t).1]
  · congr 1
    apply setLIntegral_congr_fun measurableSet_Ioc;intro s hs
    have hh : s∈Icc p t:=⟨hs.1.le,hs.2⟩
    change ENNReal.ofReal (f s)=_
    simp [f,ENNReal.ofReal_sum_of_nonneg (fun e _ => nn s hh e),ENNReal.ofReal_mul (escape_nn C d
      (sub_nonneg.mpr (ap.trans hs.1.le)) x _)]
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc p t) measurableSet_Ioc] with s hs
    exact nf s ⟨hs.1.le, hs.2⟩
  · exact hw
variable {Y : Type*} (c : X → Y)
open scoped Classical in
/-- Probability of future observation frames under the labeled rival semigroup. -/
def realFrames (p : ℝ) (x : X) : List (Obs Y)→ℝ
  | [] => 1
  | (t,E)::l => walk C (fun j => if c j∈E then realFrames t j l else 0) (t-p) x
theorem frames_nn (l : List (Obs Y)) (p : ℝ) (x : X) (ord : weakFrames l) (lb : ∀ q ∈ l, p ≤ q.1) :
    0≤realFrames C c p x l := by
  induction l generalizing p x with
  | nil => exact zero_le_one
  | cons q l ih =>
    apply walk_nn C _ (sub_nonneg.mpr (lb q List.mem_cons_self))
    intro j;split <;> first | exact ih _ _ ord.of_cons (List.pairwise_cons.mp ord).1 | exact le_rfl
open scoped Classical in
/-- Frame likelihood with a fixed observed label before the cut and rival dynamics thereafter. -/
def afterCut (y : Y) (s : ℝ) (e : X) : List (Obs Y)→ℝ≥0∞
  | [] => 1
  | (t,E)::l => if t<s then (if y∈E then afterCut y s e l else 0) else ENNReal.ofReal (realFrames C
    c s e ((t,E)::l))
/-- The fixed observed label meets every frame’s state constraint. -/
def stays (y : Y) (l : List (Obs Y)) := ∀ q∈l,y∈q.2
open scoped Classical in
theorem cylinder_first_split (y : Y) (hc : ∀ j : Inside d,c j=y) (x : Inside d) (a T p : ℝ) (l :
    List (Obs Y))
    (ap : a≤p) (pT : p≤T) (ord : weakFrames l) (lo : ∀ q∈l,p≤q.1) (hi : ∀ q∈l,q.1≤T) :
    ENNReal.ofReal (mix C d a p x (fun j => realFrames C c p j l))=
    (if stays y l then ENNReal.ofReal (mix C d a T x (fun _ => 1)) else 0)+
    fluxInt C d a p T x (fun s e => afterCut C c y s e l) := by
  classical
  induction l generalizing p with
  | nil =>
    have w (t : ℝ) (ht : 0≤t) (j : X) : walk C (fun _ =>
      1) t j=1 := by simpa [walk] using (native_flow C t ht j).2.1
    have h:=splice_block C d ap pT x (fun _ => 1) (fun _ => zero_le_one)
    rw [funext (w (T-p) (sub_nonneg.mpr pT))] at h
    simp only [realFrames,stays,List.not_mem_nil,IsEmpty.forall_iff,implies_true,ite_true];rw [h]
    congr 1;apply flux_congr;intro s hs e;simp [afterCut,w (T-s) (sub_nonneg.mpr hs.2)]
  | cons q l ih =>
    obtain ⟨t,E⟩:=q
    have pt:=lo (t,E) List.mem_cons_self;have tt:=hi (t,E) List.mem_cons_self
    have lb:= (List.pairwise_cons.mp ord).1
    let w (j : X):=if c j∈E then realFrames C c t j l else 0
    have wn (j : X) : 0≤w j := by
      dsimp [w];split <;> first | exact frames_nn C c l _ _ ord.of_cons lb | exact le_rfl
    have h:=splice_block C d ap pt x w wn
    have early:=flux_congr C d a p t x (v:=fun s e => afterCut C c y s e ((t,E)::l))
      (w:=fun s e => ENNReal.ofReal (walk C w
        (t-s) e)) (fun s hs _ => by simp [afterCut,not_lt.mpr hs.2,realFrames,w])
    have tail:=ih t (ap.trans pt) tt ord.of_cons lb (fun q hq => hi q (List.mem_cons_of_mem _ hq))
    change ENNReal.ofReal (mix C d a p x (walk C w (t-p)))=_
    rw [h,flux_cut C d a p t T pt tt,early]
    by_cases yes : y∈E
    · have he : mix C d a t x w=mix C d a t x (fun j => realFrames C c t j l) := by
        unfold mix;apply Finset.sum_congr rfl;intro j _;simp [w,hc j,yes]
      have hf:=flux_congr C d a t T x (v:=fun s e => afterCut C c y s e ((t,E)::l))
        (w:=fun s e => afterCut C c y s e l) (fun s hs _ => by simp [afterCut,hs.1,yes])
      rw [he,tail,hf];simp [stays,yes];ac_rfl
    · have he : mix C d a t x w=0 := by unfold mix;simp [w,hc,yes]
      have hf:=flux_congr C d a t T x (v:=fun s e => afterCut C c y s e ((t,E)::l))
        (w:=fun _ _ => 0) (fun s hs _ => by simp [afterCut,hs.1,yes])
      rw [he,hf];simp [stays,yes,fluxInt]

end A62U12.Ideal
