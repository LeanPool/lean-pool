/-
Copyright (c) 2026 Greg Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Partin
-/

module

public import LeanPool.C19LightDeflection.FullSupport

/-! # C19 light deflection · FixedTime -/

@[expose] public section

/-! ## Return Orbit -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- A test of what the free equations alone enforce, without a Maxwell
or gravity preparation. A single matter oscillator in the chi-zero sector. -/
def oscillator (p : CubicSite) (a : ℝ) : Q :=
  ⟨fun i => if i = p then ![(a:ℂ),0,0] else 0, fun _ => 0⟩
/-- Scalar update for the isolated matter oscillator with zero regulator. -/
def nextValue (a b : ℝ) := 2*b-a-b^3/361

theorem oscillatorArea (p : CubicSite) (a : ℝ) : W (oscillator p a) = 0 := by
  funext i k
  fin_cases k <;> simp [wedge,oscillator]

theorem scalarStep (p : CubicSite) (a b : ℝ) :
    advance Wave.tick (oscillator p a) (oscillator p b) = oscillator p (nextValue a b) := by
  have zero (i : CubicSite) : lap (0 : CubicSite → C3) i = 0 := by
    funext k; simp [Stage1.InfiniteDynamics.lap,scalarC19Laplacian]
  have spring (i) : lap (oscillator p b).chi i = 0 := zero i
  rw [advance_formula]
  apply congrArg₂ (fun x y => (⟨x,y⟩ : Q)) <;> funext i k
  · simp only [oscillatorArea,zero]
    by_cases h : i = p
    · subst i
      fin_cases k <;> simp [advanceRow_formula,oscillator,kickP_formula,c3Add,c3ScaleReal,
        adj_formula,density,
        LeanDirac.c3Add, LeanDirac.c3ScaleReal,
        Fin.sum_univ_three,Wave.tick,ApprovedLight.step,nextValue,Complex.normSq_apply]; ring
    · fin_cases k <;> simp [advanceRow_formula,oscillator,kickP_formula,c3Add,c3ScaleReal,
      adj_formula,h,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal]
  · simp only [oscillatorArea,zero,spring]
    fin_cases k <;> simp [oscillator,advanceRow_formula,kickC_formula,c3Add,c3ScaleReal,adj_formula,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal]

theorem amplitudes : ∃ a b : ℝ, 0 < a ∧ b < -a ∧ nextValue a a = b ∧
    nextValue a b = a ∧ nextValue b a = a := by
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (a:=(1:ℝ)) (b:=2) (by norm_num)
    (f:=fun x => x^3) (by fun_prop) (show (2:ℝ) ∈ Set.Icc (1^3) (2^3) by norm_num)
  change t^3 = 2 at eq
  have gt : 1 < t := by
    by_contra! h
    have := pow_le_pow_left₀ (by linarith [ht.1] : 0 ≤ t) h 3
    linarith
  let a := Real.sqrt (361*(1+t))
  have p : 0 < a := by unfold a; positivity
  have sq : a^2 = 361*(1+t) := Real.sq_sqrt (by positivity)
  have cube : a^3 = a*(361*(1+t)) := by rw [← sq]; ring
  refine ⟨a,-t*a,p,by nlinarith,?_,?_,?_⟩
  · unfold nextValue; rw [cube]; ring
  · unfold nextValue; rw [mul_pow,
      show (-t)^3 = -2 by rw [show (-t)^3 = -(t^3) by ring,eq],cube]; ring
  · unfold nextValue; rw [cube]; ring

/-- Single-site history repeating the three amplitudes a, b, a. -/
def triple (p : CubicSite) (a b : ℝ) (n : ℕ) := oscillator p (if n % 3 = 1 then b else a)

theorem tripleFree (p : CubicSite) {a b : ℝ}
    (ab : nextValue a a = b) (ba : nextValue a b = a) (aa : nextValue b a = a) :
    Stage1.FreelyEvolves Wave.tick (triple p a b) := by
  intro n
  have step : triple p a b (n+2) = advance Wave.tick (triple p a b n) (triple p a b (n+1)) := by
    rw [triple,triple,triple,scalarStep]
    congr 1
    split_ifs <;> first | omega | exact ab.symm | exact ba.symm | exact aa.symm
  rw [step]
  exact native _ _ _

end LightDeflection.Dynamic

end

/-! ## Return Sum -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem pumpSwap (x y : Q) (i : CubicSite) : pump y x i = -pump x y i := by
  rw [← driftChanges,← driftChanges,drift,drift]; ring

theorem pumpSame (x : Q) (i : CubicSite) : pump x x i = 0 := by
  rw [← driftChanges,drift,sub_self]

theorem oscillatorWork (p i : CubicSite) (a b : ℝ) :
    pump (oscillator p a) (oscillator p b) i =
      if i = p then (b^2-a^2)*(a*b)/2 else 0 := by
  have z (t : ℝ) (site : CubicSite) (k : Fin 3) : W (oscillator p t) site k = 0 :=
    congrFun (congrFun (oscillatorArea p t) site) k
  unfold pump vary changeLink
  simp only [z]
  by_cases h : i = p
  · subst i
    simp [dotR,oscillator,psiLoad,density,Complex.normSq_apply,Fin.sum_univ_three]
    ring_nf
    simp
  · simp [dotR,oscillator,h]

theorem noCurrent (p : CubicSite) (a b : ℝ) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    current (triple p a b) n 0 i d = 0 := by
  have z (site : CubicSite) : W (triple p a b (n+1)) site = 0 :=
    congrFun (oscillatorArea _ _) site
  simp only [current,feed,pullC,pullP]
  rw [z i, z (nb i d)]
  simp [triple,oscillator,adj_formula,dotR]

theorem returnSum {p j : CubicSite} (hp : p ∈ screen j) (a b : ℝ) (N : ℕ) :
    changeSum (triple p a b) j (3*N) = 0 ∧
    changeSum (triple p a b) j (3*N+2) = arm (lateral j) p * ((b^2-a^2)*(a*b)/2) := by
  let f (n) := changingMoment (triple p a b) (lateral j) (screen j) (n+2)
  have z (n) : f (3*n) = 0 := by
    have h : triple p a b (3*n+2) = triple p a b (3*n+2+1) := by
      unfold triple; split_ifs <;> first | omega | rfl
    simp only [f,changingMoment,h,pumpSame,mul_zero,Finset.sum_const_zero]
  have pos (n) : f (3*n+1) = arm (lateral j) p * ((b^2-a^2)*(a*b)/2) := by
    have x : triple p a b (3*n+1+2) = oscillator p a := by
      rw [triple,ite_eq_right (by omega)]
    have y : triple p a b (3*n+1+2+1) = oscillator p b := by
      rw [triple,ite_eq_left (by omega)]
    simp [f,changingMoment,x,y,oscillatorWork,Finset.sum_ite_eq',hp]
  have neg (n) : f (3*n+2) = -f (3*n+1) := by
    have h : triple p a b (3*n+2+2+1) = triple p a b (3*n+1+2) := by
      unfold triple; split_ifs <;> first | omega | rfl
    unfold f changingMoment
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h,pumpSwap,mul_neg]
  have u (n) : (∑ k ∈ Finset.range (3*n), f k) = 0 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
        ih,z,neg]; ring
  refine ⟨u N,?_⟩
  change (∑ k ∈ Finset.range (3*N+2), f k) = _
  rw [Finset.sum_range_succ,Finset.sum_range_succ,u,z,pos,zero_add,zero_add]

end LightDeflection.Dynamic

end

/-! ## No Limit -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

private theorem noCommonLimit {f : ℕ → ℝ} {a : ℝ} (ne : a ≠ 0)
    (h : ∀ n, f (3 * n) = 0 ∧ f (3 * n + 2) = a) : ¬∃ x, Tendsto f atTop (𝓝 x) := by
  rintro ⟨x,hx⟩
  have u : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have v : Tendsto (fun n : ℕ => 3*n+2) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have l : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 x) :=
    (hx.comp u).congr fun n => (h n).1
  have r : Tendsto (fun _ : ℕ => a) atTop (𝓝 x) :=
    (hx.comp v).congr fun n => (h n).2
  exact ne ((tendsto_nhds_unique tendsto_const_nhds r).trans
    (tendsto_nhds_unique l tendsto_const_nhds))

/-- A bounded, spatially localized solution need not admit a limit for the
isolated change term. This control has no incident carrier or point source. -/
theorem noUniversalLimit (j : CubicSite) :
    ∃ q : History, Stage1.FreelyEvolves Wave.tick q ∧ (∀ n, q (n+3) = q n) ∧
      (∃ p : CubicSite, ∀ n i, (q n).chi i = 0 ∧ (i ≠ p → (q n).psi i = 0)) ∧
      (∀ n i d, current q n 0 i d = 0) ∧
      (∀ N, window q (screen j) N 0 sideways = 0) ∧
      ¬∃ z, Tendsto (changeSum q j) atTop (𝓝 z) := by
  obtain ⟨a,b,pos,neg,ab,ba,aa⟩ := amplitudes
  let p := endSite j 2
  have hp : p ∈ screen j := Finset.mem_image.mpr ⟨2,by decide,rfl⟩
  have armP : arm (lateral j) p = 1 := by
    rw [arm,show lateral p = lateral j + 1 by rw [show p = nb (lead j) 2 by rfl,
      lateralStep,leadSide,show skew 2 = 1 by decide]]
    push_cast
    ring
  have sq : 0 < b^2-a^2 := by nlinarith
  have nz : arm (lateral j) p * ((b^2-a^2)*(a*b)/2) ≠ 0 := by
    rw [armP,one_mul]
    have : b < 0 := by linarith
    exact div_ne_zero (mul_ne_zero sq.ne' (mul_ne_zero pos.ne' this.ne)) (by norm_num)
  refine ⟨triple p a b,tripleFree p ab ba aa,?_,?_,noCurrent _ _ _,?_,
    noCommonLimit nz (returnSum hp a b)⟩
  · intro n; simp [triple]
  · refine ⟨p,fun n i => ⟨rfl,?_⟩⟩
    intro h; simp [triple,oscillator,h]
  · intro N; simp [window,reading,noCurrent]

end LightDeflection.Dynamic

end

/-! ## Work Difference -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- First two terms keep one factor at its reference value. -/
def oneChange (a b c d : ℂ) := dotR (a-c) d + dotR c (b-d)
/-- Quadratic cost of simultaneous changes in both arguments of the work pairing. -/
def bothCost (a b c d : ℂ) := pairCost (a-c) (b-d)

theorem workError (a b c d : ℂ) :
    |dotR a b - dotR c d - oneChange a b c d| ≤ bothCost a b c d := by
  have h : dotR a b - dotR c d - oneChange a b c d = dotR (a-c) (b-d) := by
    simp [oneChange,dotR,Complex.mul_re]
    ring
  rw [h]
  exact pairCostBound _ _

/-- Comparison of two force-displacement pairs with a real output. -/
abbrev FeedOp := ℂ → ℂ → ℂ → ℂ → ℝ

/-- Apply the comparison to regulator and matter data on the same link. -/
def feedPair (f : FeedOp) (q r : History) (n : ℕ) (i j : CubicSite) :=
  f (pullC (q (n+1)) i j 0) (dc q n i 0) (pullC (r (n+1)) i j 0) (dc r n i 0) +
  f (pullP (q (n+1)) i j 0) (dp q n i 0) (pullP (r (n+1)) i j 0) (dp r n i 0)

/-- Weighted directed work response from changing one factor at a time. -/
def responseLink (q r : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (feedPair oneChange q r n i (nb i d) -
    feedPair oneChange q r n (nb i d) i) / 2

theorem feedError (q r : History) (n : ℕ) (i j : CubicSite) :
    |feed q n 0 i j - feed r n 0 i j - feedPair oneChange q r n i j| ≤
      feedPair bothCost q r n i j := by
  rw [feed,feed,feedPair,feedPair,add_sub_add_comm,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (workError _ _ _ _) (workError _ _ _ _))

theorem currentError (q r : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    |current q n 0 i d - current r n 0 i d - responseLink q r n i d| ≤
      bondCost (feedPair bothCost q r n) i d := by
  let E := fun x y => feed q n 0 x y - feed r n 0 x y - feedPair oneChange q r n x y
  have h : current q n 0 i d - current r n 0 i d - responseLink q r n i d =
      c19Weight d * (E i (nb i d) - E (nb i d) i)/2 := by
    unfold current responseLink E
    ring
  have w : 0 ≤ c19Weight d := by unfold c19Weight LeanDirac.c19Weight; split <;> norm_num
  rw [h,abs_div,abs_mul,abs_of_nonneg w,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (feedError _ _ _ _ _) (feedError _ _ _ _ _))) w)
    (by norm_num)

/-- Projected one-factor response on the finite detector. -/
def responseAt (q r : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  project (responseLink q r n) D v
/-- Projected cost of simultaneous force and displacement changes. -/
def errorAt (q r : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  project (bondCost (feedPair bothCost q r n)) D (fun d => |v d|)

theorem stepError (q r : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :
    |(∑ i ∈ D, reading q n 0 i v) - (∑ i ∈ D, reading r n 0 i v) -
      responseAt q r D v n| ≤ errorAt q r D v n := by
  have p := projectionBound D v (currentError q r n)
  simpa only [project,mul_sub,Finset.sum_sub_distrib,reading,responseAt,errorAt] using p

end LightDeflection.Dynamic

end

/-! ## Quadratic -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- A finite coefficient in the right-hand quadratic scaling limit. -/
def QuadraticAt (f : ℝ → ℝ) := ∃ L : ℝ, Tendsto (fun s => f s / s^2) (𝓝[>] 0) (𝓝 L)

theorem QuadraticAt.plus {f g : ℝ → ℝ} (h : QuadraticAt f) (k : QuadraticAt g) :
    QuadraticAt (fun s => f s + g s) := by
  obtain ⟨a,u⟩ := h
  obtain ⟨b,v⟩ := k
  exact ⟨a+b,by simpa only [add_div] using u.add v⟩

theorem QuadraticAt.scale {f : ℝ → ℝ} (h : QuadraticAt f) (c : ℝ) :
    QuadraticAt (fun s => c * f s) := by
  obtain ⟨a,u⟩ := h
  exact ⟨c*a,by simpa only [mul_div_assoc] using u.const_mul c⟩

theorem quadraticSum {α : Type} (D : Finset α) (f : α → ℝ → ℝ)
    (h : ∀ i, QuadraticAt (f i)) :
    QuadraticAt (fun s => ∑ i ∈ D, f i s) := by
  unfold QuadraticAt at h
  choose L t using h
  refine ⟨∑ i ∈ D, L i,?_⟩
  simp only [Finset.sum_div]
  exact tendsto_finsetSum D fun i _ => t i

theorem slopeRight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : E} (h : HasDerivAt f a 0) :
    Tendsto (fun s : ℝ => s⁻¹ • (f s - f 0)) (𝓝[>] 0) (𝓝 a) := by
  have m : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  simpa only [zero_add] using (hasDerivAt_iff_tendsto_slope_zero.mp h).mono_left m

theorem normChange {f : ℝ → ℂ} (h : DifferentiableAt ℝ f 0) :
    QuadraticAt (fun s => Complex.normSq (f s - f 0)) := by
  refine ⟨‖deriv f 0‖^2,?_⟩
  have p := (slopeRight h.hasDerivAt).norm.pow 2
  simpa only [norm_smul,Real.norm_eq_abs,Complex.normSq_eq_norm_sq,mul_pow,sq_abs,
    inv_pow,div_eq_inv_mul] using p

theorem bothQuadratic {f g : ℝ → ℂ} (h : DifferentiableAt ℝ f 0)
    (k : DifferentiableAt ℝ g 0) :
    QuadraticAt (fun s => bothCost (f s) (g s) (f 0) (g 0)) := by
  simpa only [bothCost,pairCost,div_eq_inv_mul] using
    ((normChange h).plus (normChange k)).scale 2⁻¹

end LightDeflection.Dynamic

end

/-! ## Packet Bound -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem feedQuadratic {q : ℝ → History} (h : ∀ n, regular (fun s => q s n))
    (n : ℕ) (i j : CubicSite) :
    QuadraticAt (fun s => feedPair bothCost (q s) (q 0) n i j) := by
  have w := areaSmooth (x:=fun s => q s (n+1)) (h (n+1)) j
  have p := adjSmooth (x:=fun s => (q s (n+1)).psi i) (y:=fun s => W (q s (n+1)) j)
    ((h (n+1)).2 i) w 0
  have c := adjSmooth (x:=fun s => (q s (n+1)).chi i) (y:=fun s => W (q s (n+1)) j)
    ((h (n+1)).1 i) w 0
  have x : DifferentiableAt ℝ (fun s => pullC (q s (n+1)) i j 0) 0 :=
    ((h (n+1)).1 j 0).sub (p.div_const _)
  have y : DifferentiableAt ℝ (fun s => pullP (q s (n+1)) i j 0) 0 := c.div_const _
  have a : DifferentiableAt ℝ (fun s => dc (q s) n i 0) 0 :=
    ((h (n+2)).1 i 0).sub ((h n).1 i 0)
  have b : DifferentiableAt ℝ (fun s => dp (q s) n i 0) 0 :=
    ((h (n+2)).2 i 0).sub ((h n).2 i 0)
  exact (bothQuadratic x a).plus (bothQuadratic y b)

theorem detectorQuadratic {q : ℝ → History} (h : ∀ n, regular (fun s => q s n))
    (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :
    QuadraticAt (fun s => errorAt (q s) (q 0) D v n) := by
  unfold errorAt project
  apply quadraticSum D (fun i s => ∑ d, |v d| * bondCost (feedPair bothCost (q s) (q 0) n) i d)
  intro i
  apply quadraticSum Finset.univ (fun d s => |v d| * bondCost (feedPair bothCost (q s) (q 0) n) i d)
  intro d
  have a := ((feedQuadratic h n i (nb i d)).plus (feedQuadratic h n (nb i d) i)).scale (c19Weight d)
  simpa only [bondCost,div_eq_inv_mul] using (a.scale 2⁻¹).scale |v d|

theorem QuadraticAt.small {f : ℝ → ℝ} (h : QuadraticAt f) :
    Tendsto (fun s => f s / s) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a,r⟩ := h
  have p := r.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))))
  rw [mul_zero] at p
  apply p.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ne : s ≠ (0:ℝ) := ne_of_gt hs
  change f s / s^2 * s = f s / s
  field_simp

end LightDeflection.Dynamic

end

/-! ## Interaction Bound -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Local absolute envelope for the surviving area transfer. -/
def linkCap (x y : Q) (i j : CubicSite) :=
  (pairCost (W x j 0) (areaChange x y i 1) +
    pairCost (W x j 1) (areaChange x y i 2))/361

/-- Sum of absolute link bounds controlling the variation of oriented area. -/
def varyCap (x y : Q) (i : CubicSite) :=
  ∑ d : C19Neighbor, |c19Weight d| *
    ((linkCap x y i (nb i d) + linkCap x y (nb i d) i)/2 + linkCap x y i i)

theorem linkCapBound (x y : Q) (i j : CubicSite) :
    |changeLink x y i j| ≤ linkCap x y i j := by
  rw [changeLink,linkCap,abs_div,abs_of_pos (by norm_num : (0:ℝ)<361)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (pairCostBound _ _) (pairCostBound _ _))) (by norm_num)

theorem varyCapBound (x y : Q) (i : CubicSite) :
    |vary x y i| ≤ varyCap x y i := by
  unfold vary varyCap
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ?_ (linkCapBound _ _ _ _))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (linkCapBound _ _ _ _) (linkCapBound _ _ _ _))) (by norm_num)

/-- Upper bound combining the load and area contributions at a site. -/
def interactionCap (x y : Q) (i : CubicSite) :=
  |crossLoad x y i| + |stepLoad x y i| + varyCap x y i + varyCap y x i

theorem remainingBoundAt (x y : Q) (i : CubicSite) :
    |remaining x y i| ≤ interactionCap x y i := by
  rw [remaining,areaPart,interactionCap,add_assoc (_ + _)]
  exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _)
    ((abs_sub _ _).trans (add_le_add (varyCapBound _ _ _) (varyCapBound _ _ _))))

/-- Screen bound for the absolute moment of the remaining interaction. -/
def bulkCap (q : History) (j : CubicSite) (n : ℕ) :=
  ∑ i ∈ screen j, |arm (lateral j) i| * interactionCap (q (n+2)) (q (n+3)) i

theorem bulkBound (q : History) (j : CubicSite) (n : ℕ) :
    |layerSum q j remaining n| ≤ bulkCap q j n := by
  unfold layerSum bulkCap
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (remainingBoundAt _ _ _) (abs_nonneg _)

theorem intervalBound (q : History) (j : CubicSite) (N m : ℕ) :
    |survivingSum q j (N+m) - survivingSum q j N| ≤
      ∑ k ∈ Finset.range m, bulkCap q j (N+k) := by
  rw [survivingSum,survivingSum,Finset.sum_range_add,add_sub_cancel_left]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => bulkBound _ _ _)

end LightDeflection.Dynamic

end

/-! ## Net Bound -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

/-- Sum over N updates starting after the two early readings. -/
def lateSum (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Finset.range N, f (n+2)

theorem windowLate (q : History) (j : CubicSite) (N : ℕ) :
    window q (screen j) (N+2) 0 sideways = earlyTurn q j +
      lateSum (fun n => ∑ i ∈ screen j, reading q n 0 i sideways) N := by
  rw [window,earlyTurn,window,lateSum,Nat.add_comm N,Finset.sum_range_add]
  simp only [Nat.add_comm 2]

/-- The reference has zero transverse screen reading for every finite horizon. -/
def balanced (r : History) (j : CubicSite) :=
  ∀ N, window r (screen j) N 0 sideways = 0

theorem referenceBalanced (a : Launch) (e : ℝ) (j : CubicSite) :
    balanced (along a e j 0) j := by
  intro n
  rw [along,runHead,← transverseOnly]
  exact noBias a e (depth j) (Or.inr rfl) (tandemSymmetry j) (mirrorScreen j) n 0

/-- Cumulative one-factor response on the screen after the initial updates. -/
def responseTotal (q r : History) (j : CubicSite) :=
  lateSum (responseAt q r (screen j) sideways)
/-- Cumulative two-factor cost after the initial updates. -/
def errorTotal (q r : History) (j : CubicSite) :=
  lateSum (errorAt q r (screen j) sideways)

theorem totalError (q : History) {r : History} (hr : balanced r j) (N : ℕ) :
    |window q (screen j) (N+2) 0 sideways - earlyTurn q j - responseTotal q r j N| ≤
    errorTotal q r j N := by
  have zero := windowLate r j N
  rw [hr,earlyTurn,hr,zero_add] at zero
  rw [windowLate,add_sub_cancel_left,← sub_zero
    (lateSum (fun n => ∑ i ∈ screen j, reading q n 0 i sideways) N),zero]
  unfold responseTotal errorTotal lateSum
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n _ => stepError q r (screen j) sideways (n+2))

/-- Subtract only the two known endpoint terms at a finite cutoff. -/
def netWork (q : History) (j : CubicSite) (N : ℕ) :=
  reduced q j N - 2 * (balanceMoment q (lateral j) (screen j) (N+2) - selfMoment q j (N+2))

theorem netIdentity (t : Starting q j s u) (hb : Bath (Stage2.history s)) (N : ℕ) :
    netWork q j N = threshold q j - window q (screen j) (N+2) 0 sideways := by
  rw [netWork,clearingLaw t hb,reducedFinite t hb]
  ring

theorem netBound (t : Starting q j s u) (hb : Bath (Stage2.history s))
    {r : History} (hr : balanced r j) (N : ℕ) :
    |netWork q j N - (threshold q j - earlyTurn q j - responseTotal q r j N)| ≤
      errorTotal q r j N := by
  rw [netIdentity t hb,← abs_neg]
  convert totalError q hr N using 2
  ring

end LightDeflection.Dynamic

end

/-! ## Weak Bound -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- One-factor response relative to the identical launch at zero source strength. -/
def correction (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) :=
  responseTotal (along a e j s) (along a e j 0) j
/-- Two-factor cost relative to the identical launch at zero source strength. -/
def penalty (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) :=
  errorTotal (along a e j s) (along a e j 0) j

theorem finiteQuadratic (a : Launch) (e : ℝ) (j : CubicSite) (N : ℕ) :
    QuadraticAt (fun s => penalty a e j s N) := by
  exact quadraticSum (Finset.range N)
    (fun n s => errorAt (along a e j s) (along a e j 0) (screen j) sideways (n+2))
    (fun n => detectorQuadratic (q:=along a e j) (packetSmooth a e (tandem j) (depth j))
      (screen j) sideways (n+2))

theorem firstRate (a : Launch) (e : ℝ) {j : CubicSite} (hj : 2 ≤ lateral j) :
    Tendsto (fun s => -earlyTurn (along a e j s) j / s) (𝓝[>] 0) (𝓝 (margin a j)) := by
  have t := (slopeRight (sideDerivative a e (tandemTip j) hj)).neg
  simp only [(originReadings a e (tandemTip j)).1,sub_zero,smul_eq_mul] at t
  apply t.congr
  intro s
  rw [monitor,transverseOnly,earlyTurn,along,runHead,neg_div,div_eq_inv_mul]

private theorem smallPenalty {f g : ℝ → ℝ} {m : ℝ}
    (a : Tendsto (fun s => f s / s) (𝓝[>] 0) (𝓝 0))
    (b : Tendsto (fun s => -g s / s) (𝓝[>] 0) (𝓝 m)) (p : 0 < m) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, f s < -g s / 2 := by
  filter_upwards [a.eventually_lt (b.div_const 2) (half_pos p),
    self_mem_nhdsWithin] with s hs hp
  change f s / s < -g s / s / 2 at hs
  rw [div_right_comm] at hs
  exact (div_lt_div_iff_of_pos_right (show 0 < s from hp)).mp hs

private theorem mustMove {w g r f : ℝ} (p : f < -g / 2) (k : |w - g - r| ≤ f) :
    f < -g / 2 ∧ (0 ≤ w → -g / 2 < r) :=
  ⟨p,fun hw => by linarith only [p,(abs_le.mp k).2,hw]⟩

/-- At any fixed cutoff the simultaneous changes alone cannot erase the
inward margin. The size of the source neighborhood may depend on N. -/
theorem cannotReverseAlone (a : Launch) (e : ℝ) {j : CubicSite}
    (hj : 2 ≤ lateral j) (N : ℕ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      penalty a e j s N < -earlyTurn (along a e j s) j / 2 ∧
      (0 ≤ window (along a e j s) (screen j) (N+2) 0 sideways →
        (-earlyTurn (along a e j s) j)/2 < correction a e j s N) := by
  have h := smallPenalty (f:=fun s => penalty a e j s N)
    (g:=fun s => earlyTurn (along a e j s) j)
    (finiteQuadratic a e j N).small (firstRate a e hj) (marginPos a hj)
  exact h.mono fun s hs => mustMove hs (totalError (along a e j s) (referenceBalanced a e j) N)

end LightDeflection.Dynamic

end
