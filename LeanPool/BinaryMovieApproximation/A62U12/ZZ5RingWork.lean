/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ4ReachSchedule

/-! Closing the inverse-resolution traffic and entropy bounds from primitive
generator projections and actual signed-coordinate tests. No bound on true
traffic, stop or reach frequency, Green row, or stationary mass is an input. -/

@[expose] public section
noncomputable section
namespace A62U12.Work
open A62U12.Palm A62U12.Stopped A62U12.Physical
variable {Z : Type*} [Fintype Z]

/-- Ring coordinate and threshold cells realizing one adaptive continuation test. -/
structure Gate (F : Clock Z) (J i H : ℕ) (c : Z → ℝ) where
  /-- One less than the number of sites in the gate’s ring. -/
  predSize : ℕ
  large : scale i ≤ (predSize+1:ℕ)
  /-- Projection from the common clock state to this gate’s ring coordinate. -/
  site : Z → ZMod (predSize+1)
  gen : ∀ v z, F.res (v ∘ site) z = ringRes (scale i) v (site z)
  /-- Injective signed integer representative of each ring site. -/
  signed : ZMod (predSize+1) ↪ ℤ
  /-- Real center assigned to each threshold cell. -/
  center : Fin H → ℝ
  /-- Ring sites belonging to each threshold cell. -/
  cells : Fin H → Finset (ZMod (predSize+1))
  /-- Tolerance width for identifying sites near the thresholds. -/
  width : ℝ
  width0 : 0 ≤ width
  widthMax : width ≤ major J i
  band : ∀ d, ∀ x ∈ cells d, center d - scale i*width ≤ (signed x:ℝ) ∧
      (signed x:ℝ) ≤ center d+scale i*width
  decision : ∀ z, c z = (1-d (4*J))*(if site z ∈ Finset.univ.biUnion cells then 1 else 0)+d (4*J)/2

theorem gate_charge {F : Clock Z} {J i H : ℕ} {c : Z → ℝ} (G : Gate F J i H c) (hi : i < J) :
    (∑ z, (renew F).g z * c z) ≤ (6*(H:ℝ)+1)*major J i := by
  let B := Finset.univ.biUnion G.cells
  let n := scale i
  have hn : 0 < n := by dsimp [n,scale]; positivity
  have cap := observed_band F G.site hn G.gen B
  have large : n ≤ (G.predSize+1:ℕ) := G.large
  have size := union_lattice (Finset.univ : Finset (Fin H)) G.cells G.signed G.center
    (n*G.width) (mul_nonneg hn.le G.width0) (fun d _ => G.band d)
  simp only [Finset.card_univ,Fintype.card_fin] at size
  change (B.card:ℝ) ≤ _ at size
  have inv : 1/((G.predSize+1:ℕ):ℝ) ≤ 1/n := one_div_le_one_div_of_le hn large
  have cb := mul_le_mul size (show 1/((G.predSize+1:ℕ):ℝ)+1/n ≤ 1/n+1/n by linarith only [inv])
    (show 0≤1/((G.predSize+1:ℕ):ℝ)+1/n by positivity)
    (show 0≤(H:ℝ)*(2*(n*G.width)+1) by have := G.width0; positivity)
  have eq : (H:ℝ)*(2*(n*G.width)+1)*(1/n+1/n) = 4*(H:ℝ)*G.width + 2*(H:ℝ)*(1/n) := by
    field_simp [hn.ne']; ring
  rw [eq] at cb
  let v (z : Z) : ℝ := if G.site z ∈ B then 1 else 0
  have point (z : Z) : c z ≤ v z+d (4*J) := by
    rw [G.decision]; dsimp [v,B]; split <;> linarith only [(d_pos (4*J)).le]
  have cs := Finset.sum_le_sum (s:=Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (point z) ((second_law F).2 z)
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,(second_law F).1,one_mul] at cs
  have H0 : 0 ≤ (H:ℝ) := by positivity
  have ls := small_losses J i hi.le
  change d (4*J) ≤ 1/n ∧ 1/n ≤ major J i at ls
  change (∑ z, (renew F).g z * v z) ≤ _ at cap
  linarith only [cs,cap,cb,mul_le_mul_of_nonneg_left G.widthMax (show 0≤4*(H:ℝ) by positivity),
    mul_le_mul_of_nonneg_left ls.2 (show 0≤2*(H:ℝ) by positivity),ls.1,ls.2]

variable {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M] {J H : ℕ}
  {X : M → Fin (J + 1) → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  {A : Machine W M (Fin (J + 1)) X} {F : Clock Z} {pr : (m : M) → (l : Fin (J + 1)) → Z → X m l}

/-- Common clock lift equipped with continuation probabilities and a ring gate at each
nonterminal level. -/
structure Adaptive (A : Machine W M (Fin (J + 1)) X) (F : Clock Z)
    (pr : (m : M) → (l : Fin (J + 1)) → Z → X m l) (H : ℕ) where
  lift : Lift A F pr
  /-- Probability of continuing at the specified state and level. -/
  c : Z → ℕ → ℝ
  valid : ∀ z i, 0≤c z i ∧ c z i≤1
  /-- Ring gate realizing the continuation test for each level below the last. -/
  gates : ∀ i, i<J → Gate F J i H (fun z => c z i)
  markFactor : ∀ z l, ∃ row : M → ℝ, (∑ m, row m)=1 ∧
    ∀ m, (A.D m l).b (pr m l z)=stop J (c z) l.val * row m
  escape : ∀ m l i, (∑ j, q (A.D m l).toClock i j)=workPrefix pay l.val

theorem actual_traffic (V : Adaptive A F pr H) :
    traffic A ≤ (3+36*(6*(H:ℝ)+1))*(2:ℝ)^J := by
  let mass (i : ℕ) := ∑ z, (renew F).g z * survival (V.c z) i
  have ss (z : Z) (l : Fin (J+1)) : (∑ m, (A.D m l).b (pr m l z)) = stop J (V.c z) l.val := by
    obtain ⟨r,hr,fac⟩ := V.markFactor z l
    simp only [fac,←Finset.mul_sum,hr,mul_one]
  rw [traffic_endpoint V.lift (fun l => workPrefix pay l.val) V.escape]
  simp_rw [ss,endpoint_schedule,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i : ℕ) : (∑ z, (renew F).g z * (survival (V.c z) i*pay i)) = mass i*pay i := by
    simp only [mass,Finset.sum_mul,mul_assoc]
  simp_rw [he]
  apply dyadic_sum J mass _ (by positivity)
  · simpa only [mass,survival,Finset.range_zero,Finset.prod_empty,mul_one] using (second_law F).1
  · intro i hi
    apply le_trans _ (gate_charge (V.gates i hi) hi)
    apply Finset.sum_le_sum; intro z _
    apply mul_le_mul_of_nonneg_left _ ((second_law F).2 z)
    rw [survival,Finset.prod_range_succ]
    exact mul_le_of_le_one_left (V.valid z i).1 (surv_bounds (V.c z) (V.valid z) i).2

theorem actual_entropy {k C : ℕ} (S : CounterInputs A J k C) (V : Adaptive A F pr H) :
    entropy A ≤ (Real.log 2*(3+36*(6*(H:ℝ)+1))+
        3*((25+3*(k:ℝ))*Real.log 2))*(2:ℝ)^J := by
  rw [stationary_flow_identity A (fun x y => (edge_budget (counter_bounds S) x y).1)]
  exact dyadic_entropy_from_traffic S _ (actual_traffic V)
end A62U12.Work
