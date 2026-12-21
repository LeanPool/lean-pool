/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B226.RobustOverlap
public import LeanPool.BinaryMovieApproximation.U12B145.RawClosure

/-! Arbitrary finite stationary generators, not merely primitive
reciprocal rivals: a finite raw liminf permits extracting only
finite-cost terms, then CP30 provides the actual support lift and
regular native proxy law without changing observed words or cost. -/

@[expose] public section
namespace U12B226
open Set Filter MeasureTheory A62U12.Path A62U12.Flow
open A62U12.Ideal hiding Film
open U12B105 U12B136 U12B143 U12B145 U12B176 U12B182 U12B197 U12B203 U12B206 U12B209 U12B213
open U12B216 U12B220 U12B223
open scoped ENNReal NNReal Topology
noncomputable section




open scoped Classical in
theorem raw_grid_lift_exact {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (A : StationaryRates X) [MeasurableSpace (Lifted A)]
    [MeasurableSingletonClass (Lifted A)] (b : X → Bool) (h : ℝ)
    (P : Measure (ℝ → X)) (H : Measure (RegularPath (Lifted A)))
    (proj : (H.map Subtype.val).map (eraseAux A) = P) :
    ((H.map Subtype.val).map (rivalGridWord (b ∘ forget A) h))=P.map (rivalGridWord b h) := by
  rw [←proj,Measure.map_map (rivalGridWord_measurable _ _) (eraseAux_meas A)]
  rfl

open scoped Classical in
theorem raw_family_overlap_liminf {S : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, MeasurableSpace (S n)] [∀ n,
      MeasurableSingletonClass (S n)]
    (C : ∀ n, StationaryRates (S n)) (b : ∀ n, S n → Bool)
    (P : ∀ n, Measure (ℝ → S n))
    (pl : ∀ n, rawHiddenLaw (C n) (P n))
    (V : Measure Film) [IsProbabilityMeasure V]
    (wc : ∀ j, WordConverges (fun n => (P n).map (rivalGridWord (b n) (mesh j)))
      (V.map (sample (mesh j))))
    (st : lineStationary V) (fin : Integrable trueCount V) (rp : 0 < ∫ f,
      trueCount f ∂V) {k : ℕ} (hk : 0 < k)
    (proper : ∀ᵐ f ∂V, properPackets f (2 * k - 1) (2 * k))
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (left : wholeMean V (2 * k - 1) (2 * k) (leftRead k ⁻¹' frontier G) = 0)
    (right : wholeMean V (2 * k - 1) (2 * k) (rightRead k ⁻¹' frontier G) = 0)
    (finite : liminf (fun n => extendedEntropy (C n)) atTop < ∞) :
    let L := liminf (fun n=>extendedEntropy (C n)) atTop
    let rate := ∫ f,trueCount f ∂V
    ∃ W : FiniteMeasure ℝ≥0∞,properCompact W ∧
      pricedMixture (selectedTimeFinite V hk mG fin rp) W ((k:ℝ)*L.toReal/rate) := by
  dsimp only
  let L := liminf (fun n=>extendedEntropy (C n)) atTop
  obtain ⟨s,slim,cf⟩:=exists_seq_tendsto_liminf (f:=atTop) (u:=fun n : ℕ=>extendedEntropy (C n))
  have e := slim.eventually (Iio_mem_nhds finite)
  obtain ⟨N,hN⟩:=eventually_atTop.mp e
  let i (n : ℕ) := s (n+N)
  have addN : Tendsto (fun n : ℕ=>n+N) atTop atTop :=
    (show StrictMono (fun n : ℕ=>n+N) from fun _ _ p=>Nat.add_lt_add_right p _).tendsto_atTop
  have ilim : Tendsto (fun n=>extendedEntropy (C (i n))) atTop (𝓝 L) := slim.comp addN
  have itop : Tendsto i atTop atTop := cf.comp addN
  have recip (n : ℕ) : supportedReciprocal (C (i n)) := by
    have f : extendedEntropy (C (i n))<∞ := hN (n+N) (by omega)
    by_contra p
    rw [extendedEntropy,ite_eq_right p] at f
    exact lt_irrefl _ f
  let X (n : ℕ) := Lifted (C (i n))
  let _ (n : ℕ) : MeasurableSpace (X n) := ⊤
  let _ (n : ℕ) : MeasurableSingletonClass (X n) := ⟨fun _=>trivial⟩
  let R (n : ℕ) := liftRival (C (i n)) (recip n)
  have E (n : ℕ) : ∃ H : Measure (RegularPath (X n)),IsProbabilityMeasure H ∧
      hiddenLaw (rivalSkeleton (R n)) (H.map Subtype.val) ∧
      (H.map Subtype.val).map (eraseAux (C (i n)))=P (i n) :=
    stationary_lift_exists (C (i n)) (recip n) (P (i n)) (pl (i n))
  choose H hprob hlaw hproj using E
  let _ (n : ℕ) : IsProbabilityMeasure (H n) := hprob n
  let p (n : ℕ) := (H n).map Subtype.val
  let _ (n : ℕ) : IsProbabilityMeasure (p n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have S (n : ℕ) : Nonempty (X n) := by
    by_contra e'
    let _ : IsEmpty (X n) := not_nonempty_iff.mp e'
    have norm := (R n).norm
    simp at norm
  let seed (n : ℕ) := Classical.choice (S n)
  have J (j n : ℕ) : ∃ Q : Measure (RegularPath (X n)),IsProbabilityMeasure Q ∧
      hiddenLaw (rivalSkeleton (retimedRival (R n) (mesh j) (mesh_pos j))) (Q.map Subtype.val) := by
    obtain ⟨Q,ps,law,_,_⟩:=rival_cadlag_law (retimedRival (R n) (mesh j) (mesh_pos j)) (seed n)
    exact ⟨Q,ps,law⟩
  choose Q qp ql using J
  let _ (j n : ℕ) : IsProbabilityMeasure (Q j n) := qp j n
  let d (n : ℕ) : X n→Bool := opp ((b (i n)) ∘ forget (C (i n)))
  have words (j : ℕ) : WordConverges (fun n=>(p n).map (rivalGridWord (opp (d n)) (mesh j)))
      (V.map (sample (mesh j))) := by
    have eq (n : ℕ) : (p n).map (rivalGridWord (opp (d n)) (mesh j))=
        (P (i n)).map (rivalGridWord (b (i n)) (mesh j)) := by
      change (p n).map (rivalGridWord (opp (opp ((b (i n))∘forget (C (i n))))) (mesh j))=_
      rw [opp_involution]
      exact raw_grid_lift_exact (C (i n)) (b (i n)) (mesh j) (P (i n)) (H n) (hproj n)
    simp_rw [eq]
    intro A a
    exact ((wc j) A a).comp itop
  have raw : Tendsto (fun n=>dissipation (R n)) atTop (𝓝 L.toReal) := by
    have t := (ENNReal.tendsto_toReal finite.ne).comp ilim
    apply t.congr
    intro n
    change (extendedEntropy (C (i n))).toReal=dissipation (R n)
    rw [extendedEntropy,ite_eq_left (recip n),←lift_entropy (C (i n)) (recip n)]
    exact ENNReal.toReal_ofReal (U12B150.native_entropy_nonneg (R n))
  exact native_overlap_convergent_budget R d seed p Q hlaw ql V words st fin rp hk
      proper mG left right raw

end
end U12B226
