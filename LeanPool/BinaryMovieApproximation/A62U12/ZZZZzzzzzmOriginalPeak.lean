/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzlGeometricEvidence

/-! Quadratic peak *necessity* for every finite rival on the original
measured window. The upper cap is not an assumption: any upper bound
on the actual exit rates must exceed this floor. -/

@[expose] public section
noncomputable section




namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal
open A62U12.Family A62U12.Bridge A62U12.Accuracy
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (C
    : Rival X) (b : X → Bool)
theorem peak_from_original_window (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))
    (k c hc u v z s Λ) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (hs : 0 < s) (hw : 4 * s < Real.log 2) (hB : 2 * s ≤ hi c)
    (hΛ : 0 ≤ Λ) (peak : ∀ x : Inside b,exits C x≤Λ) :
    let L:=reach k v z;let R:=outerR k u v z c
    let m:=perGuard k u v z c;let ε:=u*m*s/16
    eventTV ((idealFilm k c hc).map (readWindow id (-L) (L+R)))
      (P.map (readWindow b (-L) (L+R) ∘ Subtype.val))≤ENNReal.ofReal ε →
    (hi c)*(u*m)^2*Real.log (45/13)/(256*ε^2)≤Λ := by
  intro L R m ε tv
  let B:=hi c;let q:=geoRatio B s
  let Q:=P.map (readWindow b (-L) (L+R) ∘ Subtype.val)
  let I:=(idealFilm k c hc).map (readWindow id (-L) (L+R))
  let T(l r : ℝ):=windowTest k u v z L R (times l r)
  let A:=palmPass C b (fun j _ => nearGate (reversedRival C) b u v z k j)
    (fun j _ => near_bounds (reversedRival C) b hu.le hv.le hz.le k j)
  let G := fun (_ : Inside b) e => nearGate C b u v z k e
  let f := successDensity A G
  let X0 := ∫ t in B/q..B,f t
  let Y0 := ∫ t in B..B*q,f t
  let Z0 := ∫ t in B*q..B*q^2,f t
  have hb : 0<B:=by change 2*s≤B at hB;linarith
  have hsB : s≤B:=by change 2*s≤B at hB;linarith
  obtain ⟨hq,hq2,hmid,hel,hbu,htail⟩:=geo_ranges hb hs hsB
  have BQ0 : B≤B*q:=by linarith
  have QR : B*q≤B*q^2:=by have h:=mul_pos hs (show 0<q by linarith);linarith
  obtain ⟨ie,im,it,room⟩:=third_window_signal k c hc u v z s hu hv hcut hz hshort hs hw hB
  have eL : 0≤B/q:=by positivity
  have qeq (l r) (l0 : 0≤l) (lr : l≤r) (rr : r≤B*q^2) :
      Q (T l r)=ENNReal.ofReal (u*(∫ t in l..r,f t)) := by
    exact original_native_window C b P law k hu.le hv.le hz.le l0 lr le_rfl (by linarith)
  have eQ:=qeq (B/q) B eL hbu (BQ0.trans QR)
  have mQ:=qeq B (B*q) hb.le BQ0 QR
  have tQ:=qeq (B*q) (B*q^2) (hb.le.trans BQ0) QR le_rfl
  have f0 (t : ℝ) (ht : 0≤t) : 0≤f t := (success_le_exit A G
    (fun _ e => near_bounds C b hu.le hv.le hz.le k e) t ht).1
  have y0 : 0≤Y0:=intervalIntegral.integral_nonneg BQ0 (fun t ht => f0 t (hb.le.trans ht.1))
  have z0 : 0≤Z0:=intervalIntegral.integral_nonneg QR (fun t ht => f0 t
    ((hb.le.trans BQ0).trans ht.1))
  have hm : 0<m:=perGuard_pos k hu hv hz
  have ep : 0<ε:=by dsimp [ε];positivity
  have num : ENNReal.ofReal (u*m)=gain k u v z c := by
    have e : u*m=(gain k u v z c).toReal := by dsimp [m,perGuard];field_simp
    rw [e,ENNReal.ofReal_toReal (gain_finite k u v z c)]
  have ttv (l r : ℝ) := (eventTV_le I Q
    (ENNReal.ofReal ε)).mp tv (T l r) (windowTest_meas k u v z L R (times_meas ..))
  have hX : X0≤ε/u := by
    have h := (ttv (B/q) B).2
    change Q (T (B/q) B)≤I (T (B/q) B)+ENNReal.ofReal ε at h
    rw [show I (T (B/q) B)=0 from ie,zero_add,eQ] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff ep.le).mp h
    exact (le_div_iff₀ hu).mpr (by simpa [X0,mul_comm] using h')
  have hY : 15*(ε/u)≤Y0 := by
    have h : gain k u v z c*ENNReal.ofReal s≤Q (T B (B*q))+ENNReal.ofReal ε := im.trans (ttv B
      (B*q)).1
    rw [mQ,←num,←ENNReal.ofReal_mul (mul_pos hu hm).le,←ENNReal.ofReal_add
      (mul_nonneg hu.le y0) ep.le] at h
    have h' : u*m*s≤u*Y0+ε := (ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (mul_nonneg hu.le y0) ep.le)).mp h
    have e : u*m*s=16*ε := by dsimp [ε];ring
    rw [e] at h'
    have h'' : (15*ε)/u≤Y0 := (div_le_iff₀ hu).2 (by linarith)
    simpa only [mul_div_assoc] using h''
  have hZ : Z0≤65*(ε/u) := by
    have h : Q (T (B*q) (B*q^2)) ≤ gain k u v z c*ENNReal.ofReal (4*s)+ENNReal.ofReal ε :=
      (ttv (B*q) (B*q^2)).2.trans (add_le_add_left it _)
    rw [tQ,←num,←ENNReal.ofReal_mul (mul_pos hu hm).le,←ENNReal.ofReal_add
      (by positivity) ep.le] at h
    have h' : u*Z0≤(u*m)*(4*s)+ε := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    have e : (u*m)*(4*s)=64*ε := by dsimp [ε];ring
    rw [e] at h'
    have h'' : Z0≤(65*ε)/u := (le_div_iff₀ hu).2 (by linarith)
    simpa only [mul_div_assoc] using h''
  have pf := actual_geometric_bins A Λ (fun i => show loss A i≤Λ from (color_loss ..).trans_le
    (peak i))
      hΛ G (fun _ e => near_bounds C b hu.le hv.le hz.le k e) hb hq
  rw [show Λ*B*(q-1)^2=Λ*s^2/B from geo_finish B s Λ hb,mul_assoc] at pf
  exact A62U12.inverse_square_peak (div_pos ep hu) hb hu hm ep z0 hX hY hZ pf rfl
    (by dsimp [ε];field_simp)
theorem original_edge_state_peak (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))
    (k c hc u v z s) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (hs : 0 < s) (hw : 4 * s < Real.log 2) (hB : 2 * s ≤ hi c) :
    let L:=reach k v z;let R:=outerR k u v z c
    let m:=perGuard k u v z c;let ε:=u*m*s/16
    eventTV ((idealFilm k c hc).map (readWindow id (-L) (L+R)))
      (P.map (readWindow b (-L) (L+R) ∘ Subtype.val))≤ENNReal.ofReal ε →
    ∃ x : Inside b,(hi c)*(u*m)^2*Real.log (45/13)/(256*ε^2)≤exits C x := by
  classical
  intro L R m ε tv
  by_cases h : (Finset.univ : Finset (Inside b)).Nonempty
  · let Λ:=(Finset.univ : Finset (Inside b)).sup' h (fun x => exits C x)
    obtain ⟨x,_,hx⟩:=(Finset.univ : Finset (Inside b)).exists_mem_eq_sup' h (fun x => exits C x)
    have hΛ : 0≤Λ := by dsimp [Λ];rw [hx];exact (C.live x).le
    have le (i : Inside b) : exits C i≤Λ := Finset.le_sup' (fun x :
      Inside b => exits C x) (Finset.mem_univ i)
    exact ⟨x,(peak_from_original_window C b P law k c hc u v z s Λ hu hv hcut hz hshort hs hw hB hΛ
      le tv).trans_eq hx⟩
  · have none (x : Inside b) : exits C x≤0 := False.elim (h ⟨x,Finset.mem_univ x⟩)
    have bound:=peak_from_original_window C b P law k c hc u v z s 0 hu hv hcut hz
        hshort hs hw hB le_rfl none tv
    have hm : 0<m:=perGuard_pos k hu hv hz
    have he : 0<ε:=by dsimp [ε];positivity
    have hc' : 0<hi c:=by linarith
    have lg:=Real.log_pos (by norm_num : (1:ℝ)<45/13)
    exact False.elim ((not_le_of_gt (by positivity)) bound)
/-- Radius of the peak-rate test determined by guard mass and central-bin width. -/
def peakRadius (k : ℕ) (u v z c : ℝ) :=
  (u*perGuard k u v z c/16)*min (Real.log 2/8) (hi c/2)
theorem positive_peak_radius (k : ℕ) {u v z c : ℝ} (hu : 0 < u) (hv : u < v) (hz : 0 < z) (hc :
    Real.log (3 / 2) ≤ c) :
    0<peakRadius k u v z c := by
  have log0 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have c0 : 0≤c := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
  have hb : 0<hi c := by unfold hi;linarith
  have hm:=perGuard_pos (c:=c) k hu hv hz
  unfold peakRadius;positivity
/-- An original-window bound at an externally specified error ε, not
merely a bin-width reparametrization assuming the rival's TV is attained. -/
theorem original_peak_inverse_square (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))
    (k c hc u v z ε) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (he : 0 < ε) (small : ε ≤ peakRadius k u v z c) :
    let L:=reach k v z;let R:=outerR k u v z c
    let m:=perGuard k u v z c
    eventTV ((idealFilm k c hc).map (readWindow id (-L) (L+R)))
      (P.map (readWindow b (-L) (L+R) ∘ Subtype.val))≤ENNReal.ofReal ε →
    ∃ x : Inside b,(hi c)*(u*m)^2*Real.log (45/13)/(256*ε^2)≤exits C x := by
  intro L R m tv
  let s:=16*ε/(u*m)
  have hm : 0<m:=perGuard_pos k hu hv hz
  have a : 0<u*m:=mul_pos hu hm
  have s0 : 0<s := div_pos (by positivity) a
  have bs : s≤min (Real.log 2/8) (hi c/2) := by
    apply (div_le_iff₀ a).2
    change ε≤(u*m/16)*min (Real.log 2/8) (hi c/2) at small
    linarith only [small]
  have w : 4*s<Real.log 2 := by
    linarith [bs.trans (min_le_left ..),Real.log_pos (by norm_num : (1:ℝ)<2)]
  have hB : 2*s≤hi c := by linarith [bs.trans (min_le_right ..)]
  have eq : u*m*s/16=ε := by dsimp only [s];field_simp [a.ne']
  have val := original_edge_state_peak C b P law k c hc u v z s hu hv hcut hz hshort s0 w hB
  change eventTV _ _≤ENNReal.ofReal (u*m*s/16) → ∃ x : Inside b,
      _/(256*(u*m*s/16)^2)≤exits C x at val
  rw [eq] at val
  exact val tv
end A62U12.Ideal
