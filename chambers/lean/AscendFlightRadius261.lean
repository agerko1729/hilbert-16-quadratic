/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.ChordRotation
import FourCycles.SaddleFlight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
open Set Filter FourCycles FourCycles.Saddle
open scoped Topology
noncomputable section
namespace ChamberFlightRadius

/-! Euclidean avoidance radii for physical quadratic periodic orbits.
The product norm of `Plane` is the maximum norm. Here all radii
and the diameter test use the Euclidean metric explicitly. -/

def dot (v w : Plane) := v.1*w.1 + v.2*w.2

def euclid (v : Plane) := Real.sqrt (v.1^2 + v.2^2)

theorem euclid_sq (v : Plane) : euclid v ^ 2 = v.1^2 + v.2^2 :=
  Real.sq_sqrt (by positivity)

theorem euclid_nonneg (v : Plane) : 0 ≤ euclid v := Real.sqrt_nonneg _

theorem euclid_pos {v : Plane} (h : v ≠ 0) : 0 < euclid v := by
  apply Real.sqrt_pos.mpr
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := fun he => h (Prod.ext hx he)
    positivity
  positivity

theorem euclid_le_sum (v : Plane) : euclid v ≤ |v.1| + |v.2| := by
  apply (sq_le_sq₀ (euclid_nonneg v) (by positivity)).mp
  rw [euclid_sq,add_sq,sq_abs,sq_abs]
  linarith only [mul_nonneg (abs_nonneg v.1) (abs_nonneg v.2)]

theorem dot_le (v w : Plane) : |dot v w| ≤ euclid v * euclid w := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (euclid_nonneg v) (euclid_nonneg w))).mp
  rw [sq_abs,mul_pow,euclid_sq,euclid_sq]
  unfold dot
  nlinarith only [sq_nonneg (v.1*w.2-v.2*w.1)]

theorem wedge_le (v w : Plane) : |wedge v w| ≤ euclid v * euclid w := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (euclid_nonneg v) (euclid_nonneg w))).mp
  rw [sq_abs,mul_pow,euclid_sq,euclid_sq]
  unfold wedge
  nlinarith only [sq_nonneg (v.1*w.1+v.2*w.2)]

theorem euclid_sub (v w : Plane) : euclid (v-w) ≤ euclid v + euclid w := by
  apply (sq_le_sq₀ (euclid_nonneg _) (add_nonneg (euclid_nonneg v) (euclid_nonneg w))).mp
  rw [euclid_sq,add_sq,euclid_sq,euclid_sq]
  have h := (abs_le.mp (dot_le v w)).1
  unfold dot at h
  simp only [Prod.fst_sub,Prod.snd_sub]
  nlinarith only [h]

def jac (F : Field) (m v : Plane) := (F.X.tangent m v, F.Y.tangent m v)

theorem decompose {F : Field} {m : Plane} (he : F.eval m = 0) (z : Plane) :
    F.eval z = jac F m (z-m) + F.quad.eval (z-m) := by
  have he' : F.eval z = F.eval m + jac F m (z-m) + F.quad.eval (z-m) := by
    apply Prod.ext <;>
      dsimp [Field.eval,Field.quad,jac,Poly.eval,Poly.quad,Poly.tangent,Poly.dx,Poly.dy] <;> ring
  rwa [he,zero_add] at he'

def quadraticBound (F : Field) (D : ℝ) : Prop :=
  ∀ v : Plane, euclid (F.quad.eval v) ≤ D * euclid v ^ 2

def jacBound (F : Field) (m : Plane) (J : ℝ) : Prop :=
  ∀ v : Plane, euclid (jac F m v) ≤ J * euclid v

def angularBound (F : Field) (m : Plane) (b : ℝ) : Prop :=
  ∀ v : Plane, b * euclid v ^ 2 ≤ |F.rotation m v|

variable {F : Field} {m : Plane} {D J b : ℝ}

theorem local_speed (he : F.eval m = 0)
    (hq : quadraticBound F D) (hj : jacBound F m J) (hb : angularBound F m b)
    (hD : 0 < D) {z : Plane} (hz : euclid (z-m) ≤ b/(2*D)) :
    |dot (z-m) (F.eval z)| ≤ (J+b/2)*euclid (z-m)^2 ∧
      (b/2)*euclid (z-m)^2 ≤ |wedge (z-m) (F.eval z)| := by
  let v := z-m
  let N := F.quad.eval v
  let H := jac F m v
  have hδ : D * euclid v ≤ b/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*D)).mp hz
    change euclid v * (2*D) ≤ b at hh
    linarith only [hh]
  have hn : euclid v * euclid N ≤ b/2 * euclid v^2 := calc
    _ ≤ euclid v * (D*euclid v^2) := mul_le_mul_of_nonneg_left (hq v) (euclid_nonneg v)
    _ = D*euclid v * euclid v^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
  have hh : euclid v * euclid H ≤ J * euclid v^2 := calc
    _ ≤ euclid v * (J*euclid v) := mul_le_mul_of_nonneg_left (hj v) (euclid_nonneg v)
    _ = _ := by ring
  have hd := decompose he z
  change F.eval z = H+N at hd
  change |dot v (F.eval z)| ≤ (J+b/2)*euclid v^2 ∧ b/2*euclid v^2 ≤ |wedge v (F.eval z)|
  constructor
  · rw [show dot v (F.eval z) = dot v H + dot v N by rw [hd]; unfold dot; dsimp; ring]
    linarith only [abs_add_le (dot v H) (dot v N),dot_le v H,dot_le v N,hh,hn]
  have hrot : b*euclid v^2 ≤ |wedge v H| := hb v
  rw [show wedge v H = wedge v (F.eval z)-wedge v N by rw [hd]; unfold wedge; dsimp; ring] at hrot
  linarith only [hrot,abs_sub (wedge v (F.eval z)) (wedge v N),wedge_le v N,hn]

theorem log_deriv {v : ℝ → Plane} {w : Plane} {t : ℝ}
    (hv : HasDerivAt v w t) (hne : v t ≠ 0) :
    HasDerivAt (fun x => Real.log (euclid (v x))) (dot (v t) w / euclid (v t)^2) t := by
  have h : 0 < (v t).1^2 + (v t).2^2 := by rw [←euclid_sq]; exact sq_pos_of_pos (euclid_pos hne)
  have hx : HasDerivAt (fun x => (v x).1) w.1 t := hv.fst
  have hy : HasDerivAt (fun x => (v x).2) w.2 t := hv.snd
  have hd := ((((hx.pow 2).add (hy.pow 2)).sqrt h.ne').log (euclid_pos hne).ne')
  refine hd.congr_deriv ?_
  unfold euclid dot
  dsimp
  ring

theorem angle_deriv {v : ℝ → Plane} {w : Plane} {t : ℝ}
    (hv : HasDerivAt v w t) (hne : (v t).2 ≠ 0) :
    HasDerivAt (fun x => Real.arctan ((v x).1 / (v x).2))
      (-wedge (v t) w / euclid (v t)^2) t := by
  have h : 0 < (v t).1^2 + (v t).2^2 := by positivity
  have hx : HasDerivAt (fun x => (v x).1) w.1 t := hv.fst
  have hy : HasDerivAt (fun x => (v x).2) w.2 t := hv.snd
  refine (hx.div hy hne).arctan.congr_deriv ?_
  rw [euclid_sq]
  unfold wedge
  dsimp
  field_simp
  ring


/-- A local bound on the derivative persists on a time window
when the initial value is sufficiently far below the cutoff. -/
private theorem first_exit {f g : ℝ → ℝ} {C T M : ℝ}
    (hc : 0 ≤ C) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, f t < M → g t ≤ C) (h₀ : f 0 + T*C < M) :
    ∀ t ∈ Icc 0 T, f t < M := by
  intro z hz
  by_contra! hn
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun u => (hf u).continuousAt)
  let S := Icc 0 T ∩ f ⁻¹' Ici M
  have hK : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hcont)
  obtain ⟨u,hu,hfirst⟩ := hK.exists_isLeast ⟨z,hz,hn⟩
  have h0 : 0 < u := by
    refine hu.1.1.lt_of_ne ?_
    intro eq
    have hh : M ≤ f 0 := eq ▸ hu.2
    linarith only [hh,h₀,mul_nonneg (hz.1.trans hz.2) hc]
  obtain ⟨t,ht,hs⟩ := exists_hasDerivAt_eq_slope f g h0 hcont.continuousOn (fun x _ => hf x)
  have hsmall : f t < M := lt_of_not_ge fun h =>
    ht.2.not_ge (hfirst ⟨⟨ht.1.le,ht.2.le.trans hu.1.2⟩,h⟩)
  have hb := hg t hsmall
  rw [hs,sub_zero] at hb
  have hval : M ≤ f u := hu.2
  linarith only [hval,h₀,(div_le_iff₀ h0).mp hb,mul_le_mul_of_nonneg_right hu.1.2 hc]

private theorem time_window {f g : ℝ → ℝ} {C T M t : ℝ}
    (hc : 0 ≤ C) (hf : ∀ u, HasDerivAt f (g u) u)
    (hg : ∀ u, f u < M → |g u| ≤ C) (h₀ : f t + T*C < M) :
    ∀ u ∈ Icc (t-T) (t+T), f u < M := by
  have aux (e : ℝ) (he : |e| = 1) : ∀ u ∈ Icc 0 T, f (t+e*u) < M := by
    refine first_exit (g := fun u => g (t+e*u)*e) hc ?_ ?_ (by simpa only [mul_zero,add_zero] using h₀)
    · intro u
      simpa only [mul_one,Function.comp_def,id_eq] using
        (hf (t+e*u)).comp u (((hasDerivAt_id u).const_mul e).const_add t)
    intro u hu
    refine (le_abs_self _).trans ?_
    rw [abs_mul,he,mul_one]
    exact hg _ hu
  intro u hu
  rcases le_total t u with h|h
  · have hs := aux 1 (by norm_num) (u-t) ⟨sub_nonneg.mpr h,by linarith only [hu.2]⟩
    rwa [show t+1*(u-t)=u by ring] at hs
  have hs := aux (-1) (by norm_num) (t-u) ⟨sub_nonneg.mpr h,by linarith only [hu.1]⟩
  rwa [show t+(-1)*(t-u)=u by ring] at hs

/-- If the angular speed has magnitude at least b/2, an interval
of duration 2π/b meets the horizontal axis. An angle lift is unnecessary. -/
theorem crossing {v w : ℝ → Plane} {s t : ℝ}
    (hb : 0 < b) (hst : 2*Real.pi/b ≤ t-s)
    (hder : ∀ u, HasDerivAt v (w u) u)
    (hrot : ∀ u ∈ Ioo s t, (b/2)*euclid (v u)^2 ≤ |wedge (v u) (w u)|) :
    ∃ u ∈ Icc s t, (v u).2 = 0 := by
  have hlt : s < t := sub_pos.mp ((by positivity : 0 < 2*Real.pi/b).trans_le hst)
  by_contra! hn
  let f u := Real.arctan ((v u).1/(v u).2)
  let g u := -wedge (v u) (w u) / euclid (v u)^2
  have hd (u : ℝ) (hu : u ∈ Icc s t) : HasDerivAt f (g u) u :=
    angle_deriv (hder u) (hn u hu)
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope f g hlt
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hr : 0 < euclid (v u)^2 := sq_pos_of_pos (euclid_pos
    (fun he => (hn u (Ioo_subset_Icc_self hu)) (congrArg Prod.snd he)))
  have he : b/2 ≤ |g u| := by
    unfold g
    rw [abs_div,abs_neg,abs_of_pos hr]
    exact (le_div_iff₀ hr).mpr (hrot u hu)
  rw [h,abs_div,abs_of_pos (sub_pos.mpr hlt)] at he
  have hpi : |f t - f s| < Real.pi := by
    have hf (x : ℝ) : -(Real.pi/2) < f x ∧ f x < Real.pi/2 :=
      ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩
    rw [abs_lt]
    constructor <;> linarith only [(hf t).1,(hf t).2,(hf s).1,(hf s).2]
  linarith only [(div_le_iff₀ hb).mp hst,(le_div_iff₀ (sub_pos.mpr hlt)).mp he,hpi]

private theorem three_horizontal (L : Loop F) (hF : F.T (1,0) = 0)
    {s t u : ℝ} (h₁ : (L.z s).2=(L.z t).2) (h₂ : (L.z t).2=(L.z u).2) :
    L.z s = L.z t ∨ L.z s = L.z u ∨ L.z t = L.z u := by
  let B : Frame := ⟨(1,0),(0,1),by simp [wedge]⟩
  obtain ⟨S⟩ := B.nonempty_span L hF
  have hy (v : Plane) : B.y v = v.2 := by simp [Frame.y,B,wedge]
  let up := Icc S.a S.b
  let dn := Icc S.b S.c
  have rep (z : ℝ) : ∃ v, L.z v = L.z z ∧ (v ∈ up ∨ v ∈ dn) := by
    obtain ⟨v,hv,he⟩ := S.represent z
    exact ⟨v,he,(le_total v S.b).imp (fun h => ⟨hv.1.le,h⟩) (fun h => ⟨h,hv.2⟩)⟩
  obtain ⟨i,hi,hi'⟩ := rep s
  obtain ⟨j,hj,hj'⟩ := rep t
  obtain ⟨k,hk,hk'⟩ := rep u
  rw [←hi,←hj] at h₁
  rw [←hj,←hk] at h₂
  rw [←hi,←hj,←hk]
  have eq₁ : B.y (L.z i) = B.y (L.z j) := by rw [hy,hy,h₁]
  have eq₂ : B.y (L.z j) = B.y (L.z k) := by rw [hy,hy,h₂]
  have eq₃ := eq₁.trans eq₂
  rcases hi' with h|h <;> rcases hj' with g|g <;> rcases hk' with e|e
  all_goals first
    | exact Or.inl (congrArg L.z (S.mono.injOn h g eq₁))
    | exact Or.inl (congrArg L.z (S.anti.injOn h g eq₁))
    | exact Or.inr (Or.inl (congrArg L.z (S.mono.injOn h e eq₃)))
    | exact Or.inr (Or.inl (congrArg L.z (S.anti.injOn h e eq₃)))
    | exact Or.inr (Or.inr (congrArg L.z (S.mono.injOn g e eq₂)))
    | exact Or.inr (Or.inr (congrArg L.z (S.anti.injOn g e eq₂)))


private theorem shrink (L : Loop F) (he : F.eval m = 0)
    (hF : F.T (1,0) = 0) (hq : quadraticBound F D)
    (hj : jacBound F m J) (hb : angularBound F m b)
    (hD : 0 < D) (hJ : 0 ≤ J) (hb' : 0 < b)
    {R t : ℝ} (hR : 0 < R) (hr : R ≤ b/(2*D))
    (hsmall : euclid (L.z t-m) < R*Real.exp (-2*Real.pi*(1+2*J/b))) :
    ∀ z ∈ range L.z, euclid (z-m) < R := by
  let T := Real.pi/b
  have hT : 0 < T := div_pos Real.pi_pos hb'
  let v u := L.z u-m
  let w u := F.eval (L.z u)
  let f u := Real.log (euclid (v u))
  let g u := dot (v u) (w u) / euclid (v u)^2
  have hne (u : ℝ) : v u ≠ 0 := by
    intro hh
    exact L.regular u (by rw [sub_eq_zero.mp hh,he])
  have hd (u : ℝ) : HasDerivAt v (w u) u := (L.ode u).sub_const _
  have hder (u : ℝ) : HasDerivAt f (g u) u := log_deriv (hd u) (hne u)
  have hh (u : ℝ) : f u < Real.log R ↔ euclid (v u) < R :=
    Real.log_lt_log_iff (euclid_pos (hne u)) hR
  have hg (u : ℝ) (h : f u < Real.log R) : |g u| ≤ J+b/2 := by
    unfold g
    rw [abs_div,abs_sq]
    apply (div_le_iff₀ (sq_pos_of_pos (euclid_pos (hne u)))).mpr
    exact (local_speed he hq hj hb hD (((hh u).mp h).le.trans hr)).1
  have hinit : f t+4*T*(J+b/2) < Real.log R := by
    have h := Real.log_lt_log (euclid_pos (hne t)) hsmall
    rw [Real.log_mul hR.ne' (Real.exp_ne_zero _),Real.log_exp] at h
    change f t < _ at h
    have hk : 4*T*(J+b/2)=2*Real.pi*(1+2*J/b) := by unfold T;field_simp; ring
    linarith only [hk,h]
  have hwin : ∀ u ∈ Icc (t-4*T) (t+4*T), euclid (v u) < R := fun u hu =>
    (hh u).mp (time_window (by positivity) hder hg hinit u hu)
  have get (s u : ℝ) (hl : t-4*T ≤ s) (hu : u ≤ t+4*T) (ht : 2*T ≤ u-s) :
      ∃ x ∈ Icc s u, (L.z x).2=m.2 := by
    obtain ⟨x,hx,hcross⟩ := crossing hb' (s := s) (t := u)
      (by simpa only [T,mul_div_assoc] using ht) hd (by
        intro v' hv
        exact (local_speed he hq hj hb hD
          ((hwin v' ⟨hl.trans hv.1.le,hv.2.le.trans hu⟩).le.trans hr)).2)
    exact ⟨x,hx,sub_eq_zero.mp hcross⟩
  obtain ⟨i,hi,hy⟩ := get (t-4*T) (t-2*T) le_rfl (by linarith only [hT]) (by linarith only [])
  obtain ⟨j,hj',hy'⟩ := get (t-T) (t+T) (by linarith only [hT]) (by linarith only [hT]) (by linarith only [])
  obtain ⟨k,hk,hy''⟩ := get (t+2*T) (t+4*T) (by linarith only [hT]) le_rfl (by linarith only [])
  have hij : i < j := by linarith only [hi.2,hT,hj'.1]
  have hjk : j < k := by linarith only [hj'.2,hT,hk.1]
  have finish {x y : ℝ} (hx : i ≤ x) (hu : y ≤ k) (hxy : x < y)
      (h : L.z x=L.z y) : ∀ z ∈ range L.z, euclid (z-m)<R := by
    intro z hz
    rw [←(L.period_of_hit h.symm).image_Icc (sub_pos.mpr hxy) x,show x+(y-x)=y by ring] at hz
    obtain ⟨u,hv,rfl⟩ := hz
    exact hwin _ ⟨hi.1.trans (hx.trans hv.1),hv.2.trans (hu.trans hk.2)⟩
  rcases three_horizontal L hF (hy.trans hy'.symm) (hy'.trans hy''.symm) with h|h|h
  · exact finish le_rfl hjk.le hij h
  · exact finish le_rfl le_rfl (hij.trans hjk) h
  exact finish hij.le le_rfl hjk h

def diameterPair (Γ : Orbit) (d : ℝ) : Prop :=
  ∃ x ∈ Γ, ∃ y ∈ Γ, d ≤ euclid (x-y)

def radius (d b D J : ℝ) :=
  min (d/4) (b/(2*D)) * Real.exp (-2*Real.pi*(1+2*J/b))

theorem radius_pos {d : ℝ} (hd : 0 < d) (hb : 0 < b) (hD : 0 < D) :
    0 < radius d b D J := by unfold radius; positivity

/-- The horizontal leading direction suffices. The mark may have zero trace.
No enclosure, return multiplier or sign of the angular velocity is assumed. -/
theorem elliptic_field (he : F.eval m = 0) (hF : F.T (1,0) = 0)
    (hq : quadraticBound F D) (hj : jacBound F m J) (hb : angularBound F m b)
    (hD : 0 < D) (hJ : 0 ≤ J) (hb' : 0 < b) {Γ : Orbit} (hΓ : F.PeriodicOrbit Γ)
    {d : ℝ} (hd : 0 < d) (hdiam : diameterPair Γ d) :
    ∀ z ∈ Γ, radius d b D J ≤ euclid (z-m) := by
  obtain ⟨y,hy,hm,⟨T,hT,hper⟩,rfl⟩ := hΓ
  let L : Loop F := ⟨y,hy,hm,T,hT,hper⟩
  rintro _ ⟨t,rfl⟩
  by_contra! bad
  have hv := shrink L he hF hq hj hb hD hJ hb' (t := t)
    (by positivity : 0 < min (d/4) (b/(2*D))) (min_le_right _ _) bad
  obtain ⟨x,hx,z,hz,hd'⟩ := hdiam
  have hl := (hv x hx).trans_le (min_le_left _ _)
  have hu := (hv z hz).trans_le (min_le_left _ _)
  have h := euclid_sub (x-m) (z-m)
  rw [show x-m-(z-m)=x-z by abel] at h
  linarith only [hl,hu,h,hd,hd']

theorem elliptic {p : Params} (he : p.field.eval m = 0)
    (hq : quadraticBound p.field D) (hj : jacBound p.field m J) (hb : angularBound p.field m b)
    (hD : 0 < D) (hJ : 0 ≤ J) (hb' : 0 < b) {Γ : Orbit} (hΓ : p.field.PeriodicOrbit Γ)
    {d : ℝ} (hd : 0 < d) (hdiam : diameterPair Γ d) :
    ∀ z ∈ Γ, radius d b D J ≤ euclid (z-m) :=
  elliptic_field he (by simp [Params.field,Field.T,Field.quad,Poly.quad,Poly.eval]) hq hj hb hD hJ hb' hΓ hd hdiam


structure Sym where
  a : ℝ
  c : ℝ
  d : ℝ

def Sym.act (S : Sym) (v : Plane) : Plane :=
  (S.a*v.1+S.c*v.2, S.c*v.1+S.d*v.2)

def Sym.form (S : Sym) (v : Plane) := dot (S.act v) v

private theorem Sym.rate (S : Sym) {v : ℝ → Plane} {w : Plane} {t : ℝ}
    (hv : HasDerivAt v w t) :
    HasDerivAt (fun u => S.form (v u)) (2 * dot (S.act (v t)) w) t := by
  have hx : HasDerivAt (fun x => (v x).1) w.1 t := hv.fst
  have hy : HasDerivAt (fun x => (v x).2) w.2 t := hv.snd
  have hz := ((((hx.const_mul S.a).add (hy.const_mul S.c)).mul hx).add
    (((hx.const_mul S.c).add (hy.const_mul S.d)).mul hy))
  refine hz.congr_deriv ?_
  dsimp [dot,Sym.act]
  ring

/-- Either sign of the Lyapunov equation is sufficient. -/
structure Certificate (F : Field) (m : Plane) where
  S : Sym
  lo : ℝ
  hi : ℝ
  lp : 0 < lo
  hp : 0 < hi
  lower : ∀ v, lo * euclid v^2 ≤ S.form v
  upper : ∀ v, euclid (S.act v) ≤ hi * euclid v
  equation : ∀ v, |2 * dot (S.act v) (jac F m v)| = euclid v^2

def Certificate.oval (c : Certificate F m) (D : ℝ) :=
  (4*D*c.hi)⁻¹ * Real.sqrt (c.lo/c.hi)

theorem Certificate.oval_pos (c : Certificate F m) (hD : 0 < D) :
    0 < c.oval D := by
  have := c.lp
  have := c.hp
  unfold oval
  positivity

/-- The minimum of the Lyapunov form on the orbit cannot occur
where its time derivative is strictly signed. -/
theorem hyperbolic (he : F.eval m = 0) (hq : quadraticBound F D) (hD : 0 < D)
    (c : Certificate F m) {Γ : Orbit} (hΓ : F.PeriodicOrbit Γ) :
    ∀ z ∈ Γ, c.oval D ≤ euclid (z-m) := by
  obtain ⟨y,hy,hm,⟨T,hT,hper⟩,rfl⟩ := hΓ
  let L : Loop F := ⟨y,hy,hm,T,hT,hper⟩
  let f (v : Plane) := c.S.form (v-m)
  have hc : Continuous f := by unfold f Sym.form dot Sym.act; fun_prop
  obtain ⟨z,⟨t,rfl⟩,hmin⟩ := L.compact.exists_isMinOn (range_nonempty _) hc.continuousOn
  let v := L.z t-m
  have hv : 0 < euclid v := by
    apply euclid_pos
    intro h
    exact L.regular t (by rw [sub_eq_zero.mp h,he])
  have hlocal : IsLocalMin (fun t => f (L.z t)) t :=
    Eventually.of_forall (fun u => hmin (mem_range_self u))
  have hh : 2*dot (c.S.act v) (F.eval (L.z t)) = 0 :=
    hlocal.hasDerivAt_eq_zero (c.S.rate ((L.ode t).sub_const m))
  rw [decompose he] at hh
  have ha : 2*dot (c.S.act v) (jac F m v) = -(2*dot (c.S.act v) (F.quad.eval v)) := by
    change 2*dot (c.S.act v) (jac F m v+F.quad.eval v) = 0 at hh
    simp only [dot,Prod.fst_add,Prod.snd_add] at hh ⊢
    linarith only [hh]
  have hl := c.lp
  have hu := c.hp
  have hs : euclid v^2 ≤ (2*D*c.hi*euclid v)*euclid v^2 := calc
    _ = |2*dot (c.S.act v) (jac F m v)| := (c.equation v).symm
    _ = 2*|dot (c.S.act v) (F.quad.eval v)| := by rw [ha,abs_neg,abs_mul]; norm_num
    _ ≤ 2*(euclid (c.S.act v)*euclid (F.quad.eval v)) :=
      mul_le_mul_of_nonneg_left (dot_le _ _) (by norm_num)
    _ ≤ 2*((c.hi*euclid v)*(D*euclid v^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (c.upper v) (hq v) (euclid_nonneg _) (by positivity)) (by norm_num)
    _ = _ := by ring
  have hr : (4*D*c.hi)⁻¹ ≤ euclid v := by
    have h : 1*euclid v^2 ≤ (2*D*c.hi*euclid v)*euclid v^2 := by simpa using hs
    have h' := le_of_mul_le_mul_right h (sq_pos_of_pos hv)
    rw [←one_div]
    apply (div_le_iff₀ (by positivity : 0 < 4*D*c.hi)).mpr
    linarith only [h']
  intro z hz
  have hoval : (c.oval D)^2 * c.hi = c.lo * ((4*D*c.hi)⁻¹)^2 := by
    rw [Certificate.oval,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  apply (sq_le_sq₀ (c.oval_pos hD).le (euclid_nonneg _)).mp
  refine le_of_mul_le_mul_right ?_ hu
  calc
    _ = c.lo * ((4*D*c.hi)⁻¹)^2 := hoval
    _ ≤ c.lo * euclid v^2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) hv.le).mpr hr) hl.le
    _ ≤ f (L.z t) := c.lower v
    _ ≤ f z := hmin hz
    _ ≤ euclid (c.S.act (z-m))*euclid (z-m) := (le_abs_self _).trans (dot_le _ _)
    _ ≤ (c.hi*euclid (z-m))*euclid (z-m) := mul_le_mul_of_nonneg_right (c.upper _) (euclid_nonneg _)
    _ = _ := by ring


/-! Explicit bounds in terms of the coefficients, avoiding any
assumption about finding a certificate or taking a matrix norm. -/

def major (P : Poly) := |P.xx| + |P.xy| + |P.yy|

def quadNorm (F : Field) := 1 + major F.X + major F.Y

theorem quadNorm_pos (F : Field) : 0 < quadNorm F := by unfold quadNorm major; positivity

private theorem majorize (P : Poly) (v : Plane) : |P.quad.eval v| ≤ major P * euclid v^2 := by
  have h₁ : v.1^2 ≤ euclid v^2 := by rw [euclid_sq]; linarith only [sq_nonneg v.2]
  have h₂ : v.2^2 ≤ euclid v^2 := by rw [euclid_sq]; linarith only [sq_nonneg v.1]
  have h₃ : |v.1*v.2| ≤ euclid v^2 := by
    rw [euclid_sq,abs_le]
    constructor <;> nlinarith only [sq_nonneg (v.1-v.2),sq_nonneg (v.1+v.2)]
  have hq : P.quad.eval v = P.xx*v.1^2 + P.xy*(v.1*v.2) + P.yy*v.2^2 := by
    unfold Poly.quad Poly.eval; dsimp; ring
  rw [hq]
  calc
    _ ≤ |P.xx*v.1^2 + P.xy*(v.1*v.2)| + |P.yy*v.2^2| := abs_add_le _ _
    _ ≤ |P.xx*v.1^2| + |P.xy*(v.1*v.2)| + |P.yy*v.2^2| := add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by
      rw [abs_mul,abs_sq,abs_mul P.xy,abs_mul P.yy,abs_sq,major,add_mul,add_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _))) (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

theorem quadratic_bound (F : Field) : quadraticBound F (quadNorm F) := by
  intro v
  refine (euclid_le_sum _).trans ?_
  change |F.X.quad.eval v| + |F.Y.quad.eval v| ≤ quadNorm F * euclid v ^ 2
  unfold quadNorm
  linarith only [majorize F.X v,majorize F.Y v,sq_nonneg (euclid v)]

def frob (a b c d : ℝ) := Real.sqrt (a^2+b^2+c^2+d^2)

private theorem frob_le (a b c d : ℝ) (v : Plane) :
    euclid (a*v.1+b*v.2,c*v.1+d*v.2) ≤ frob a b c d * euclid v := by
  apply (sq_le_sq₀ (euclid_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (euclid_nonneg v))).mp
  rw [mul_pow,euclid_sq,euclid_sq,Real.sq_sqrt (by positivity)]
  dsimp
  nlinarith only [sq_nonneg (a*v.2-b*v.1),sq_nonneg (c*v.2-d*v.1)]

def jacNorm (F : Field) (m : Plane) := frob (F.X.dx m) (F.X.dy m) (F.Y.dx m) (F.Y.dy m)

theorem jac_bound (F : Field) (m : Plane) : jacBound F m (jacNorm F m) :=
  fun v => frob_le _ _ _ _ v

def angularMin (F : Field) (m : Plane) :=
  (|F.Y.dx m-F.X.dy m| - euclid (F.Y.dx m+F.X.dy m,F.Y.dy m-F.X.dx m))/2

theorem angularMin_pos (hg : m ∈ F.good) : 0 < angularMin F m := by
  have h := hg.2
  unfold Field.trace Field.det at h
  unfold angularMin
  apply div_pos _ (by norm_num)
  apply sub_pos.mpr
  apply (sq_lt_sq₀ (euclid_nonneg _) (abs_nonneg _)).mp
  rw [euclid_sq,sq_abs]
  dsimp
  nlinarith only [h]

theorem angular_bound (F : Field) (m : Plane) : angularBound F m (angularMin F m) := by
  intro v
  let a := F.Y.dx m-F.X.dy m
  let w : Plane := (F.Y.dx m+F.X.dy m,F.Y.dy m-F.X.dx m)
  let u : Plane := (v.1^2-v.2^2,2*v.1*v.2)
  have he : euclid u=euclid v^2 := by
    rw [euclid_sq,euclid,show u.1^2 + u.2^2 = (v.1^2+v.2^2)^2 by dsimp [u]; ring,
      Real.sqrt_sq (by positivity)]
  have hw : a*euclid v^2 = 2*F.rotation m v - dot w u := by
    rw [euclid_sq]
    dsimp [a,w,u,dot,Field.rotation,Poly.tangent]
    ring
  have h := abs_sub (2*F.rotation m v) (dot w u)
  rw [←hw,abs_mul,abs_sq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have ht := dot_le w u
  rw [he] at ht
  change (|a| - euclid w)/2 * euclid v^2 ≤ |F.rotation m v|
  linarith only [ht,h]

def focusRadius (F : Field) (m : Plane) (d : ℝ) :=
  radius d (angularMin F m) (quadNorm F) (jacNorm F m)

theorem elliptic_explicit {p : Params} (hm : m ∈ p.field.good)
    {Γ : Orbit} (hΓ : p.field.PeriodicOrbit Γ) {d : ℝ} (hd : 0 < d) (hdiam : diameterPair Γ d) :
    0 < focusRadius p.field m d ∧ ∀ z ∈ Γ, focusRadius p.field m d ≤ euclid (z-m) :=
  ⟨radius_pos hd (angularMin_pos hm) (quadNorm_pos _),
    elliptic hm.1 (quadratic_bound _) (jac_bound _ _) (angular_bound _ _)
      (quadNorm_pos _) (Real.sqrt_nonneg _) (angularMin_pos hm) hΓ hd hdiam⟩


def factor (F : Field) (m : Plane) := 2 * |F.trace m| * F.det m

/-- (det(J) I + adj(J)ᵀ adj(J))/(2 |tr J| det J).
It solves the signed Lyapunov equation even at a repeated eigenvalue. -/
def lyapunov (F : Field) (m : Plane) : Sym :=
  let a := F.X.dx m
  let b := F.X.dy m
  let c := F.Y.dx m
  let d := F.Y.dy m
  let u := factor F m
  ⟨(F.det m + d^2 + c^2)/u, -(b*d+a*c)/u, (F.det m + b^2 + a^2)/u⟩

def Sym.norm (S : Sym) := frob S.a S.c S.c S.d

theorem lyapunov_pos (hdet : 0 < F.det m) (ht : F.trace m ≠ 0) :
    0 < (lyapunov F m).norm := by
  have hu : 0 < factor F m := by unfold factor; positivity
  have hh : 0 < (lyapunov F m).a := by dsimp [lyapunov]; positivity
  unfold Sym.norm frob
  positivity

theorem lyapunov_lower (hdet : 0 < F.det m) (ht : F.trace m ≠ 0) (v : Plane) :
    (F.det m / factor F m) * euclid v^2 ≤ (lyapunov F m).form v := by
  have hu : 0 < factor F m := by unfold factor; positivity
  let e := F.Y.dy m*v.1 - F.X.dy m*v.2
  let f := F.X.dx m*v.2 - F.Y.dx m*v.1
  have he : (lyapunov F m).form v =
      (F.det m * euclid v^2 + e^2 + f^2) / factor F m := by
    rw [euclid_sq]
    dsimp [Sym.form,Sym.act,dot,lyapunov,e,f]
    ring
  rw [he,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hu]
  linarith only [sq_nonneg e,sq_nonneg f]

theorem lyapunov_eq (hdet : 0 < F.det m) (ht : F.trace m ≠ 0) (v : Plane) :
    |2*dot ((lyapunov F m).act v) (jac F m v)| = euclid v^2 := by
  have he : 2*dot ((lyapunov F m).act v) (jac F m v) =
      (2 * F.trace m * F.det m / factor F m) * euclid v^2 := by
    rw [euclid_sq]
    dsimp [jac,Poly.tangent,dot,Sym.act,lyapunov,Field.trace,Field.det]
    ring
  have hu : 0 < factor F m := by unfold factor; positivity
  rw [he,abs_mul,abs_sq,abs_div,abs_of_pos hu,abs_mul,abs_mul,abs_of_pos hdet,
      abs_of_pos (by norm_num : (0:ℝ)<2),←factor,div_self hu.ne',one_mul]

def lyapunovCertificate (hdet : 0 < F.det m) (ht : F.trace m ≠ 0) : Certificate F m :=
  { S := lyapunov F m
    lo := F.det m / factor F m
    hi := (lyapunov F m).norm
    lp := by unfold factor; positivity
    hp := lyapunov_pos hdet ht
    lower := lyapunov_lower hdet ht
    upper := fun v => frob_le _ _ _ _ v
    equation := lyapunov_eq hdet ht }

def ovalRadius (F : Field) (m : Plane) :=
  (4*quadNorm F*(lyapunov F m).norm)⁻¹ * Real.sqrt (F.det m/factor F m/(lyapunov F m).norm)

theorem hyperbolic_explicit (he : F.eval m = 0) (hdet : 0 < F.det m)
    (ht : F.trace m ≠ 0) {Γ : Orbit} (hΓ : F.PeriodicOrbit Γ) :
    0 < ovalRadius F m ∧ ∀ z ∈ Γ, ovalRadius F m ≤ euclid (z-m) := by
  let c := lyapunovCertificate hdet ht
  exact ⟨c.oval_pos (quadNorm_pos _),hyperbolic he (quadratic_bound _) (quadNorm_pos _) c hΓ⟩


/-- Neighbourhood estimate through zero trace or a repeated eigenvalue.
Only the quadratic majorant and first jet have to vary continuously. -/
theorem uniform {X : Type*} [TopologicalSpace X] (p : X → Params) (u : X → Plane)
    (x : X) (hA : ContinuousAt (fun y => (p y).A) x)
    (hq : ContinuousAt (fun y => (p y).q) x) (hC : ContinuousAt (fun y => (p y).C) x)
    (he : ContinuousAt (fun y => (p y).e) x) (hu : ContinuousAt u x)
    (hzero : (p x).field.eval (u x) = 0) (hdet : 0 < (p x).field.det (u x)) {d : ℝ} (hd : 0 < d) :
    ∃ r > (0:ℝ), ∀ᶠ y in 𝓝 x, (p y).field.eval (u y) = 0 →
      ∀ Γ, (p y).field.PeriodicOrbit Γ → ((p x).field.trace (u x) = 0 → diameterPair Γ d) →
        ∀ z ∈ Γ, r ≤ euclid (z-u y) := by
  let f y := (p y).field
  have h₁ : ContinuousAt (fun y => (f y).X.dx (u y)) x := by dsimp [f,Params.field,Poly.dx]; fun_prop
  have h₂ : ContinuousAt (fun y => (f y).X.dy (u y)) x := by dsimp [f,Params.field,Poly.dy]; fun_prop
  have h₃ : ContinuousAt (fun y => (f y).Y.dx (u y)) x := by dsimp [f,Params.field,Poly.dx]; fun_prop
  have h₄ : ContinuousAt (fun y => (f y).Y.dy (u y)) x := by dsimp [f,Params.field,Poly.dy]; fun_prop
  have hdt : ContinuousAt (fun y => (f y).det (u y)) x := (h₁.mul h₄).sub (h₂.mul h₃)
  have htr : ContinuousAt (fun y => (f y).trace (u y)) x := h₁.add h₄
  have hqn : ContinuousAt (fun y => quadNorm (f y)) x := by
    dsimp [quadNorm,major,f,Params.field]; fun_prop
  have hq' := quadNorm_pos (f x)
  change 0 < (f x).det (u x) at hdet
  by_cases ht : (f x).trace (u x) = 0
  · have hel : u x ∈ (f x).good := ⟨hzero,by rw [ht]; linarith only [hdet]⟩
    have hb := angularMin_pos hel
    have ha : ContinuousAt (fun y => angularMin (f y) (u y)) x := by
      dsimp [angularMin,euclid]; fun_prop
    have hj : ContinuousAt (fun y => jacNorm (f y) (u y)) x := by
      dsimp [jacNorm,frob]; fun_prop
    have hc : ContinuousAt (fun y => focusRadius (f y) (u y) d) x := by
      unfold focusRadius radius; fun_prop (disch := positivity)
    have hr : 0 < focusRadius (f x) (u x) d := radius_pos hd hb hq'
    refine ⟨_,half_pos hr,?_⟩
    filter_upwards [hc.tendsto.eventually_const_lt (half_lt_self hr),ha.tendsto.eventually_const_lt hb]
      with y hbound hy
    intro he' Γ hΓ hdiam z hz
    refine hbound.le.trans ?_
    exact elliptic he' (quadratic_bound _) (jac_bound _ _) (angular_bound _ _)
      (quadNorm_pos _) (Real.sqrt_nonneg _) hy hΓ hd (hdiam ht) z hz
  have hfact : ContinuousAt (fun y => factor (f y) (u y)) x := by unfold factor; fun_prop
  have hf₀ : 0 < factor (f x) (u x) := by unfold factor; positivity
  have hp := lyapunov_pos hdet ht
  have hn : ContinuousAt (fun y => (lyapunov (f y) (u y)).norm) x := by
    dsimp [Sym.norm,frob,lyapunov]; fun_prop (disch := positivity)
  have hc : ContinuousAt (fun y => ovalRadius (f y) (u y)) x := by
    unfold ovalRadius; fun_prop (disch := positivity)
  have hr : 0 < ovalRadius (f x) (u x) := (lyapunovCertificate hdet ht).oval_pos hq'
  refine ⟨_,half_pos hr,?_⟩
  filter_upwards [hc.tendsto.eventually_const_lt (half_lt_self hr),hdt.tendsto.eventually_const_lt hdet,
    htr.eventually_ne ht] with y hbound hy hne
  intro he' Γ hΓ _ z hz
  exact hbound.le.trans ((hyperbolic_explicit he' hy hne hΓ).2 z hz)


private theorem no_short_period {p : Params} {L : Loop p.field} (d : TwoArcs p L)
    {a c : ℝ} (h : L.z a=L.z c) (hac : a<c) : d.c-d.a ≤ c-a := by
  by_contra! hs
  have ht : d.a+(c-a)∈Ioo d.a d.c := ⟨by linarith only [hac],by linarith only [hs]⟩
  have he := L.period_of_hit h.symm d.a
  have he' : d.y (d.a+(c-a))=d.y d.a := congrArg Prod.snd he
  rcases le_total (d.a+(c-a)) d.b with hi|hi
  · exact (d.rising_mono ⟨le_rfl,d.ab.le⟩ ⟨ht.1.le,hi⟩ ht.1).ne he'.symm
  have hh := d.falling_anti ⟨hi,ht.2.le⟩ ⟨d.bc.le,le_rfl⟩ ht.2
  rw [d.cy,he'] at hh
  exact lt_irrefl _ hh

def smallRadius (b D J : ℝ) := (b/(2*D))*Real.exp (-2*Real.pi*(1+2*J/b))

/-- Without a diameter lower bound, either the arc avoids a uniform
ball, or the *whole* arc is small and its physical period is bounded. -/
theorem diameter_free {p : Params} {L : Loop p.field} (d : TwoArcs p L)
    (he : p.field.eval m=0) (hq : quadraticBound p.field D) (hj : jacBound p.field m J)
    (hb : angularBound p.field m b) (hD : 0<D) (hJ : 0≤J) (hb' : 0<b) :
    (∀ z ∈ range L.z, smallRadius b D J ≤ euclid (z-m)) ∨
      ((∀ z ∈ range L.z, euclid (z-m) < b/(2*D)) ∧ d.c-d.a ≤ 4*Real.pi/b) := by
  by_cases h : ∀ z ∈ range L.z, smallRadius b D J ≤ euclid (z-m)
  · exact .inl h
  push Not at h
  obtain ⟨z,⟨t,rfl⟩,hs⟩ := h
  have hF : p.field.T (1,0)=0 := by simp [Params.field,Field.T,Field.quad,Poly.quad,Poly.eval]
  have hw := shrink L he hF hq hj hb hD hJ hb' (by positivity : 0 < b/(2*D)) le_rfl hs
  refine .inr ⟨hw,?_⟩
  let T := 2*Real.pi/b
  have hT : 0<T := by unfold T; positivity
  have find (u : ℝ) : ∃ x∈Icc u (u+T), (L.z x).2=m.2 := by
    let v u := L.z u-m
    obtain ⟨x,hx,hv⟩ := crossing (v := v) hb' (s := u) (t := u+T)
      (by unfold T; linarith only []) (fun x => (L.ode x).sub_const m) (fun x _ =>
        (local_speed he hq hj hb hD (hw _ (mem_range_self x)).le).2)
    exact ⟨x,hx,sub_eq_zero.mp hv⟩
  by_contra! hbad
  have hlt : 2*T < d.c-d.a := by convert hbad using 1; unfold T; ring
  let ε := (d.c-d.a-2*T)/3
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
  obtain ⟨i,_,hi⟩ := find 0
  obtain ⟨j,hj',hj''⟩ := find (i+ε)
  obtain ⟨k,hk,hk'⟩ := find (j+ε)
  have hij : i<j := by linarith only [hj'.1,hε]
  have hjk : j<k := by linarith only [hk.1,hε]
  have hspan : k-i < d.c-d.a := by
    unfold ε at hj' hk
    linarith only [hj'.2,hk.2,hlt]
  rcases three_horizontal L hF (hi.trans hj''.symm) (hj''.trans hk'.symm) with h|h|h
  · linarith only [no_short_period d h hij,hspan,hjk]
  · exact hspan.not_ge (no_short_period d h (hij.trans hjk))
  linarith only [no_short_period d h hjk,hspan,hij]

theorem diameter_free_explicit {p : Params} {L : Loop p.field} (d : TwoArcs p L)
    (hm : m ∈ p.field.good) :
    let b := angularMin p.field m
    let D := quadNorm p.field
    let J := jacNorm p.field m
    0 < smallRadius b D J ∧
      ((∀ z ∈ range L.z, smallRadius b D J ≤ euclid (z-m)) ∨
        ((∀ z ∈ range L.z, euclid (z-m) < b/(2*D)) ∧ d.c-d.a ≤ 4*Real.pi/b)) := by
  have hb := angularMin_pos hm
  have hD := quadNorm_pos p.field
  refine ⟨by unfold smallRadius; positivity,?_⟩
  exact diameter_free d hm.1 (quadratic_bound _) (jac_bound _ _) (angular_bound _ _)
    hD (Real.sqrt_nonneg _) hb

end ChamberFlightRadius
