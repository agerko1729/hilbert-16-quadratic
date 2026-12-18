/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberWeakWall.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefSecant261
import StrandRefNegativeMass261
import StrandRefHomoclinic261
import StrandRefResponse261

/-! Smooth primitives for both annihilating moments on the
order-two locus, for either sign of the leading index. The
physical upper homoclinic gives the two-parameter descent
criterion without an assumed signed-measure inequality. -/
namespace ChamberWeakWall
noncomputable section
open Set Filter MeasureTheory FourCycles
open FourCycles.Saddle (F S J Sd Jd S_pos S_deriv J_deriv F_deriv_regular heightD)
open ChamberPressure ChamberBranches
open ChamberLoopBarrier (r)
open scoped Topology
variable {p : Params} {l u b y e : ℝ} {f g : Branch}

def z (y : ℝ) := y/(1+y)
def scale (p : Params) := p.γ/(p.β*(1-p.p)*p.q)
def density (p : Params) (w : ℝ → ℝ) (y : ℝ) := (y-p.A)*r p.q y*w y
def eta (p : Params) := ChamberSecant.target p.p p.q
def P (p : Params) (y : ℝ) := ChamberSecant.P p.p p.q (scale p) (z y)
def Z (p : Params) (y : ℝ) := ChamberSecant.Z p.p p.q (z y)
def W (p : Params) (y : ℝ) := -p.γ*F p y-p.θ*S p y+p.β*J p y
def L (p : Params) (y : ℝ) := p.γ-p.β*(1-p.p)*(z y)^2*(1+p.k-p.p-z y)
def v (p : Params) (f : Branch) (y : ℝ) := S p y*f.X y/y^2

structure Wall (p : Params) : Prop where
  apos : 0 < p.A
  nz : p.q ≠ 0
  lo : -1/2 < p.q
  hi : p.q < 1/3
  cp : 0 < p.C
  bp : 0 < p.β
  zero : p.α=0
  cubic : p.θ=p.β*p.f p.p
  star : p.pStar < p.p
  ceiling : p.p < p.k

namespace Wall
variable (W₀ : Wall p)
include W₀

theorem phi : p.p < 1 := (div_lt_one (by linarith only [W₀.apos])).mpr (by linarith only [])
theorem large : 1 < p.A := by
  have hh := W₀.star
  unfold Params.pStar Params.k at hh
  have h : 1/2 < p.p := by linarith only [hh,W₀.hi]
  unfold Params.p at h
  rw [lt_div_iff₀ (by linarith only [W₀.apos])] at h
  linarith only [h]
theorem kpos : 0 < p.k := by unfold Params.k; linarith only [W₀.hi]
theorem q1 : 0 < 1+p.q := by linarith only [W₀.lo]
theorem q2 : 0 < 1+2*p.q := by linarith only [W₀.lo]
theorem range : p.saddleRange := ⟨W₀.apos,W₀.kpos.ne',W₀.nz,W₀.q2.ne'⟩
theorem root : p.R p.A=0 := by
  have h := W₀.zero
  have hi := W₀.apos
  unfold Params.α at h
  exact neg_eq_zero.mp ((div_eq_zero_iff).mp h |>.resolve_right (by positivity))

theorem shape : ChamberSecant.Shape p.p p.q (scale p) := by
  have ha := W₀.apos
  have h1 := W₀.q1
  have h2 := W₀.q2
  have hb := W₀.bp
  have hh := W₀.star
  have hpos := sub_pos.mpr W₀.phi
  have hk := W₀.kpos
  unfold Params.pStar Params.k at hh
  refine ⟨W₀.nz,W₀.lo,W₀.hi,by linarith only [hh],W₀.phi,W₀.ceiling,?_,?_⟩
  · have he : scale p=(1+p.q)*p.t^2/(p.β*(1-p.p)) := by
      unfold scale Params.γ
      field_simp [W₀.nz]
    rw [he];positivity
  have he : p.q*scale p=p.γ/(p.β*(1-p.p)) := by
    unfold scale;field_simp [W₀.nz]
  rw [he,div_le_iff₀ (mul_pos hb hpos)]
  have hd := W₀.cubic
  rw [FourCycles.Saddle.theta_eq] at hd
  unfold Params.f at hd
  field_simp at hd
  change p.γ ≤ (p.k-p.p)*(p.β*(1-p.p))
  linarith only [hd,mul_pos W₀.cp hk]

theorem DW (hy : 0 < y) : HasDerivAt (W p) (L p y*heightD p y) y := by
  have ha := W₀.apos
  have hk := W₀.kpos
  have h := (F_deriv_regular p hk.ne' W₀.nz W₀.q1.ne' hy).const_mul (-p.γ)
  have hd := (h.fun_sub ((S_deriv p hy).const_mul p.θ)).fun_add ((J_deriv p hy).const_mul p.β)
  refine hd.congr_deriv ?_
  rw [W₀.cubic]
  unfold Sd Jd heightD L z Params.f Params.p
  field_simp
  unfold Params.k
  ring

theorem force (hy : 0 < y) (hn : y ≠ p.A) :
    W p y=-S p y*p.R y/((y-p.A)*(1+y)) := by
  have h := FourCycles.Saddle.force_regular p W₀.apos W₀.kpos.ne' W₀.nz W₀.q1.ne' W₀.q2.ne' hy hn
  rw [W₀.zero,zero_mul,add_zero] at h
  exact h.symm

theorem pair (hy : 0 < y) : heightD p y*W p y= -(S p y)^2*p.R y/y^3 := by
  rcases eq_or_ne y p.A with rfl|hn
  · simp [heightD,W₀.root]
  rw [W₀.force hy hn]
  unfold heightD
  field_simp [sub_ne_zero.mpr hn]

end Wall


private theorem vne (hy : 0 < y) (hd : f.Motion p y) : v p f y ≠ 0 :=
  div_ne_zero (mul_ne_zero (S_pos p hy).ne' hd.moves) (pow_ne_zero _ hy.ne')

private theorem velocity (H : Wall p) (hy : 0 < y) (hd : f.Motion p y) :
    HasDerivAt (v p f) (heightD p y-heightD p y*W p y/v p f y) y := by
  refine (((S_deriv p hy).fun_mul hd.curve).fun_div
    ((hasDerivAt_id' y).fun_pow 2) (pow_ne_zero _ hy.ne')).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [H.pair hy]
  unfold v Sd heightD Branch.speedD Params.k Params.h
  field_simp [(S_pos p hy).ne',hd.moves]
  ring

private theorem adjoint (hy : 0 < y) (hd : f.Motion p y) :
    HasDerivAt f.H (-heightD p y*f.H y/v p f y) y := by
  refine hd.adjoint.congr_deriv ?_
  unfold v heightD Branch.weightD Params.h
  field_simp [(S_pos p hy).ne',hd.moves]

def first (p : Params) (f : Branch) (y : ℝ) := f.H y*(W p y-v p f y)
def second (p : Params) (f : Branch) (y : ℝ) := F p y*first p f y-f.H y*(v p f y)^2

theorem Dfirst (H : Wall p) (hy : 0 < y) (hd : f.Motion p y) :
    HasDerivAt (first p f) (f.H y*heightD p y*L p y) y := by
  refine ((adjoint hy hd).fun_mul ((H.DW hy).fun_sub (velocity H hy hd))).congr_deriv ?_
  field_simp [vne hy hd]; ring

theorem Dsecond (H : Wall p) (hy : 0 < y) (hd : f.Motion p y) :
    HasDerivAt (second p f) (f.H y*heightD p y*(W p y+F p y*L p y)) y := by
  let DF := F_deriv_regular p H.kpos.ne' H.nz H.q1.ne' hy
  refine ((DF.fun_mul (Dfirst H hy hd)).fun_sub
    ((adjoint hy hd).fun_mul ((velocity H hy hd).fun_pow 2))).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold first
  field_simp [vne hy hd]; ring

private theorem ypower (hy : 0 < y) : y^p.q*S p y=y := by
  unfold S Params.k
  rw [←Real.rpow_add hy,show p.q+(1-p.q)=1 by ring,Real.rpow_one]

private theorem yshape (hy : 0 < y) : heightD p y*J p y=(y-p.A)*r p.q y := by
  unfold heightD J r S Params.k
  have he : y^(-(2*p.q))=y^(1-p.q)*y^(1-p.q)/y^2 := by
    rw [←Real.rpow_add hy,←Real.rpow_two,←Real.rpow_sub hy]
    congr 1;ring
  rw [he];field_simp

private theorem xeq (H : Wall p) (hy : 0 < y) : ChamberSecant.x p.p (z y)=y/p.A := by
  have ha := H.apos
  have h₁ : 1-z y=1/(1+y) := by unfold z;field_simp;ring
  unfold ChamberSecant.x
  rw [h₁]
  unfold z Params.p;field_simp;ring

def c₁ (p : Params) := -p.A^p.q*p.β*(1-p.p)
def c₂ (p : Params) := -ChamberSecant.d p.p p.q*p.β/(p.q*p.k*(1+p.q))

theorem factors (H : Wall p) (hy : 0 < y) :
    L p y=c₁ p*J p y*P p y ∧
      W p y+F p y*L p y=c₂ p*J p y*Z p y := by
  have hp := H.apos
  have hn := H.nz
  have hβ := H.bp
  have hk := H.kpos
  have hq := H.q1
  have ha := sub_pos.mpr H.phi
  have hS := S_pos p hy
  have hd := H.shape.d0
  constructor
  · unfold c₁ P ChamberSecant.P
    rw [xeq H hy,Real.div_rpow hy.le hp.le,show y^p.q=y/S p y from
      (eq_div_iff hS.ne').mpr (ypower hy)]
    unfold J L ChamberSecant.m scale z
    field_simp
    unfold Params.k
    ring
  unfold W L F J Saddle.K c₂ Z ChamberSecant.Z
  rw [H.cubic]
  unfold Params.f
  field_simp
  unfold ChamberSecant.m ChamberSecant.d z Params.p
  field_simp;unfold Params.k;ring



private theorem junction (H : Wall p) (he : 0 < e) (ha : e ≠ p.A) {δ : ℝ}
    (hs : Tendsto f.X (𝓝[Ioo l u] e) (𝓝 0))
    (hv : Tendsto (fun y => f.X y*f.H y) (𝓝[Ioo l u] e) (𝓝 0))
    (hR : Tendsto (fun y => p.R y*f.H y) (𝓝[Ioo l u] e) (𝓝 δ)) :
    let k := -S p e/((e-p.A)*(1+e))*δ
    Tendsto (first p f) (𝓝[Ioo l u] e) (𝓝 k) ∧
    Tendsto (second p f) (𝓝[Ioo l u] e) (𝓝 (F p e*k)) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[Ioo l u] e) (𝓝 e) := continuousWithinAt_id
  have hS := (S_deriv p he).continuousAt.tendsto.comp hi
  have hF := (F_deriv_regular p H.kpos.ne' H.nz H.q1.ne' he).continuousAt.tendsto.comp hi
  have hn := sub_ne_zero.mpr ha
  have hB := (hS.neg.div ((hi.sub_const p.A).mul (hi.const_add 1)) (by positivity)).mul hR
  have hC := hS.div (hi.pow 2) (by positivity)
  have h₁ := hB.sub (hC.mul hv)
  simp only [mul_zero,sub_zero] at h₁
  have h₀ : Tendsto (first p f) (𝓝[Ioo l u] e) (𝓝 (-S p e/((e-p.A)*(1+e))*δ)) := by
    apply h₁.congr'
    filter_upwards [hi.eventually (eventually_gt_nhds he),hi.eventually (eventually_ne_nhds ha)] with y hy hA
    unfold first v
    rw [H.force hy hA]
    dsimp only [Function.comp_apply,Pi.div_apply]
    ring
  refine ⟨h₀,?_⟩
  have h₂ := (hF.mul h₀).sub (((hC.pow 2).mul hs).mul hv)
  simp only [mul_zero,sub_zero] at h₂
  apply h₂.congr'
  filter_upwards [] with y
  unfold second v
  dsimp only [Function.comp_apply,Pi.div_apply]
  ring

private theorem ends (H : Wall p) (he : 0 < e) (ha : e ≠ p.A)
    (he' : End p f g l u e) :
    Tendsto (fun y => first p f y-first p g y) (𝓝[Ioo l u] e) (𝓝 0) ∧
    Tendsto (fun y => second p f y-second p g y) (𝓝[Ioo l u] e) (𝓝 0) := by
  rcases he' with ⟨d,hf,hg⟩|⟨hf,hg⟩
  · have hR := (Confinement.slope_deriv p he.ne').continuousAt.continuousWithinAt (s:=Ioo l u)
    obtain ⟨ha₁,ha₂⟩ := junction H he ha hf.speed (by simpa only [zero_mul] using hf.speed.mul hf.common)
      (hR.tendsto.mul hf.common)
    obtain ⟨hb₁,hb₂⟩ := junction H he ha hg.speed (by simpa only [zero_mul] using hg.speed.mul hg.common)
      (hR.tendsto.mul hg.common)
    exact ⟨by simpa only [sub_self] using ha₁.sub hb₁,by simpa only [sub_self] using ha₂.sub hb₂⟩
  obtain ⟨ha₁,ha₂⟩ := junction H he ha hf.speed hf.velocity hf.force
  obtain ⟨hb₁,hb₂⟩ := junction H he ha hg.speed hg.velocity hg.force
  exact ⟨by simpa only [sub_self] using ha₁.sub hb₁,by simpa only [sub_self] using ha₂.sub hb₂⟩

private theorem continuous (H : Wall p) (hy : 0 < y) :
    ContinuousAt (P p) y ∧ ContinuousAt (Z p) y := by
  have hp₁ := H.shape.p0
  have h₁ : 0 < 1-z y := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith only []))
  have h₀ : 0 < z y := by unfold z;positivity
  have hd := H.shape.d0
  have hc : ContinuousAt z y := by unfold z;fun_prop (disch := positivity)
  have hx : ContinuousAt (fun y => ChamberSecant.x p.p (z y)) y := by
    unfold ChamberSecant.x
    fun_prop (disch := positivity)
  have hg := H.shape.x0 ⟨h₀,sub_pos.mp h₁⟩
  have he := hx.rpow_const (p:=p.q) (Or.inl hg.ne')
  constructor
  · unfold P ChamberSecant.P
    exact he.mul ((hc.mul (continuousAt_const.sub hc)).sub (continuousAt_const.div hc h₀.ne'))
  unfold Z ChamberSecant.Z
  fun_prop (disch := positivity)

variable {w : ℝ → ℝ}
def test (p : Params) (w g : ℝ → ℝ) (y : ℝ) := density p w y*g y
def tested (p : Params) (w g : ℝ → ℝ) := ∫ y in Ioi 0, test p w g y

theorem integrable (V : Bundle p w l u b) {g : ℝ → ℝ} (hg : ∀ y : ℝ, 0 < y → ContinuousAt g y) :
    IntegrableOn (test p w g) (Ioi 0) := by
  obtain ⟨hf,hf'⟩ := ChamberNegativeMass.branches V
  have hw : IntegrableOn w (Ioo l u) := by rw [←V.same];exact hf.sub hf'
  have hc : ContinuousOn (fun y : ℝ => (y-p.A)*r p.q y*g y) (Icc l u) := by
    intro y hy
    have h := V.lo.trans_le hy.1
    exact (((continuousAt_id.sub continuousAt_const).mul (dr h).continuousAt).mul
      (hg y h)).continuousWithinAt
  have hi := hw.continuousOn_mul_of_subset hc isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hi' : IntegrableOn (test p w g) (Ioo l u) := by
    refine IntegrableOn.congr_fun hi ?_ measurableSet_Ioo
    intro y _
    unfold test density;ring
  exact (hi'.integrable_of_forall_notMem_eq_zero (by
    intro y hy
    have hx : w y=0 := by rw [←congrFun V.same y];exact V.pair.outside hy
    simp [test,density,hx])).integrableOn



private theorem transfer {Q D : ℝ → ℝ} {k : ℝ}
    (hl : 0 < l) (hu : l < u) (hk : k ≠ 0)
    (hQ : IntegrableOn Q (Ioi 0))
    (hd : ∀ y ∈ Ioo l u, HasDerivAt D (k*Q y) y)
    (hout : ∀ y ∉ Ioo l u, D y=0 ∧ Q y=0)
    (h₀ : Tendsto D (𝓝[Ioo l u] l) (𝓝 0)) (h₁ : Tendsto D (𝓝[Ioo l u] u) (𝓝 0)) :
    (∫ y in Ioi 0, Q y) = 0 := by
  have h := ChamberResponse.transfer (J:=fun _ => 0) (Y:=0) hl hu (hQ.const_mul k)
    ⟨integrable_zero _ _ _,integral_zero _ _⟩ (by simpa only [sub_zero] using hd)
    (fun y hy => ⟨(hout y hy).1,by rw [(hout y hy).2,mul_zero,sub_zero]⟩) h₀ h₁
  have h' := h.2
  rw [integral_const_mul] at h'
  exact (mul_eq_zero.mp h').resolve_left hk

theorem annihilation (H : Wall p) (V : Bundle p w l u b) :
    tested p w (P p)=0 ∧ tested p w (Z p)=0 := by
  let f := V.f
  let g := V.g
  have hl := V.lo
  have hu := V.sectionL.trans V.sectionU
  have e₀ : End p f g l u l := Or.inl V.start
  have e₁ : End p f g l u u := V.stop.imp_right (fun h => ⟨h.2.1,h.2.2.1⟩)
  have h₀ := ends H hl V.sectionL.ne e₀
  have h₁ := ends H (hl.trans hu) V.sectionU.ne' e₁
  have hs := H.shape
  have hp := H.apos
  have hb := H.bp
  have hn := H.nz
  have hk := H.kpos
  have hq := H.q1
  have hD := hs.d0
  have hP := sub_pos.mpr H.phi
  have hC₁ : c₁ p ≠ 0 := mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne') hb.ne') hP.ne'
  have hC₂ : c₂ p ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hD.ne') hb.ne')
    (mul_ne_zero (mul_ne_zero hn hk.ne') hq.ne')
  have hw (y : ℝ) : w y=f.H y-g.H y := (congrFun V.same y).symm
  have he (y : ℝ) (hy : y ∉ Ioo l u) : f.H y=0 ∧ g.H y=0 :=
    ⟨V.rise.outside _ hy,V.fall.outside _ hy⟩
  constructor
  · apply transfer hl hu hC₁ (integrable V (fun _ hy => (continuous H hy).1)) ?_ ?_ h₀.1 h₁.1
    · intro y hy
      have ht := hl.trans hy.1
      refine ((Dfirst H ht (V.rise.motion _ hy)).fun_sub
        (Dfirst H ht (V.fall.motion _ hy))).congr_deriv ?_
      rw [(factors H ht).1]
      unfold test density
      rw [hw y,←yshape ht]
      unfold f g;ring
    intro y hy
    simp [first,test,density,hw y,(he _ hy).1,(he _ hy).2]
  apply transfer hl hu hC₂ (integrable V (fun _ hy => (continuous H hy).2)) ?_ ?_ h₀.2 h₁.2
  · intro y hy
    have ht := hl.trans hy.1
    refine ((Dsecond H ht (V.rise.motion _ hy)).fun_sub
      (Dsecond H ht (V.fall.motion _ hy))).congr_deriv ?_
    rw [(factors H ht).2]
    unfold test density
    rw [hw y,←yshape ht]
    unfold f g;ring
  intro y hy
  simp [second,first,test,density,hw y,(he _ hy).1,(he _ hy).2]



theorem switch (V : Bundle p w l u b) :
    ∃ n ∈ Ioc p.A u, w n=0 ∧ ∀ y ∈ Ioo l u, y ≠ n → 0 < w y*(n-y) := by
  let h := V.pair
  obtain ⟨hin,hout⟩ := h.ordering
  rw [V.same] at hin hout
  have hstart : Tendsto w (𝓝[Ioo l u] l) (𝓝 0) := by rw [←V.same];exact h.start_E
  have hL (y : ℝ) (hy : y ∈ Ioc l p.A) : 0 < w y := by
    obtain ⟨t,ht,ht'⟩ := exists_between hy.1
    apply lt_of_le_of_lt _ (hin ⟨ht,ht'.le.trans hy.2⟩ hy ht')
    have : (𝓝[Ioo l u] l).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT (h.sectionL.trans h.sectionU)]; infer_instance
    apply le_of_tendsto hstart
    filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds]
      with s hs hst
    exact hin.monotoneOn ⟨hs.1,(hst.trans ht').le.trans hy.2⟩ ⟨ht,ht'.le.trans hy.2⟩ hst.le
  by_cases hg : ∀ y ∈ Ioo p.A u, 0 < w y
  · have hu : w u=0 := by rw [←congrFun V.same u];exact h.outside (by simp)
    refine ⟨u,⟨V.sectionU,le_rfl⟩,hu,fun y hy _ => mul_pos ?_ (sub_pos.mpr hy.2)⟩
    rcases le_or_gt y p.A with hx|hx
    · exact hL y ⟨hy.1,hx⟩
    exact hg y ⟨hx,hy.2⟩
  push Not at hg
  obtain ⟨a,ha,hn⟩ := hg
  have hc : ContinuousOn w (Icc p.A a) := by
    intro x hx
    have hu : x ∈ Ioo l u := ⟨V.sectionL.trans_le hx.1,hx.2.trans_lt ha.2⟩
    rw [←V.same];exact (h.hdE hu).continuousAt.continuousWithinAt
  have hp := hL p.A ⟨V.sectionL,le_rfl⟩
  obtain ⟨n,hn,he⟩ := intermediate_value_Icc' ha.1.le hc ⟨hn,hp.le⟩
  have hn' : p.A<n := lt_of_le_of_ne hn.1 (fun h => by rw [h,he] at hp; exact hp.false)
  have hu := hn.2.trans_lt ha.2
  refine ⟨n,⟨hn',hu.le⟩,he,?_⟩
  intro y hy hx
  rcases lt_or_gt_of_ne hx with hx|hx
  · refine mul_pos ?_ (sub_pos.mpr hx)
    rcases le_or_gt y p.A with ht|ht
    · exact hL y ⟨hy.1,ht⟩
    exact he ▸ hout ⟨ht.le,hy.2⟩ ⟨hn'.le,hu⟩ hx
  exact mul_pos_of_neg_of_neg (he ▸ hout ⟨hn'.le,hu⟩ ⟨(hn'.trans hx).le,hy.2⟩ hx) (sub_neg.mpr hx)

private theorem sign (H : Wall p) {n : ℝ} (hn : p.A < n) (hy : 0 < y) (hA : y ≠ p.A)
    (hw : 0<w y*(n-y)) : density p w y*((z y-p.p)*(z y-z n))<0 := by
  have ha := H.apos
  have hb := ha.trans hn
  have hr := ChamberLoopBarrier.rpos (q:=p.q) hy
  have he : density p w y*((z y-p.p)*(z y-z n))=
        -((y-p.A)^2*r p.q y*(w y*(n-y))/((1+p.A)*(1+n)*(1+y)^2)) := by
    unfold z Params.p density
    field_simp;ring
  rw [he]
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hA)
  exact neg_neg_of_pos (by positivity)



def one (p : Params) (w : ℝ → ℝ) := tested p w (fun _ => 1)
def two (p : Params) (w : ℝ → ℝ) := tested p w (fun y => y-eta p)

def Descent (p : Params) (w : ℝ → ℝ) : Prop :=
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ChamberSecant.margin p.p p.q ≤ a₁ ∧
      a₂ < 8*(1+scale p) ∧ 0 < a₁*one p w - a₂*two p w

/-- Directly in physical ordinates, including the possibility of
    a single positive weight throughout the interior. -/
theorem descend (H : Wall p) (V : Bundle p w l u b) : Descent p w := by
  obtain ⟨n,hn,hz,hs⟩ := switch V
  have hb := H.apos.trans hn.1
  have h₀ : p.p<z n := by
    have hh := H.apos
    unfold Params.p z
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hn.1]
  have h₁ : z n<1 := (div_lt_one (by positivity)).mpr (by linarith only [])
  let q := p.q
  let t := ChamberSecant.choose p.p q (z n)
  let L := ChamberSecant.line p.p q (scale p) t (z n)
  let a₁ := L (eta p)
  let a₂ := -ChamberSecant.slope p.p q (scale p) t (z n)
  have hm := ChamberSecant.lower H.shape h₀ h₁.le
  refine ⟨a₁,a₂,(ChamberSecant.margin_pos H.shape).trans_le hm,
    neg_pos.mpr (ChamberSecant.slope_neg H.shape h₀ h₁),hm,ChamberSecant.upper H.shape h₀ h₁,?_⟩
  let a := test p w (fun _ => 1)
  let c := test p w (fun y => y-eta p)
  let h := test p w (P p)
  let j := test p w (Z p)
  let G (y : ℝ) := a₁*a y-a₂*c y+(1/q)*h y+(1/q-t)*j y
  have hi₁ : IntegrableOn a (Ioi 0) := integrable V (fun _ _ => continuousAt_const)
  have hi₂ : IntegrableOn c (Ioi 0) := integrable V (fun _ _ => continuousAt_id.sub continuousAt_const)
  have hi₃ : IntegrableOn h (Ioi 0) := integrable V (fun _ hy => (continuous H hy).1)
  have hi₄ : IntegrableOn j (Ioi 0) := integrable V (fun _ hy => (continuous H hy).2)
  have hai : IntegrableOn (fun y => a₁*a y-a₂*c y) (Ioi 0) := (hi₁.const_mul _).sub (hi₂.const_mul _)
  have hbi : IntegrableOn (fun y => a₁*a y-a₂*c y+(1/q)*h y) (Ioi 0) := hai.add (hi₃.const_mul _)
  have hgi : IntegrableOn G (Ioi 0) := hbi.add (hi₄.const_mul _)
  have ht (y : ℝ) (hy : y ∈ Ioo l u) (hA : y ≠ p.A) (hx : y ≠ n) : 0 < G y := by
    have hh := V.lo.trans hy.1
    have hp := sign H hn.1 hh hA (hs y hy hx)
    have hz' : z y ∈ Ioo 0 1 := ⟨div_pos hh (by positivity),(div_lt_one (by positivity)).mpr (by linarith only [])⟩
    have he := ChamberSecant.point H.shape h₀ h₁ hz' hp
    have hy' : ChamberSecant.A (z y)=y := by unfold ChamberSecant.A z;field_simp;ring
    rw [hy'] at he
    convert he using 1
    unfold G a₁ a₂ L ChamberSecant.line a c h j test P Z ChamberSecant.V t q
    ring
  have hl (y : ℝ) (hy : y ∈ Ioo l p.A) : 0 < G y :=
    ht y ⟨hy.1,hy.2.trans V.sectionU⟩ hy.2.ne (hy.2.trans hn.1).ne
  have hall (y : ℝ) (hy : y ∈ Ioi 0) : 0 ≤ G y := by
    have he (h₀ : density p w y=0) : 0 ≤ G y := by simp [G,a,c,h,j,test,h₀]
    by_cases hu : y ∈ Ioo l u
    · rcases eq_or_ne y p.A with rfl|hA
      · exact he (by simp [density])
      rcases eq_or_ne y n with rfl|hx
      · exact he (by simp [density,hz])
      exact (ht y hu hA hx).le
    have h' : w y=0 := by rw [←congrFun V.same y];exact V.pair.outside hu
    exact he (by simp [density,h'])
  have hG := ChamberAscent.pos_integral hgi hall V.lo.le V.sectionL hl
  obtain ⟨h₃,h₄⟩ := annihilation H V
  change (∫ y in Ioi 0, h y)=0 at h₃
  change (∫ y in Ioi 0, j y)=0 at h₄
  unfold G at hG
  rw [integral_add hbi (hi₄.const_mul _),integral_add hai (hi₃.const_mul _),
    integral_sub (hi₁.const_mul _) (hi₂.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,h₃,h₄] at hG
  simpa only [mul_zero,add_zero] using! hG



open ChamberRight (Homoclinic)
/-- On the upper wing the mechanical force is strictly
    decreasing up to and beyond the connection ordinate. -/
theorem negative (H : Wall p) (hy : p.A < y) : L p y < 0 := by
  have ha := H.apos
  have h0 := ha.trans hy
  have h₁ : z y<1 := (div_lt_one (by positivity)).mpr (by linarith only [])
  have hp : p.p<z y := by
    unfold Params.p z
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hy]
  have hm := H.star
  unfold Params.pStar at hm
  have hz : 2*(p.k-p.p)<3*z y-2 := by linarith only [hm,hp]
  have hp' := sub_pos.mpr H.phi
  have hU : 0 < 1+z y := by linarith only [hp,H.shape.p0]
  have hT : 0 < (z y)^2-(p.k-p.p)*(1+z y) := by
    have hX := mul_lt_mul_of_pos_right hz hU
    have hY := mul_pos (sub_pos.mpr h₁) (by linarith only [hU] : 0 < 2+z y)
    nlinarith only [hX,hY]
  have hh : p.k-p.p < (z y)^2*(1+p.k-p.p-z y) := by
    have he := mul_pos (sub_pos.mpr h₁) hT
    linarith only [he]
  have hG := H.cubic
  have hk := H.kpos
  rw [Saddle.theta_eq] at hG
  unfold Params.f at hG
  field_simp at hG
  have hS := mul_lt_mul_of_pos_left hh (mul_pos H.bp hp')
  unfold L
  linarith only [hS,hG,mul_pos H.cp H.kpos]

theorem region (H : Wall p) (a : ChamberHomoclinic.Path p b) : ChamberHomoclinic.Region p b := by
  have hm : StrictAntiOn (W p) (Ioi p.A) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun y hy => (H.DW (H.apos.trans hy)).continuousAt.continuousWithinAt)
    rw [interior_Ioi]
    intro y hy
    rw [(H.DW (H.apos.trans hy)).deriv]
    exact mul_neg_of_neg_of_pos (negative H hy) (Saddle.heightD_right p (H.apos.trans hy) hy)
  have h₀ : W p b=0 := by rw [H.force (H.apos.trans a.above) a.above.ne',a.saddle,mul_zero,zero_div]
  have h₁ (y : ℝ) (hy : p.A < y) : p.R y= -(y-p.A)*(1+y)/S p y*W p y := by
    have hz := H.apos.trans hy
    rw [H.force hz hy.ne']
    field_simp [(S_pos p hz).ne', (sub_pos.mpr hy).ne']
  have h₂ (y : ℝ) (hy : p.A < y) : -(y-p.A)*(1+y)/S p y<0 := by
    have hz := H.apos.trans hy
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hy))
      (by positivity)) (S_pos p hz)
  refine ⟨H.range,mul_pos H.apos (inv_pos.mpr H.q2),?_,?_⟩
  · intro y hy
    rcases hy.1.eq_or_lt with rfl|ht
    · exact H.root.le
    rw [h₁ y ht]
    exact (mul_neg_of_neg_of_pos (h₂ y ht) (h₀ ▸ hm ht a.above hy.2)).le
  intro y hy
  have ht := a.above.trans hy
  rw [h₁ y ht]
  exact mul_pos_of_neg_of_neg (h₂ y ht) (h₀ ▸ hm a.above ht hy)


theorem slope (H : Wall p) (c : Homoclinic p) : Saddle.slope p (p.A+c.h) < 0 := by
  let y := p.A+c.h
  have ha : p.A<y := lt_add_of_pos_right _ c.top
  have hy := H.apos.trans ha
  have hF : Saddle.W p =ᶠ[𝓝 y] W p := by
    filter_upwards [eventually_gt_nhds ha] with t ht
    exact (H.force (H.apos.trans ht) ht.ne').symm
  have hd := (Saddle.W_deriv_all p H.range (by linarith only [H.lo]) hy ha.ne').unique
    ((H.DW hy).congr_of_eventuallyEq hF)
  have he := mul_right_cancel₀ (Saddle.heightD_right p hy ha).ne' hd
  exact he.trans_lt (negative H ha)

def pack (H : Wall p) (c : Homoclinic p) :=
  ChamberMassBridge.pack c H.range (by linarith only [H.lo]) (slope H c)

/-- At a single monotone upper homoclinic both moments vanish
    and the strictly negative combination has explicit bounds. -/
theorem physical (H : Wall p) (c : Homoclinic p) :
    let w := ChamberMassBridge.signed c H.range
    tested p w (P p)=0 ∧ tested p w (Z p)=0 ∧ Descent p w := by
  obtain ⟨h₀,h₁⟩ := annihilation H (pack H c)
  exact ⟨h₀,h₁,descend H (pack H c)⟩

#print axioms physical


end
end ChamberWeakWall
