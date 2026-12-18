/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberNegativeAction.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefNegativeRank261
import StrandRefEndpointVariation261

/-! Physical determinant integrals for simultaneous contacts and
    homoclinic connections at negative index. -/
namespace ChamberNegativeAction
noncomputable section
open Set Filter MeasureTheory FourCycles ChamberBranches
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open ChamberResponse (poly xpos fieldx dirx diry ell action dilation actionA yA ye yj deltaA chart)
open scoped Topology
variable {p : Params} {y l u e : ℝ} {f g : Branch}

def cost (p : Params) := -p.R p.A/p.A
def value (p : Params) := ChamberResponse.b p-2*p.q*cost p
def z (p : Params) (f : Branch) (y : ℝ) :=
  dilation p f y + r p.q y*f.H y*(poly p (xpos p (f.X y) y) y-cost p*y)
def kernel (p : Params) (y : ℝ) := cost p*p.A*B (shift p.q) p.A y
def corrected (p : Params) (f : Branch) (y : ℝ) :=
  z p f y-kernel p y*(f.H y-f.H p.A)
def raw (p : Params) (f : Branch) (y : ℝ) :=
  yA p*actionA p f y+(ye p*y+yj p)*r p.q y*f.H y
def regular (p : Params) (w : ℝ → ℝ) (y : ℝ) :=
  value p*mass p.q w y-cost p*p.A*pole (shift p.q) p.A w y

structure Range (p : Params) : Prop where
  apos : 0 < p.A
  lower : -1/2 < p.q
  upper : p.q < 0

theorem Range.qpos (hp : Range p) : 0 < 1+2*p.q := by linarith only [hp.lower]

private theorem xpos_motion (hp : Range p) (hy : 0 < y) (hm : f.Motion p y) :
    HasDerivAt (fun y => xpos p (f.X y) y) (fieldx p (xpos p (f.X y) y) y/f.X y) y := by
  have hq := hp.qpos
  have hq' : 1+p.q*2 ≠ 0 := by linarith only [hq]
  have hn := hm.moves
  refine (((hm.curve.sub_const (p.A*p.t)).fun_div (hasDerivAt_id' y) hy.ne')).congr_deriv ?_
  unfold Branch.speedD fieldx xpos
  rw [p.field_eval,p.R_expand hy.ne']
  unfold Params.t Params.h
  field_simp [hq.ne',hq']; ring


theorem dpoly (hp : Range p) (hy : 0 < y) (hm : f.Motion p y) :
    HasDerivAt (fun y => poly p (xpos p (f.X y) y) y)
      ((y+p.q*p.t)*fieldx p (xpos p (f.X y) y) y/f.X y +
        xpos p (f.X y) y+2*p.C*y+ell p) y := by
  let H := xpos_motion hp hy hm
  let G := hasDerivAt_id' y
  let J := (H.fun_mul G).fun_add ((G.fun_pow 2).const_mul p.C)
  let L := (J.fun_add (H.const_mul (p.q*p.t))).fun_add (G.const_mul (ell p))
  refine (L.add_const ((1+p.q)*p.t^2)).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one];ring



private theorem dx (hp : Range p) (hy : 0 < y) (hm : f.Motion p y) :
    let x := xpos p (f.X y) y
    HasDerivAt (fun y => fieldx p (xpos p (f.X y) y) y)
      ((2*p.q*x+1-p.A+y)*fieldx p x y/f.X y+x+2*p.C*y+p.e) y := by
  let G := hasDerivAt_id' y
  let H := xpos_motion hp hy hm
  let u := ((H.fun_pow 2).const_mul p.q).fun_add ((G.const_add (1-p.A)).fun_mul H)
  let v := ((u.fun_add ((G.fun_pow 2).const_mul p.C)).fun_add (G.const_mul p.e)).add_const p.j
  have he : (fun y => fieldx p (xpos p (f.X y) y) y) = fun y =>
      p.q*(xpos p (f.X y) y)^2+(1-p.A+y)*xpos p (f.X y) y+p.C*y^2+p.e*y+p.j := by
    funext y;rw [fieldx,p.field_eval]
  rw [he]
  refine v.congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one];ring

theorem dilation_variation (hp : Range p) (hy : 0 < y) (hm : f.Motion p y) :
    HasDerivAt (dilation p f)
      (yA p*actionA p f y+(ye p*y+yj p)*r p.q y*f.H y-action p f y) y := by
  have hr := (dr (q := p.q) hy).fun_mul hm.adjoint
  have h₁ := (dx hp hy hm).fun_mul (hasDerivAt_id' y)
  have h₂ := hm.curve.fun_mul (xpos_motion hp hy hm)
  refine ((hr.fun_mul (h₁.fun_sub h₂)).div_const (1+p.A)).congr_deriv ?_
  have hn := hm.moves
  have hq := hp.qpos
  have hq' : 1+p.q*2 ≠ 0 := by linarith only [hq]
  have ha := hp.apos
  unfold Branch.speedD Branch.weightD action actionA dirx diry yA ye yj fieldx xpos
  rw [p.R_expand hy.ne']
  simp only [p.field_eval]
  unfold Params.h Params.k Params.t
  field_simp [hq.ne',hq'];ring



private theorem balance (hp : Range p) (hy : 0 < y) (H : f.Motion p y) :
    HasDerivAt (z p f) (raw p f y - value p*r p.q y*f.H y -
        cost p*p.A*(1+y)*r p.q y*f.H y/f.X y) y := by
  let h := ((dr (q:=p.q) hy).fun_mul H.adjoint).fun_mul
     ((dpoly hp hy H).fun_sub ((hasDerivAt_id' y).const_mul (cost p)))
  have ha := hp.apos
  have hn := H.moves
  have hq := hp.qpos
  have hq' : 1+p.q*2 ≠ 0 := by linarith only [hq]
  refine ((dilation_variation hp hy H).fun_add h).congr_deriv ?_
  unfold Branch.weightD action raw value ChamberResponse.b poly dirx diry cost ell fieldx xpos
  simp only [p.field_eval,p.R_expand ha.ne']
  unfold Params.h Params.t
  field_simp [hq.ne',hq'];ring

private theorem times (hy : 0 < y) (hn : y ≠ p.A) :
    kernel p y*p.h y=cost p*p.A*(1+y)*r p.q y := by
  have hd := sub_ne_zero.mpr hn
  unfold kernel
  rw [mul_assoc (cost p) p.A,shift_B]
  unfold Params.h r
  field_simp

private theorem kernelD (hy : 0 < y) (hn : y ≠ p.A) :
    HasDerivAt (kernel p) (cost p*p.A*(-(r (shift p.q) y*K (shift p.q) p.A y))) y :=
  (bderiv hy hn).const_mul _

theorem calculate (hp : Range p) (hy : 0 < y) (hn : y ≠ p.A) (H : f.Live p y) :
    HasDerivAt (corrected p f) (raw p f y - regular p f.H y) y := by
  have hk := kernelD hy hn
  rcases H with H|H
  · have hd := (balance hp hy H).fun_sub (hk.fun_mul (H.adjoint.sub_const (f.H p.A)))
    refine hd.congr_deriv ?_
    unfold regular mass pole Branch.weightD
    linear_combination (f.H y/f.X y) * times hy hn
  have hg : corrected p f =ᶠ[𝓝 y] fun x => kernel p x*f.H p.A := by
    filter_upwards [H] with x hx
    simp [corrected,z,dilation,hx]
  refine ((hk.mul_const (f.H p.A)).congr_of_eventuallyEq hg).congr_deriv ?_
  unfold raw actionA regular mass pole
  rw [show f.H y = 0 from H.self_of_nhds]
  ring



private def flux (p : Params) (f : Branch) (y : ℝ) :=
  z p f y - kernel p y*f.H y
private def a (p : Params) (y X : ℝ) :=
  1+p.q*p.t/y+(1-p.A+y+(1-2*p.q)*p.A*p.t/y+(p.q-1)*X/y)/(1+p.A)
private def b (p : Params) (y : ℝ) :=
  y/(y-p.A)+y/(1+p.A)

private theorem vertex (hp : Range p) (hy : 0 < y) (hn : y ≠ p.A) :
    flux p f y=r p.q y*((f.X y*f.H y)*a p y (f.X y)+(p.R y*f.H y)*b p y) := by
  have hq := hp.qpos
  have hq' : 1+p.q*2 ≠ 0 := by linarith only [hq]
  have ha := hp.apos
  have hn' := sub_ne_zero.mpr hn
  unfold flux z
  rw [ChamberResponse.dilation_value hy]
  unfold kernel
  rw [mul_assoc (cost p) p.A,shift_B]
  unfold cost poly xpos ell a b r
  rw [p.R_expand hy.ne',p.R_expand ha.ne']
  unfold Params.t
  field_simp [hq.ne',hq'];ring

private theorem saddle (hp : Range p) (he : 0 < e) (hn : e ≠ p.A) (hf : f.Saddle p l u e) :
    Tendsto (flux p f) (𝓝[Ioo l u] e) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[Ioo l u] e) (𝓝 e) := continuousWithinAt_id
  have hr := (dr (q := p.q) he).continuousAt.tendsto.comp hi
  have ha := hp.apos
  have hd : ContinuousAt (fun v : ℝ × ℝ => a p v.1 v.2) (e,0) := by
    unfold a; fun_prop (disch := positivity)
  have hn' := sub_ne_zero.mpr hn
  have hb : ContinuousAt (b p) e := by unfold b;fun_prop (disch := positivity)
  have ht := hd.tendsto.comp (hi.prodMk_nhds hf.speed)
  have hs := hr.mul ((hf.velocity.mul ht).add (hf.force.mul (hb.tendsto.comp hi)))
  simp only [zero_mul,zero_add,mul_zero] at hs
  apply hs.congr'
  filter_upwards [hi.eventually (eventually_gt_nhds he),hi.eventually (eventually_ne_nhds hn)] with y hy hA
  exact (vertex hp hy hA).symm

private theorem turn {h : ℝ} (hp : Range p) (he : 0 < e) (hn : e ≠ p.A) (hf : f.Turn l u e h) :
    Tendsto (flux p f) (𝓝[Ioo l u] e) (𝓝 (r p.q e*(p.R e*h*b p e))) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[Ioo l u] e) (𝓝 e) := continuousWithinAt_id
  have hr := (dr (q := p.q) he).continuousAt.tendsto.comp hi
  have ha := hp.apos
  have hd : ContinuousAt (fun v : ℝ × ℝ => a p v.1 v.2) (e,0) := by
    unfold a; fun_prop (disch := positivity)
  have hn' := sub_ne_zero.mpr hn
  have hb : ContinuousAt (b p) e := by unfold b;fun_prop (disch := positivity)
  have hR : ContinuousAt p.R e := by
    have hh := hp.qpos
    unfold Params.R Params.xNull;fun_prop (disch := positivity)
  have ht := hd.tendsto.comp (hi.prodMk_nhds hf.speed)
  have hs := hr.mul (((hf.speed.mul hf.common).mul ht).add
    (((hR.tendsto.comp hi).mul hf.common).mul (hb.tendsto.comp hi)))
  simp only [zero_mul,zero_add] at hs
  apply hs.congr'
  filter_upwards [hi.eventually (eventually_gt_nhds he),hi.eventually (eventually_ne_nhds hn)] with y hy hA
  exact (vertex hp hy hA).symm

def primitive (p : Params) (f g : Branch) (y : ℝ) :=
  corrected p f y-corrected p g y

private theorem inside (p : Params) (f g : Branch) : primitive p f g =
    fun y => flux p f y-flux p g y+kernel p y*E f g p.A := by
  funext y; unfold primitive flux corrected E; ring

private theorem outside (hf : f.Curve p l u) (hg : g.Curve p l u) (hy : y ∉ Ioo l u) :
    primitive p f g y=kernel p y*E f g p.A := by
  rw [inside]
  simp [flux,z,dilation,hf.outside _ hy,hg.outside _ hy]

theorem endpoint (e₀ : End p f g l u e) (hf : f.Curve p l u) (hg : g.Curve p l u)
    (hp : Range p) (he : 0 < e) (hn : e ≠ p.A) (hout : e ∉ Ioo l u) :
    ContinuousAt (primitive p f g) e := by
  have h : Tendsto (fun y => flux p f y-flux p g y) (𝓝[Ioo l u] e) (𝓝 0) := by
    rcases e₀ with ⟨c,hf',hg'⟩|⟨hf',hg'⟩
    · simpa only [sub_self] using (turn hp he hn hf').sub (turn hp he hn hg')
    simpa only [sub_self] using (saddle hp he hn hf').sub (saddle hp he hn hg')
  have hc : ContinuousAt (fun y => kernel p y*E f g p.A) e :=
    (kernelD he hn).continuousAt.mul continuousAt_const
  have hi : ContinuousWithinAt (primitive p f g) (Ioo l u) e := by
    unfold ContinuousWithinAt
    rw [outside hf hg hout,inside]
    simpa only [zero_add] using h.add hc.continuousWithinAt
  have hx : ContinuousWithinAt (primitive p f g) (Ioo l u)ᶜ e :=
    hc.continuousWithinAt.congr_of_mem (fun _ hy => outside hf hg hy) hout
  simpa only [union_compl_self,continuousWithinAt_univ] using hi.union hx



private theorem section_cont (hp : Range p) (H : f.Motion p p.A) :
    ContinuousAt (corrected p f) p.A := by
  have hd : HasDerivAt f.H 0 p.A := by simpa [Branch.weightD,Params.h] using H.adjoint
  have he : corrected p f=fun y => z p f y-
      cost p*p.A*y^(1-2*shift p.q)*dslope f.H p.A y := by
    funext y
    rcases eq_or_ne y p.A with h|h
    · subst y
      simp [corrected,hd.deriv]
    rw [dslope_of_ne _ h,slope_def_field,corrected,kernel,B]
    ring
  rw [he]
  exact (balance hp hp.apos H).continuousAt.sub ((continuousAt_const.mul
    (Real.continuousAt_rpow_const _ _ (Or.inl hp.apos.ne'))).mul
    (continuousAt_dslope_same.mpr hd.differentiableAt))

private theorem atInfinity (hp : Range p) : Tendsto (kernel p) atTop (𝓝 0) := by
  have hq : 0 < 2*shift p.q := by unfold shift; linarith only [hp.lower]
  have H : Tendsto (fun y : ℝ => y^(-(2*shift p.q))/(1-p.A*y⁻¹)) atTop (𝓝 (0/(1-p.A*0))) :=
    (tendsto_rpow_neg_atTop hq).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)) (by simp)
  have hc := H.const_mul (cost p*p.A)
  simp only [zero_div,mul_zero] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop p.A] with y hy
  have h0 := hp.apos.trans hy
  unfold kernel B
  rw [show 1-2*shift p.q=-(2*shift p.q)+1 by ring,Real.rpow_add_one h0.ne',
    show 1-p.A*y⁻¹=(y-p.A)/y by field_simp]
  field_simp

private theorem closes (hp : Range p) (hl : 0 < l) (ha : l < p.A) (hu : p.A < u)
    (hf : f.Curve p l u) (hg : g.Curve p l u)
    (h₀ : End p f g l u l) (h₁ : End p f g l u u) :
    ContinuousOn (primitive p f g) (Ici 0) ∧
      Tendsto (primitive p f g) atTop (𝓝 (primitive p f g 0)) := by
  have hb := bzero hp.apos (q:=shift p.q) (by unfold shift;linarith only [hp.upper])
  have hc : ContinuousAt (fun y => kernel p y*E f g p.A) 0 :=
    (continuousAt_const.mul hb.2).mul continuousAt_const
  have hz : primitive p f g 0=0 := by
    rw [outside hf hg (fun h => hl.asymm h.1),kernel,hb.1,mul_zero,zero_mul]
  constructor
  · intro y hy
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_eq_of_le (show 0 ≤ y from hy) with hy|hy
    swap
    · subst y
      apply hc.congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds hl] with y hy
      exact outside hf hg (fun h => hy.asymm h.1)
    rcases eq_or_ne y l with rfl|hyl
    · exact endpoint h₀ hf hg hp hl ha.ne (by simp)
    rcases eq_or_ne y u with rfl|hyu
    · exact endpoint h₁ hf hg hp (hp.apos.trans hu) hu.ne' (by simp)
    rcases eq_or_ne y p.A with rfl|hne
    · exact (section_cont hp (hf.motion _ ⟨ha,hu⟩)).sub (section_cont hp (hg.motion _ ⟨ha,hu⟩))
    exact ((calculate hp hy hne (hf.live hyl hyu)).fun_sub
      (calculate hp hy hne (hg.live hyl hyu))).continuousAt
  rw [hz]
  have h := (atInfinity hp).mul_const (E f g p.A)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop u] with y hy
  exact (outside hf hg (fun h => hy.asymm h.2)).symm



open ChamberResponse (vanishes)
variable {V : ℝ → ℝ} {h : ℝ}

private theorem ends (he : End p f g l u e) : vanishes f l u e ∧ vanishes g l u e := by
  rcases he with ⟨c,hf,hg⟩|⟨hf,hg⟩
  · unfold vanishes
    exact ⟨by simpa only [zero_mul] using hf.speed.mul hf.common,
      by simpa only [zero_mul] using hg.speed.mul hg.common⟩
  exact ⟨hf.velocity,hg.velocity⟩

def result (p : Params) (V : ℝ → ℝ) :=
  response p.q p.A (ChamberResponse.b p) (cost p) V

/-- No coefficient other than q is needed for the identity.
    The singular correction has a removable value at A. -/
theorem bundle (V₀ : Bundle p V l u h) (h₀ : -1/2 < p.q) (h₁ : p.q < 0) :
    IntegrableOn (deltaA p V₀.f V₀.g) (Ioi 0) ∧
      yA p*ChamberPhysicalRank.coefficient p V₀.f V₀.g+
        ye p*mean p.q V+yj p*total p.q V=result p V := by
  let f := V₀.f
  let g := V₀.g
  have hp : Range p := ⟨V₀.lo.trans V₀.sectionL,h₀,h₁⟩
  have he : End p f g l u l := Or.inl V₀.start
  have he' : End p f g l u u := V₀.stop.imp_right (fun t => ⟨t.2.1,t.2.2.1⟩)
  obtain ⟨hi,ho⟩ := ChamberNegativeMass.branches V₀
  have hlu := V₀.sectionL.trans V₀.sectionU
  have ht : -1 < p.q := by linarith only [h₀]
  have hA : IntegrableOn (deltaA p f g) (Ioi 0) :=
    (ChamberResponse.absoluteQ ht V₀.rise V₀.lo hlu (ends he).1 (ends he').1
      (fun y hy => (V₀.signs y hy).2.2.1.ne') hi).sub
      (ChamberResponse.absoluteQ ht V₀.fall V₀.lo hlu (ends he).2 (ends he').2
      (fun y hy => (V₀.signs y hy).2.2.2.ne') ho)
  have hm := measured V₀ h₀ h₁
  have h₂ := (hA.const_mul (yA p)).add (hm.linear.const_mul (ye p))
  have h₃ := hm.plain.const_mul (yj p)
  have h₄ := hm.plain.const_mul (value p)
  have h₅ := hm.centered.const_mul (cost p*p.A)
  let X (y : ℝ) := yA p*deltaA p f g y+ye p*first p.q V y+yj p*mass p.q V y
  let D (y : ℝ) := X y-regular p V y
  have hX : IntegrableOn X (Ioi 0) := h₂.add h₃
  have hR : IntegrableOn (regular p V) (Ioi 0) := h₄.sub h₅
  have hD : IntegrableOn D (Ioi 0) := hX.sub hR
  have h₂' : IntegrableOn (fun y => yA p*deltaA p f g y+ye p*first p.q V y) (Ioi 0) := h₂
  let F := primitive p f g
  obtain ⟨hc,hd⟩ := closes hp V₀.lo V₀.sectionL V₀.sectionU V₀.rise V₀.fall he he'
  have hf : ∀ b : ℝ, 0 ≤ b → (∫ y in 0..b, D y)=F b-F 0 := by
    intro b hb
    apply integral_eq_of_hasDerivAt_off_countable_of_le F D hb
      (((countable_singleton u).insert l).insert p.A)
    · exact hc.mono Icc_subset_Ici_self
    · intro y hy
      obtain ⟨ha,hh⟩ := not_or.mp hy.2
      obtain ⟨hl,hu⟩ := not_or.mp hh
      refine ((calculate hp hy.1.1 ha (V₀.rise.live hl hu)).fun_sub
        (calculate hp hy.1.1 ha (V₀.fall.live hl hu))).congr_deriv ?_
      unfold D X regular raw deltaA first mass pole
      rw [←congrFun V₀.same y,←congrFun V₀.same p.A]
      unfold E f g;ring
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
      (hD.mono_set (fun _ h => h.1))
  have hT : Tendsto (fun b : ℝ => ∫ y in 0..b, D y) atTop (𝓝 (F 0-F 0)) := by
    apply (hd.sub_const (F 0)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    exact (hf b hb).symm
  have hh := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hD tendsto_id) hT
  unfold D at hh
  rw [integral_sub hX hR,sub_self,sub_eq_zero] at hh
  unfold X regular at hh
  rw [integral_add h₂' h₃,integral_add (hA.const_mul _) (hm.linear.const_mul _),integral_sub h₄ h₅,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul] at hh
  exact ⟨hA,hh⟩



open ChamberTimeIntegral (Column orbit loop clock slope jDir eDir)
open ChamberRight (Homoclinic)
open ChamberLoopGeometry (Data negative_link)
variable {Γ : Orbit} {c : Homoclinic p} {P : ℝ → ℝ} {s : ℝ}
variable {F : Column → ℝ}

def direction (p : Params) (v j : ℝ) : Column := ⟨yA p,ye p+v,yj p+j⟩

structure Basis (p : Params) (F : Column → ℝ) (V : ℝ → ℝ) : Prop where
  jpos : 0 < F jDir
  epos : 0 < F eDir
  mean_eq : slope F eDir=mean p.q V/total p.q V
  value_eq : ∀ v j, slope F (direction p v j)=(result p V+v*mean p.q V+j*total p.q V)/total p.q V

private theorem basis (W : Bundle p V l u h)
    (hY : yA p*ChamberPhysicalRank.coefficient p W.f W.g+
        ye p*mean p.q V+yj p*total p.q V=result p V)
    (h₀ : 0 < total p.q V) (h₁ : 0 < mean p.q V) {k : ℝ} (hk : 0 < k)
    (hd : ∀ X : Column, k*F X=ChamberTimeIntegral.read W X (total p.q V) (mean p.q V)) :
    Basis p F V := by
  have hj : k*F jDir=total p.q V := by
    simpa only [ChamberTimeIntegral.read,jDir,zero_mul,one_mul,zero_add,add_zero] using hd jDir
  have he : k*F eDir=mean p.q V := by
    simpa only [ChamberTimeIntegral.read,eDir,zero_mul,one_mul,zero_add,add_zero] using hd eDir
  have hJ := pos_of_mul_pos_right (hj.symm ▸ h₀) hk.le
  have hE := pos_of_mul_pos_right (he.symm ▸ h₁) hk.le
  have slope' (X : Column) : slope F X=k*F X/total p.q V := by
    unfold ChamberTimeIntegral.slope
    rw [←hj,mul_div_mul_left _ _ hk.ne']
  refine ⟨hJ,hE,by rw [slope',he],?_⟩
  intro v j
  rw [slope',hd,←hY]
  unfold ChamberTimeIntegral.read direction
  ring

/-- Time-integral signs and the directional derivative identity
    for a single upper connection. At zero residue both coefficients
    in the pole term vanish. -/
theorem single (c : Homoclinic p) (hl : -1/2 < p.q) (hu : p.q < 0)
    (hC : 0 < p.C) (ha : 0 ≤ p.α) (hb : 0 < p.β) :
    (∀ X : Column, Integrable (clock p c.z 0 X)) ∧
      ∃ hp : p.saddleRange, Basis p (loop c) (ChamberMassBridge.signed c hp) := by
  obtain ⟨hp,h₀,h₁,h₂,h₃⟩ := ChamberNegativeMass.physical c hl hu hC ha hb
  obtain ⟨H⟩ := ChamberNegativeMass.roots (sub_pos.mpr c.positive) (sub_lt_self _ c.bottom)
    (lt_add_of_pos_right _ c.top) hl hu ha hb c.saddle (ChamberLoopGeometry.bottom c)
  let W := ChamberMassBridge.pack c hp (by linarith only [hl]) (H.slope_signs hp hl hC).1
  obtain ⟨hA,hY⟩ := bundle W hl hu
  obtain ⟨k,hk,hd⟩ := ChamberTimeIntegral.unbounded_solo_of_pos (by linarith only [hl]) hp W h₀ h₁ hA
  exact ⟨fun X => (hd X).1,hp,basis W hY h₂ h₃ hk (fun X => (hd X).2)⟩

theorem periodic (d : Data Γ c) (hl : -1/2 < p.q) (hu : p.q < 0)
    (hr : ReturnAt p.field Γ P s) (hn : deriv P s=1) : Basis p (orbit d) d.orbit := by
  let W := ChamberBranches.orbit d hr hn zero_lt_one
  obtain ⟨hA,hY⟩ := bundle W hl hu
  have hW := measured W hl hu
  obtain ⟨h₀,h₁⟩ := orbit_mass d (by simpa only [one_mul] using hW)
  obtain ⟨k,hk,hd⟩ := ChamberTimeIntegral.periodic_of_pos (by linarith only [hl]) d hr hn W hW.plain hW.linear hA
  have ht := basis (F:=orbit d) W hY (by simpa only [one_mul] using h₀)
    (by simpa only [one_mul] using h₁) hk hd
  simpa only [one_mul] using ht



def separates (d : Data Γ c) : Prop :=
    (∀ X : Column, Integrable (clock p c.z 0 X)) ∧
    0 < orbit d jDir ∧ 0 < loop c jDir ∧ 0 < orbit d eDir ∧ 0 < loop c eDir ∧
    (slope (loop c) eDir=slope (orbit d) eDir →
       slope (loop c) (direction p 0 0)<slope (orbit d) (direction p 0 0)) ∧
    ∃ v j, let X := direction p v j
           X.A < 0 ∧ loop c X < 0 ∧ 0 < orbit d X

theorem pair (d : Data Γ c) (hl : -1/2 < p.q) (hu : p.q < 0)
    (ht : 0 ≤ p.θ) (ha : 0 < p.α) (hr : ReturnAt p.field Γ P s) (hn : deriv P s=1) :
    separates d := by
  have hg : Γ ⊆ upperHalfPlane := by
    rw [←d.same]; rintro _ ⟨t,rfl⟩; exact d.d.pos t
  have hw := ChamberLoopGeometry.Negative.coefficients d.hp.1 hl hu ht ha hg hr hn
  have hA := ChamberNegativeVariation.copy.FourCycles.Variation.Exterior.A_large hw
  have hbc : 0 < cost p := by
    unfold cost
    unfold Params.α at ha
    exact div_pos ((div_pos_iff_of_pos_right (by linarith only [hA])).mp ha) d.hp.1
  have hx : yA p < 0 := by
    have h : 2/(1+p.A)<1 := (div_lt_one (by linarith only [hA])).mpr (by linarith only [hA])
    unfold yA Params.k
    linarith only [h,hu]
  have i := periodic d hl hu hr hn
  obtain ⟨hK,hp,o⟩ := single c hl hu (ChamberLoopGeometry.Negative.C hw) ha.le hw.2.2.2.1
  have hs : ChamberMassBridge.signed c hp=d.loop := by
    funext y; unfold ChamberMassBridge.signed Fits.signed;rw [one_mul];rfl
  rw [hs] at o
  obtain ⟨_,_,mi,mo,_,_,hs⟩ := ChamberNegativeRank.pair d hl hu ht ha hr hn
  obtain ⟨he,v,j,ho,hi⟩ := hs (ChamberResponse.b p) (cost p) hbc
  refine ⟨hK,i.jpos,o.jpos,i.epos,o.epos,?_,v,j,hx,?_,?_⟩
  · rw [o.mean_eq,i.mean_eq,o.value_eq,i.value_eq]
    simpa only [zero_mul,add_zero,result] using he
  · have h : slope (loop c) (direction p v j)<0 := by
      rw [o.value_eq];exact div_neg_of_neg_of_pos ho mo
    exact lt_of_lt_of_eq ((div_lt_iff₀ o.jpos).mp h) (zero_mul _)
  have h : 0<slope (orbit d) (direction p v j) := by
    rw [i.value_eq];exact div_pos hi mi
  exact (div_pos_iff_of_pos_right i.jpos).mp h

/-- Start with a single regular neutral inside the projection of a
    monotone upper homoclinic. The time integral for the latter
    converges absolutely. The chart direction keeps q and C fixed.
    Variational identification of the determinant integrals with
    derivatives of section splittings is a separate step. -/
theorem physical (c : Homoclinic p) (hl : -1/2 < p.q) (hu : p.q < 0)
    (ht : 0 ≤ p.θ) (ha : 0 < p.α) (hr : ReturnAt p.field Γ P s) (hn : deriv P s=1)
    (hc : ∀ z ∈ Γ, z.2 ∈ Ioo (p.A-c.M) (p.A+c.h)) :
    ∃ d : Data Γ c, separates d := by
  obtain ⟨d⟩ := negative_link (c.bottom.trans c.positive) hl hu ht ha hr hn hc
  exact ⟨d,pair d hl hu ht ha hr hn⟩

#print axioms single
#print axioms physical



def weak (p : Params) := (1-p.A)*(p.C+(1+p.q)*p.t^2) -
    p.k*p.θ*(1+p.A)^2/(p.k-p.q*p.A)
def detune (p : Params) (v : ℝ) :=
  -(2*p.C*p.A+p.e)*yA p-p.A*(ye p+v)-yj p
def hopf (p : Params) (v : ℝ) := direction p v (detune p v)
def rise (p : Params) := -(p.k-p.q*p.A)*(p.e-weak p)/(1+p.A)

private theorem tangent (hp : Range p) (ha : p.α=0) :
    cost p=0 ∧ ChamberResponse.b p+detune p 0=rise p := by
  have h₀ := hp.apos
  have h₁ := hp.qpos
  have h₂ : 1+p.q*2 ≠ 0 := by linarith only [h₁]
  have hk : 0 < p.k := by unfold Params.k;linarith only [hp.upper]
  have hz : 0 < p.k-p.q*p.A := sub_pos.mpr ((mul_neg_of_neg_of_pos hp.upper hp.apos).trans hk)
  have hr : p.R p.A=0 := by
    unfold Params.α at ha
    exact neg_eq_zero.mp ((div_eq_zero_iff).mp ha |>.resolve_right (by positivity))
  have hj : p.j=(1+p.q)*p.t^2-p.C*p.A^2-p.e*p.A := by
    rw [p.R_expand h₀.ne'] at hr
    unfold Params.t at hr ⊢
    field_simp [h₁.ne',h₂] at hr ⊢
    linarith only [hr]
  refine ⟨by simp only [cost,hr,neg_zero,zero_div],?_⟩
  unfold ChamberResponse.b diry ell detune yA ye yj rise weak
  rw [hj]
  unfold Params.θ Params.t
  field_simp [h₁.ne',h₂,hz.ne']
  unfold Params.k;ring

theorem Basis.hopf (M : Basis p F V) (hp : Range p) (ha : p.α=0)
    (h₀ : 0 < total p.q V) (v : ℝ) :
    slope F (hopf p v)=rise p+v*(slope F eDir-p.A) := by
  obtain ⟨hc,hd⟩ := tangent hp ha
  unfold ChamberNegativeAction.hopf
  rw [M.mean_eq,M.value_eq,←hd]
  unfold result response
  rw [hc]
  unfold detune
  field_simp;ring

/-- Formula for a Hopf-locus direction at one isolated saddle
    connection with the active residue zero. -/
theorem weak_loop (c : Homoclinic p) (hl : -1/2 < p.q) (hu : p.q < 0)
    (hC : 0 < p.C) (ha : p.α=0) (hb : 0 < p.β) :
    (∀ X : Column, Integrable (clock p c.z 0 X)) ∧
      0 < loop c jDir ∧ 0 < loop c eDir ∧
      ∀ v : ℝ, slope (loop c) (hopf p v)=rise p+v*(slope (loop c) eDir-p.A) := by
  obtain ⟨h,hp,M⟩ := single c hl hu hC ha.ge hb
  obtain ⟨_,_,_,h₀,_⟩ := ChamberNegativeMass.physical c hl hu hC ha.ge hb
  exact ⟨h,M.jpos,M.epos,M.hopf ⟨hp.1,hl,hu⟩ ha h₀⟩

#print axioms weak_loop


open ChamberEndpointVariation (Realized Splits inner outer)
theorem split_single (c : Homoclinic p) (hl : -1/2 < p.q) (hu : p.q < 0)
    (hC : 0 < p.C) (ha : 0 ≤ p.α) (hb : 0 < p.β) :
    Splits c ∧ 0 < outer c jDir ∧ 0 < outer c eDir := by
  obtain ⟨hK,hp,h⟩ := single c hl hu hC ha hb
  obtain ⟨H⟩ := ChamberNegativeMass.roots (sub_pos.mpr c.positive) (sub_lt_self _ c.bottom)
    (lt_add_of_pos_right _ c.top) hl hu ha hb c.saddle (ChamberLoopGeometry.bottom c)
  let W := ChamberMassBridge.pack c hp (by linarith only [hl]) (H.slope_signs hp hl hC).1
  exact ⟨ChamberEndpointVariation.splits hp W hK,div_pos h.jpos (ChamberLoopGeometry.bottom c),
    div_pos h.epos (ChamberLoopGeometry.bottom c)⟩

def Contact (d : Data Γ c) : Prop :=
  Realized d ∧ Splits c ∧ separates d ∧
    ∃ X : Column, X.A < 0 ∧ outer c X < 0 ∧ 0 < inner d X

/-- A nonconstant connection limiting to the upper equilibrium
    at both infinities and a single upper neutral return.
    Projection, monotonicity, nesting and the regular first-hit
    family are conclusions. Splits tests any smooth separatrix
    families with bounded columns. -/
theorem path (hA : 0 < p.A) (hl : -1/2 < p.q) (hu : p.q < 0)
    (ht : 0 ≤ p.θ) (ha : 0 < p.α) (a : ChamberHomoclinic.Path p h)
    (hr : ReturnAt p.field Γ P s) (hn : deriv P s=1) (hg : Γ ⊆ upperHalfPlane) :
    ∃ (c : Homoclinic p) (d : Data Γ c), p.A+c.h=h ∧
      (∃ t : ℝ, c.z=fun s => a.z (s+t)) ∧ Contact d := by
  obtain ⟨c,d,h₀,h₁,_⟩ := ChamberHomoclinic.negative hA hl hu ht ha a hr hn hg
  have hs := pair d hl hu ht ha hr hn
  obtain ⟨v,j,hX,ho,hi⟩ := hs.2.2.2.2.2.2
  let W := negative_loop d hl hu ht ha hr hn zero_lt_one
  exact ⟨c,d,h₀,h₁,ChamberEndpointVariation.realized d hr hn,
    ChamberEndpointVariation.splits d.hp W hs.1,hs,direction p v j,hX,
      div_neg_of_neg_of_pos ho (ChamberLoopGeometry.bottom c),div_pos hi d.d.bottom⟩

#print axioms split_single
#print axioms path



/-- The four-root case of a single connection. To identify the
    interval to the left of A it is enough to specify a single
    positive value of R there. -/
theorem connection (a : ChamberHomoclinic.Path p u)
    (hl : -1/2 < p.q) (hu : p.q < 0) (hC : 0 < p.C)
    (ha : 0 ≤ p.α) (hb : 0 < p.β) (hy : 0 < y) (hy' : y < p.A) (hR : 0 < p.R y) :
    ∃ (c : Homoclinic p) (t : ℝ), p.A+c.h=u ∧ c.z=(fun s => a.z (s+t)) ∧
      Splits c ∧ 0 < outer c jDir ∧ 0 < outer c eDir ∧
      (p.α=0 → ∀ v : ℝ, slope (loop c) (hopf p v)=rise p+v*(slope (loop c) eDir-p.A)) := by
  obtain ⟨H⟩ := ChamberNegativeMass.roots hy hy' a.above hl hu ha hb a.saddle hR
  have hA := hy.trans hy'
  have hp : p.saddleRange := ⟨hA,by unfold Params.k;linarith only [hu],hu.ne,by linarith only [hl]⟩
  let Q (x : ℝ) := p.C*(x-H.s)*(x+H.v)/x^2
  have hQ (x : ℝ) (hx : p.A ≤ x) : 0 < Q x ∧ p.R x=Q x*(x-H.m)*(x-u) := by
    have h₀ := hA.trans_le hx
    have h₁ := sub_pos.mpr ((H.sl.trans hy').trans_le hx)
    have h₂ := H.v0
    unfold Q
    exact ⟨by positivity,by rw [H.R x h₀];ring⟩
  have hG : ChamberHomoclinic.Region p u := by
    refine ⟨hp,mul_pos hA (inv_pos.mpr (by linarith only [hl])),?_,?_⟩
    · intro x hx
      obtain ⟨hk,he⟩ := hQ x hx.1
      rw [he]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk.le (sub_nonneg.mpr (H.ma.trans hx.1)))
        (sub_neg.mpr hx.2).le
    intro x hx
    have hi := a.above.trans hx
    obtain ⟨hk,he⟩ := hQ x hi.le
    rw [he]
    exact mul_pos (mul_pos hk (sub_pos.mpr (H.ma.trans_lt hi))) (sub_pos.mpr hx)
  obtain ⟨c,t,he,hf,_⟩ := a.retime hG
  obtain ⟨h₀,h₁,h₂⟩ := split_single c hl hu hC ha hb
  exact ⟨c,t,he,hf,h₀,h₁,h₂,fun h => (weak_loop c hl hu hC h hb).2.2.2⟩

#print axioms connection

end
end ChamberNegativeAction
