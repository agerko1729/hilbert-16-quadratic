import StrandClimbSlope261

/-! Coordinates of the attracting order-two
    weak focus surface. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
def axis (v:Site):Space:=(v.1,v.2.1)
def canvas (z:Space):Params:=⟨z.1.1,z.1.2,z.2,0,0⟩
def ink (z:Space):=ChamberWeakPath.ew (canvas z) z.2 z.1.2
def cap (z:Space) (e:ℝ):=ChamberWeakPath.jh (canvas z) z.2 z.1.2 e
def paint (z:Space) (e d:ℝ):Site:=(z.1,z.2,e,cap z e+d)
def tone (v:Site):=v.2.2.2-cap (axis v) v.2.2.1
def tower (z:Space):=paint z (ink z) 0
def lim (q:ℝ):=(1-q)/q
def start (q:ℝ):=(4-2*q)/(1+2*q)
def Domain (z:Space):=0<z.1.1 ∧ z.1.1<1/3 ∧ 0<z.1.2 ∧ z.2∈Ioo (start z.1.1) (lim z.1.1)
def Proper (v:Site):=Wall (decode v) ∧ 0<v.1.1 ∧ Glean v
@[simp] theorem rebuilt (v:Site):paint (axis v) v.2.2.1 (tone v)=v:=by simp [paint,axis,tone]
@[simp] theorem axis_tower (z:Space):axis (tower z)=z:=rfl
theorem is_tower (h:Wall (decode v)):tower (axis v)=v:=by
  obtain ⟨he,hj⟩:=ChamberWeakPath.values h
  change v.2.2.1=ink (axis v) at he
  change v.2.2.2=cap (axis v) v.2.2.1 at hj
  unfold tower paint
  rw [←he,add_zero,←hj];rfl
theorem above {q:ℝ} (hq:0<q) (hh:q<1/3):2<start q:=by
  rw [start,lt_div_iff₀ (by positivity)];linarith only [hh]
theorem enough {q:ℝ} (hq:0<q) (hh:q<1/3):start q<lim q:=by
  rw [start,lim,div_lt_div_iff₀ (by positivity) hq];linarith only [hh]
theorem star (ha:0<p.A) (hq:0<p.q):p.pStar<p.p ↔ start p.q<p.A:=by
  unfold start Params.pStar Params.p Params.k
  rw [div_lt_div_iff₀ (by norm_num) (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]
theorem endpt (ha:0<p.A) (hq:0<p.q):p.p<p.k ↔ p.A<lim p.q:=by
  unfold lim Params.p Params.k
  rw [div_lt_iff₀ (by positivity),lt_div_iff₀ hq]
  constructor <;> intro h <;> linarith only [h]
theorem Domain.pos (h:Domain z):0<z.2:=lt_of_lt_of_le (by norm_num:0<(2:ℝ)) ((above h.1 h.2.1).trans h.2.2.2.1).le
theorem Domain.top (h:Domain z):0<1-z.1.1-z.1.1*z.2:=by
  have he:=(lt_div_iff₀ h.1).mp h.2.2.2.2
  linarith only [he]
theorem Domain.smooth (h:Domain z):AnalyticAt ℝ tower z:=by
  have hq:=h.1
  have hk:0<1-z.1.1:=by linarith only [h.2.1]
  have hd:=h.top
  unfold tower paint cap ink ChamberWeakPath.ew ChamberWeakPath.jh Params.γ Params.t Params.k canvas
  dsimp only;apply ContDiffAt.analyticAt;fun_prop (disch:=positivity)
theorem Domain.near (h:Domain z):∀ᶠ w in 𝓝 z,Domain w:=by
  have hq:=h.1
  have hc:ContinuousAt (fun z:Space=>start z.1.1) z:=by unfold start;fun_prop (disch:=positivity)
  have hd:ContinuousAt (fun z:Space=>lim z.1.1) z:=by unfold lim;fun_prop (disch:=positivity)
  filter_upwards [continuousAt_fst.fst.eventually_mem (Ioo_mem_nhds h.1 h.2.1),
    continuousAt_fst.snd.eventually_const_lt h.2.2.1,hc.eventually_lt continuousAt_snd h.2.2.2.1,
    continuousAt_snd.eventually_lt hd h.2.2.2.2] with w hq hC ha hb
  exact ⟨hq.1,hq.2,hC,ha,hb⟩
theorem domain (h:Wall (decode v)) (hq:0<v.1.1):Domain (axis v):=
  ⟨hq,h.hi,h.cp,(star h.apos hq).mp h.star,(endpt h.apos hq).mp h.ceiling⟩
theorem tone_eq (hq:0<v.1.1) (hA:0<v.2.1):tone v=(decode v).R (decode v).A:=by
  rw [Params.R_at_A _ hA.ne' (show 1+2*v.1.1≠0 by positivity)]
  unfold tone cap ChamberWeakPath.jh axis Params.t canvas decode
  dsimp only;ring
@[simp] theorem tone_paint (z:Space) (e d:ℝ):tone (paint z e d)=d:=by simp [tone,paint,axis]
theorem alpha_paint (h:Domain z) (e d:ℝ):(decode (paint z e d)).α= -d/(1+z.2):=by
  rw [Params.α,←tone_eq (v:=paint z e d) h.1 h.pos,tone_paint];rfl
theorem Domain.wall (h:Domain z):Wall (decode (tower z)):=by
  let p:=decode (tower z)
  have ha:0<p.A:=h.pos
  have hq:0<p.q:=h.1
  have hi:p.q<1/3:=h.2.1
  have hk:0<p.k:=by unfold Params.k;linarith only [hi]
  have hp:p.p<p.k:=(endpt ha hq).mpr h.2.2.2.2
  have hz:p.α=0:=by simp [p,tower,alpha_paint h]
  have he:p.e=ChamberWeakPath.ew p p.A p.C:=rfl
  have hθ:0<p.θ:=Saddle.theta_pos _ ⟨ha,h.2.2.1,hq,by linarith only [hi]⟩
  have hd:0<p.k-p.q*p.A:=h.top
  have hh:=p.interpolate_e ha (by positivity)
  rw [hz,he,ChamberWeakPath.ew,←Saddle.theta_eq] at hh
  have hb:p.β=p.k*p.θ*(1+p.A)^2/(p.k-p.q*p.A):=by linarith only [hh]
  have hb':0<p.β:=by rw [hb];positivity
  have hg:p.θ=p.β*p.f p.p:=by
    rw [hb]
    unfold Params.f Params.p
    field_simp [hd.ne',mul_comm p.A p.q]
    unfold Params.k;ring
  exact ⟨ha,hq.ne',by linarith only [hq],hi,h.2.2.1,hb',hz,hg,(star ha hq).mpr h.2.2.2.1,hp⟩
end Chambers.Sct.Jump.Fade
