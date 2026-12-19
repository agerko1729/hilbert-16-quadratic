import SkiesWaveScreen261
import SkiesWaveScore261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel Chart
def F (p C:ℝ) (x:Box) (s:ℝ):=atRate (data p C x) (C^2*s)
def g (p C:ℝ) (x:Box) (s:ℝ):=core (F p C x s)
def xy (C z u:ℝ):Plane:=(C*(u/(1+z)-z),-z/(C*(1+z)))
def Z (C:ℝ) (q:Plane):=1/(1+C*q.2)-1
def speed (C:ℝ) (q:Plane):=(1+Z C q)*(q.1/C+Z C q)
def ZU (C:ℝ) (q:Plane):Plane:=(Z C q,speed C q)
def flow (C z u h:ℝ):Plane:=(C^2*(h+u^2+(1+z)^2*u)/(1+z)^2,u/(1+z)^2)
variable {p C z u s:ℝ} {x:Box} {w:Data} {q:Plane}
theorem Base.ready (h:Base p x) (hc:0<C) (s:ℝ):(F p C x s).Roots:=at_roots (h.roots hc) _
theorem xpos (h:0<1+C*q.2):0<1+Z C q:=by rw [Z,add_sub_cancel];exact one_div_pos.mpr h
theorem ypos (hc:0<C) (hz:0<1+z):1+C*(xy C z u).2=1/(1+z):=by unfold xy;dsimp;field_simp;ring
theorem decode (hc:0<C) (h:0<1+C*q.2):xy C (Z C q) (speed C q)=q:=by
  have hz:=xpos h
  unfold xy speed;rw [mul_div_cancel_left₀ _ hz.ne',add_sub_cancel_right,mul_div_cancel₀ _ hc.ne']
  apply Prod.ext
  · rfl
  dsimp only;rw [Z,add_sub_cancel];field_simp;ring
theorem encodeZ (hc:0<C) (hz:0<1+z):Z C (xy C z u)=z:=by
  rw [Z,ypos hc hz,one_div_one_div,add_sub_cancel_left]
theorem encodeU (hc:0<C) (hz:0<1+z):speed C (xy C z u)=u:=by
  rw [speed,encodeZ hc hz]
  unfold xy;dsimp;field_simp;ring
theorem decode_zero (C:ℝ):xy C 0 0=0:=by ext <;>simp [xy]
theorem encode_zero (C:ℝ):ZU C 0=0:=by ext <;>simp [ZU,Z,speed]
theorem stretch (h:w.Roots) (hz:0<1+z):
    vel (core w) (xy w.C z u)=
    ((w.k*((1+z)*w.C-w.A)*((1+z)*w.C-w.B)*z*((1+z)*w.C+w.v)/w.C+
      ((1+z)*w.C*(w.D-2*w.k*(1+z)*w.C)+w.m)*u+w.k*w.C^2*u^2)/(1+z)^2,u/(1+z)^2):=by
  have hc:=h.hC
  have hw:xy w.C z u+w.q=(w.C*(u/(1+z)-(1+z)),1/((1+z)*w.C)):=by
    rw [Data.zenith];ext <;>unfold xy <;>dsimp <;>field_simp <;>ring
  rw [core_vel h,hw]
  have hh : w.f 6=1 := w.param 1
  have hv := h.R₁ ((1+z)*w.C)
  unfold Gain.R at hv
  rw [hh,h.k_id,h.grad,h.shear] at hv
  obtain ⟨a,b,c,d,e⟩ := h.chart.1
  apply Prod.ext
  · unfold vel hom
    simp only [h.k_id,h.grad,h.shear]
    field_simp
    linear_combination hv
  unfold vel hom
  simp only [a,b,c,d,e,hh]
  field_simp;ring
theorem formula (h:Base p x) (hc:0<C) (hz:0<1+z):
    vel (g p C x s) (xy C z u)=flow C z u (W p x z u+s*u):=by
  let w:=F p C x s
  have he:rate w=C^2*s:=rt _ _
  have ha:w.A=C+C*a x:=rfl
  have hb:w.B=C+C*b x:=rfl
  have hv:w.v=C*(c x-1):=rfl
  have hk:w.k=k p:=rfl
  have hC:w.C=C:=rfl
  have ht:=h.aligned
  have hw:=stretch (w:=w) (u:=u) (h.ready hc s) hz
  rw [hC] at hw
  change vel (core w) _=_
  rw [hw];apply Prod.ext
  · unfold flow W f d G
    unfold rate Data.U₁ Data.N at he
    unfold Data.m Data.N Data.D
    rw [ha,hb,hv,hk,hC] at he ⊢
    simp only [k,r,T] at ht he ⊢
    field_simp
    linear_combination u*he+C^2*u*z*ht
  rfl
end Chambers.Skies.Median.Coast.Wave