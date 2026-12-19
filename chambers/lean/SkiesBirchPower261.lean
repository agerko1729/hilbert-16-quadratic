import SkiesBirchZero261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Trine
variable {w:Data} {r:Pole w}
def zP (f:Coeff):=(Real.sqrt (f 4^2-4*(f 3-1)*f 5)-f 4)/(2*(f 3-1))
def lP (f:Coeff):=f 3*zP f+((f 3-1)*zP f+f 4)
def qP (f:Coeff):=zP f/lP f
def hP (f:Coeff):= -(f 1*zP f+f 2)/lP f
def bP (f:Coeff):=2*f 3*qP f-f 3-1
def dP (f:Coeff):=hP f-2*qP f*(f 1+2*f 3*hP f)
def gP (f:Coeff):= -(f 3*(hP f)^2+f 1*hP f+f 0-zP f)
def aP (f:Coeff):=Real.sqrt ((dP f/bP f)^2+4*(1+2*qP f)*gP f/bP f)
def sP (f:Coeff):=(aP f+dP f/bP f)/2
def power (f:Coeff):=(1+2*qP f)*(aP f/sP f)
theorem read_data (h:w.Roots):w.f 3=w.k∧w.f 4=w.m∧w.f 1=w.D:=by
  unfold Data.f Data.F
  rw [h.one.rectangle]
  refine ⟨rfl,by simp [Chart.rect],?_⟩
  change (w.row 1).data.d=w.D
  simp [FourRoots.Row.data,Duet.Hyper.Data.d,Data.D,Data.row,h.posK.ne'];ring
theorem rootP (h:w.Roots) (hs:r.σ=1):zP w.f=r.z:=by
  have hz:=r.hs'
  have hj:=r.join h
  rw [hs,one_mul] at hz hj
  have hp:0<2*(w.k-1)*r.z+w.m:=by
    unfold Pole.j at hj;linarith only [hj,mul_pos (sub_pos.mpr h.k) hz]
  unfold zP
  obtain ⟨hh,he,_⟩:=read_data h
  rw [hh,he,area_eq h,show w.m^2-4*(w.k-1)*(-area w)=(2*(w.k-1)*r.z+w.m)^2 by
    have hv:=r.test;unfold poly at hv;linear_combination -4*(w.k-1)*hv,Real.sqrt_sq hp.le]
  apply (div_eq_iff (mul_pos (by norm_num) (sub_pos.mpr h.k)).ne').mpr
  ring
theorem pP (h:w.Roots) (hs:r.σ=1):
    lP w.f=r.l∧qP w.f=r.tilt∧bP w.f=r.raw.B∧dP w.f=r.raw.d∧gP w.f=r.raw.g:=by
  obtain ⟨hk,hm,hd⟩:=read_data h
  have hz:=rootP h hs
  simp only [bP,dP,gP,hP,qP,lP,hz,hk,hm,hd,Pole.raw,Pole.J,Pole.g,Pole.H,Pole.tilt,Pole.l,Pole.j,hs,one_mul,neg_one_mul,and_self]
theorem a_eq (h:r.Shore) (hs:r.σ=1):aP w.f=h.ray.s+h.ray.r∧sP w.f=h.ray.s:=by
  obtain ⟨_,hq,hb,hd,hg⟩:=pP h.h hs
  have hk:r.raw.B≠0:=h.ray.B_ne
  have he:dP w.f/bP w.f=h.ray.s-h.ray.r:=by
    rw [hd,hb,div_eq_iff hk,mul_comm];exact h.ray.sum
  have hp:4*(1+2*qP w.f)*gP w.f/bP w.f=4*h.ray.s*h.ray.r:=by
    rw [hq,hg,hb,div_eq_iff hk]
    have hu:(1+2*r.tilt)*r.raw.g=r.raw.B*h.ray.s*h.ray.r:=h.ray.prod
    linear_combination 4*hu
  have ha:aP w.f=h.ray.s+h.ray.r:=by
    rw [aP,he,hp,show (h.ray.s-h.ray.r)^2+4*h.ray.s*h.ray.r=(h.ray.s+h.ray.r)^2 by ring,
      Real.sqrt_sq (add_pos h.ray.hs h.ray.hr).le]
  exact ⟨ha,by rw [sP,ha,he];ring⟩
theorem power_eq (h:r.Shore) (hs:r.σ=1):power w.f=Focused.strength h.par:=by
  rw [power,(pP h.h hs).2.1,(a_eq h hs).1,(a_eq h hs).2,add_div,div_self h.ray.hs.ne']
  rfl
end Chambers.Skies.Median.Haven.Birch