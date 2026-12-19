import InletRead261
import InletSheet261

/-! All four-zero fields in the positive three-direction sector
    can be put in the reciprocal chart by a direct affine change and
    positive time dilation. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
open Jump.Shoal (Two)
namespace Rectangle
def M (a b:ℝ):Matrix2:=((a,0),(0,1/b))
theorem direct (ha:0<x) (hb:0<y):0<determinant (M x y):=by
  simpa [determinant,wedge,M] using mul_pos ha (inv_pos.mpr hb)
variable {c:RChart} {u:Plane}
def rescale (c:RChart) (u:Plane) (x:ℝ):Coeff:=R c.q
  (x*u.2*c.B-x*tr (Sct.frame c u) 0) ((x*u.2)^2*c.C) (x^2*det (Sct.frame c u) 0) (x*tr (Sct.frame c u) 0)
theorem dilate (hx:0<x) (hy:0<u.2) (he:x*u.1= -1):
    Pushes (M x u.2) 0 (x • Sct.frame c u) (rescale c u x):=by
  apply Binest.push_vel (direct hx hy).ne'
  have hn:x≠0:=hx.ne'
  have hu:u.1= -1/x:=(eq_div_iff hn).mpr (by rwa [mul_comm])
  intro p
  ext <;>simp [act,M,rescale,R,vel,hom,tr,det,Sct.frame,hu] <;>field_simp <;>ring
theorem normal (h:Positive f) (he:vel f 0=0) (hd:0<det f 0) (hf:f∈U) (hs:Two f):
    ∃ (a:Sheet) (x:ℝ),a.Valid ∧ 0<x ∧ a.Δ=x^2*det f 0 ∧
      JoinedIn U f (a.F (x*tr f 0)) ∧ sizes f 0=sizes (a.F (x*tr f 0)) 0:=by
  obtain ⟨A,u,c,hA,hp,hc,hy⟩:=h
  have hu: u.1 < 0:=by
    have ho:=congrArg Prod.snd (center hp he).1
    simp [FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval] at ho
    exact neg_of_mul_neg_left (by linarith only [ho,hc.base]) hy.le
  let x:= -1/u.1
  have hx:0<x:=div_pos_of_neg_of_neg (by norm_num) hu
  have hex:x*u.1= -1:=div_mul_cancel₀ _ hu.ne
  have hp:=reframe hp he
  have hh:=hp.eigenvalues 0
  simp only [act_zero,add_zero] at hh
  have hv:=dilate (c:=c) hx hy hex
  have hj:=hp.joined hA hf
  have h₁:=hj.trans (joined_scale hj.target_mem hx)
  have h₂:=h₁.trans (hv.joined (direct hx hy) h₁.target_mem)
  have htag:leadingTag (rescale c u x)=0:=by
    have hr:Sct.Face (rescale c u x):=by
      have hC:=mul_pos (sq_pos_of_pos (mul_pos hx hy)) hc.top
      apply horizontal (by simp [rescale,R,vel,hom]) rfl one_pos hc.pos hc.small one_pos hC
      · simpa [rescale,R] using hC
      simp [rescale,R]
    exact hr.sector.infty.2.2
  have hq:(zeros (rescale c u x)).ncard=4:=by
    have hi:=(Zeros.index_sum (regular_of_mem h₂.target_mem) (simple_of_mem h₂.target_mem)).2
    have htwo:=hs.along h₂
    rw [htag,htwo] at hi
    omega
  have hb:0<x^2*det (Sct.frame c u) 0:=by rw [hh.2];positivity
  obtain ⟨a,ha,hr⟩:=sheet ⟨hc.pos,hc.small⟩ (mul_pos (sq_pos_of_pos (mul_pos hx hy)) hc.top) hb hq
  change a.F (x*tr (Sct.frame c u) 0)=rescale c u x at hr
  rw [hh.1] at hr
  refine ⟨a,x,ha,hx,?_,hr.symm ▸ h₂,?_⟩
  · have hd:=(hv.eigenvalues 0).2
    rw [act_zero,add_zero,←hr,(a.mark _).2.2,smul_det,hh.2] at hd
    exact hd
  rw [hr,hp.sizes_eq 0,act_zero,add_zero,sizes_scale hx.ne',hv.sizes_eq 0,act_zero,add_zero]
end Rectangle

theorem carries (h:Positive f) (hf:f∈U) (hs:Two f) (hz:vel f 0=0) (ht:0<tr f 0)
    (hd:tr f 0^2<4*det f 0) (hn:(sizes f 0).2=2):∃a:Sheet,a.Carries f:=by
  obtain ⟨a,x,h,hx,he,hg,hc⟩:=Rectangle.normal h hz (by linarith only [sq_nonneg (tr f 0),hd]) hf hs
  have hi:x*tr f 0∈h.route.interval:=by
    change _∈Ioo 0 a.cap
    refine ⟨mul_pos hx ht,?_⟩
    have he':(x*tr f 0)^2<a.cap^2:=by
      rw [mul_pow,h.radius,he]
      linarith only [mul_lt_mul_of_pos_left hd (sq_pos_of_pos hx)]
    nlinarith only [he',h.size]
  have ho:=Route.ok_of_count (L:=h.route) hi hg.target_mem ((congrArg Prod.snd hc).symm.trans hn)
  exact ⟨_,h,(ho.chosen hg.target_mem).prepend hg⟩

end Chambers.Sct.Inlet
