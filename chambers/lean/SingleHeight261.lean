import SingleRails261
import SingleDark261
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine
variable {v : Well} {t : ℝ}
def link (v : Well) := v.twin v.seed
theorem pin_link (v : Well) : v.link.form (-v.link.β)=v.ear v.seed := by
  simp [ear,link,seed_shift]
theorem Wide.ear_other (h : v.Wide) : act (v.axes t) (-1,0)+v.middle = v.N := by
  have hb := h.left.ne'
  ext <;> simp [N,pole,axes,middle,act,Well.step] <;> field_simp <;>ring

theorem Wide.axis (h : v.Wide) (ht : t^2<v.width) {x : Plane}
    (he : ang (-v.F t) x=0) : x.2=0 := by
  by_contra hn
  have hw : x.2*((1+v.p)*x.1^2-t*x.1*x.2+v.p*v.a*v.b*v.c*x.2^2)=0 := by
    rw [F,v.terms h.unit] at he
    simp [ang,hom,Offset.Raw.make] at he
    linarith only [he]
  have hu := (mul_eq_zero.mp hw).resolve_left hn
  have hf : (2*(1+v.p)*x.1-t*x.2)^2+(v.width-t^2)*x.2^2=0 := by
    unfold width
    linear_combination 4*(1+v.p)*hu
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hn))).ne' hf

theorem Wide.backwards (h : v.Wide) (ht : t^2<v.width) {p : Plane}
    (he : (act (v.axes t) p+v.middle).2<0) : AlignMark.Backward (v.ear t) p := by
  have hc := h.sec_pair ht
  apply AlignMark.backwards
  intro q hq ha
  let z := act (v.axes t) p+v.middle
  let x := act (v.axes t) q
  have hy : x.2=0 := h.axis ht (by rw [show x=act (v.axes t) q from rfl,hc.angular,ha,mul_zero])
  have hx : x.1≠0 := by
    intro hh
    have hh : act (v.axes t) q=0 := Prod.ext hh hy
    exact hq (by rw [←inv_act (v.axes t) q hc.nonsingular,hh,act_zero])
  have hu : AlignMark.turn (-v.F t) z x= -z.2*x.1^2 := by
    rw [F,v.terms h.unit]
    simp [AlignMark.turn,Offset.Raw.make,act,jac,wedge,hy];ring
  have hh : 0<AlignMark.turn (-v.F t) z x := by rw [hu];exact mul_pos (neg_pos.mpr he) (sq_pos_of_ne_zero hx)
  unfold z x at hh
  rw [AlignMark.forward_moment hc] at hh
  exact neg_of_mul_pos_right hh (h.back ht).le

def traceSeed (v : Well) (x : ℝ) := tr (v.F v.seed) (v.pole x)
def barrier (v : Well) := v.A*v.b-v.seed
def indexN (v : Well) := v.p*(v.c-v.b)*(1+v.b)*(v.a+v.b)/v.b
theorem Wide.barrier (h : v.Wide) : v.traceSeed (-v.b)=2*v.step*v.barrier := by
  have hb := h.left.ne'
  unfold traceSeed
  rw [v.trace_at h.unit]
  unfold Well.step Well.barrier seed;field_simp;ring
theorem Wide.indexN (h : v.Wide) : det (v.F v.seed) v.N=v.indexN := by
  rw [F,v.terms h.unit]
  have hb := h.left.ne'
  rcases (unit_iff _).mp h.unit with hg|hg <;>
    simp [det,Offset.Raw.make,N,pole,Well.indexN,data,T,Binest.Data.E,hg] <;>field_simp <;>ring
end Chambers.Flank.Well