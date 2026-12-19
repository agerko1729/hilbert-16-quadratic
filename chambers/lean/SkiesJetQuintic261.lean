import SkiesJetSource261
import FocusSlice261

/-! At a vanishing first coefficient on the upper finite
sheet the second coefficient is strictly positive. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Wheel Trine FourCycles.Focus.General
def trial (k x y u:ℝ):Quad:=⟨k,(-2-u)*y,x,0,1,y⟩
theorem trial_sign {k x y u:ℝ} (hk:1<k) (hy:0<y) (hu:0<u) (he:D4 (trial k x y u)=0):
    0<D6 (trial k x y u):=by
  have hg:(x+k)*u= -(2*k+1):=by
    rw [D4_formula] at he;unfold trial at he;dsimp only at he
    apply mul_right_cancel₀ hy.ne'
    linarith only [he]
  let a:=-(k+x)
  have ha:a*u=2*k+1:=by unfold a;linarith only [hg]
  have hp:0<a:=pos_of_mul_pos_left (ha.symm ▸ (show 0<2*k+1 by linarith only [hk])) hu.le
  have hh: trial k x y u=slice (2*k-1+a) ((-3-u)*y) (-a) y (-u):=by
    unfold trial FourCycles.Focus.General.slice
    dsimp only
    unfold a at *
    congr 1 <;>linarith only [hg]
  rw [hh,D6_slice]
  have hl:phase (2*k-1+a) ((-3-u)*y) (-a) y=
      -y*((8*a+4*(k+1))*y^2+4*(k-1)*a^2):=by
    unfold phase;linear_combination y*(a^2-3*y^2)*ha
  rw [hl]
  have hd:0<5- -u:=by linarith only [hu]
  have hs:0<(8*a+4*(k+1))*y^2+4*(k-1)*a^2:=by positivity
  exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) hd)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hy) hs)) (by norm_num)

variable {w:Data}
theorem positive_second (h:Sheet w) (hz:ell w=0):Hopf.first w.f w.q=0 ∧ 0<Hopf.second w.f w.q:=by
  obtain ⟨r,hr,he⟩:=first_mul h.h h.ht
  rw [hz,mul_zero] at he
  refine ⟨he,?_⟩
  have hl:L w=0:=(mul_eq_zero.mp ((coeff h.h).symm.trans hz)).resolve_left (mul_pos h.h.hC (span_pos h.h)).ne'
  have hb:0<H w:=(posB h.h).trans (higher h.h h.hs hl.ge).1
  have hi:=h.h.orig_id
  have hd:=h.h.marked.2.1.2
  have hv:=center_level h.h
  let v:=Real.sqrt (det w.f w.q)/w.q.2
  let y:=w.C^2/v
  let u:=rise w*H w/w.C
  have hu:0<u:=div_pos (mul_pos (rise_pos h.h) hb) h.h.hC
  have hp:0<v:=div_pos (Real.sqrt_pos.mpr hd) hv
  have hy:0<y:=div_pos (sq_pos_of_pos h.h.hC) hp
  have ht:tr w.original.make w.q=0:=by rw [hi];exact h.ht
  have hm:mode (field w.f) w.q=Tests.model w.original w.q:=by
    rw [←hi];exact Tests.modal ht (by rwa [hi]) hv.ne'
  have ha:w.q.1/w.q.2= -w.C^2:=by rw [w.zenith];simp [pow_two]
  have hk:w.m= -rise w*w.C*split w:=by
    have hh:=h.h.tq;rw [h.ht,mul_zero,trace_id h.h] at hh;linarith only [hh]
  obtain ⟨x,hq⟩:∃x,mode (field w.f) w.q=trial w.k x y u:=by
    rw [hm,Tests.model,hi,ha,show w.original.q=w.k from h.h.k_id,show w.original.B=w.m from h.h.shear]
    have heq:(w.m+(1-2*w.k)*(-w.C^2))/v=(-2-u)*y:=by
      rw [hk];unfold u y H rise;field_simp [h.h.hC.ne'];ring
    change ∃x,(⟨w.k,(w.m+(1-2*w.k)*(-w.C^2))/v,_,0,1,-(-w.C^2)/v⟩:Quad)=_
    rw [heq,neg_neg];exact ⟨_,rfl⟩
  rw [Hopf.first,hq] at he
  rw [Hopf.second,hq]
  exact trial_sign h.h.k hy hu (by linarith only [he])
end Chambers.Skies.Median.Jet