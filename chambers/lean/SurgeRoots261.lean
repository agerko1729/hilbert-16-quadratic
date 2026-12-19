import SurgeEdge261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
def root (q:ℝ) (r:Slice):Plane:=(-clock q,K r)
namespace Area
variable (h:Area q C r)
include h
theorem T:0<1+2*q:=by linarith only [h.lo]
theorem fast:0<clock q:=one_div_pos.mpr h.T
theorem kind:leadingTag (F q C r)= -2:=Corners.ChamberTag h.hi (Rock.cpos h.small) rfl rfl rfl
theorem fit (hm:vel (F q C r) m=0) (hy:0<m.2):Reef.Zoom.Fit (pos (chart q C r)) m:=
   ⟨div_pos h.k h.T,hy,hm⟩
theorem hard:0<(Tests.chart (pos (chart q C r))).score:=by
  change 0<(1-q)*(1+2*q)^2*C+q*(1+q)*(-1)^2
  have hh:=mul_pos h.left (sq_pos_of_pos h.T)
  have he:1+q*2≠0:=by linarith only [h.lo]
  unfold L lift at hh
  have ht:=h.T
  field_simp at hh
  nlinarith only [hh]
theorem radial (hm:vel (F q C r) m=0) (hy:0<m.2):
    tr (F q C r) m= -((m.2-1)*(m.2-K r))/m.2:=
  (field_trace ..).symm.trans (weight h.small.hp ((field_eval ..).trans hm) hy.ne')
theorem fixed (hm:vel (F q C r) m=0) (hy:m.2=K r):m=root q r:=by
  have he:=congrArg Prod.snd hm
  simp only [law,Prod.snd_zero,Q,hy] at he
  refine Prod.ext ?_ hy
  change m.1= -clock q
  apply mul_right_cancel₀ h.k.ne'
  linarith only [he]
theorem face:vel (F q C r) (root q r)=((K r-1)*b r,0):=by
  rw [law]
  have ht:=h.T
  have he:1+q*2≠0:=by linarith only [h.lo]
  ext <;> simp only [P,Q,root,e,j,lift,clock] <;> field_simp <;> ring
theorem seat:vel (F q C r) (root q r)=0 ↔ b r=0:=by
  simp [h.face,(sub_pos.mpr h.zone).ne']
theorem area (hb:b r=0):det (F q C r) (root q r)=
    K r*(a r-K r*L q C)+C*K r*(1-q*K r)+((K r*(1+q))^2-K r*q-1)/(1+2*q)^2:=by
  have ht:=h.T
  have he:1+q*2≠0:=by linarith only [h.lo]
  simp [flow,root,det,e,L,clock,lift,hb]
  field_simp;ring
theorem good (hb:b r=0):0<det (F q C r) (root q r):=by
  have hg:1<K r*(1+q):=by
    nlinarith only [mul_pos h.k (show 0<1/2+q by linarith only [h.lo]),h.three]
  have hc:0<C:=Rock.cpos h.small
  have ha:=mul_neg_of_pos_of_neg h.k h.hi
  rw [h.area hb]
  exact add_pos (add_pos (mul_pos h.k (sub_pos.mpr h.key))
    (mul_pos (mul_pos hc h.k) (by linarith only [ha])))
    (div_pos (by nlinarith only [hg,ha]) (sq_pos_of_pos h.T))
end Area
end Chambers.Rock.Surge