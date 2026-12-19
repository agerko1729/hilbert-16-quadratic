import CorkLifts261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
def discr (j l:ℝ):=(1+j-l)^2-4*j
def neg (j l:ℝ):=(1+j-l-Real.sqrt (discr j l))/2
def posi (j l:ℝ):=(1+j-l+Real.sqrt (discr j l))/2
def make (q i j l:ℝ):Sheet:=((q,i),(neg j l,posi j l))
structure Frame (a:Sheet):Prop where
  q:a.q∈Ioo 0 1
  u:a.u<0
  band:a.Split
variable {q i j l:ℝ} {a:Sheet}
theorem solve (hj:j<0) (hl:0<l):neg j l<0∧posi j l∈Ioo 0 1∧
    neg j l*posi j l=j ∧ (1-neg j l)*(1-posi j l)=l:=by
  have he:0<discr j l:=by unfold discr;linarith only [sq_nonneg (1+j-l),hj]
  have hh:=Real.sq_sqrt he.le
  have hm:neg j l*posi j l=j:=by unfold neg posi;unfold discr at *;linarith only [hh]
  have hv:(1-neg j l)*(1-posi j l)=l:=by unfold neg posi at *;linarith only [hm]
  have hs:neg j l<posi j l:=by unfold neg posi;linarith only [Real.sqrt_pos.mpr he]
  rcases mul_neg_iff.mp (hm.trans_lt hj) with ⟨h,h'⟩|⟨h,h'⟩
  · exact (h.not_gt (hs.trans h')).elim
  exact ⟨h,⟨h',sub_pos.mp (pos_of_mul_pos_right (hl.trans_eq hv.symm) (sub_pos.mpr (h.trans one_pos)).le)⟩,hm,hv⟩
theorem fit (hq:q∈Ioo 0 1) (hi:i<0) (hj:j<0) (hl:0<l):
    Frame (make q i j l) ∧ m (make q i j l)=j ∧ n (make q i j l)=l:=by
  obtain ⟨ha,hb,he,hz⟩:=solve hj hl
  exact ⟨⟨hq,hi,ha,hb⟩,he,hz⟩
theorem equal_make (h:a.Side):make a.q a.u (m a) (n a)=a:=by
  have he:discr (m a) (n a)=(a.w-a.v)^2:=by unfold discr m n;ring
  have hk:Real.sqrt (discr (m a) (n a))=a.w-a.v:=by rw [he,Real.sqrt_sq (sub_nonneg.mpr h.good.sorted.2.1.le)]
  have hu:neg (m a) (n a)=a.v:=by unfold neg;rw [hk];unfold m n;ring
  have hv:posi (m a) (n a)=a.w:=by unfold posi;rw [hk];unfold m n;ring
  unfold make;rw [hu,hv];rfl
theorem Frame.side (h:Frame a) (he:0<height a-n a):a.Side:=by
  have hh:(height a-n a)*(-a.u)=(a.v-a.u)*(a.w-a.u):=by
    unfold height bar loc point m n;dsimp;field_simp [h.u.ne];ring
  have hu:=mul_pos he (neg_pos.mpr h.u)
  rw [hh] at hu
  have hz:a.Stair:=⟨sub_pos.mp (pos_of_mul_pos_left hu (sub_pos.mpr (h.u.trans h.band.2.1)).le),h.band⟩
  exact ⟨hz.valid h.q,h.band⟩
theorem Frame.same (h:Frame a) (p:Plane) (hp:p≠0) (hu:sc a p=0) (he:p.1-p.2+p.1*p.2=0):p=loc a:=by
  rw [sub_eq_zero.mp hu] at he
  rcases mul_eq_zero.mp (show p.2*(a.u*(1+p.2)-1)=0 by linarith only [he]) with hk|hk
  · exact (hp (Prod.ext (by rw [sub_eq_zero.mp hu,hk,mul_zero];rfl) hk)).elim
  have hv:p.2=1/a.u-1:=by rw [eq_sub_iff_add_eq,eq_div_iff h.u.ne];linarith only [hk]
  refine Prod.ext ?_ hv
  change p.1=1-a.u;rw [sub_eq_zero.mp hu,hv];field_simp [h.u.ne]
end Sheet.Bowing
end Chambers.Sct.Inlet
