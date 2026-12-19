import PorticoCrypt261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
variable {N:Network f} {u:Data}
def adj (f:Coeff) (v:Plane):=act (jac f 0) v-tr f 0 • v
def twine (f:Coeff) (v:Plane):=wedge v (hom f (adj f v) 0)
def Rope (f:Coeff):=∀v:Plane,v≠0→ang f v=0→twine f v≠0
lemma stretch (x:ℝ):twine f (x • v)=x^3*twine f v:=by
  have he:adj f (x • v)=x • adj f v:=by unfold adj;rw [act_scale,smul_sub,smul_comm]
  unfold twine;rw [he,Axes.hom_scale,wedge_scale₁,wedge_scale₂];ring
lemma rope (h:Data.Tower u):∀ᶠg in 𝓝 (Data.model u),Rope g:=by
  have ha:Continuous (fun x:Coeff×Plane=>ang x.1 x.2):=by unfold ang hom;fun_prop
  have hb:Continuous (fun x:Coeff×Plane=>twine x.1 x.2):=by unfold twine adj hom tr act jac wedge;fun_prop
  have hi:∀ᶠg in 𝓝 (Data.model u),∀v∈ball,ang g v≠0 ∨ twine g v≠0:=by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    by_cases he:ang (Data.model u) v=0
    · have hd:twine (Data.model u) v≠0:=by rw [twine,adj,h.hearth.flat,zero_smul,sub_zero];exact h.hearth.taut _ (nn hv) he
      exact ((hb.continuousAt (x:=(Data.model u,v))).eventually_ne hd).mono fun _ h=>.inr h
    exact ((ha.continuousAt (x:=(Data.model u,v))).eventually_ne he).mono fun _ h=>.inl h
  filter_upwards [hi] with g hg v hv he ht
  rcases hg _ (on_sphere hv) with hh|hh
  · apply hh;unfold ray ang;rw [Axes.hom_scale];simp [ang] at he ⊢;linear_combination ‖v‖⁻¹^3*he
  apply hh;rw [ray,stretch,ht,mul_zero]
lemma Rope.cross (h:Rope f) (hr:Wheel.Rotor f) (hv:v≠0) (he:ang f v=0)
    (hh:Sense.K f p v=0):wedge v (vel f p)≠0:=by
  have hp:0<wedge v (adj f v):=by
    have hi:=hr.rot _ hv
    simp [Wheel.initial,adj,wedge] at hi ⊢;linarith only [hi]
  have hi:wedge v p≠0:=by
    intro hi;obtain ⟨t,ht⟩:=Equator.proportional hv hi
    rw [ht,←zero_add (t • v),Sense.parallel,he,mul_zero,add_zero] at hh
    exact (hr.rot v hv).ne' hh
  let r:=wedge v p/wedge v (adj f v)
  have hk:r≠0:=div_ne_zero hi hp.ne'
  obtain ⟨s,hs⟩:=Equator.proportional hv (show wedge v (r • adj f v-p)=0 by
    have hl:r*wedge v (adj f v)=wedge v p:=div_mul_cancel₀ _ hp.ne'
    simp [wedge] at hl ⊢;linarith only [hl])
  have ht:=Sense.constant he hh s
  rw [←hs,add_sub_cancel] at ht
  have hj:act (jac f 0) (adj f v)= -det f 0 • v:=by
    ext <;>simp [act,jac,det,adj,tr] <;>ring
  have hd:wedge v (vel f (r • adj f v))=r^2*twine f v:=by
    rw [←zero_add (r • adj f v),Collar.expansion,hr.base,act_scale,Axes.hom_scale,hj]
    simp [wedge,twine];ring
  rw [←ht,hd];exact mul_ne_zero (pow_ne_zero 2 hk) (h v hv he)
lemma Rope.side (h:Rope f) (hr:Wheel.Rotor f) (hv:v≠0) (he:ang f v=0) (hh:Sense.K f p v=0)
    (hn:N.Interior):N.Sided (fun z=>wedge v (affine z-p)):=by
  have hi (q:Plane) (hq:wedge v (q-p)=0):wedge v (vel f q)=wedge v (vel f p):=by
    obtain ⟨t,ht⟩:=Equator.proportional hv hq
    rw [show q=p+t • v by rw [←ht];abel,Sense.constant he hh]
  rcases lt_or_gt_of_ne (h.cross hr hv he hh) with ha|ha
  swap
  · exact (N.chart hn).strict_line p v fun _ _ hz=>ha.trans_eq (hi _ hz).symm
  have hl (q):wedge (-v) q= -wedge v q:=by simp [wedge];ring
  have hj: N.Sided (fun z=>wedge (-v) (affine z-p)):=(N.chart hn).strict_line p (-v) (by
    intro q _ hz;rw [hl,neg_eq_zero] at hz;rw [hl,hi _ hz];exact neg_pos.mpr ha)
  rcases hj with hj|hj
  · right;intro z hz;simpa only [hl,neg_pos] using hj z hz
  left;intro z hz;simpa only [hl,neg_lt_zero] using hj z hz
lemma Rope.aligned (h:Rope f) (hr:Guard f K) (hn:N.Interior) (hk:K⊆affine '' N.support)
    (hq:q∈K):Hinge.Aligned f q:=by
  intro v hv he
  obtain ⟨t,ht,hw⟩:=hr.point hv
  have hj:0<Sense.K f (t • v) v:=by rw [←zero_add (t • v),Sense.parallel,he,mul_zero,add_zero];exact hr.rot _ hv
  obtain ⟨w,hw,ha⟩:=hk hw.1
  obtain ⟨z,hz,rfl⟩:=hk hq
  by_contra! hd
  change Sense.K f (affine z) v≤0 at hd
  rcases hd.lt_or_eq with hd|hd
  · obtain ⟨a,hh,hv'⟩:=Sense.separator hv he (mul_neg_of_pos_of_neg (ha.symm ▸ hj) hd)
    rcases h.side hr.toRotor hv he hh hn with hs|hs
    · exact hv'.not_ge (mul_pos (hs w hw) (hs z hz)).le
    exact hv'.not_ge (mul_pos_of_neg_of_neg (hs w hw) (hs z hz)).le
  rcases h.side hr.toRotor hv he hd hn with hs|hs <;>simpa [wedge] using hs z hz
end Hill
end Chambers.Portico
