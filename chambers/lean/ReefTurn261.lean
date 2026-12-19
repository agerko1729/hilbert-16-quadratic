import ReefWeights261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Tie
open Chambers.Affine
variable {a b r:ℝ}
def A (w:Site):=top (rate w) (height w) w.2.2
def L (w:Site):=bnd (rate w) (height w) w.2.2
def angle (w:Site):=L w/(4*A w)
def turn (w:Site):=hanging (angle w) (height w/(A w)^2) (-w.2.2/A w)
def frame (w:Site):=M (A w) (L w) (rate w)
def step (w:Site):=o (A w) (L w) (rate w)
def image (w:Site) (v:Plane):=act (frame w) v+step w
theorem target (w:Site):image w mark=mark:=by simp [image,frame,step,o]
def F:=axis bright
theorem init:rate F=1 ∧ height F=8 ∧ F.2.2=0:=by
  norm_num [rate,F,axis,bright,index,hinge,height,size,scale,bend,u,T,Q,V,W]
theorem init':A F=1/2 ∧ L F=2 ∧ angle F=1 ∧ turn F=axis dark:=by
  norm_num [A,L,angle,turn,top,bnd,hanging,init.1,init.2.1,init.2.2,axis,dark,hinge]
theorem rates:ContinuousAt rate F ∧ ContinuousAt height F ∧ ContinuousAt A F ∧ ContinuousAt L F ∧ ContinuousAt angle F:=by
  have h:=Domain.home white
  have hh:u F≠0:=h.nz
  have hv:scale F≠0:=h.factor.ne'
  have ht:rate F≠0:=init.1.trans_ne one_ne_zero
  have ha:A F≠0:=by rw [init'.1];norm_num
  have hr:ContinuousAt rate F:=by unfold rate bend T u at *;fun_prop (disch:=assumption)
  have hd:ContinuousAt height F:=by unfold height size scale u at *;fun_prop (disch:=assumption)
  have hL:ContinuousAt L F:=by unfold L bnd;fun_prop (disch:=positivity)
  have hA:ContinuousAt A F:=by unfold A top;change ContinuousAt (fun w:Site=>1+w.2.2-rate w+L w/4) F;fun_prop
  exact ⟨hr,hd,hA,hL,by unfold angle;fun_prop (disch:=positivity)⟩
theorem move:Tendsto turn (𝓝 F) (𝓝 (axis dark)):=by
  rw [←init'.2.2.2]
  obtain ⟨_,hd,hA,_,ht⟩:=rates
  have ha:A F≠0:=by rw [init'.1];norm_num
  have hv:1-5*angle F≠0:=by rw [init'.2.2.1];norm_num
  apply ContinuousAt.tendsto
  unfold turn hanging index hinge
  fun_prop (disch:=positivity)
theorem flight:ContinuousAt (fun z:Site×Plane=>image z.1 z.2) (F,mark):=by
  obtain ⟨hr,_,hA,hL,_⟩:=rates
  have ha:A F≠0:=by rw [init'.1];norm_num
  have hb:L F≠0:=by rw [init'.2.1];norm_num
  have ht:ContinuousAt frame F:=by unfold frame M;fun_prop (disch:=positivity)
  have hu:Continuous (fun x:Matrix2×Plane=>act x.1 x.2):=by unfold act;fun_prop
  have hv:ContinuousAt step F:=continuousAt_const.sub (hu.continuousAt.comp (ht.prodMk continuousAt_const))
  have hj:ContinuousAt (fun z:Site×Plane=>frame z.1) (F,mark):=ht.comp (f:=Prod.fst) (x:=(F,mark)) continuousAt_fst
  have hk:ContinuousAt (fun z:Site×Plane=>step z.1) (F,mark):=hv.comp (f:=Prod.fst) (x:=(F,mark)) continuousAt_fst
  exact (hu.continuousAt.comp (hj.prodMk continuousAt_snd)).add hk
end Tie
end Chambers.Rock.Reef