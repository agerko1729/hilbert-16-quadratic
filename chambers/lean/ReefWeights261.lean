import ReefTie261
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
def rate (w:Site):= -2/5*bend w
def hinge (r:ℝ):=1/(1-5*r)
def index (r d:ℝ):Space:=((-1/4,-1/4),5/4*d*(hinge r)^2+2*hinge r-3/4)
def hanging (r d τ:ℝ):Site:=(index r d,hinge r+1/4,τ)
theorem represent (h:Ready w) (hq:Q w.1= -1/4) (hv:V w.1= -1/4):
    G w=H (rate w) (height w) w.2.2:=by
  have he:=h.score
  change (1-Q w.1)*(1+2*Q w.1)^2*rise w+Q w.1*(1+Q w.1)*bend w^2=_ at he
  rw [hv,hq,sub_self,zero_mul,zero_mul] at he
  have ht:rise w=15/4*(rate w)^2:=by unfold rate;linarith only [he]
  have hy:bend w= -5/2*rate w:=by unfold rate;ring
  rw [make,hq,ht,hy];rfl
theorem evalU:u (hanging r d τ)=hinge r:=by simp [u,V,hanging,index];ring
theorem equations (hr:1-5*r≠0) (hd:0<d):
    Ready (hanging r d τ) ∧ G (hanging r d τ)=H r d τ:=by
  let w:=hanging r d τ
  have hb:hinge r≠0:=one_div_ne_zero hr
  have he:u w=hinge r:=evalU
  have hk:size w=5/4*d*(hinge r)^2:=by unfold size;rw [he];simp [w,hanging,index,Q,W];ring
  have hg:Ready w:=⟨by norm_num [Q,w,hanging,index],by norm_num [Q,w,hanging,index],he.trans_ne hb,by rw [hk];positivity⟩
  have hf:height w=d:=by
    unfold height scale
    rw [hk,he,show Q w.1= -1/4 from rfl];field_simp;ring
  have hv:rate w=r:=by
    unfold rate bend
    rw [he,show T w.1=1/2 by norm_num [T,Q,w,hanging,index],hinge]
    field_simp;ring
  exact ⟨hg,by rw [represent hg rfl rfl,hv,hf];rfl⟩
def bnd (r d τ:ℝ):=((1-r)*(1+τ-r)+d)/(4*r)
def top (r d τ:ℝ):=1+τ-r+bnd r d τ/4
theorem lawPE (hr:0<r):d=P (top r d τ) (bnd r d τ) r ∧ τ=E (top r d τ) (bnd r d τ) r:=by
  unfold P E top bnd
  constructor <;> field_simp <;> ring
def bright:=index 1 8
def dark:=index 1 32
theorem white:bright∈Domain .left:=by norm_num [bright,Domain,Kind.band,index,hinge,Q,V,W]
theorem black:dark∈Domain .right:=by norm_num [dark,Domain,Kind.band,index,hinge,Q,V,W]
end Tie
end Chambers.Rock.Reef