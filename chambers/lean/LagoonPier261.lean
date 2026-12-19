import LagoonCoast261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
def tag (a j d:ℝ):Base:=(((a,a*j^2),(2*a*j,d)),0)
def length (a j d:ℝ):=(1+a)*j-d
variable {a j d:ℝ}
theorem sign_tag : (tag a j d).first=a*j*(3-a)*(1+j^2)-a*(1+3*j^2)*length a j d:=by
  unfold Base.first Base.a Base.b Base.h Base.d tag SecWeak.ell length;dsimp only;ring
theorem res_tag:leadResultant (tag a j d).W=a*(length a j d)^2:=by
  simp [leadResultant,Binary.resultant,Base.W,SecWeak.S,tag,Base.a,Base.b,Base.d,Base.h,length];ring
theorem speed_tag (p:Plane):vel (tag a j d).W p=
    (p.2*(-1+(1-a)*p.1+(2*a*j-d)*p.2),p.1*(1-p.1+d*p.2)-a*j^2*p.2^2):=by
  ext <;>simp [vel,hom,Base.W,SecWeak.S,tag,Base.a,Base.b,Base.d,Base.h]<;>ring
theorem parted_tag (ha:0<a) (hc:j*length a j d<1+j^2):Hold.parted (tag a j d):=by
  intro p hp hz
  rw [speed_tag] at hz
  have hv:p.2*(-1+(1-a)*p.1+(2*a*j-d)*p.2)=0:=congrArg Prod.fst hz
  have hw:p.1*(1-p.1+d*p.2)-a*j^2*p.2^2=0:=congrArg Prod.snd hz
  rcases eq_or_ne p.2 0 with he|he
  · simp [he] at hw
    rcases hw with h|h
    · exact .inl (Prod.ext h he)
    exact .inr (Prod.ext (sub_eq_zero.mp h).symm he)
  have hy: -1+(1-a)*p.1+(2*a*j-d)*p.2=0:=(mul_eq_zero.mp hv).resolve_left he
  have hx:a*(p.1-j*p.2)^2=0:=by linear_combination -p.1*hy-hw
  have hh:p.1=j*p.2:=sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left ha.ne'))
  rw [hh] at hy
  have hl:length a j d*p.2=1:=by unfold length;linarith only [hy]
  obtain ⟨_,_,_,_,hv,hw⟩:=Cut.colors (P:=tag a j d) ha
  change _=d at hv;change _= -a at hw
  let z:=j-length a j d
  have hr:(z-Cut.lo (tag a j d))*(z-Cut.hi (tag a j d))=a*(j*length a j d-(1+j^2)):=by
    unfold z length;linear_combination -(j-((1+a)*j-d))*hv+hw
  have hu:0≤(z-Cut.lo (tag a j d))*(z-Cut.hi (tag a j d))*p.2^2:=by
    have hk:(z-Cut.lo (tag a j d))*p.2≤0:=by unfold z;linarith only [hl,hh,hp.1]
    have hk':(z-Cut.hi (tag a j d))*p.2≤0:=by unfold z;linarith only [hl,hh,hp.2]
    linarith only [mul_nonneg_of_nonpos_of_nonpos hk hk']
  rw [hr] at hu
  exact False.elim ((mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (sub_neg.mpr hc)) (sq_pos_of_ne_zero he)).not_ge hu)
theorem pass_tag (ha:0<a):Hold.Pass (tag a j d) 0 j:=by
  have he:∀p:Plane,Hold.form (tag a j d) 0 p=a*(Hold.axis j p)^2:=by
    intro p;simp [Hold.form,Hold.inner,Hold.axis,SecWeak.D,tag,Base.a,Base.b,Base.h];ring
  exact ⟨fun p=>by rw [he];positivity,fun p h=>by rw [he];exact mul_pos ha (sq_pos_of_ne_zero h)⟩
theorem pressure_tag (ha:0<a) (hd:0<d) (hl:0<length a j d) (hc:j*length a j d<1+j^2) (he:(tag a j d).first<0):
    Pressure (tag a j d) (Hold.E 0):=by
  have hr:0<leadResultant (tag a j d).W:=by rw [res_tag];positivity
  exact (show Hold.Air (tag a j d) from ⟨hr,he,ha,hd,parted_tag ha hc⟩).sector_capture (pass_tag ha)
end Lagoon.Bar
end Chambers.Sct.Inlet
