import HoldCap261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (m u w L cap surplus R X D Box)
open Glide (K)
abbrev SetPoint:=Base×ℝ
variable {f:Coeff} {v:SetPoint} {P:Base} {r:ℝ}
def riders (f:Coeff):Set SetPoint:={v|state f v.1 ∧ Box v.1 v.2}
def Edge (f:Coeff) (v:SetPoint):=v∈closure (riders f)
theorem Edge.keep (h:Edge f v) (F:SetPoint→ℝ) (hc:ContinuousAt F v)
    (hw:∀z:SetPoint,Box z.1 z.2 → 0≤F z):0≤F v:=by
  by_contra! hn
  obtain ⟨z,hz,hh⟩:=((mem_closure_iff_frequently.mp h).and_eventually (hc.eventually_lt_const hn)).exists
  exact hh.not_ge (hw z hz.2)
theorem Edge.lower (h:Edge f v):v.1∈closure (space f):=by
  apply mem_closure_iff_frequently.mpr
  exact (continuous_fst.tendsto v).frequently ((mem_closure_iff_frequently.mp h).mono fun _ hz=>hz.1)
theorem cK:Continuous (fun v:SetPoint=>K v.1):=by unfold K Base.a Base.b;fun_prop
theorem cd:Continuous (fun v:SetPoint=>v.1.d):=by unfold Base.d;fun_prop
theorem cmeter (hd:v.1.d≠0):ContinuousAt (fun v:SetPoint=>meter v.1) v:=by
  have hx:ContinuousAt (fun v:SetPoint=>X v.1) v:=cK.continuousAt.div cd.continuousAt hd
  unfold meter R Base.a Base.b Base.h;fun_prop
theorem Edge.close (h:Edge f v) (ht:0<v.1.d) : Shut v.1 v.2:=by
  have hv:IsClosed {z:SetPoint|z.1.cubic z.2=0}:=by
    refine isClosed_eq ?_ continuous_const
    unfold Base.cubic Base.a Base.b Base.h Base.d;fun_prop
  have hr:v.1.cubic v.2=0:=(closure_minimal (s:=riders f) (fun _ hx=>hx.2.root) hv) h
  have hpos:=h.keep (fun v=>v.1.a) (by unfold Base.a;fun_prop) (fun _ h=>h.pos.le)
  have hmerit:=h.keep (fun v=>-v.1.first) (by unfold Base.first SecWeak.ell Base.a Base.b Base.h Base.d;fun_prop) (fun _ h=>(neg_pos.mpr h.merit).le)
  have hsurplus:=h.keep (fun v=>Rich.surplus v.1 v.2) (by unfold Rich.surplus u w m Base.a Base.b Base.d;fun_prop) (fun _ h=>h.surplus.le)
  have hwidth:=h.keep (fun v=>w v.1 v.2) (by unfold w Base.b Base.d;fun_prop) (fun _ h=>h.width.le)
  have haxis:=h.keep (fun v=>L v.1 v.2) (by unfold L Base.a Base.d;fun_prop) (fun _ h=>h.axis.le)
  have hactive:=h.keep (fun v=>cap v.1 v.2) (by unfold cap L Base.a Base.d;fun_prop) (fun _ h=>h.active.le)
  have hamplitude:=h.keep (fun v=>Rich.pressure v.1 v.2) (by unfold Rich.pressure L w Base.a Base.b Base.d;fun_prop) (fun _ h=>h.amplitude.le)
  have hdisc:=h.keep (fun v=>D v.1) (by unfold D Base.a Base.b Base.h;fun_prop) (fun _ h=>h.disc.le)
  have ticks:=h.keep _ (cmeter ht.ne') (fun _ h=>h.ticks.le)
  exact ⟨hpos,ht,neg_nonneg.mp hmerit,hr,hsurplus,hwidth,haxis,hactive,hamplitude,hdisc,ticks⟩
def shelf (f:Coeff) (k l d t:ℝ):Set SetPoint:=
  {v | Edge f v ∧ K v.1=k ∧ v.1.z=l ∧ v.1.d∈Icc d t}
def build (k l:ℝ) (v:Plane×ℝ):SetPoint:=
  let a:=v.1.1;let d:=v.1.2;let r:=v.2;let b:=(k+1-a)/2
  ((((a,b),(d-r*(1-a+b+r^2-d*r),d)),l),r)
theorem bound_shelf (k l d t:ℝ) (hd:0<d) : IsCompact (shelf f k l d t):=by
  let b:=2*(k+3)+t^2+1
  let B:=(Icc 0 (k+3) ×ˢ Icc d t) ×ˢ Icc (-b) b
  have hB:IsCompact B:=(isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hi:Continuous (build k l):=by unfold build;fun_prop
  apply (hB.image hi).of_isClosed_subset
  · exact isClosed_closure.inter ((isClosed_eq cK continuous_const).inter
      ((isClosed_eq continuous_fst.snd continuous_const).inter (isClosed_Icc.preimage cd)))
  rintro ⟨P,r⟩ ⟨hh,he,hz,hu⟩
  change K P=k at he
  change P.z=l at hz
  have h:Shut P r:=hh.close (hd.trans_le hu.1)
  have ha:P.a≤k+3:=he ▸ h.high
  have hr:|r|≤b:=by unfold b;rw [←he];exact h.limit hu.2
  refine ⟨((P.a,P.d),r),⟨⟨⟨h.pos,ha⟩,hu⟩,abs_le.mp hr⟩,?_⟩
  have hv:(k+1-P.a)/2=P.b:=by unfold K at he;linarith only [he]
  have hw:P.d-r*(1-P.a+P.b+r^2-P.d*r)=P.h:=by rw [scale_mark h.root];unfold u w;ring
  unfold build;dsimp only;rw [hv,hw,←hz];rfl
end Chambers.Sct.Hold