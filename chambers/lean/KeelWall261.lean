import KeelStop261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

def finish (v:Site):=lane v (edge v)
theorem zero (h:High (decode v)):(decode (finish v)).α=0:=by rw [finish,alpha h,sub_self,zero_mul]
def limitScore (v:Site):=Fade.score (decode (finish v))
def Ordinary (v:Site):=limitScore v≠0
def tilt (v:Site) (t:ℝ):Site:=(v.1,v.2.1,v.2.2.1+t,v.2.2.2-v.2.1*t)
@[simp] theorem tilt₀ (v:Site):tilt v 0=v:=by simp [tilt]
theorem rise (v:Site):Tendsto (tilt v) (𝓝[>] 0) (𝓝 v):=by
  have hc:Continuous (tilt v):=by unfold tilt;fun_prop
  simpa only [tilt₀] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
theorem tilt_R (v:Site) (t y:ℝ):(decode (tilt v t)).R y=(decode v).R y+(y-v.2.1)*t:=by
  simp only [tilt,decode,Params.R,Params.xNull];ring
theorem still (v:Site) (t:ℝ):edge (tilt v t)=edge v:=by
  unfold edge;rw [show (decode (tilt v t)).A=v.2.1 from rfl,tilt_R,sub_self,zero_mul,add_zero];rfl
theorem tilt_end (v:Site) (t:ℝ):finish (tilt v t)=tilt (finish v) t:=by
  unfold finish
  rw [still]
  ext <;> simp only [tilt,lane,weight,ChamberKeel.Z,decode] <;>ring
theorem Shore.back (h:Shore v):0<(decode v).β:=(mul_pos (add_pos one_pos h.well.mode.1) h.well.bound.1.2.2.2).trans h.excess
theorem Initial.final (h:Initial v):Shore (finish v):=h.shift (right_mem_Icc.mpr h.pos.le)
theorem raises (h:Initial v) (ht:0<x) (hw:Initial (tilt v x)):
    limitScore v<limitScore (tilt v x):=by
  have he:(decode (finish (tilt v x))).β < (decode (finish v)).β:=by
    rw [tilt_end,Params.β,Params.β,tilt_R]
    apply div_lt_div_of_pos_right _ (add_pos one_pos h.final.well.mode.1)
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (by linarith only [show 0<(finish v).2.1 from h.well.mode.1]) ht)
  exact sub_lt_sub_right (div_lt_div_of_pos_left h.well.bound.1.2.2.2 hw.final.back he) _
def Exit (f:Coeff):=∃v,Last f v ∧ (decode v).α=0 ∧ Fade.score (decode v)≠0
structure Blocked (f:Coeff):Prop where
  one:(field f).cycles.encard=1
  none:¬Exit f
structure Contact (f:Coeff) (v:Site):Prop extends Last f v where
  active:0<(decode v).α
theorem Contact.initial (h:Contact f v):Initial v:=⟨h.toLast.toShore,h.active⟩
theorem need (h:Peak v a) (ha : 0<(decode v).α) (u : Unit a v x) : Sct.deep (decode v):=by
  obtain ⟨G,_,hr⟩:=u.1.ray.orbit h.eval u.1.fix
  have he:=h.surrounds _ hr.periodic
  have hn:=Ascend.strong_orbit hr.periodic h.eval (horiz _) (h.tr_neg ha).ne he
  have ht:=u.2
  rw [dr_eq (h.at_hit u.1).differentiableAt,delta_eq u.1.ray h.eval,sub_eq_zero] at ht
  exact ChamberInputs.indefinite_sink h.well.mode (fun e=>(h.well.bound.1.2.1.not_ge e).elim)
    ⟨h.good u.1,h.tr_neg ha⟩ h.height hn hr ht.le
theorem Contact.deep (h:Contact f v) (hf:Blocked f):deep (decode v):=by
  obtain ⟨a,k⟩:=h.toLast.toShore.peak
  obtain ⟨x,hx⟩:=h.toLast.contact hf.one h.active k
  exact need k h.active hx
theorem Blocked.contact (hf:Blocked f) (hi:Initial v) (he:Ordinary v) (hj:JoinedIn U f (F v)):
    ∃ x∈Ioo 0 (edge v),Contact f (lane v x):=by
  obtain ⟨x,hx,h⟩:=stop hi hj
  rcases hx.2.eq_or_lt with rfl|hh
  · exact (hf.none ⟨_,h,zero hi.well,he⟩).elim
  exact ⟨x,⟨hx.1,hh⟩,h,(hi.step ⟨hx.1.le,hh⟩).active⟩

theorem Blocked.ever (hf:Blocked f) (hi:Initial v) (hj:JoinedIn U f (F v)):
    ∃ w,w.1=v.1 ∧ w.2.1=v.2.1 ∧ Contact f w:=by
  by_cases hh:Ordinary v
  · obtain ⟨t,_,ht⟩:=hf.contact hi hh hj
    exact ⟨lane v t,rfl,rfl,ht⟩
  have hq:0<v.1.1:=hi.well.mode.2.2.1
  obtain ⟨t,ht,hg,hu⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    ((rise v).eventually (hi.near.and ((works hq).eventually (Duet.Hyper.near_join hj.target_mem))))).exists
  have hv:Ordinary (tilt v t):=((not_ne_iff.mp hh).symm.trans_lt (raises hi ht hg)).ne'
  obtain ⟨x,_,he⟩:=hf.contact hg hv (hj.trans hu)
  exact ⟨lane (tilt v t) x,rfl,rfl,he⟩
end Chambers.Sct.Jump.Shoal.Keel
