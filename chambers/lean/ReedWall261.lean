import ReedExit261

/-! By an arbitrarily small increase of e
    the vertical trace endpoint is ordinary. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
def finish (v:Site):=lane v (edge v)
theorem zero (v:Site):(decode (finish v)).α=0:=by rw [finish,alpha,sub_self,zero_div]
theorem beta (v:Site):(decode (finish v)).β=(decode v).α+(decode v).β:=by
  rw [finish,shifted,One.Stable.Drive.shifted_β,ONE,mul_one,edge,Params.α,add_comm]
theorem phase (v:Site):Fade.score (decode (finish v))=(decode v).θ/((decode v).α+(decode v).β)-(decode v).f (decode v).p:=by
  rw [Fade.score,beta];rfl
def Ordinary (v:Site):=Fade.score (decode (finish v))≠0
def tilt (v:Site) (t:ℝ):Site:=(v.1,v.2.1,v.2.2.1+t,v.2.2.2)
@[simp] theorem tilt₀ (v:Site):tilt v 0=v:=by simp [tilt]
theorem rise (v:Site):Tendsto (tilt v) (𝓝[>] 0) (𝓝 v):=by
  have hc:Continuous (tilt v):=by unfold tilt;fun_prop
  simpa only [tilt₀] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
def K (v:Site):=(decode v).α+(decode v).β
theorem total (h:(decode v).indefinite):K v=(1-(decode v).A)*((decode v).C+(1+(decode v).q)*(decode v).t^2)-(decode v).e:=by
  have hq:=h.2.2.1
  unfold K;linarith only [(decode v).interpolate_e h.1 (by positivity)]
theorem positive (h:Shore v):0<K v:=by
  have hp:=h.well.mode.1
  have ht:=h.well.bound.1.2.2.2
  have hβ:0<(decode v).β:=lt_trans (by positivity) h.excess
  exact add_pos_of_nonneg_of_pos h.well.bound.2.2.1 hβ
theorem raises (h:Initial v) (ht:0<x) (hw:Initial (tilt v x)):
    Fade.score (decode (finish v))<Fade.score (decode (finish (tilt v x))):=by
  have he: K (tilt v x)<K v:=by
    rw [total hw.well.mode,total h.well.mode]
    change (1-(decode v).A)*((decode v).C+(1+(decode v).q)*(decode v).t^2)-((decode v).e+x)<_
    linarith only [ht]
  rw [phase,phase]
  exact sub_lt_sub_right (div_lt_div_of_pos_left h.well.bound.1.2.2.2 (positive hw.toShore) he) _
theorem ordinary (h:Initial v):∀ᶠ t in 𝓝[>] (0:ℝ),Ordinary (tilt v t):=by
  by_cases hz:Ordinary v
  · have hq:0<v.1.1:=h.well.mode.2.2.1
    have hk:0<1-v.1.1:=sub_pos.mpr h.well.mode.2.2.2
    have ha:0<v.2.1:=h.well.mode.1
    have hu:ContinuousAt (fun w:Site=>(decode w).f (decode w).p) v:=by
      unfold Params.f Params.p Params.k decode;fun_prop (disch:=positivity)
    have hc:ContinuousAt (fun w=>Fade.score (decode (finish w))) v:=by
      simp only [phase]
      exact ((at_theta hq h.well.mode.2.2.2).div ((at_alpha hq ha).add (at_beta hq ha)) (positive h.toShore).ne').sub hu
    exact (rise v).eventually (hc.eventually_ne hz)
  have hz:Fade.score (decode (finish v))=0:=not_ne_iff.mp hz
  filter_upwards [eventually_mem_nhdsWithin,(rise v).eventually h.near] with t ht hi
  exact (hz.symm.trans_lt (raises h ht hi)).ne'

structure Blocked (f:Coeff):Prop where
  one:(field f).cycles.encard=1
  none:¬Base.negativeAccess (reverse f)
structure Contact (f:Coeff) (v:Site):Prop extends Last f v where
  active:0<(decode v).α
theorem Contact.initial (h:Contact f v):Initial v:=⟨h.toLast.toShore,h.active⟩
theorem Contact.deep (h:Contact f v) (hf:Blocked f):deep (decode v):=by
  obtain ⟨a,k⟩:=h.toLast.toShore.peak
  have he:=(k.regular_near h.active).self_of_nhds h.dry (h.arrive.clear h.toLast.toShore hf.one)
  obtain ⟨x,hx⟩:=h.toLast.contact hf.one h.active k
  exact Menace.demand he.range h.well.bound.1.2.1 he.pos he.sink (he.tangent hx)

theorem Blocked.contact (hf:Blocked f) (hi:Initial v) (he:Ordinary v) (hj:JoinedIn U f (F v)):
    ∃ x∈Ioo 0 (edge v),Contact f (lane v x):=by
  obtain ⟨x,hx,h⟩:=stop hi hj
  rcases hx.2.eq_or_lt with rfl|hh
  · exact (hf.none (h.weak_exit hf.one (zero v) he)).elim
  exact ⟨x,⟨hx.1,hh⟩,h,(hi.step ⟨hx.1.le,hh⟩).active⟩
theorem Blocked.ever (hf:Blocked f) (hi:Initial v) (hj:JoinedIn U f (F v)):
    ∃ w,w.1=v.1 ∧ w.2.1=v.2.1 ∧ v.2.2.1<w.2.2.1 ∧ Contact f w:=by
  have hq:0<v.1.1:=hi.well.mode.2.2.1
  obtain ⟨t,ht,hg,hh,hu⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    ((ordinary hi).and ((rise v).eventually (hi.near.and ((works hq).eventually (Duet.Hyper.near_join hj.target_mem)))))).exists
  obtain ⟨x,_,he⟩:=hf.contact hh hg (hj.trans hu)
  exact ⟨lane (tilt v t) x,rfl,rfl,lt_add_of_pos_right _ ht,he⟩
end Chambers.Sct.Jump.Reed
