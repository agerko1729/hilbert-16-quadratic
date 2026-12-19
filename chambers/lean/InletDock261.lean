import InletOpening261
import InletSeat261
import InletBorder261

/-! The chosen secant-shift chamber varies locally constantly
    over its supporting sheet of marked parameters. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet} {u v:Steps}
theorem Seat.smooth (h:a.Seat t) (s:ℝ):
    ContinuousAt (fun z:Steps=>(z.1.twin z.2).turn s) (a,t):=by
  have hw:a.w≠0:=(one_pos.trans h.hi).ne'
  have hp:a.half≠0:=h.hp.ne'
  have hs:a.spread≠0:=h.width.ne'
  have he:2*a.w≠0:=mul_ne_zero two_ne_zero hw
  have hf:a.half*a.spread≠0:=mul_ne_zero hp hs
  have cσ:Continuous (fun z:Steps=>z.1.σ z.2):=by unfold σ;fun_prop
  have ce:Continuous (fun z:Steps=>z.1.skew z.2):=by unfold skew;fun_prop
  have cg:ContinuousAt (fun z:Steps=>z.1.half) (a,t):=by unfold half;fun_prop
  have cd:Continuous (fun z:Steps=>z.1.spread):=by unfold spread;fun_prop
  have ca:=cσ.continuousAt (x:=(a,t))
  have cb:=ce.continuousAt (x:=(a,t))
  have cc:=cd.continuousAt (x:=(a,t))
  unfold Twin.Pair.turn Twin.Pair.atMark
  apply change_contAt continuousAt_const continuousAt_const _ (by rw [Twin.Pair.direct];norm_num)
  apply continuousAt_pi.mpr
  intro i;fin_cases i <;> simp [Twin.Pair.form,twin,incline] <;> fun_prop
theorem Seat.smooth_stop (h:a.Seat t):ContinuousAt (fun z:Steps=>z.1.stop z.2) (a,t):=by
  have hw:a.w≠0:=(one_pos.trans h.hi).ne'
  unfold stop cutTime Sheet.cap skew σ;fun_prop
def Has (u:Steps):=∃h:u.1.Seat u.2,h.line.Works
def Dock (u:Steps) (f:Coeff):=∃h:u.1.Seat u.2,h.line.Chooses f
theorem Has.get (h:Has u):∃f,Dock u f:=by
  obtain ⟨h,he⟩:=h
  obtain ⟨f,hf⟩:=he.chooses
  exact ⟨f,h,hf⟩
theorem Dock.prepend (h:Dock u f) (hg:JoinedIn U g f):Dock u g:=⟨h.choose,h.choose_spec.prepend hg⟩
theorem Dock.unique (h:Dock u f) (k:Dock u g):JoinedIn U f g:=h.choose_spec.unique k.choose_spec
theorem Dock.near (h:Dock u f):∀ᶠ v:Steps in 𝓝 u,v.1.Seat v.2 → Dock v f:=by
  obtain ⟨k,s,hs,he⟩:=h
  have hm:=k.smooth s
  have ht:=k.smooth_stop.eventually_const_lt hs.valid.2
  filter_upwards [ht,hm.eventually he.near,hm.eventually hs.double.near] with v hv hh hD h
  have hi:s∈h.line.interval:=⟨hs.valid.1,hv⟩
  exact ⟨h,s,Route.ok_of_bands hi (hD (h.line.rotor _ hi).base),hh⟩
theorem Dock.transfer (h:Dock u f) {W:Set Steps} (hw:IsPreconnected W) (hh:∀x∈W,Has x)
    (hx:u∈W) (hy:v∈W):Dock v f:=by
  let :PreconnectedSpace W:=Subtype.preconnectedSpace hw
  let r:=fun x:W=>Dock x.val f
  have he:IsLocallyConstant r:=by
    apply (IsLocallyConstant.iff_eventually_eq r).mpr
    intro x
    obtain ⟨g,hg⟩:=(hh x x.2).get
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hg.near] with y hy
    have hv:=hy (hh y y.2).choose
    exact propext ⟨fun hh=>hg.prepend (hh.unique hv),fun hh=>hv.prepend (hh.unique hg)⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨u,hx⟩ ⟨v,hy⟩).mp h
end Sheet
end Chambers.Sct.Inlet
