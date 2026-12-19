import InletShape261
import InletRegion261

/-! The double-orbit component extends uniquely over
    connected sets supporting reversed crossings. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a b:Sheet}
namespace Valid
variable (h:a.Valid)
include h
theorem narrow (ht:t∈Ioo 0 a.cap):t^2<4*a.Δ:=by
  rw [←h.radius];exact pow_lt_pow_left₀ ht.2 ht.1.le (by decide)
def route:Route where
  F:=a.F
  top:=a.cap
  cont:=a.continuous
  simple:=fun t _=>h.simple t
  center:=fun t _=>h.pos.trans_eq (a.mark t).2.2.symm
  rotor:=fun _ ht=>h.rotor (h.narrow ht)
  trace:=fun t ht=>ht.1.trans_eq (a.mark t).2.1.symm
  good:=fun t _=>(h.range t).sector.infty.1
  lead:=fun t _=>(h.range t).sector.infty.2.2
  one:=fun t _=>(h.range t).sector
  up:=by intro t _ x hx;simpa [spin,peg,wedge,F,vel,hom] using mul_pos hx hx
  polar:=fun _ ht _ hk _ _ hi=>(a.peg_polar (h.narrow ht).le hk hi).1
  compare:=by
    intro t ht s hs K hk hm x hx
    by_cases he:s=t
    · subst s;simp
    have hh:Tall (a.F s) K:=by intro p hp;simpa [F] using a.high hk hm p hp
    have hd:=h.pos.trans_eq (a.mark t).2.2.symm
    have hr:=strict (h.rotor (h.narrow hs)) (periodic_guard (h.rotor (h.narrow ht)) hd hk hm)
      hk hm hd hx hh (a.shift _ _) (sub_ne_zero.mpr he)
    exact ⟨fun hu=>hr.1 (sub_pos.mpr hu),fun hu=>hr.2 (sub_neg.mpr hu)⟩

variable {S:Set Space}
theorem before (hc:IsClosed S) (hp:Limit.Inlet.Expands (a.F a.cap) S)
    (hf:∀ᶠ t in 𝓝 a.cap,h.route.Fits S t) (hn:¬h.route.Works):
    a.cap∉closure h.route.seen:=by
  intro hseen
  obtain ⟨x,hx,hh⟩:=Route.at_boundary (L:=h.route) (h.simple _) (h.range _).sector.infty.1 hc hp hf hn hseen
  let pair:=fun w:ℝ×ℝ=>(a.F w.1,Lift.up (peg w.2))
  have hd:Continuous pair:=(a.continuous.comp continuous_fst).prodMk
    (Lift.continuous_up.comp (continuous_snd.prodMk continuous_const))
  have he:¬Limit.weak (a.F a.cap) (Lift.up (peg x)):=by
    intro hw
    have hz:=(finite_zero hw.2.1.ne' hw.1.2).2
    rw [Lift.affine_up] at hz
    have hv:x=0:=by simpa [F,peg,vel,hom] using congrArg Prod.snd hz
    have hr:=hw.2.2.2
    rw [Lift.affine_up,hv,show peg 0=0 from rfl,(a.mark _).2.1] at hr
    exact h.size.ne' hr
  obtain ⟨z,T,hz,he⟩:=Limit.Inlet.pointed_limit (h.simple _) (h.range _).sector.infty.1 hp hc he
    ((hd.tendsto (a.cap,x)).frequently hh)
  have hm:peg x∈Set.range (affine ∘ z):=⟨0,by rw [comp_apply,he,Lift.affine_up]⟩
  exact h.radius.not_lt (a.peg_polar h.radius.le hz.projects hm).2
theorem supported_of {r:ℝ} (hr:r∈h.route.seen)
    (hh:∀ t∈Icc r a.cap,∃S,IsClosed S ∧ Limit.Inlet.Expands (a.F t) S ∧
      ∀ᶠ s in 𝓝 t,h.route.Fits S s):h.route.Works:=by
  by_contra hn
  have hb:h.route.seen⊆Icc (0:ℝ) a.cap:=by rintro _ ⟨x,K,h⟩;exact ⟨h.ht.1.le,h.ht.2.le⟩
  have hk:=isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hb isClosed_Icc)
  obtain ⟨E,he,hu⟩:=hk.exists_isGreatest ⟨r,subset_closure hr⟩
  have ht:E∈Icc r a.cap:=⟨hu (subset_closure hr),(closure_minimal hb isClosed_Icc he).2⟩
  obtain ⟨S,hc,hp,hh⟩:=hh E ht
  rcases ht.2.eq_or_lt with h₀|h₁
  · subst E;exact h.before hc hp hh hn he
  obtain ⟨x,K,hR⟩:=hr
  exact hn (Route.projection (L:=h.route) ⟨hR.ht.1.trans_le ht.1,h₁⟩ hc hp hh he
    (fun _ hv=>hu (subset_closure hv)))
end Valid
def Supported(a:Sheet):=∃ h:a.Valid,h.route.Works
def Carries(a:Sheet)(f:Coeff):=∃ h:a.Valid,h.route.Chooses f
theorem valid_near (h:a.Valid):∀ᶠ b in 𝓝 a,b.Valid:=by
  unfold Valid at *
  have hq:Continuous q:=by unfold q;fun_prop
  have hu:Continuous u:=by unfold u;fun_prop
  have hv:Continuous v:=by unfold v;fun_prop
  have hw:Continuous w:=by unfold w;fun_prop
  have hC:Continuous C:=by unfold C;fun_prop
  have hd:Continuous Δ:=by unfold Δ;fun_prop
  exact ((hq.tendsto a).eventually (isOpen_Ioo.mem_nhds h.1)).and
    ((hu.continuousAt.eventually_lt hv.continuousAt h.2.1).and
    ((hv.continuousAt.eventually_lt hw.continuousAt h.2.2.1).and
    ((hC.continuousAt.eventually_const_lt h.2.2.2.1).and (hd.continuousAt.eventually_const_lt h.2.2.2.2))))
theorem Carries.near (h:a.Carries f):∀ᶠ b in 𝓝 a,b.Carries f:=by
  obtain ⟨h,t,ht,hf⟩:=h
  have hc:Continuous cap:=by unfold cap Δ q u v w;fun_prop
  have hd:Continuous (fun b:Sheet=>b.F t):=cont.comp (continuous_id.prodMk continuous_const)
  filter_upwards [valid_near h,hc.continuousAt.eventually_const_lt ht.valid.2,
    (hd.tendsto a).eventually hf.near,(hd.tendsto a).eventually ht.double.near] with b hb ht' hh hg
  exact ⟨hb,t,Route.ok_of_bands (L:=hb.route) ⟨ht.valid.1,ht'⟩ (hg (b.mark t).1),hh⟩
theorem Carries.prepend (h:a.Carries f) (hg:JoinedIn U g f):a.Carries g:=⟨h.choose,h.choose_spec.prepend hg⟩
theorem Carries.unique (h:a.Carries f) (k:a.Carries g):JoinedIn U f g:=h.choose_spec.unique k.choose_spec
theorem Supported.choose (h:a.Supported):∃ f,a.Carries f:=by
  obtain ⟨v,h⟩:=h
  obtain ⟨f,hf⟩:=h.chooses
  exact ⟨f,v,hf⟩
theorem Carries.transfer (h:a.Carries f) {W:Set Sheet} (hw:IsPreconnected W)
    (hh:∀ x∈W,x.Supported) (hx:a∈W) (hy:b∈W):b.Carries f:=by
  let :PreconnectedSpace W:=Subtype.preconnectedSpace hw
  let r:=fun x:W=>x.val.Carries f
  have he:IsLocallyConstant r:=by
    apply (IsLocallyConstant.iff_eventually_eq r).mpr
    intro x
    obtain ⟨g,hg⟩:=(hh x x.2).choose
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hg.near] with y hy
    exact propext ⟨fun hh=>hg.prepend (hh.unique hy),fun hh=>hy.prepend (hh.unique hg)⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨a,hx⟩ ⟨b,hy⟩).mp h
end Sheet

end Chambers.Sct.Inlet
