import InletReverse261

/-! Closure of right-repelling returns over the inner
    region with negative active trace. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
def slope (z:Base):=fderiv ℝ D z (0,1)
theorem slope_prop (h:Root f x) (he:vel f 0=0):
    ContinuousAt slope (f,x) ∧ deriv (FourCycles.Confinement.delta (field f) 0) x=slope (f,x):=by
  have ha:=(regular h.1 he).1
  refine ⟨ha.fderiv.continuousAt.clm_apply continuousAt_const,?_⟩
  exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x f).prodMk (hasDerivAt_id' x))).deriv
end Hit
namespace Sheet
variable {a:Sheet} {u:Steps} {L:ℝ}
def Cool (z:Steps):=z.1.Valid ∧ z.1.Inner ∧ 0<z.2 ∧ z.1.Falling z.2
def Cold (z:Steps):=z.2^2<4*z.1.Δ ∧ ∃x,Hit.Red (out z) x
def Frigid (L:ℝ):Set Steps:={z|Cool z ∧ z.2^2<4*z.1.Δ ∧ ∃x,L≤x ∧ Hit.Red (out z) x}
theorem Valid.ins (h:a.Valid) (ht:0<t) (hh:t^2<4*a.Δ):t∈h.route.interval:=by
  change t∈Ioo 0 a.cap
  rw [←h.radius] at hh
  exact ⟨ht,by nlinarith only [h.size,ht,hh]⟩
theorem Cold.frigid (h:Cold u) (k:Cool u):u∈Frigid 0:=
  ⟨k,h.1,_,h.2.choose_spec.1.radius.le,h.2.choose_spec⟩
theorem Falling.arrives (hh:a.Falling t) (v:a.Valid) (k:a.Inner) (ht:t=0 → 0<L)
    (hc:(a,t)∈closure (Frigid L)):t^2<4*a.Δ ∧ ∃x,Hit.Root (a.F t) x ∧
    0≤Hit.slope (a.F t,x) ∧ (0<t → Hit.Red (a.F t) x):=by
  obtain ⟨i,h,hj⟩:=hh.passive v k
  obtain ⟨S,hS,hi,hc'⟩:=h.shield k v
  have he:Limit.Inlet.Expands (-a.F t) S:=v.contracts (fun p he hd hm=>hj p he hd (fun he=>hi (he ▸ hm)))
  obtain ⟨l,hl,hm⟩:=closure_filter hc
  have hf:Tendsto out l (𝓝 (a.F t)):=(cout.tendsto _).mono_left hl
  have hw:t^2≤4*a.Δ:=(isClosed_le (show Continuous (fun v:Steps=>v.2^2) by fun_prop)
    (show Continuous (fun v:Steps=>4*v.1.Δ) by fun_prop)).mem_of_tendsto (tendsto_id.mono_left hl)
      (hm.mono fun _ h=>h.2.1.le)
  have hp:∀ᶠ z in (l:Filter Steps),∃r,Hit.Red (out z) r ∧ L≤r ∧ Limit.AffineLocal.Stays (-out z) S (peg r):=by
    filter_upwards [hm,hc'.filter_mono hl] with z hz he
    obtain ⟨x,hx,h'⟩:=hz.2.2
    exact ⟨x,h',hx,Hit.Red.bound h' hz.2.1.le (he hz.1.2.1)⟩
  obtain ⟨r,hp⟩:=hp.choice
  have hs:=v.simple t
  have hi:=(v.range t).sector.infty.1
  have hi':=Node.neg_infinity hi
  obtain ⟨m,hm',hG⟩:=Limit.AffineLocal.held hS hf.neg (Limit.Inlet.localized (Wheel.simple_rev hs) hi')
    (by rw [neg_neg];exact Limit.Inlet.localized hs hi) hi' he (hp.mono fun _ h=>h.2.2)
  have hr:Tendsto r l (𝓝 m.1):=hm'.fst_nhds
  have he:peg m.1=m:=Prod.ext rfl (tendsto_nhds_unique tendsto_const_nhds hm'.snd_nhds)
  rcases hG with ⟨heq,htr⟩|⟨G,hG,hi⟩
  · rw [Node.neg_vel,neg_eq_zero] at heq
    have hz:m.1=0:=by rw [←he] at heq;simpa [Sheet.F,vel,hom,peg] using congrArg Prod.snd heq
    have hu:m=0:=by rw [←he,hz];rfl
    rw [hu,Node.neg_tr,neg_eq_zero,(a.mark _).2.1] at htr
    exact ((ht htr).not_ge ((ge_of_tendsto hr (hp.mono fun _ h=>h.2.1)).trans_eq hz)).elim
  have hG:=neg_periodic hG
  have hx:0≤m.1:=ge_of_tendsto hr (hp.mono fun _ ht=>ht.1.1.radius.le)
  have hx':0<m.1:=by
    rcases hx.eq_or_lt with hx|hx
    swap;exact hx
    obtain ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩:=hG
    obtain ⟨u,hu⟩:=hi
    have hv:=(show FourCycles.Loop _ from ⟨z,hz,hn,T,hT,hper⟩).regular u
    exfalso;apply hv
    change (field (a.F t)).eval (z u)=0
    rw [hu,←he,←hx,field_eval];exact (a.mark _).1
  have hv:=(a.peg_polar hw hG (he.symm ▸ hi)).2
  have hx:=(Hit.periodic hw hx' hG (he.symm ▸ hi)).1
  refine ⟨hv,_,hx,?_,fun ht=>hx.red v (v.ins ht hv) (tendsto_id.mono_left hl) hr ?_⟩
  · apply ge_of_tendsto ((Hit.slope_prop hx (a.mark _).1).1.tendsto.comp (hf.prodMk_nhds hr))
    filter_upwards [hp] with z hz
    exact hz.1.up.trans_eq (Hit.slope_prop hz.1.1 (z.1.mark _).1).2
  filter_upwards [hp,hm] with z hz hg
  exact ⟨hg.1.1,hg.1.1.ins hg.1.2.2.1 hg.2.1,hz.1⟩
theorem Cool.closed (h:Cool u) (hc:u∈closure (Frigid 0)):Cold u:=by
  obtain ⟨hw,x,_,_,hh⟩:=h.2.2.2.arrives h.1 h.2.1 (fun e=>(h.2.2.1.ne' e).elim) hc
  exact ⟨hw,x,hh h.2.2.1⟩
end Sheet
end Chambers.Sct.Inlet
