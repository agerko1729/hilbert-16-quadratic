import KeelLong261

/-! All launches in a common return interval are
    separated from the incoming saddle turns. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
def Visits (a:Site→Plane) (v:Site) (m:Plane) (x:ℝ):=∃ h:Hit a v x,m∈range h.L.z
theorem Visits.lifted (h:Visits a v m x):∃ Z W T,ClosedOrbit (F v) Z T ∧ Z 0=Lift.up m ∧
    ClosedOrbit (F v) W T ∧ W 0=Lift.up (launch (a v) x) ∧ ∀ t,W t∈roof:=by
  obtain ⟨k,hm⟩:=h
  obtain ⟨z,T,hz,he⟩:=Lift.of_periodic (f:=F v) k.periodic
  obtain ⟨s,hs⟩:=he.symm.subset (mem_image_of_mem Lift.up hm)
  obtain ⟨t,ht⟩:=he.symm.subset (mem_image_of_mem Lift.up k.launch_mem)
  refine ⟨_,_,_,hz.shift s,by simpa using hs,hz.shift t,by simpa using ht,?_⟩
  exact fun i=>Bautin.Sky.upper_lift k.upper (he.subset (mem_range_self (i+t)))

theorem away (k:Peak v a) (hm:Crest v m) (hx:x=0 ∨ returns a v x):
    ∀ᶠ w in 𝓝 ((v,m),x),¬Visits a w.1.1 w.1.2 w.2:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro he
  have hw:Tendsto (fun w:(Site×Plane)×ℝ=>w.1.1) l (𝓝 v):=continuousAt_fst.fst.tendsto.mono_left hl
  have hu:Tendsto (fun w:(Site×Plane)×ℝ=>w.1.2) l (𝓝 m):=continuousAt_fst.snd.tendsto.mono_left hl
  have hr:Tendsto (fun w:(Site×Plane)×ℝ=>w.2) l (𝓝 x):=continuousAt_snd.tendsto.mono_left hl
  obtain ⟨Z,hZ⟩:=(he.mono fun _ h=>h.lifted).choice
  obtain ⟨W,hW⟩:=hZ.choice
  obtain ⟨T,hT⟩:=hW.choice
  have hf:=(works k.q).tendsto.comp hw
  have ht:Tendsto T l atTop:=long hm hf (hT.mono fun _ h=>h.1)
    (((Lift.continuous_up.tendsto _).comp hu).congr' (hT.mono fun _ h=>h.2.1.symm))
  have ha:Tendsto (fun w:(Site×Plane)×ℝ=>launch (a w.1.1) w.2) l (𝓝 (launch (a v) x)):=
    (k.smooth.continuousAt.tendsto.comp hw).add (hr.prodMk_nhds tendsto_const_nhds)
  have hp:Tendsto (fun i=>W i 0) l (𝓝 (Lift.up (launch (a v) x))):=
    ((Lift.continuous_up.tendsto _).comp ha).congr' (hT.mono fun _ h=>h.2.2.2.1.symm)
  apply remote k hf ht (hT.mono fun _ h=>⟨h.2.2.1,h.2.2.2.2⟩) hp
  rcases hx with h|h
  · exact .inl h
  have hh:D a (x,v)=0:=tendsto_nhds_unique ((k.at_ray h).1.continuousAt.tendsto.comp (hr.prodMk_nhds hw))
    (tendsto_const_nhds.congr' (he.mono fun _ h=>(sub_eq_zero.mpr h.choose.fix).symm))
  exact .inr ⟨k.eval,k.height,h,sub_eq_zero.mp hh⟩
def Shelf (a:Site→Plane) (v:Site) (r:ℝ):=∀ t∈Ioc 0 r,returns a v t
theorem far (k:Peak v a) (hm:Crest v m) (hr:Shelf a v x):
    ∃ P∈𝓝 m,∀ᶠ w in 𝓝 v,∀ y∈P,∀ s,Visits a w y s → x<s:=by
  have h:∀ᶠ z in 𝓝 (v,m),∀ s∈Icc 0 x,¬Visits a z.1 z.2 s:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    exact away k hm (hs.1.eq_or_lt.imp Eq.symm (fun hh=>hr s ⟨hh,hs.2⟩))
  obtain ⟨W,hW,P,hP,h⟩:=mem_nhds_prod_iff.mp h
  exact ⟨P,hP,show ∀ᶠ w in 𝓝 v,∀ y∈P,∀ s,Visits a w y s → x<s from
    Filter.mem_of_superset hW (fun w hw y hy s he=>lt_of_not_ge fun hs=>
      h (show (w,y)∈W ×ˢ P from ⟨hw,hy⟩) s ⟨he.choose.ray.pos.le,hs⟩ he)⟩
end Chambers.Sct.Jump.Shoal.Keel