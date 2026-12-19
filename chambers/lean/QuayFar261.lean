import QuayPeak261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)

open Limit
open Sct.Jump (roof closed_roof)
open Sct.Jump.Shoal.Keel (long fixed_up)
variable {ι : Type*} {l : Ultrafilter ι} {H:ι→Coeff} {T:ι→ℝ} {Z:ι→ℝ→Space}
theorem remote (k:Peak v a) (hf:Tendsto H l (𝓝 (F v))) (ht:Tendsto T l atTop)
    (hz:∀ᶠ i in (l:Filter ι),ClosedOrbit (H i) (Z i) (T i) ∧ ∀ t,Z i t∈Sct.Jump.roof)
    (he:Tendsto (fun i=>Z i 0) l (𝓝 (Lift.up (launch (a v) x)))):¬(x=0 ∨ Hit a v x):=by
  obtain ⟨w,hw,hl⟩:=Solution.extract (hz.mono fun _ h=>h.1.toTrajectory.solution) hf
  have h₀:w 0=Lift.up (launch (a v) x):=tendsto_nhds_unique (hl 0) he
  have hh:limitWithin l H T roof w:=⟨Z,hz,hl⟩
  have hg:=upper (S:=roof) k.room.simple k.room.inf
  obtain ⟨b,hb,hB⟩:=(hh.toOrbit.ends hf ht hg.finite).2
  rintro (rfl|hx)
  · have he:w 0=Lift.up (a v):=by simpa [launch,show ((0,0):Plane)=0 from rfl] using h₀
    have hk:=hw.const_of_zero (s:=0) (he.symm ▸ fixed_up ((Ascend.evalu ..).symm.trans k.eval))
    have hr:Tendsto w atTop (𝓝 (Lift.up (a v))):=by rw [hk,he];exact tendsto_const_nhds
    have hs:=hh.knot hg (negative_upper k.room.simple k.room.inf) closed_roof hf ht hb hB
    rw [tendsto_nhds_unique hB hr] at hs
    have hd:=(hs.2.2.resolve_right (fun e=>(Wheel.up_pos (a v)).ne' e.1)).2
    rw [Lift.affine_up] at hd
    exact (k.pos.trans_eq (Ascend.determinant ..)).not_gt hd
  obtain ⟨y,S,hy,he⟩:=Lift.of_periodic (f:=F v) hx.periodic
  obtain ⟨t,ht⟩:=he.symm.subset (mem_image_of_mem Lift.up hx.launch_mem)
  have heq:=hw.unique (hy.toTrajectory.solution.shift t) (s:=0) (by simpa using h₀.trans ht.symm)
  have hc:IsClosed (range y):=by rw [he];exact ((Rotation.compact_orbit hx.periodic).image Lift.continuous_up).isClosed
  have hd:∀ᶠ t in atTop,w t∈range y:=by rw [heq];exact Eventually.of_forall fun _=>mem_range_self _
  obtain ⟨u,hu⟩:=hc.mem_of_tendsto hB hd
  exact hy.toTrajectory.moving u (hu.symm ▸ hb.2)

theorem away (k:Peak v a) (hm:Sct.Jump.Crest v m) (hx:x=0 ∨ returns a v x):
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
  have hf:=k.works.tendsto.comp hw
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
theorem far (k:Peak v a) (hm:Sct.Jump.Crest v m) (hr:Shelf a v x):
    ∃ P∈𝓝 m,∀ᶠ w in 𝓝 v,∀ y∈P,∀ s,Visits a w y s → x<s:=by
  have h:∀ᶠ z in 𝓝 (v,m),∀ s∈Icc 0 x,¬Visits a z.1 z.2 s:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    exact away k hm (hs.1.eq_or_lt.imp Eq.symm (fun hh=>hr s ⟨hh,hs.2⟩))
  obtain ⟨W,hW,P,hP,h⟩:=mem_nhds_prod_iff.mp h
  exact ⟨P,hP,show ∀ᶠ w in 𝓝 v,∀ y∈P,∀ s,Visits a w y s → x<s from
    Filter.mem_of_superset hW (fun w hw y hy s he=>lt_of_not_ge fun hs=>
      h (show (w,y)∈W ×ˢ P from ⟨hw,hy⟩) s ⟨he.choose.ray.pos.le,hs⟩ he)⟩

end Chambers.Quay
