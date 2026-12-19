import WakeShore261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Chambers.Affine
open Inlet.Rectangle (M direct)
def clear (p:Params):=p.A<Fade.start p.q ∨ p.β<(1+p.A)*125*p.k*p.θ/32
def convert (a:Sheet) (w:Site→Plane) (v:Site):Coeff:=
  change (M a.P a.data.A) (-act (M a.P a.data.A) (w v)) (a.P • F v)
theorem straighten (h:a.Side):Pushes (M a.P a.data.A) (1,-1) (a.P • Bautin.model a.data) (a.F 0):=by
  have hp:=h.good.leading
  have hb:=h.bp
  apply Binest.push_vel (direct hp (Gauge.mode h).1).ne'
  intro m
  ext <;> simp [act,M,Sheet.F,Bautin.model,Sheet.data,vel,hom,show 1+2*a.q=a.P from rfl] <;> field_simp <;> unfold Sheet.P <;> ring
theorem center (h:a.Side) (hh:a.data=decode v) (k:Peak v w):convert a w v=a.F 0:=by
  have hp:=h.good.leading
  have hb:=h.bp
  have hw: -act (M a.P a.data.A) (w v)=(1,-1):=by
    rw [(focus k (hh ▸ Gauge.root h)).1,←hh]
    ext <;> simp [act,M,Focus.mark,Params.t,Sheet.data,show 1+2*a.q=a.P from rfl] <;> field_simp
  unfold convert F;rw [hw,←hh]
  exact (change_spec _ _ _ (direct hp (Gauge.mode h).1).ne').unique (straighten h)
theorem bear (h:a.Side) (hh:a.data=decode v) (k:Peak v w) (he:See (reverse f) v):
    Sheet.Bowing.approach a f:=by
  have hp:=h.good.leading
  have hu:=direct hp (Gauge.mode h).1
  have hc:ContinuousAt (fun v=> -act (M a.P a.data.A) (w v)) v:=by
    have hs:=k.smooth.continuousAt
    unfold act;fun_prop
  have hi:ContinuousAt (convert a w) v:=change_contAt continuousAt_const hc ((continuousAt_const (y:=a.P)).smul (works k.q)) hu.ne'
  have hv: Tendsto (fun v=>reverse (convert a w v)) (𝓝 v) (𝓝 a.ash):=by
    change Tendsto _ _ (𝓝 (reverse (a.F 0)))
    rw [←center h hh k]
    exact reverse_cont.continuousAt.comp hi
  apply hv.frequently
  refine (he.and_eventually k.place).mono ?_
  rintro z ⟨⟨hz,hj⟩,hk⟩
  have hl:=hk hz hj.target_mem
  have hr:Pushes _ _ (a.P • F z) (convert a w z):=change_spec _ _ _ hu.ne'
  have ht:=hj.trans (joined_scale hj.target_mem hp)
  have hx:=reverse_joins (ht.trans (hr.joined hu ht.target_mem))
  rw [reverse_twice] at hx
  have hy:=hr.forward (w z)
  have hs:vel (a.P • F z) (w z)=0:=by
    rw [vel,smul_hom,←vel,hl.solve.self_of_nhds,smul_zero]
  have hm:tr (F z) (w z)<0:=(Ascend.trace ..).symm.trans_lt (hl.toPeak.tr_neg hl.strong)
  have ha:tr (convert a w z) 0<0:=by
    simpa only [add_neg_cancel,smul_tr] using ((hr.eigenvalues (w z)).1.trans_lt
      (by rw [smul_tr];exact mul_neg_of_pos_of_neg hp hm))
  refine ⟨⟨(Hold.reverse_base _).mpr ?_,by rw [reverse_tr];exact neg_pos.mpr ha⟩,hx⟩
  simpa only [add_neg_cancel,hs,act_zero] using hy
theorem dusk (h:Shore v) (he:See (reverse f) v) (hh:0<Fade.score (decode v)) (hc:clear (decode v)):Sheet.Dusk f:=by
  obtain ⟨a,ha,hs,hv⟩:=Form.sheet h
  obtain ⟨w,k⟩:=h.toWater.peak
  have hb:Sheet.Bow.aboard a:=by
    rw [←hv] at hh hc
    refine ⟨ha,hs,(Gauge.positive ha (Gauge.back ha hs)).mp hh,?_⟩
    right
    rcases hc with hg|hg
    · exact .inl ((div_lt_div_iff_of_pos_right ha.good.leading).mp hg)
    exact .inr ((Sheet.Bow.ratio ha).mpr hg)
  obtain ⟨g,hg⟩:=hb.warm.ashore.2
  obtain ⟨l,⟨hl,hj⟩,hk⟩:=((bear ha hv k he).and_eventually hg).exists
  have hu:=hj.trans (hk hl hj.target_mem).symm
  have hm:Sheet.Bow.reached f:=⟨a,hb,hg.mono (fun _ he hp hq=>hu.trans (he hp hq))⟩
  exact hm.dusk
end Chambers.Sct.Jump.Shoal.Wake
