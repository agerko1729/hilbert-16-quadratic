import CrestGap261
import CrestSection261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}

open Ascend.Basin.Vale (Core)
variable {y:ℝ}
theorem exclude (hp:p.saddleRange) (hm:m∈p.field.good) (hy:0<m.2) (hj:Core p m J) (hu:y∈Icc 0 J):
    ∀ᶠ w:Chart×Plane in 𝓝 ((code p,m),launch 0 y), ∀ r≥J,∀ h:Cross (form w.1.1) w.1.2 r,
      w.2∉ringSet h:=by
  rcases hu.1.eq_or_lt with he|he
  · subst y
    obtain ⟨a,ha,h₁⟩:=away hm.1 (FourCycles.good_det hm) hj.1
    have hk:ContinuousAt (fun w:Chart×Plane=>euclid w.2) ((code p,m),launch 0 0):=by unfold euclid;fun_prop
    have ha':euclid (launch 0 0)<a:=by simpa [euclid,launch] using ha
    filter_upwards [continuousAt_fst.eventually h₁,hk.eventually_lt_const ha'] with w hw he r hr h hv
    exact he.not_ge (hw r hr h _ hv)
  obtain ⟨H,hH,h₁⟩:=gap hp hm.1 hj
  have hv:0<(vel (central p m) (launch 0 y)).2:=by
    rw [←field_eval,←launch_shift m y,centered hm.1];exact Lag.updraft hm.1 hy _ he
  have ht:=passage hv (by simp [launch]) (J:=H) (by simpa [launch] using And.intro he (hu.2.trans_lt hH))
  have hd:ContinuousAt (fun w:Chart×Plane=>(mid w.1,w.2)) ((code p,m),launch 0 y):=
    (mid_cont.comp continuous_fst).continuousAt.prodMk continuousAt_snd
  filter_upwards [continuousAt_fst.eventually h₁,hd.eventually ht] with w hw he r hr h hv
  obtain ⟨t,u,hu,hg⟩:=he
  have hk:launch 0 u∈ringSet h:=hg ▸ travels (ring_data h).1 hv t
  have hh:=hw r hr h
  rw [same h hu.1 hk] at hh
  exact hh.not_ge hu.2.le

theorem inside (hp:p.saddleRange) (hm:m∈p.field.good) (hy:0<m.2) (hj:Core p m J) (hu:y∈Icc 0 J):
    ∀ᶠ w:Chart×Plane in 𝓝 ((code p,m),launch 0 y), ∀ r≥J,∀ h:Cross (form w.1.1) w.1.2 r,
      w.2∈inner (ringSet h):=by
  have hl:∀ᶠ w:Chart×Plane in 𝓝 ((code p,m),launch 0 y), ∀ u∈Icc (0:ℝ) 1,∀ r≥J,
      ∀ h:Cross (form w.1.1) w.1.2 r, u • w.2∉ringSet h:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u he
    have hw:u*y∈Icc 0 J:=⟨mul_nonneg he.1 hu.1,(mul_le_of_le_one_left hu.1 he.2).trans hu.2⟩
    have hc:ContinuousAt (fun w:(Chart×Plane)×ℝ=>(w.1.1,w.2 • w.1.2)) (((code p,m),launch 0 y),u):=by fun_prop
    have hg:=exclude hp hm hy hj hw
    rw [show launch 0 (u*y)=u • launch 0 y by simp [launch]] at hg
    exact hc.eventually hg
  exact hl.mono fun _ ht r hr h u he=>ht u he r hr h

theorem rail {X:Type*} [TopologicalSpace X] (a:X) (v:X→Chart) (R:X×Plane→Plane)
    (hv:Tendsto v (𝓝 a) (𝓝 (code p,m))) (hs:∀ x,Tendsto R (𝓝 (a,x)) (𝓝 x))
    (hp:p.saddleRange) (hm:m∈p.field.good) (hy:0<m.2) (hj:Core p m J):
    ∀ᶠ z in 𝓝 a,∀ t∈Icc 0 J,∀ r≥J,∀ h:Cross (form (v z).1) (v z).2 r,
      R (z,launch 0 t)∈inner (ringSet h):=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hu
  have hc:ContinuousAt (fun u:X×ℝ=>(u.1,launch 0 u.2)) (a,y):=by unfold launch;fun_prop
  have ht:= (hs (launch 0 y)).comp hc.tendsto
  have hw:Tendsto (fun u:X×ℝ=>v u.1) (𝓝 (a,y)) (𝓝 (code p,m)):=hv.comp continuousAt_fst.tendsto
  exact (hw.prodMk_nhds ht).eventually (inside hp hm hy hj hu)
end Chambers.Crest