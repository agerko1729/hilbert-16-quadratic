import JettyArrival261
import JettyStable261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Ascend.Basin.Peak (tail tail_le)
open Vale (Pin Core Above)
variable {a:Patch→Plane}
namespace Arrival
open Crest.Transfer (Input first step advance)
variable (w:Arrival p)
def direction (t:ℝ):Base:=(t,1,1)
def route (v:Patch) (t:ℝ):Patch:=(v.1,v.2-t • direction t)
def transfer (u:Patch×ℝ):Input:=((route u.1 u.2,direction u.2),u.2)
theorem route_start (v:Patch):route v 0=v:=by simp [route]
theorem transfer_start (p:Params):transfer (code p,0)=first p (Vale.raise 1):=by rw [transfer,route_start];rfl
theorem transfer_end (v:Patch×ℝ):step (transfer v)=v.1:=by
  apply Prod.ext
  · change v.1.1+v.2 • 0=v.1.1;simp
  exact sub_add_cancel ..
theorem transfer_cont:Continuous transfer:=by unfold transfer route direction;fun_prop
def Trip (a:Patch→Plane) (v:Patch):Prop:=LeastSide (Basin.form v) ∧ Nonempty (Pair (Basin.form v) (a v))
theorem obstruction {T:ℝ} (ht:0<T)
    (hr:∀ᶠ n in (tail:Filter ℕ),∀ t∈Icc 0 T,Trip a (route (code (w.v n)) t)):False:=by
  have hn:w.chart.A<w.chart.A+T*T:=lt_add_of_pos_right _ (mul_pos ht ht)
  obtain ⟨n,hv,hu⟩:=(hr.and (w.here.snd_nhds.fst_nhds.eventually (Iio_mem_nhds hn))).exists
  let q:=w.v n
  let c (t:ℝ):=route (code q) t
  let F (t:ℝ):=model (Basin.form (c t))
  have hz:F 0=model (w.v n):=by simp [F,c,route_start,q]
  have hf:Continuous F:=by
    change Continuous (fun t:ℝ=>model (fit q (Ascend.base q-t • direction t)))
    exact (fit_cont q).comp (by unfold direction;fun_prop)
  have hh:∀ t∈Icc 0 T,F t∈U:=fun t ht=>(hv t ht).2.some.live
  have hj:JoinedIn U (F 0) (F T):=by
    have hb:=((convex_Icc (0:ℝ) T).isPathConnected ⟨0,le_rfl,ht.le⟩).image' hf.continuousOn
    exact (hb.joinedIn _ (mem_image_of_mem _ ⟨le_rfl,ht.le⟩) _ (mem_image_of_mem _ ⟨ht.le,le_rfl⟩)).mono
      (image_subset_iff.mpr hh)
  rw [hz] at hj
  have hb:=hv T ⟨ht.le,le_rfl⟩
  have hk:=w.bound (Basin.form (c T)) (a (c T)) (w.fixed n).1 (w.fixed n).2 hb.1 ((w.joined n).trans hj) hb.2.some
  change w.chart.A≤(w.v n).A-T*T at hk
  change (w.v n).A<w.chart.A+T*T at hu
  linarith only [hk,hu]
end Arrival
end Chambers.Jetty