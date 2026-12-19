import MarinaOnce261
import ForceMove261
import RawLineClean261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
open FourCycles Ascend Confinement
open Ascend.Basin.Shove (coeff tilted tippedGap)
variable {y k l r u:ℝ}
open Offset (Raw)
variable {p:Raw}
def swish (p:Raw) (t:ℝ):Raw:={p with B:=p.B+t,j:=p.j+t*p.g}
lemma same_swish (p:Raw) (t:ℝ):coeff p.make t=(swish p t).make:=by
  funext i;fin_cases i <;> simp [swish,coeff,Raw.make]
@[simp] theorem swish0 (p:Raw):swish p 0=p:=by simp [swish]
theorem horizontal (p:Raw):(field p.make).T (1,0)=0:=by
  rw [Tests.spec];exact (Tests.chart p).hor_T
theorem mixed (h:Canopy p m):∀ᶠ t in 𝓝 (0:ℝ),Canopy (swish p t) m:=by
  have hc:Continuous (fun t:ℝ=> (Tests.chart (swish p t)).score):=by
    change Continuous (fun t=>(1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*(p.B+t)^2);fun_prop
  have hb:Continuous (fun t:ℝ=>(swish p t).B):=by unfold swish;fun_prop
  have ht:Continuous (fun t:ℝ=>tr (swish p t).make m):=by simp [tr,swish,Raw.make];fun_prop
  have he:∀ᶠ t in 𝓝 (0:ℝ),0<(swish p t).B → 0<tr (swish p t).make m:=by
    rcases lt_or_gt_of_ne h.mixed with hi|hi
    · filter_upwards [hb.continuousAt.eventually_lt_const ((swish0 p).symm ▸ hi)] with t ht hp
      exact (ht.not_ge hp.le).elim
    filter_upwards [ht.continuousAt.eventually_const_lt ((swish0 p).symm ▸ h.side hi)] with t ht _
    exact ht
  filter_upwards [hc.continuousAt.eventually_const_lt ((swish0 p).symm ▸ h.strict),
    hb.continuousAt.eventually_ne ((swish0 p).symm ▸ h.mixed),he] with t hh hb he
  exact ⟨h.left,h.right,hh,h.green,hb,h.high,he⟩
theorem canopy (h:Canopy p m) (hm:m∈(field p.make).good) (ht:tr p.make m≠0)
    (hb:Curved (field p.make) m):Grid p.make m:=by
  refine ⟨hm,horizontal p,?_,hb,?_⟩
  · intro x hx
    have he:=hm.1
    rw [Tests.spec] at he ⊢
    rw [Perko.Chart.launch_vertical he]
    have hy:=h.high
    positivity
  have hc:Continuous (fun t:ℝ=>tr (swish p t).make m):=by simp [swish,Raw.make,tr];fun_prop
  have hd:Continuous (fun t:ℝ=>det (swish p t).make m):=by simp [swish,Raw.make,det];fun_prop
  have h₀:tr (swish p 0).make m^2<4*det (swish p 0).make m:=by
    rw [swish0,←field_trace,←field_det];exact hm.2
  filter_upwards [mixed h,hc.continuousAt.eventually_ne ((swish0 p).symm ▸ ht),
    (hc.pow 2).continuousAt.eventually_lt (continuous_const.mul hd).continuousAt h₀] with t h ht hd
  have he:=stationary hm.1 t
  rw [tilted,same_swish] at he ⊢
  have hv:m∈(field (swish p t).make).good:=⟨he,by rw [field_trace,field_det];exact hd⟩
  exact (hit_count hv (horizontal _) ((field_trace ..).trans_ne ht)).trans h.ceiling
theorem Grid.clean (w:Grid f m) (h:Tests.Robust f m) (hh:∀ t,(tilted f t).T (1,0)=0):
    Tests.Clean (field f) m:=by
  intro G hs P r hr
  obtain ⟨u,_,hu,he⟩:=launches hr.1 hs
  have hv:=periodic_fixed hr.1 hs w.good.1 w.hor hu (he true)
  have hp:=disk_return hr.1 hs w.good.1 w.hor hu (he true) _ ⟨hu,le_rfl⟩
  have hn:=w.free h ⟨hp,sub_eq_zero.mpr hv⟩ hh
  rw [Rock.D,delta_eq hp w.good.1,sub_ne_zero] at hn
  obtain ⟨Γ,hΓ,hP⟩:=hp.orbit w.good.1 hv
  have hj:launch m (u true)∈Γ∩markRay m:=hΓ.symm ▸ mem_singleton _
  rw [hr.1.eq_of_mem hP.periodic (he true) hj.1] at hr
  rwa [hr.deriv_eq hP]
theorem strict_canopy (h:Canopy p m) (hm:m∈(field p.make).good) (ht:tr p.make m≠0)
    (hb:Curved (field p.make) m) (hr:Tests.Robust p.make m):Tests.Clean (field p.make) m:=
  (canopy h hm ht hb).clean hr (by intro t;rw [tilted,same_swish,horizontal])

end Chambers.Rock.Marina
