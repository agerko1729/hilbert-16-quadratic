import WallPulse261
import WallSlide261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall
namespace Params
variable {p:Params} {z:ℝ} {f:Coeff}
theorem Seed.smooth_raw (h:Seed p):DifferentiableAt ℝ raw p:=by
  have hm:=h.smooth_m
  have hr:=h.smooth_r
  have hk:=h.center.ne'
  unfold raw s n i k at *;fun_prop (disch:=assumption)
def approach (p:Params):=deriv (fun t=>raw (p.path t)) 0
def vectorSpeed (p q:Params) (t:ℝ):=t⁻¹ • (raw q-raw p)
theorem Seed.approach_limit (h:Seed p):Tendsto (fun t=>vectorSpeed p (p.path t) t)
    (𝓝[>] (0:ℝ)) (𝓝 p.approach):=by
  have ht:DifferentiableAt ℝ raw (p.path 0):=by rw [path₀];exact h.smooth_raw
  have hu:HasDerivAt (fun t=>raw (p.path t)) p.approach 0:=(ht.comp 0 smooth_path).hasDerivAt
  simpa only [zero_add,path₀,vectorSpeed] using hu.tendsto_slope_zero_right
theorem Seed.drift_at (h:Seed p):drift (p.point z) p.approach 0=p.dpoint z:=by
  have hc:=cdrift.tendsto (p.point z,p.approach,0)
  have ht:=h.approach_limit.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hm:=hc.comp (tendsto_const_nhds.prodMk_nhds ht)
  have hv: (fun t=>drift (p.point z) (vectorSpeed p (p.path t) t) t) =ᶠ[𝓝[>] (0:ℝ)]
    (fun t=>t⁻¹ • ((p.path t).base z-p.base z)):=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hh:=congrArg Prod.fst (goal (p:=p) (q:=p.path t) (z:=z) t (show 0<t from ht).ne')
    change p.base z+t • drift (p.point z) (vectorSpeed p (p.path t) t) t=(p.path t).base z at hh
    rw [←hh,add_sub_cancel_left,inv_smul_smul₀ (show 0<t from ht).ne']
  have hh:=(h.speed_base z).tendsto_slope_zero_right
  simp only [zero_add,path₀] at hh
  exact tendsto_nhds_unique hm (hh.congr' hv.symm)
theorem Track.sweep (h:Track p) (he:Edge f (p.point z)) (hs:p.num<0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ᶠq in 𝓝 (p.path t),Edge f (q.point z):=by
  have h₀:=h.toCore.toSeed
  have ht:Tendsto p.path (𝓝[>] (0:ℝ)) (𝓝 p):=by
    simpa only [path₀] using (p.pathc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hu:pulseGood (p.base z) (drift (p.point z) p.approach 0):=by
    rw [h₀.drift_at];exact h.push he hs
  have hr:=drift_edge (A:=p.point z) (v:=p.approach) (h.stop he) (h₀.signEq.mpr hs) hu
  have hm:=h₀.approach_limit.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [ht.eventually h₀.near,hm.eventually hr.eventually_nhds,self_mem_nhdsWithin] with t hb hw ht
  have hc:ContinuousAt (fun q:Params=>(vectorSpeed p q t,t)) (p.path t):=
    ((hb.smooth_raw.continuousAt.sub (continuousAt_const (y:=raw p))).const_smul t⁻¹).prodMk continuousAt_const
  filter_upwards [hc.tendsto.eventually hw] with q hq
  rw [←goal (p:=p) (q:=q) (z:=z) t (show 0<t from ht).ne']
  exact hq ht
end Params
end Chambers.Sct.Hold.Wall