import HoldDiffer261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
open Chambers.Affine
variable (p:Params) (z:ℝ)
def dpoint:=deriv (fun t=>(p.path t).base z) 0
def dg:=deriv (fun t=>(p.path t).g) 0
def daxis:=deriv (fun t=>(p.path t).axis) 0
def row (x:Plane):=act p.daxis x
namespace Seed
variable {p} (h:Seed p)
include h
theorem near:∀ᶠ q in 𝓝 p,Seed q:=by
  have ha:Continuous (fun p:Params=>p.k*p.v):=by unfold k v;fun_prop
  have hb:Continuous b:=by unfold b;fun_prop
  have hi:Continuous i:=by unfold i k;fun_prop
  filter_upwards [ha.continuousAt.eventually_const_lt h.side,hb.continuousAt.eventually_const_lt h.pos,
    hi.continuousAt.eventually_const_lt h.center] with q ha hb hc
  exact ⟨ha,hb,hc⟩
theorem grad: DifferentiableAt ℝ g p:=by
  have ht:p.det0≠0:=(mul_pos h.side h.pos).ne'
  unfold g det0 k v b at *;fun_prop (disch:=assumption)
theorem smooth_m:DifferentiableAt ℝ m p:=by
  have hg:=h.grad
  have he:=h.gt.ne'
  change DifferentiableAt ℝ (fun p:Params=>p.1/p.g) p
  fun_prop (disch:=assumption)
theorem smooth_r:DifferentiableAt ℝ r p:=by
  have ht:=h.smooth_m
  have hk:=h.center.ne'
  unfold r Z v b i k at *;fun_prop (disch:=assumption)
theorem smooth_b:DifferentiableAt ℝ (fun p:Params=>p.base z) p:=by
  have hm:=h.smooth_m
  have hr:=h.smooth_r
  have hk:=h.center.ne'
  unfold base form s n i k at *;fun_prop (disch:=assumption)
theorem smooth_A:DifferentiableAt ℝ axis p:=by
  have hg:=h.grad
  have hm:=h.smooth_m
  have hk:=h.center.ne'
  unfold axis l u n i k at *;fun_prop (disch:=assumption)
omit h in
theorem smooth_path:DifferentiableAt ℝ p.path 0:=by unfold path ramp;fun_prop
theorem speed_base:HasDerivAt (fun t=>(p.path t).base z) (p.dpoint z) 0:=
by
  have ht:DifferentiableAt ℝ (fun q:Params=>q.base z) (p.path 0):=by rw [path₀];exact (h.smooth_b z)
  exact (ht.comp 0 smooth_path).hasDerivAt
theorem speed_frame:HasDerivAt (fun t=>(p.path t).axis) p.daxis 0:=
by
  have ht:DifferentiableAt ℝ axis (p.path 0):=by rw [path₀];exact h.smooth_A
  exact (ht.comp 0 smooth_path).hasDerivAt
theorem speed_g:HasDerivAt (fun t=>(p.path t).g) p.dg 0:=
by
  have ht:DifferentiableAt ℝ g (p.path 0):=by rw [path₀];exact h.grad
  exact (ht.comp 0 smooth_path).hasDerivAt
theorem space (x V:Plane):p.lin (p.frame x) (p.frame V)=p.g • p.frame (Glide.DF (p.base z) x V):=by
  have ht:=Flux.ray_deriv x V 0
  have ha:=p.diff_F (act_diff p.axis ht)
  have hb:=(act_diff p.axis (Glide.F_diff (p.base z) ht)).const_smul p.g
  have hc:(fun t=>p.F (act p.axis (Flux.ray x V t))) =ᶠ[𝓝 (0:ℝ)]
    (fun t=>p.g • act p.axis (Glide.F (p.base z) (Flux.ray x V t))):=by
    filter_upwards [] with t
    rw [←Glide.force];exact h.canon z _
  simpa [frame,Flux.ray] using ha.unique (hb.congr_of_eventuallyEq hc)
end Seed
theorem Track.move {p:Params} (h:Track p) (x:Plane):
    p.lin (p.frame x) (p.row x)+p.G (p.frame x)=
    p.g • (p.row (vel (p.base z).W x)+p.frame (Cut.changeAt (p.dpoint z) x))+
    p.dg • p.frame (vel (p.base z).W x):=by
  have hs:=h.toCore.toSeed
  have hm:=act_moving hs.speed_frame (hasDerivAt_const (0:ℝ) x)
  have hh:=change_F h.dd Track.dM h.dN hm
  have hv:=hs.speed_g.smul (act_moving hs.speed_frame (vel_diff (hs.speed_base z) x))
  have ht:Tendsto p.path (𝓝 0) (𝓝 p):=by simpa only [path₀] using p.pathc.tendsto 0
  have he:(fun t=>(p.path t).F ((p.path t).frame x)) =ᶠ[𝓝 (0:ℝ)]
      (fun t=>(p.path t).g • (p.path t).frame (vel ((p.path t).base z).W x)):=by
    filter_upwards [ht.eventually hs.near] with t ht
    exact ht.canon z _
  simpa only [path₀,act_zero,add_zero,frame,row,G,tang] using hh.unique (hv.congr_of_eventuallyEq he)
end Chambers.Sct.Hold.Wall.Params