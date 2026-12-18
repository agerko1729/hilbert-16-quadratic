import StrandJet261
import SctJumpSpread261

/-! Transfer the variational row at the
    bottom of the orbit to its moving ray.
    The factor is strictly positive. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open ChamberTimeIntegral (orbit clock clock_cont)
open ChamberEndpointVariation (inner outer)
namespace Period
variable {p:Params} {Γ:Orbit} {c:ChamberRight.Homoclinic p} {P:ℝ→ℝ} {r₀ s T:ℝ}
  {u:ChamberLoopGeometry.Data Γ c} {X:Column}
open Confinement
variable {M:ℝ→Plane} {x:ℝ}

theorem ending {z:ℝ→Plane} {S:Set ℝ} {b:ℝ} (g:Family p z X S) {e:ℝ→ℝ}
    (hs:e 0=b) (hd:DifferentiableAt ℝ e 0) (hb:b∈S):
    HasDerivAt (fun t=>g.f (t,e t)) (g.column b+deriv e 0 • p.field.eval (z b)) 0:=by
  have h:=((g.smooth b hb).differentiableAt (by norm_num)).hasFDerivAt
  have hv:=h.comp_hasDerivAt b ((hasDerivAt_const b (0:ℝ)).prodMk (hasDerivAt_id b))
  have he:fderiv ℝ g.f (0,b) (0,1)=p.field.eval (z b):=by
    have hh:=hv.unique (g.ode b hb).self_of_nhds
    simpa only [ChamberEndpointVariation.move_zero,g.same b hb] using hh
  have hk:=h.comp_hasDerivAt_of_eq (0:ℝ) ((hasDerivAt_id (0:ℝ)).prodMk hd.hasDerivAt)
    (show ((0,b):Plane)=(0,e 0) by rw [hs])
  rw [show (1,deriv e 0)=((1,0):Plane)+deriv e 0 • ((0,1):Plane) by simp,map_add,map_smul,he] at hk
  exact hk

theorem Motion.derivative (h:Motion u M X s T x) {b:ℝ}
    (ht:HasDerivAt (radius p M X x) b 0) (hr:ReturnAt p.field Γ P r₀) (hn:deriv P r₀=1):
    orbit u X=weight u s*(b*(p.field.eval (u.L.z s)).2):=by
  have hl:s≤s+T:=by rw [h.duration];exact le_add_of_nonneg_right (sub_nonneg.mpr (u.d.ab.trans u.d.bc).le)
  have he:=ending h.g h.same h.regular (right_mem_Icc.mpr hl)
  have hi:=ending h.g (e:=fun _=>s) rfl (differentiableAt_const s) (left_mem_Icc.mpr hl)
  rw [deriv_const,zero_smul,add_zero] at hi
  have hk:=(he.fun_sub hi).unique ((ht.prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))).congr_of_eventuallyEq h.difference)
  have hh:u.L.z (s+T)=u.L.z s:=by rw [h.duration];exact u.d.periodic s
  rw [hh] at hk
  have ha:h.g.column (s+T)-h.g.column s=(b,0)-deriv h.time 0 • p.field.eval (u.L.z s):=by rw [←hk];abel
  rw [integral h.g h.duration hr hn,ha]
  simp only [ChamberTimeIntegral.det,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

variable {v:Site} {a:Site→Plane}
theorem rate (k:Peak v a) (hh:Hit a v x) (X:Column) :
    HasDerivAt (radius (decode v) (a ∘ walk v X) X x) (Ascend.Motion.col (D a) (0,vector X) (x,v)) 0:=by
  have hd:=(hasDerivAt_const (0:ℝ) x).prodMk (walk_deriv v X)
  have he:=(k.at_hit hh).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  apply he.congr_of_eventuallyEq
  filter_upwards [] with t
  change Confinement.delta (move (decode v) X t).field _ _=Confinement.delta (decode (walk v X t)).field _ _
  rw [walk_eq];rfl

theorem transfer {c:Knot v} (u:ChamberLoopGeometry.Data Γ c) (k:Peak v a)
    (hh:Hit a v x) (hs:launch (a v) x∈Γ) (hr:ReturnAt (decode v).field Γ P r₀) (hn:deriv P r₀=1)
    (he:0 < inner u X):0<Ascend.Motion.col (D a) (0,vector X) (x,v):=by
  obtain ⟨s,hs⟩:=u.same.symm ▸ hs
  let m:=a ∘ walk v X
  have hz:m 0=a v:=by simp [m]
  have hc:ContDiffAt ℝ 2 (walk v X) 0:=by unfold walk;fun_prop
  have hd:ContDiffAt ℝ 2 m 0:=by
    have ha:AnalyticAt ℝ a (walk v X 0):=by simpa using k.smooth
    exact ha.contDiffAt.comp 0 hc
  obtain ⟨T,⟨b⟩⟩:=build (u:=u) (s:=s) (M:=m) (x:=x) (by rwa [hz]) hd
    (by rw [hz];exact k.eval) (by rw [hz];exact hh.ray) (by rw [hz];exact hh.fix) X
  have hv:0<orbit u X:=(div_pos_iff_of_pos_right u.d.bottom).mp he
  rw [b.derivative (rate k hh X) hr hn,hs] at hv
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hv (Real.exp_pos _).le)
    (Variation.launch_positive k.eval k.height hh.ray.pos).le
end Period
end Chambers.Sct.Jump.Wire