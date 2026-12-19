import CornersRaw261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Corners
open Chambers.Affine
variable {f:Coeff} {m z:Plane} {G:Set Plane}
open Offset (Raw)
open Ascend (alternate_raw rawOf spec_raw score_down)
variable {n:ℕ}
variable {p:Raw}

structure Strict (n:ℕ) (p:Raw) (m:Plane) extends Found n p m where
  sharp:0<(Tests.chart p).score
  mixed:p.N≠0

def shift (m:Plane) (t:ℝ):Plane:=(m.1+t,m.2)
def push (p:Raw) (m:Plane) (t:ℝ):Raw:=
  let x:=m.1+t
  let y:=m.2
  {p with
    B:=p.B+t^2
    C:=p.C+t
    g:= -x*y
    j:= -(p.q*x^2+(p.d+(p.B+t^2)*y)*x+(p.C+t)*y^2+p.e*y)}
theorem pushed (p:Raw) (m:Plane) (t:ℝ):vel (push p m t).make (shift m t)=0:=by
  ext <;>simp [vel,hom,Raw.make,shift,push] <;>ring
theorem restore (hz:vel p.make m=0):push p m 0=p:=by
  have he:=congrArg Prod.fst hz
  have hj:=congrArg Prod.snd hz
  simp [vel,hom,Raw.make] at he hj
  have he': -(p.q*m.1^2+(p.d+p.B*m.2)*m.1+p.C*m.2^2+p.e*m.2)=p.j:=by linear_combination -he
  have hj': -m.1*m.2=p.g:=by linear_combination -hj
  simp only [push,add_zero,zero_pow (by norm_num:2≠0),he',hj']
theorem Found.uphill (h:Found n p m):
    ∀ᶠ t in 𝓝[>] (0:ℝ),0<(Tests.chart (push p m t)).score:=by
  let W:ℝ→ℝ:=fun t=>(1-p.q)*(1+2*p.q)^2+p.q*(1+p.q)*(2*p.B*t+t^3)
  have ha:0<1-p.q:=by linarith [h.right]
  have hb:0<1+2*p.q:=by linarith [h.left]
  have hp:0<W 0:=by simp only [W,mul_zero,zero_pow (by norm_num:3≠0),add_zero];positivity
  have hc:Continuous W:=by unfold W;fun_prop
  filter_upwards [eventually_mem_nhdsWithin,((hc.tendsto 0).eventually (Ioi_mem_nhds hp)).filter_mono nhdsWithin_le_nhds] with t ht hv
  have he:(Tests.chart (push p m t)).score=(Tests.chart p).score+t*W t:=by
    change (1-p.q)*(1+2*p.q)^2*(p.C+t)+p.q*(1+p.q)*(p.B+t^2)^2=(1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*p.B^2+t*W t
    dsimp [W];ring
  exact (add_pos_of_nonneg_of_pos h.least (mul_pos ht hv)).trans_eq he.symm
end Chambers.Corners