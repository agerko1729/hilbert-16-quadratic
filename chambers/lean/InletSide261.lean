import InletLevel261

/-! The line through the two saddles gives a one-sided barrier. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def wall (p:Plane):=p.1+(1-a.u)*(a.v-1)-a.u*a.v*p.2
def σ (t:ℝ):=a.B+t+a.q*a.w-(1-a.q)*a.u*a.v
def drift (p:Plane):=a.q*(p.1-a.w*p.2)
def gap (i:ℝ) (p:Plane):=1-i*(1+p.2)
def side (t:ℝ) (p:Plane):=a.drift p*a.wall p+a.σ t*(vel (a.F t) p).2
theorem wet (t:ℝ) (p:Plane):(vel (a.F t) p).2=(1+p.2)*a.wall p+gap a.u p*gap a.v p:=by
  rw [a.transverse];unfold wall gap;ring
theorem flow_wall (t:ℝ) (p:Plane):
    (vel (a.F t) p).1-a.u*a.v*(vel (a.F t) p).2=a.side t p:=by
  simp [side,σ,drift,wall,F,vel,hom,B,C,Δ];ring
theorem rate_wall {z:ℝ→Plane} (hz:HasDerivAt z (vel (a.F t) (z s)) s):
    HasDerivAt (a.wall ∘ z) (a.side t (z s)) s:=by
  rw [←a.flow_wall]
  have dx:HasDerivAt (fun u=>(z u).1) _ _:=hz.fst
  have dy:HasDerivAt (fun u=>(z u).2) _ _:=hz.snd
  exact (dx.add_const _).sub (dy.const_mul _)
theorem chord {i:ℝ} (hi:i=a.u ∨ i=a.v) (hn:i≠0):a.wall (point i)=0:=by
  unfold wall point
  rcases hi with rfl|rfl <;>dsimp <;>field_simp <;>ring
variable {a}
theorem Inner.gaps (h:a.Inner) (hp:p∈a.strip):0<gap a.u p ∧ gap a.v p<0:=by
  have hk:=(lt_div_iff₀ h.1).mp hp.2
  have hr:=(div_lt_iff₀ (one_pos.trans h.2.2)).mp hp.1
  unfold gap;constructor <;>linarith only [hk,hr]
theorem Inner.wall (h:a.Inner) (hn:a.σ t≠0) (hc:(field (a.F t)).PeriodicOrbit K)
    (hs:FourCycles.Surrounds K 0):∀p∈K,0<a.wall p:=by
  have hh:=h.strip hc hs
  obtain ⟨z,hz,hu,⟨T,hT,hper⟩,rfl⟩:=hc
  have hw (s:ℝ):HasDerivAt (a.wall ∘ z) (a.side t (z s)) s:=by
    apply a.rate_wall;rw [←field_eval];exact hz s
  let U:=fun s=> -a.σ t * a.wall (z s)
  have hd (s:ℝ):HasDerivAt U (-a.σ t*a.side t (z s)) s:=(hw s).const_mul _
  have hy (s:ℝ) (he:U s=0):0<deriv U s:=by
    have hf:a.wall (z s)=0:=(mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hn)
    obtain ⟨hl,hr⟩:=h.gaps (hh (mem_range_self s))
    rw [(hd s).deriv,side,a.wet,hf,mul_zero,mul_zero,zero_add,zero_add,←mul_assoc]
    exact mul_pos_of_neg_of_neg (by linarith only [sq_pos_of_ne_zero hn]) (mul_neg_of_pos_of_neg hl hr)
  have hm (s:ℝ):a.wall (z s)≠0:=by
    intro he
    have hh:U s=0:=by simp [U,he]
    have hk:=Ribbon.rise (continuous_iff_continuousAt.mpr fun s=>(hd s).continuousAt) hy (lt_add_of_pos_right s hT) hh.ge
    simp [U,hper s,he] at hk
  obtain ⟨_,⟨u,rfl⟩,hu⟩:=Collar.meet hs (v:=(a.u*a.v,1)) (by simp)
  have hv:0<a.wall (z u):=by
    simp [wedge] at hu
    unfold Sheet.wall;linarith only [hu,mul_pos (sub_pos.mpr h.2.1) (sub_pos.mpr h.2.2)]
  rintro _ ⟨s,rfl⟩;by_contra! hn
  obtain ⟨u,he⟩:=intermediate_value_univ s u (continuous_iff_continuousAt.mpr fun s=>(hw s).continuousAt) ⟨hn,hv.le⟩
  exact hm u he
end Sheet
end Chambers.Sct.Inlet
