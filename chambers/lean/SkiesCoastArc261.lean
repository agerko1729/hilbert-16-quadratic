import SkiesCoastForce261
import BoundedTurns261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data}
structure Arc (w:Data) where
  h:w.Roots
  N:Network w.f
  pivot:N.Pivot w.q
  a:Plane
  b:Plane
  z:ℝ→Space
  run:N.Track (a,0) (b,0) z
  inner:∀t,0<(z t).2
theorem arc (h:w.Roots) (ht:test w<0) (ha:Turns w) (hn:circuit w.f):Nonempty (Arc w):=by
  obtain ⟨N⟩:=network_of_circuit hn
  have hk:=pivot h ha N
  have hb:=(is_coastal h hk ht).1
  have hm:Ribbon w.f w.q N.support:=.inr ⟨_,hk,rfl⟩
  obtain ⟨q,hq,hc⟩:=h.meetsQ hm
  have hh:0<q.2:=(div_pos_iff_of_pos_right (h.rotQ hm hq)).mp (h.hC.trans_eq hc.symm)
  rcases hq with he|⟨⟨r,t⟩,⟨s,u⟩,z,hz,x,rfl⟩
  · exact (hh.ne' (hb _ he)).elim
  have he:t=0:=hb _ hz.left
  have hf:u=0:=hb _ hz.right
  subst t;subst u
  exact ⟨⟨h,N,hk,r,s,z,hz,hz.orbit.height_pos hh⟩⟩
namespace Arc
variable (g:Arc w)
def x (t:ℝ):=(affine (g.z t)).1
def y (t:ℝ):=(affine (g.z t)).2
def v (t:ℝ):=g.x t*g.y t+1
def F (t:ℝ):=(vel w.f (affine (g.z t))).1
theorem band:Ribbon w.f w.q g.N.support:=.inr ⟨_,g.pivot,rfl⟩
theorem above (t:ℝ):0<(g.z t).1.2:=g.h.rotQ g.band (g.N.track_mem g.run t)
theorem pos (t:ℝ):0<g.y t:=div_pos (g.above t) (g.inner t)
theorem floor (t:ℝ):1/w.B<g.y t:=by
  apply (div_lt_div_iff₀ g.h.posB (g.inner t)).mpr
  linarith only [(div_lt_iff₀ (g.above t)).mp (g.h.strictQ g.band g.run.orbit (g.N.track_mem g.run) t)]
theorem hA:0<g.a.2:=g.h.rotQ g.band (g.N.knot_mem g.run.left)
theorem hB:0<g.b.2:=g.h.rotQ g.band (g.N.knot_mem g.run.right)
theorem tall {l:Filter ℝ} {q:Plane} (hq:0<q.2) (hz:Tendsto g.z l (𝓝 (q,0))):Tendsto g.y l atTop:=by
  refine tendsto_atTop.2 fun B=>?_
  have hv: Tendsto (fun t=>(g.z t).1.2-B*(g.z t).2) l (𝓝 (q.2-B*0)):=
    ((continuous_fst.snd.tendsto _).comp hz).sub (((continuous_snd.tendsto _).comp hz).const_mul B)
  rw [mul_zero,sub_zero] at hv
  filter_upwards [hv.eventually (lt_mem_nhds hq)] with t ht
  exact (le_div_iff₀ (g.inner t)).mpr (sub_pos.mp ht).le
theorem big:Tendsto g.y atTop atTop:=g.tall g.hB g.run.stop
theorem early:Tendsto g.y atBot atTop:=g.tall g.hA g.run.start
theorem dx (t:ℝ):HasDerivAt g.x ((g.z t).2*g.F t) t:=(g.run.orbit.affine_rate (g.inner t).ne').fst
theorem dy (t:ℝ):HasDerivAt g.y ((g.z t).2*g.v t) t:=by
  have he: (vel w.f (affine (g.z t))).2=g.v t:=g.h.transverse _
  rw [←he];exact (g.run.orbit.affine_rate (g.inner t).ne').snd
theorem dv (t:ℝ):HasDerivAt g.v ((g.z t).2*(g.F t*g.y t+g.x t*g.v t)) t:=by
  apply (((g.dx t).fun_mul (g.dy t)).add_const 1).congr_deriv;ring
theorem active {t:ℝ} (ht:g.v t=0):g.F t≠0:=by
  intro he
  have hh:vel w.f (affine (g.z t))=0:=Prod.ext he ((g.h.transverse _).trans ht)
  apply g.run.orbit.moving t
  unfold compact radial
  rw [hom_affine (g.inner t).ne',hh];simp
theorem calm:¬Ridge.Zig g.y:=by
  let B:=FourCycles.Perko.Chart.frame
  have ha:ang w.f B.v=0:=by
    change ang w.f (1,0)=0
    unfold Data.f Data.F;rw [g.h.one.rectangle];simp [ang,hom,rect]
  have he:Ridge.H B ∘ g.z=g.y:=funext fun t=>FourCycles.Perko.Chart.height _
  rw [←he];exact Ridge.no_zig ha g.run g.inner
end Arc
end Chambers.Skies.Median.Coast