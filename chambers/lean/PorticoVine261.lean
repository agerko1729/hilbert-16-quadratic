import PorticoArbor261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
open Data (model)
lemma high_finish (h:Data.Tower u) (hv:Data.heat u= -(1/5)) (hc:¬circuit (model u))
    (ho:Solo f) (hb:Border f (model u)):Known f:=by
  by_contra hn
  obtain ⟨H⟩:=(weak u).sectionFlow
  obtain ⟨L,h₁,h₂,h₃,h₄⟩:=sheet H (weak u) Data.zero
  let k:Tree H:=⟨L,h₁,h₂,h₃,h₄⟩
  have hi:=k.elevate h hv hc (h.neutral_free hb hc ho hn) ho hb
  have he:shoot u 0=u:=by simp [shoot,Data.slide]
  have hs:Tendsto (shoot u) (𝓝[>] 0) (𝓝 u):=by
    have hh:Continuous (shoot u):=Data.cont_slide
    simpa only [he] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have h₅:=Data.home h.base
  have hv:=hi.and ((hs.eventually h.base.near).and
    (((Data.continuous.tendsto _).comp hs).eventually (Limit.simple_no_circuit h₅.simple h₅.inf hc)))
  obtain ⟨T,hT,hv⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  obtain ⟨t,ht,hh⟩:=exists_between (show 0<T from hT)
  obtain ⟨ha,hl,hc⟩:=hv ⟨ht,hh⟩
  have hp:0<Data.score (shoot u t):=by rw [boost_score,h.flat,zero_add];positivity
  have he:Draft (model (shoot u t)) (Data.delta Data.top):=by
    refine draft (G:=fun s=>model (shoot u s)) (t:=t) rfl Data.move_slide (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    obtain ⟨ha,hl,_⟩:=hv ⟨hs.1,hs.2.trans hh⟩
    exact ha.alone (Data.yard hl) ho
  apply hn;apply ha.finish ⟨hl,hp,?_,hc⟩
  rintro ⟨G,hG⟩
  have hr:=Data.home hl
  have hg:=periodic_guard Data.rot hr.det hG (hr.surround hG)
  exact he.dim hg hr
    (Data.vertical hg (fun p hp he=>(RegularRim.of_orbit hG _ hp he).elim)) (lit hg Data.trace hr.det (Data.first.symm ▸ hp))
end Local
end Chambers.Portico
