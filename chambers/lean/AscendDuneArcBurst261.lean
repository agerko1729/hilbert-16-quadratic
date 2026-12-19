import AscendDuneArcMoment261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)
variable {h:Thread p m}

theorem sky (w:LargerSide p):Sun p:=⟨w.pos,w.left,w.right,w.down,w.contrast⟩
theorem seat (he:p.field.eval m=0) (hy:0<m.2) {G:Orbit} {P:ℝ→ℝ}
    (hg:ReturnAt p.field G P y) (hs:Surrounds G m):
    ∃x,Cross p m x ∧ deriv (Δ p m) x=deriv P y-1:=by
  obtain ⟨u,_,hu,ht⟩:=launches hg.periodic hs
  have hx:Cross p m (u true):=
    ⟨he,hy,disk_return hg.periodic hs he (horiz p) hu (ht true) _ ⟨hu,le_rfl⟩,
      periodic_fixed hg.periodic hs he (horiz p) hu (ht true)⟩
  obtain ⟨Q,hl,hP⟩:=hx.ray.orbit he hx.fix
  have hh:=show launch m (u true)∈Q∩markRay m from hl.symm ▸ mem_singleton _
  rw [hP.periodic.eq_of_mem hg.periodic hh.1 (ht true)] at hP
  exact ⟨_,hx,by rw [Duets.D,delta_eq hx.ray he,hP.deriv_eq hg]⟩

theorem enter (j:Red p m x) (h:Thread p m):
    ∀ᶠu in 𝓝 (loc p x),h.val u=0→0≤col h.val rad u→Red (fit p u.2) (h.mark u.2) u.1:=by
  obtain ⟨hD,hR⟩:=h.reg j.edge.ray j.edge.zero
  have T:ContinuousAt (fun u:Base=>(fit p u).field.trace (h.mark u)) (base p):=by
    have ha:=h.smooth.continuousAt
    simp only [fit,Params.field,Field.trace,Poly.dx,Poly.dy];fun_prop
  have ht:0<(fit p (base p)).field.trace (h.mark (base p)):=by simpa [h.point] using j.hot
  have hv:0<(h.mark (base p)).2:=h.point.symm ▸ j.edge.pos
  filter_upwards [hD.eventually_analyticAt,hR,continuousAt_snd.eventually h.solved,
    continuousAt_snd.eventually (T.eventually_mem (Ioi_mem_nhds ht)),
    continuousAt_snd.eventually (h.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hv))]
    with u hd hr hs ht hh he hu
  rcases u with ⟨u,v⟩
  exact ⟨⟨hs,hh,hr,sub_eq_zero.mp he⟩,(radial hd.differentiableAt).symm ▸ hu,ht⟩

theorem burst (j:Red p m x) (w:LargerSide p) (hb:FullBox p b) (h:Thread p m):
    ∃g:ℝ→Point,Tendsto g (𝓝 0) (𝓝 (loc p x)) ∧
    (∀t,(g t).2.1=p.A+t*p.direction.A ∧ (g t).2.2.1=p.e+t*p.direction.e) ∧
    ∀ᶠt in 𝓝[>] 0,Red (fit p (g t).2) (h.mark (g t).2) (g t).1:=by
  let u:=loc p x
  let D:=h.val
  have hD:AnalyticAt ℝ D u:=(h.reg j.edge.ray j.edge.zero).1
  have he:D u=0:=(h.here x).trans (sub_eq_zero.mpr j.edge.fix)
  have hr:deriv (Δ p m) x=col D rad u:=by
    change _=col h.val rad (x,base p)
    rw [←radial (D:=h.val) hD.differentiableAt]
    simp only [Load.Thread.here]
  have hloc:Tendsto (fun t:ℝ=>(u,t)) (𝓝 0) (𝓝 (u,0)):=continuousAt_const.prodMk continuousAt_id
  rcases j.kink.eq_or_lt with hn|hn
  · have hz:col D rad u=0:=hr.symm.trans hn.symm
    have hB:0<col D bias u:=h.push (sky w) j.edge hn.symm (Load.light _ 0 1 (by simp))
    obtain ⟨a,g,hg⟩:=Motion.increase (v:=Joint.pure p) hD hz hB (improving j w hb hz)
    have hu:=g.smooth.continuousAt.tendsto.comp hloc
    rw [g.origin] at hu
    refine ⟨fun t=>g.path (u,t),hu,?_,?_⟩
    · intro t;simp [Motion.Fix.path,Motion.travel,Joint.pure,bias,rad,u,loc,base]
    filter_upwards [(hu.eventually (enter j h)).filter_mono nhdsWithin_le_nhds,
      (hloc.eventually (g.level.and (g.improves hD hg))).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hv ht'
    exact ht (hv.1.trans he) (hz.symm.trans_le (hv.2 ht'.le))
  obtain ⟨g⟩:=Motion.fix hD (Joint.pure p) rad (hr.symm.trans_gt hn).ne'
  have hu:=g.smooth.continuousAt.tendsto.comp hloc
  rw [g.origin] at hu
  refine ⟨fun t=>g.path (u,t),hu,?_,?_⟩
  · intro t;simp [Motion.Fix.path,Motion.travel,Joint.pure,rad,u,loc,base]
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hu.eventually (enter j h),hloc.eventually g.level,
    hu.eventually ((Motion.col_reg hD rad).continuousAt.eventually_mem (Ioi_mem_nhds (hr.symm.trans_gt hn)))] with t ht hv hs
  exact ht (hv.trans he) hs.le
end Arc
end Arch

end Chambers.Ascend.Dune
