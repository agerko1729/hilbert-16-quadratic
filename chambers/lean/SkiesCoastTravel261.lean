import SkiesCoastNext261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wind
open Chambers.Affine Trine Chart Wheel
open Chambers.Skies.Median.Coast.Arc (P Q σ sig_sq)
open FourCycles (launch markRay Loop Surrounds)
open FourCycles.Perko.Chart (frame)
variable {w:Data} {f:Coeff} (h:Wind w f) (hw:w.Roots) {z:ℝ→Space} {x y:ℝ} {G:Set Plane}
include h in
theorem hor:(field f).T (1,0)=0:=by
  have ha:=congrArg Prod.snd (h.move (1,0))
  have hb:=congrArg Prod.snd (h.move (-1,0))
  have hc:=congrArg Prod.snd (h.move (0,0))
  rw [field_T];simp [ang,hom]
  simp [vel,hom,Q] at ha hb hc;linarith only [ha,hb,hc]
theorem compact_end {K:Set Plane} (hk:IsCompact K) (hz:Trajectory f z) (hp:∀t,0<(z t).2)
    (hf:∀ᶠ t in atTop,affine (z t)∈K) {v:Space} (hv:v∈Limit.omega z):0<v.2 ∧ affine v∈K:=by
  have hi:v∈Lift.up '' K:=by
    by_contra he
    obtain ⟨a,ha⟩:=eventually_atTop.mp hf
    obtain ⟨b,hb,hh⟩:=Limit.visit hv ((hk.image Lift.continuous_up).isClosed.isOpen_compl.mem_nhds he) a
    exact hh ⟨_,ha _ hb.le,Lift.up_affine (hz.mem _) (hp _)⟩
  obtain ⟨q,hq,rfl⟩:=hi;exact ⟨Wheel.up_pos _,by rwa [Lift.affine_up]⟩
include h hw
theorem exterior (hr:(field f).PeriodicOrbit G) (hs:Surrounds G w.q) (hm:launch w.q x∈G) (hx:0<x)
    (hz:Trajectory f z) (hp:∀t,0<(z t).2) (h₀:affine (z 0)=launch w.q y) (hy:x<y)
    {v:Space} (hv:v∈Limit.omega z) (he:0<v.2):affine v≠w.q:=by
  obtain ⟨u,hu,hn,⟨T,hT,hP⟩,rfl⟩:=hr
  let L:Loop (field f):=⟨u,hu,hn,T,hT,hP⟩
  let B:=FourCycles.Perko.Chart.frame
  obtain ⟨r⟩:=FourCycles.NestAnnulus.radius L h.hor (h.base hw) hs
  have hh:=FourCycles.NestAnnulus.unique_hit L h.hor (h.base hw) hs r.pos hx r.hit hm
  have hout:affine (z 0)∉B.chords L:=by
    rw [h₀,r.interval y (hx.trans hy).le,hh];exact hy.not_ge
  have hin:w.q∈B.chords L \ range L.z:=by
    refine ⟨?_,?_⟩
    · simpa only [show launch w.q 0=w.q by simp [launch]] using (r.interval 0 le_rfl).mpr r.pos.le
    rintro ⟨t,ht⟩;exact L.regular t (ht.symm ▸ h.base hw)
  intro he'
  have hw':= (Wheel.chart_cont he).eventually_mem ((B.open_disk h.hor L).mem_nhds (he'.symm ▸ hin))
  obtain ⟨a,_,ha⟩:=Limit.visit hv hw' 0
  exact hout ((Ascend.clock_chords hz hp h.hor L a 0).mp ha.1)
theorem embark (hx:0<x):∃z,Trajectory f z ∧ (∀t,0<(z t).2) ∧affine (z 0)=launch w.q x:=by
  obtain ⟨z,hz₀,hz⟩:=Solution.complete f (Lift.up_disk (launch w.q x))
  have he:affine (z 0)=launch w.q x:=by rw [hz₀,Lift.affine_up]
  have hh:0<(z 0).2:=by rw [hz₀];exact Wheel.up_pos _
  have hf:compact f (z 0)≠0:=by
    intro hu
    have ha:=congrArg Prod.snd (finite_zero hh.ne' hu).2
    rw [he,h.move,launch_Q hw] at ha
    exact mul_ne_zero h.sig_ne (mul_pos hx (center_level hw)).ne' ha
  have ht:=hz.trajectory hf
  exact ⟨z,ht,ht.height_pos hh,he⟩
end Chambers.Skies.Median.Coast.Wind