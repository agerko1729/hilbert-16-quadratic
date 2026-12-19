import InletHinge261

/-! At an axial alignment, positivity of both damping endpoints
    excludes a return in the upper well. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Axis
open FourCycles.Perko.Chart (height)
variable (a:Offset.Raw)
def point (y:ℝ):Plane:=(0,y)
theorem level_eq (h:a.g=0) (hY:0<y) (he:p.2=y) (hv:(vel a.make p).2=0):p=point y:=by
  simp [Offset.Raw.make,vel,hom,h,he,hY.ne'] at hv
  exact Prod.ext hv he
theorem lower (h:a.g=0) (hi:0<x) (hj:x<y) (hm:vel a.make (point x)=0) (hp:vel a.make (point y)=0)
    (hg:(field a.make).PeriodicOrbit K) (hs:FourCycles.Surrounds K (point x)):∀v∈K,v.2<y:=by
  obtain ⟨z,hz,hu,⟨T,hT,hper⟩,rfl⟩:=hg
  let L:FourCycles.Loop (field a.make):=⟨z,hz,hu,T,hT,hper⟩
  let p:=point y
  have hn:p≠point x:=fun h=>hj.ne' (congrArg Prod.snd h)
  have hb:=(Tests.chart a).hor_T
  rw [←Tests.spec] at hb
  obtain ⟨u,hu⟩:=(FourCycles.Perko.Chart.frame.surrounds_level (L:=L) hs).1
  have ha:FourCycles.Perko.Chart.frame.y (L.z u)<FourCycles.Perko.Chart.frame.y p:=
    hu.trans (by simpa [height,p,point])
  have hh (s:ℝ):(z s).2≤y:=by
    by_contra! he
    have hh:∃u,FourCycles.Perko.Chart.frame.y (L.z u)<FourCycles.Perko.Chart.frame.y p:=⟨u,ha⟩
    have hg:∃u,FourCycles.Perko.Chart.frame.y p<FourCycles.Perko.Chart.frame.y (L.z u):=⟨s,by simpa [height,p,point,L]⟩
    change vel a.make p=0 at hp
    obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩:=FourCycles.Perko.Chart.frame.foot_straddled hb L hh hg
    have hw:=FourCycles.Perko.Chart.frame.slope_ne hb L u
    rw [hu] at hw
    have hx:=FourCycles.Perko.Chart.frame.normal_from_foot hb (p:=p) rfl hw
    rw [field_eval,hp,height] at hx
    have hfoot:=sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_left hw)
    have hj:p∈FourCycles.Perko.Chart.frame.chords L:=⟨u,v,hu,hv,hfoot.symm ▸ hu'.le,hfoot.symm ▸ hv'.le⟩
    have hd:=FourCycles.Perko.Chart.frame.chords_angular hb L hs ((field_eval _ _).trans hm) hj hn
    simp [FourCycles.Field.angular,field_eval,hp,FourCycles.wedge] at hd

  rintro _ ⟨s,rfl⟩
  apply (hh s).lt_of_ne
  intro he
  have hmax:IsLocalMax (fun u=>(z u).2) s:=Eventually.of_forall fun u=>(hh u).trans_eq he.symm
  have hd:HasDerivAt (fun u=>(z u).2) (vel a.make (z s)).2 s:=by rw [←field_eval];exact (hz s).snd
  have hm:=level_eq a h (hi.trans hj) he (hmax.hasDerivAt_eq_zero hd)
  apply L.regular s;change (field a.make).eval (z s)=0;rw [field_eval,hm,hp]
theorem empty (h:a.g=0) (hi:0<x) (hj:x<y) (hm:vel a.make (point x)=0) (hp:vel a.make (point y)=0)
    (hd:0<a.d) (ht:0≤tr a.make (point y)) (hg:(field a.make).PeriodicOrbit K)
    (hs:FourCycles.Surrounds K (point x)):False:=by
  have hl:=lower a h hi hj hm hp hg hs
  rw [Tests.spec] at hg
  obtain ⟨z,hz,hu,⟨T,hT,hper⟩,rfl⟩:=hg
  let L:FourCycles.Loop (Tests.chart a).field:=⟨z,hz,hu,T,hT,hper⟩
  obtain ⟨s,hz⟩:=FourCycles.Perko.Chart.damping_zero L
  simp only [FourCycles.Perko.Chart.damping,Tests.chart,h,mul_zero,zero_div,sub_zero] at hz
  have hY:0<(L.z s).2:=by
    rcases FourCycles.Perko.Chart.half_plane L with hh|hh
    · exact hh s
    obtain ⟨u,hu⟩:=(FourCycles.Perko.Chart.frame.surrounds_level (L:=L) hs).2
    rw [height,height] at hu
    exact ((hh u).not_gt (hi.trans hu)).elim
  have hr:(L.z s).2<y:=hl _ (mem_range_self s)
  have hb:a.B<0:=neg_of_mul_neg_left (by linarith only [hz,hd]) hY.le
  simp [point,tr,Offset.Raw.make] at ht
  linarith only [ht,hz,mul_lt_mul_of_neg_left hr hb]
end Axis
end Chambers.Sct.Inlet
