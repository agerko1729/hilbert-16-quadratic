import InletChart261

/-! The selected nest projects above the horizontal dividing line.
    Even at the endpoint of the focus interval, there is no second
    focus on this side of the line. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
open FourCycles.Perko.Chart (height)
theorem horiz (t:ℝ):(field (a.F t)).T FourCycles.Perko.Chart.frame.v=0:=by
  simp [field,F,FourCycles.Perko.Chart.frame,FourCycles.Field.T,FourCycles.Field.quad,FourCycles.Poly.quad,FourCycles.Poly.eval]
theorem no_wall (L:FourCycles.Loop (field (a.F t))) (x:ℝ):1+(L.z x).2≠0:=by
  have he (r:ℝ):FourCycles.Perko.Chart.frame.slope (field (a.F t)) r=1+r:=by
    simp [FourCycles.Frame.slope,FourCycles.Frame.point,field,F,FourCycles.Perko.Chart.frame,FourCycles.Field.rotation,FourCycles.Poly.tangent,FourCycles.Poly.dx,add_comm]
  simpa [he] using FourCycles.Perko.Chart.frame.slope_ne (a.horiz t) L x
theorem above (h:(field (a.F t)).PeriodicOrbit K) (hp:∃p∈K,0<1+p.2):∀p∈K,0<1+p.2:=by
  obtain ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩:=h
  let L:FourCycles.Loop (field (a.F t)):=⟨z,hz,hn,T,hT,hper⟩
  obtain ⟨_,⟨u,rfl⟩,hu⟩:=hp
  rintro _ ⟨r,rfl⟩
  by_contra! hr
  have hc:Continuous (fun s=>1+(z s).2):=continuous_const.add L.continuous.snd
  obtain ⟨s,hs⟩:=intermediate_value_univ r u hc ⟨hr,hu.le⟩
  exact a.no_wall L s hs
theorem high (h:(field (a.F t)).PeriodicOrbit K) (hm:FourCycles.Surrounds K 0):∀p∈K,0<1+p.2:=by
  apply a.above h
  obtain ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩:=h
  let L:FourCycles.Loop (field (a.F t)):=⟨z,hz,hn,T,hT,hper⟩
  obtain ⟨u,hu⟩:=(FourCycles.Perko.Chart.frame.surrounds_level (L:=L) hm).2
  rw [height,height,Prod.snd_zero] at hu
  exact ⟨_,mem_range_self u,add_pos one_pos hu⟩

theorem init (ht:t^2≤4*a.Δ) (p:Plane):0≤ initial (a.F t) p:=by
  have he:4*initial (a.F t) p=(2*(p.1-p.2)-t*p.2)^2+(4*a.Δ-t^2)*p.2^2:=by
    simp [initial,F,wedge,act,jac];ring
  linarith only [he,mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg p.2),sq_nonneg (2*(p.1-p.2)-t*p.2)]
theorem mark_only (ht:t^2≤4*a.Δ) (he:vel (a.F t) p=0) (hf:Node.Focus (jac (a.F t) p))
    (hh:0<1+p.2):p=0:=by
  by_contra hn
  have hi:=a.init ht p
  have hp:=pos_of_mul_pos_right (hf.sign hn) (by simpa [jac,F,add_comm] using hh.le)
  have hw:initial (a.F t) p+wedge p (act (jac (a.F t) p) p)=2*wedge p (vel (a.F t) p):=by
    simp [initial,F,jac,wedge,act,vel,hom];ring
  have hd:wedge p (vel (a.F t) p)=0:=by simp [he,wedge]
  linarith only [hi,hp,hw,hd]
theorem peg_polar (ht:t^2≤4*a.Δ) (h:(field (a.F t)).PeriodicOrbit K)
    (hm:peg x∈K):FourCycles.Surrounds K 0 ∧ t^2<4*a.Δ:=by
  obtain ⟨p,⟨he,hf⟩,hh,_⟩:=FourCycles.periodic_orbit_mark h
  rw [field_eval] at he
  rw [field_trace,field_det] at hf
  have hF:Node.Focus (jac (a.F t) p):=by rwa [Node.Focus,trace_jac,determinant_jac]
  have hp:=a.above h ⟨_,hm,by simp [peg]⟩
  obtain ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩:=h
  let L:FourCycles.Loop (field (a.F t)):=⟨z,hz,hn,T,hT,hper⟩
  obtain ⟨u,hu⟩:=(FourCycles.Perko.Chart.frame.surrounds_level (L:=L) hh).1
  rw [height,height] at hu
  have hy:0<1+p.2:=(hp _ (mem_range_self u)).trans (add_lt_add_right hu 1)
  rw [a.mark_only ht he hF hy] at hh hf
  rw [(a.mark t).2.1,(a.mark t).2.2] at hf
  exact ⟨hh,hf⟩
end Sheet

end Chambers.Sct.Inlet
