import DeltaWing261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
open FourCycles (Params)
open ChamberPressure (Branch)
variable {p:Params} {σ:ℝ}
open Bautin (model)
def ratio (p:Params):=1/Real.sqrt p.C
theorem rp (h:Dock p):0<ratio p:=one_div_pos.mpr (Real.sqrt_pos.mpr h.cp)
theorem norm (h:Dock p):p.C*(ratio p)^2=1:=by
  rw [ratio,div_pow,Real.sq_sqrt h.cp.le,one_pow]
  exact mul_one_div_cancel h.cp.ne'
theorem loop {f:Coeff} (h:Dock p) (hf:Dock.Label f p) (hk:circuit (model p)):
    ∃ l u,Nonempty (Ring (scale p (ratio p)) l u):=by
  obtain ⟨z,hz⟩:=Crest.tip h.sound.toArea h.cp
  obtain ⟨i⟩:=bridge h.sound (h.positive hf hk) hz hk
  obtain ⟨k,_,_,_⟩:=ChamberWeakPath.path h.toWall i
  let D:=ChamberWeakWall.pack h.toWall k
  let l:=p.A-k.M
  let u:=p.A+k.h
  obtain ⟨_,ha,hb⟩:=D.start
  have ht:Tendsto D.f.X (𝓝[Ioo l u] u) (𝓝 0) ∧ Tendsto D.g.X (𝓝[Ioo l u] u) (𝓝 0):=by
    rcases D.stop with ⟨_,hu,hv⟩|⟨_,hu,hv,_⟩
    · exact ⟨hu.speed,hv.speed⟩
    exact ⟨hu.speed,hv.speed⟩
  let a:Film p l u:=⟨D.f,D.rise,ha.speed,ht.1⟩
  let b:Film p l u:=⟨D.g,D.fall,hb.speed,ht.2⟩
  have hs:=rp h
  have hc:p.C*(-ratio p)^2=1:=by rw [neg_sq,norm h]
  exact ⟨l/p.A,u/p.A,⟨hs,
    a.wing h (norm h) D.lo D.sectionL D.sectionU k.saddle (fun y hy=>mul_pos hs (D.signs y hy).1),
    b.wing h hc D.lo D.sectionL D.sectionU k.saddle
      (fun y hy=>mul_pos_of_neg_of_neg (neg_neg_of_pos hs) (D.signs y hy).2.1)⟩⟩
end Chambers.Jetty.Triangle