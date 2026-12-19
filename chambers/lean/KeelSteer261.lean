import KeelHeading261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

open ChamberTimeIntegral (Column jDir)
open ChamberEndpointVariation (outer)
variable {Γ:Orbit} {r:ChamberLoopGeometry.Data Γ c}
theorem select (hw:High (decode v)) (he:ChamberEndpointVariation.Contact r):
    ∃ X:Column,0<X.A ∧ ChamberEndpointVariation.inner r X=0 ∧
      0<outer c X ∧ (¬Wet v → ∀ y,Wall (decode v) y → changeR (decode v) X (-y)≤0):=by
  have hb:=he.2.2.1
  by_cases hs:¬Wet v ∧ ∃y,Wall (decode v) y
  · obtain ⟨hn,y,hy⟩:=hs
    have hg:=hw.well hn
    obtain ⟨δ,hδ,hr⟩:=(he.2.2.2 y hy.1 hy.2 (hy.at_min hg)).2
    obtain ⟨e,j,hi,ho,hj⟩:=hr 0 (by rwa [abs_zero])
    refine ⟨⟨1,e,j⟩,one_pos,hi,ho,fun _ z hz=>?_⟩
    rw [←hy.unique hg hz]
    unfold changeR;dsimp only;linarith only [hj]
  obtain ⟨t,j,hi,ho⟩:=hb.2.2.2.1
  exact ⟨ChamberTimeIntegral.step (decode v) t j,hb.2.2.1,hi,ho,fun hn y hy=>(hs ⟨hn,y,hy⟩).elim⟩
theorem loop_heading (k:Peak v a) (ha:0<(decode v).α) (hx:Unit a v x) (hi:circuit (F v))
    :∃ X,Heading v a x 1 X:=by
  obtain ⟨G,hG,hr⟩:=hx.1.ray.orbit k.eval hx.1.fix
  have hn:=hx.2
  rw [dr_eq (k.at_hit hx.1).differentiableAt,Confinement.delta_eq hx.1.ray k.eval,sub_eq_zero] at hn
  have hh:launch (a v) x∈G:=(show launch (a v) x∈G∩markRay (a v) from hG.symm ▸ mem_singleton _).1
  have hw:=k.well
  obtain ⟨m,hm,hc⟩:=hw.curl hi
  obtain ⟨z⟩:=hm.curve hw hc
  obtain ⟨c,y,hc,_,hu⟩:=ChamberEndpointVariation.path hw.mode k.eval (k.tr_neg ha)
    k.height (k.surrounds _ hr.periodic) hr hn z
  obtain ⟨p⟩:=make hm hw hc hu.2.1
  have hg:=hu.2.2.1
  obtain ⟨X,hA,h₁,h₂,h₃⟩:=select hw hu
  obtain ⟨δ,hd,hδ⟩:=exists_between (div_pos h₂ hg.2.1.pos)
  let Z:=reflectX X δ
  let Y:Column:=⟨X.A,X.e,X.j-δ⟩
  have he:vector Y= -vector Z:=by ext <;>simp [Y,Z,vector,reflectX]
  have hu:0<ChamberEndpointVariation.inner y Z:=by
    unfold Z;rw [Wire.reflected hg.1,h₁,sub_zero];exact mul_pos hd hg.1.pos
  have hl:=Slide.transfer y k hx.1 hh hr hn hu
  have hr:Outward v Y:=by
    intro hn t ht
    have ho:=h₃ hn t ht
    unfold changeR Y at *
    dsimp only at *
    linarith only [ho,hd]
  refine ⟨Y,hA,?_,hr.frees hw,.inr ⟨c,p,?_,?_⟩⟩
  · rw [one_mul,he,show ((0,-vector Z):Node)= -(0,vector Z) by simp,Ascend.Motion.col,map_neg,neg_neg_iff_pos]
    exact hl
  · change 0<fderiv ℝ p.gap v (vector jDir)
    rw [p.measure];exact hg.2.1.pos
  rw [he,map_neg,neg_pos,p.measure,show Z=reflectX X δ from rfl,Wire.reflected hg.2.1,sub_neg]
  exact (lt_div_iff₀ hg.2.1.pos).mp hδ


end Chambers.Sct.Jump.Shoal.Keel
