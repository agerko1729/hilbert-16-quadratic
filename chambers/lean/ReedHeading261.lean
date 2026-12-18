import ReedRule261

/-! Simultaneous strict motion at a
    return contact and a saddle loop. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
open ChamberTimeIntegral (Column jDir)
open ChamberEndpointVariation (outer)
variable {L:ℝ→ℝ} {X:Column} {Γ:Orbit} {r:ChamberLoopGeometry.Data Γ c}

theorem select (hw:Well (decode v)) (hc:circuit (F v)) (hs:Restricts v L)
    (he:ChamberEndpointVariation.Contact r):
    ∃ X:Column,0<X.A ∧ Allows v L X.A X.e ∧ ChamberEndpointVariation.inner r X=0 ∧
      0<outer c X ∧ ∃ ε>0,∀ y,Wall (decode v) y → ε≤changeR (decode v) X (-y):=by
  have hb:=he.2.2.1
  rcases hs with hs|⟨hd,_,hs⟩
  · by_cases hz:∃ y,Wall (decode v) y
    · obtain ⟨y,hy⟩:=hz
      obtain ⟨δ,hδ,hr⟩:=(he.2.2.2 y hy.1 hy.2 (hy.at_min hw)).2
      obtain ⟨ε,hε,h₁⟩:=exists_between hδ
      obtain ⟨e,j,hi,ho,hj⟩:=hr ε (by rwa [abs_of_pos hε])
      refine ⟨⟨1,e,j⟩,one_pos,hs _ _,hi,ho,ε,hε,fun z hz=>?_⟩
      rw [←hy.unique hw hz]
      unfold changeR;dsimp only;linarith only [hj]
    obtain ⟨t,j,hi,ho⟩:=hb.2.2.2.1
    exact ⟨ChamberTimeIntegral.step (decode v) t j,hb.2.2.1,hs _ _,hi,ho,1,one_pos,fun _ he=>(hz ⟨_,he⟩).elim⟩
  obtain ⟨hl,hp⟩:=hs hc
  obtain ⟨t,j,hi,ho,hj⟩:=hb.2.2.2.2 hl
  exact ⟨ChamberTimeIntegral.step (decode v) t j,hb.2.2.1,hp t j hj,hi,ho,1,one_pos,
    fun _ he=>(hd _ (neg_neg_of_pos he.1) he.2).elim⟩

theorem loop_heading (k:Peak v a) (ha:0<(decode v).α) (hx:Unit a v x) (hi:circuit (F v))
    (hs:Restricts v L):∃ X,Heading v a x L 1 X:=by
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
  obtain ⟨X,hA,h₀,h₁,h₂,ε,hε,h₃⟩:=select hw hi hs hu
  obtain ⟨δ,hd,hδ⟩:=exists_between (lt_min hε (div_pos h₂ hg.2.1.pos))
  let Z:=reflectX X δ
  let Y:Column:=⟨X.A,X.e,X.j-δ⟩
  have he:vector Y= -vector Z:=by ext <;>simp [Y,Z,vector,reflectX]
  have hu:0<ChamberEndpointVariation.inner y Z:=by
    unfold Z;rw [Wire.reflected hg.1,h₁,sub_zero];exact mul_pos hd hg.1.pos
  have hl:=Period.transfer y k hx.1 hh hr hn hu
  have hr:Inward (decode v) Y:=by
    intro t ht
    have ho:=h₃ t ht
    unfold changeR Y at *
    dsimp only at *
    linarith only [ho,hδ.trans_le (min_le_left ..)]
  refine ⟨Y,hA,h₀,?_,hr.frees hw.mode,.inr ⟨c,p,?_,?_⟩⟩
  · rw [one_mul,he,show ((0,-vector Z):Node)= -(0,vector Z) by simp,Ascend.Motion.col,map_neg,neg_neg_iff_pos]
    exact hl
  · change 0<fderiv ℝ p.gap v (vector jDir)
    rw [p.measure];exact hg.2.1.pos
  rw [he,map_neg,neg_pos,p.measure,show Z=reflectX X δ from rfl,Wire.reflected hg.2.1,sub_neg]
  exact (lt_div_iff₀ hg.2.1.pos).mp (hδ.trans_le (min_le_right ..))

theorem Roof.rise (h:Roof f u) (hi:Below f u v) (ht:Fade.start v.1.1<v.2.1)
    (k:Peak v a) (ha:0<(decode v).α) (hx:Inner a v x) (hs:Restricts v L):
    ∃ X:Column,0<X.A ∧ Allows v L X.A X.e ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),Settle f (walk v X t):=by
  have hb:2<v.2.1:=(Fade.above k.q k.well.bound.1.2.1).trans ht
  have hf:=h.toBlocked
  have hq:=h.fixed.other (h.skeleton hi.ridge).1
  have ho:=h.settle hi.ridge
  by_cases hh:Follows a v x
  · obtain ⟨σ,hσ,hp⟩:=Cusp.choose k hf ho
    obtain ⟨X,hX⟩:=free_heading k ha hq hx.1 (hh.clear k hb.le hx.1.1) hs hσ
    have hd:Part.Safety (Cusp.Sign a σ) f a v (vector X):=⟨.inl ha,hX.dry,hX.clear,Cusp.shield k hq ha hb.le hx hh hσ hX.pressure⟩
    exact ⟨X,hX.gain,hX.pass,hp.approach hf hd k hb⟩
  have he:∃ X,Heading v a x L 1 X:=by
    by_cases hi:circuit (F v)
    · exact loop_heading k ha hx.1 hi hs
    exact free_heading k ha hq hx.1 hi hs (.inl rfl)
  obtain ⟨X,hX⟩:=he
  have hd:Safety f a v (vector X):=⟨.inl ha,hX.dry,hX.clear,shield_inner k hf hq ha hx hh (by simpa using hX.pressure)⟩
  exact ⟨X,hX.gain,hX.pass,ho.approach hf hd k hb⟩

end Chambers.Sct.Jump.Reed
