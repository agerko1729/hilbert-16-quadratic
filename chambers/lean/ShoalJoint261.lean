import ShoalPlain261

/-! Simultaneous increase of the inner return, decrease of
    the loop splitting, and opening toward four simple zeros. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open ChamberTimeIntegral (Column jDir orbit)
open ChamberEndpointVariation (move inner outer)
variable {Γ:Orbit} {P:ℝ→ℝ} {r₀:ℝ} {X:Column}
namespace Slide
open Wire.Period
theorem rate (k:Peak v a) (hh:Hit a v x) (X:Column) :
    HasDerivAt (radius (decode v) (a ∘ walk v X) X x) (Ascend.Motion.col (D a) (0,vector X) (x,v)) 0:=by
  have hd:=(hasDerivAt_const (0:ℝ) x).prodMk (walk_deriv v X)
  have he:=(k.at_hit hh).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  apply he.congr_of_eventuallyEq
  filter_upwards [] with t
  change Confinement.delta (move (decode v) X t).field _ _=Confinement.delta (decode (walk v X t)).field _ _
  rw [walk_eq];rfl

theorem transfer {c:Knot v} (u:ChamberLoopGeometry.Data Γ c) (k:Peak v a)
    (hh:Hit a v x) (hs:launch (a v) x∈Γ) (hr:ReturnAt (decode v).field Γ P r₀) (hn:deriv P r₀=1)
    (he:0 < inner u X):0<Ascend.Motion.col (D a) (0,vector X) (x,v):=by
  obtain ⟨s,hs⟩:=u.same.symm ▸ hs
  let m:=a ∘ walk v X
  have hz:m 0=a v:=by simp [m]
  have hc:ContDiffAt ℝ 2 (walk v X) 0:=by unfold walk;fun_prop
  have hd:ContDiffAt ℝ 2 m 0:=by
    have ha:AnalyticAt ℝ a (walk v X 0):=by simpa using k.smooth
    exact ha.contDiffAt.comp 0 hc
  obtain ⟨T,⟨b⟩⟩:=Wire.Period.build (u:=u) (s:=s) (M:=m) (x:=x) (by rwa [hz]) hd
    (by rw [hz];exact k.eval) (by rw [hz];exact hh.ray) (by rw [hz];exact hh.fix) X
  have hv:0<orbit u X:=(div_pos_iff_of_pos_right u.d.bottom).mp he
  rw [b.derivative (rate k hh X) hr hn,hs] at hv
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hv (Real.exp_pos _).le)
    (Variation.launch_positive k.eval k.height hh.ray.pos).le

end Slide
variable {u:ChamberLoopGeometry.Data Γ c}
theorem pressure (hw:High (decode v)) (h:ChamberEndpointVariation.Contact u):
    ∃ Y:Column,Y.A<0 ∧ 0 < inner u Y ∧ outer c Y<0 ∧ Outward v Y:=by
  have hb:=h.2.2.1
  have hp:∃ X:Column,0<X.A ∧ inner u X=0 ∧ 0<outer c X ∧ ∃ ε>0,¬Wet v → ∀ z,Wall (decode v) z → ε≤changeR (decode v) X (-z):=by
    by_cases hh:Wet v
    · obtain ⟨t,j,hi,ho⟩:=hb.2.2.2.1
      exact ⟨ChamberTimeIntegral.step (decode v) t j,hb.2.2.1,hi,ho,1,one_pos,fun he=>(he hh).elim⟩
    have hw:=hw.well hh
    by_cases he:∃ z,Wall (decode v) z
    · obtain ⟨z,hz⟩:=he
      obtain ⟨ε,ht,he⟩:=(h.2.2.2 z hz.1 hz.2 (hz.at_min hw)).2
      obtain ⟨k,hk,hk'⟩:=exists_between ht
      obtain ⟨e,j,hi,ho,hj⟩:=he k (by rwa [abs_of_pos hk])
      refine ⟨⟨1,e,j⟩,one_pos,hi,ho,k,hk,fun _ t ht=>?_⟩
      rw [←hz.unique hw ht]
      unfold changeR
      dsimp only
      linarith only [hj]
    obtain ⟨t,j,hi,ho⟩:=hb.2.2.2.1
    exact ⟨ChamberTimeIntegral.step (decode v) t j,hb.2.2.1,hi,ho,1,one_pos,fun _ _ ht=>(he ⟨_,ht⟩).elim⟩
  obtain ⟨X,hA,hi,ho,ε,hε,hz⟩:=hp
  have hg:=hb.2.1.pos
  obtain ⟨δ,hd,hh⟩:=exists_between (lt_min (div_pos ho hg) hε)
  refine ⟨reflectX X δ,neg_neg_of_pos hA,?_,?_,fun hn t ht=>?_⟩
  · rw [Wire.reflected hb.1,hi,sub_zero];exact mul_pos hd hb.1.pos
  · rw [Wire.reflected hb.2.1,sub_neg];exact (lt_div_iff₀ hg).mp (hh.trans_le (min_le_left ..))
  have ho:=hz hn t ht
  unfold changeR at ho ⊢
  dsimp only [reflectX]
  linarith only [ho,hh.trans_le (min_le_right ..)]

end Chambers.Sct.Jump.Shoal
