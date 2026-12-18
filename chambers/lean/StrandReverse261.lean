import StrandActive261

/-! Reverse the simultaneous-contact pressures
    and then add a small strict bias. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open ChamberTimeIntegral (jDir Regular slope)
open ChamberEndpointVariation (inner outer)
variable {p:Params} {Γ:Orbit} {c:ChamberRight.Homoclinic p}
    {u:ChamberLoopGeometry.Data Γ c} {X:Column}
def reflectX (X:Column) (δ:ℝ):Column:=⟨-X.A,-X.e,δ-X.j⟩
theorem reflected {f:Column→ℝ} (h:Regular f) (δ:ℝ):
    f (reflectX X δ)=δ*f jDir-f X:=by
  have he (X:Column):f X=(X.A*ChamberTimeIntegral.slope f ChamberTimeIntegral.aDir+
      X.e*ChamberTimeIntegral.slope f ChamberTimeIntegral.eDir+X.j)*f jDir:=
    (div_eq_iff h.pos.ne').mp (h.exact_row X)
  rw [he (reflectX X δ),he X]
  dsimp only [reflectX];ring

theorem pressure (hw:Well p) (h:ChamberEndpointVariation.Contact u):
    ∃ Y:Column,Y.A<0 ∧ 0 < inner u Y ∧ outer c Y<0 ∧ Inward p Y:=by
  have hb:=h.2.2.1
  have hp:∃ X:Column,0<X.A ∧ inner u X=0 ∧ 0<outer c X ∧ (∀ z,Wall p z → changeR p X (-z)=0):=by
    by_cases he:∃ z,Wall p z
    · obtain ⟨z,hz⟩:=he
      obtain ⟨ε,ht,he⟩:=(h.2.2.2 z hz.1 hz.2 (hz.at_min hw)).2
      obtain ⟨e,j,hi,ho,hj⟩:=he 0 (by simpa using ht)
      refine ⟨⟨1,e,j⟩,one_pos,hi,ho,fun t ht=>?_⟩
      rw [←hz.unique hw ht]
      unfold changeR
      dsimp only
      linarith only [hj]
    obtain ⟨t,j,hi,ho⟩:=hb.2.2.2.1
    exact ⟨ChamberTimeIntegral.step p t j,hb.2.2.1,hi,ho,fun _ ht=>(he ⟨_,ht⟩).elim⟩
  obtain ⟨X,hA,hi,ho,hz⟩:=hp
  have hg:=hb.2.1.pos
  obtain ⟨δ,hd,hh⟩:=exists_between (div_pos ho hg)
  refine ⟨reflectX X δ,neg_neg_of_pos hA,?_,?_,fun t ht=>?_⟩
  · rw [reflected hb.1,hi,sub_zero];exact mul_pos hd hb.1.pos
  · rw [reflected hb.2.1,sub_neg];exact (lt_div_iff₀ hg).mp hh
  have ho:=hz t ht
  unfold changeR at ho ⊢
  dsimp only [reflectX]
  linarith only [ho,hd]
end Chambers.Sct.Jump.Wire