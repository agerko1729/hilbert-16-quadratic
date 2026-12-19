import HingeExclude261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
theorem rotation (f:Coeff) (z v:Plane):(field f).rotation z v=spin f z v:=by
  simp [spin,field,FourCycles.Field.rotation,FourCycles.Poly.tangent,FourCycles.Poly.dx,
    FourCycles.Poly.dy,wedge,act,jac];ring
theorem Direct.positive (hd:Direct f m):0<(field f).Y.dx m:=by
  have h:=hd (1,0) (by simp)
  simp [spin,field,FourCycles.Poly.dx,wedge,act,jac] at h ⊢
  linarith only [h]
theorem frame (hn:v≠0):∃B:FourCycles.Frame,B.v=v:=by
  by_cases he:v.1=0
  · have hh:v.2≠0:=fun h=>hn (Prod.ext he h)
    exact ⟨⟨v,(-v.2⁻¹,0),by simp [FourCycles.wedge,hh]⟩,rfl⟩
  exact ⟨⟨v,(0,v.1⁻¹),by simp [FourCycles.wedge,he]⟩,rfl⟩
def Aligned (f:Coeff) (z:Plane):=∀v,v≠0→ang f v=0→0<spin f z v
theorem Aligned.all (h:Aligned f z):All f z:=by
  intro v hv
  rcases eq_or_ne v 0 with rfl|hn
  · simp [spin,wedge]
  exact (h v hn hv).le
theorem on_orbit {G:Set Plane} (hr:Corners.Room f m) (hd:Direct f m)
    (h:(field f).PeriodicOrbit G) (hw:w∈G):Aligned f w:=by
  intro v hn hv
  obtain ⟨B,rfl⟩:=frame hn
  have hh:=FourCycles.rotation_aligned h (hr.surround h) ((field_eval ..).trans hr.zero) B
    ((field_T ..).trans hv) hw
  rw [rotation] at hh
  exact pos_of_mul_pos_right hh hd.positive.le
theorem continuous_spin:Continuous (fun u:(Coeff×Plane)×Plane=>spin u.1.1 u.1.2 u.2):=by
  unfold spin wedge act jac;fun_prop
theorem All.limit (hl:leadingTag f= -2) (hh:∃ᶠu in 𝓝 (f,z),All u.1 u.2):All f z:=by
  intro v ha
  by_contra! h
  have hn:v≠0:=by intro he;simp [he,spin,wedge] at h
  obtain ⟨r,hr,ht,hp⟩:=root_branch' (left_ne_zero_of_mul (Sector.pole_ne (SaddleForm.infinity_good hl) hn ha)) hn ha
  have H:Tendsto (fun u:Coeff×Plane=>(u,r u.1)) (𝓝 (f,z)) (𝓝 ((f,z),v)) :=
    tendsto_id.prodMk_nhds (hr ▸ ht.tendsto.comp (continuous_fst.tendsto (f,z)))
  obtain ⟨u,hu,hk,hl⟩:=(hh.and_eventually ((H.eventually (continuous_spin.continuousAt.eventually_lt_const h)).and
    ((continuous_fst.tendsto (f,z)).eventually hp))).exists
  exact hk.not_ge (hu _ hl.2)
theorem orbit_saddle (hr:Corners.Room f m) (hd:Direct f m) (hz:eligible f m z)
    (hw:vel f w=0) (hm:w≠m)
    (hh:∃ᶠu in 𝓝 (f,w),∃n G,Corners.Room u.1 n ∧ Direct u.1 n ∧
      (field u.1).PeriodicOrbit G ∧ u.2∈G):w=z:=
  excludes hr hd hz hw hm (All.limit hr.low (hh.mono fun _ ⟨_,_,hr,hd,h,hv⟩=>(on_orbit hr hd h hv).all))

end Chambers.Hinge
