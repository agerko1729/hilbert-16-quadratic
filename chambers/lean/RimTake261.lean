import RimSheet261
import NestChange261

/-! The rim sections vary continuously up to the seams and common
apex. At a moving point their velocity is the physical velocity
divided by its normal component. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Face
open Chambers.Affine
variable {B : Face} {f : Coeff} {K : Set Plane} {b e t : ℝ} {h : Guard f K}

def Ridge.take (g : Ridge B h b) (he : e≠0) (t : ℝ) : Plane :=
  if ht : t ∈ Icc 0 (B.radius h b) then (g.exists_at he ht).choose else 0

theorem Ridge.spec (g : Ridge B h b) (he : e≠0) (ht : t ∈ Icc 0 (B.radius h b)) :
    g.take he t ∈ B.part K b e ∧ B.X (g.take he t)=t := by
  rw [take,dite_eq_left ht]; exact (g.exists_at he ht).choose_spec

theorem Ridge.top (g : Ridge B h b) (he : e≠0) : g.take he (B.radius h b)=B.boundary h b := by
  have ha := g.spec he (right_mem_Icc.mpr (B.pos h b).le)
  exact g.unique he ha.1 (memPart h (by simp)) (ha.2.trans (B.x_point _ _).symm)

theorem Ridge.cont (g : Ridge B h b) (he : e≠0) : ContinuousOn (g.take he) (Icc 0 (B.radius h b)) := by
  intro t ht V hv
  let S := B.part K b e ∩ (interior V)ᶜ
  have hc : IsClosed (B.X '' S) := ((compactPart h).inter_right isOpen_interior.isClosed_compl).image
    B.cont_x |>.isClosed
  have hn : t ∉ B.X '' S := by
    rintro ⟨p,⟨hp,hn⟩,heq⟩
    have hq := g.spec he ht
    rw [g.unique he hp hq.1 (heq.trans hq.2.symm)] at hn
    exact hn (mem_interior_iff_mem_nhds.mpr hv)
  have hh : ∀ᶠ u in 𝓝[Icc 0 (B.radius h b)] t, u ∉ B.X '' S :=
    mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hn)
  change ∀ᶠ y in 𝓝[Icc 0 (B.radius h b)] t, g.take he y ∈ V
  filter_upwards [hh,self_mem_nhdsWithin] with u hu ht
  exact interior_subset (by by_contra hn;exact hu ⟨_,⟨(g.spec he ht).1,hn⟩,(g.spec he ht).2⟩)

theorem Ridge.tangent (g : Ridge B h b) (he : e≠0) (ht : t ∈ Ioo 0 (B.radius h b))
    (hn : B.X (vel f (g.take he t)) ≠ 0) :
    HasDerivAt (g.take he) ((B.X (vel f (g.take he t)))⁻¹ • vel f (g.take he t)) t := by
  let q := g.take he t
  let s := B.u ∘ g.take he
  have hm := g.spec he (Ioo_subset_Icc_self ht)
  have hx : 0 < B.X q := hm.2.symm ▸ ht.1
  have hr : B.radius h (s t)=t := ((B.is_rim h hx).mp hm.1.1).symm.trans hm.2
  have hq : B.boundary h (s t)=q := by rw [boundary,hr];exact (congrArg (B.point (s t)) hm.2.symm).trans (B.coords hx.ne').symm
  have hu : vel f q≠0 := by intro he;apply hn;rw [show vel f (g.take _ t)=0 from he,X,act_zero];rfl
  have hp : 0<spin f (B.boundary h (s t)) := by rw [hq]; exact (h.moving hm.1.1).resolve_right hu
  let a := B.angular f t (s t)
  let D := B.X (vel f q)
  let E := B.Y (vel f q)
  have ha : 0<a := by simpa only [hr] using B.positive h.toRotor _ _ hp
  have hD : D=t*B.growth f t (s t) := by
    unfold D X
    rw [←B.speed,←hq,boundary,B.point_frame,hr,Polar.polar (B.base h.toRotor)]
    rfl
  have hE : t*a=E-s t*D := by
    have hh := B.field_spin h.toRotor (B.radius h (s t)) (s t)
    rw [spin,←act_wedge,B.point_frame,show B.point (s t) (B.radius h (s t))=q from hq,hr] at hh
    change t*E-(t*s t)*D=t^2*a at hh
    apply mul_left_cancel₀ ht.1.ne'
    linear_combination -hh
  have hd : HasDerivAt (B.radius h) (D/a) (s t) := by
    have hh := B.rim_d h hp
    rwa [slopeAt,hr,←hD] at hh
  have hc : ContinuousAt s t := (B.cont_u hx.ne').comp
    ((g.cont he).continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hi : ∀ᶠ y in 𝓝 t, B.radius h (s y)=y ∧ g.take he y=act B.M (y,y*s y) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    obtain ⟨hz,hx⟩ := g.spec he (Ioo_subset_Icc_self hy)
    have hpos := hx.symm ▸ hy.1
    refine ⟨((B.is_rim h hpos).mp hz.1).symm.trans hx,?_⟩
    have heq := B.view hpos.ne'
    rw [hx] at heq
    rw [show (y,y*s y)=act B.N (g.take he y) from heq.symm,N,act_inv _ _ B.posM.ne']
  have hv := HasDerivAt.of_local_left_inverse hc hd (div_ne_zero hn ha.ne') (hi.mono fun _ h => h.1)
  have hh := (hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).fun_mul hv)
  have hz := ((linear B.M).hasFDerivAt.comp_hasDerivAt t hh).congr_of_eventuallyEq (hi.mono fun _ h => h.2)
  apply hz.congr_deriv
  change act B.M (1,1*s t+t*(D/a)⁻¹) = D⁻¹ • vel f q
  have hp : (1,1*s t+t*(D/a)⁻¹) = D⁻¹ • act B.N (vel f q) := by
    change (1,1*s t+t*(D/a)⁻¹) = (D⁻¹*D,D⁻¹*E)
    have hh : D≠0 := hn
    refine Prod.ext (inv_mul_cancel₀ hh).symm ?_
    dsimp only
    field_simp
    linarith only [hE]
  rw [hp,act_scale,N,act_inv _ _ B.posM.ne']

end Chambers.Wheel.Face
