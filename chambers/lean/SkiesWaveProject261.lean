import SkiesWaveBand261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel Lift
open Jet.Patch (line)
variable {p C e l s t d D h R ρ:ℝ} {x y:Box} {q:Plane} {K:Set Plane}
theorem bound_speed {z u:ℝ} (hx:Band p x e l D d R ρ) (hz:z∈Icc (-1) d) (hv:|run p x e z u l|≤R):
    |u|≤2*R+2:=by
  obtain ⟨_,hf,hh,_⟩:=hx.clamp z hz
  have he:coef p x z l*u=run p x e z u l-run p x e z 0 l:=by unfold coef run ψ;ring
  have hc:0≤coef p x z l:=(by norm_num:0≤(1:ℝ)/2) |>.trans hf
  have hw:coef p x z l*|u|≤R+1:=by
    rw [←abs_of_nonneg hc,←abs_mul,he]
    exact (abs_sub _ _).trans (add_le_add hv hh)
  linarith only [hw,mul_le_mul_of_nonneg_right hf (abs_nonneg u)]
theorem project (hc:0<C) (hx:Band p x e l D d R ρ) (hd:D<d) (hD:0≤D)
    (hy:Base p y) (ha:Base p (line y (drive p x) l)) (hi:d≤b (line y (drive p x) l))
    (hk:Canvas C D R ρ (g p C y s) K)
    (hv:∀q∈mask d R ρ,signed p x e q.1 q.2 l y s h<0):
    Nonempty (Screen (Sct.reverse (g p C (line y (drive p x) l) h)) (g p C y s) K):=by
  have hZ:ContinuousOn (Z C) (closure (inner K)):=fun q hq=>(wall (hk.right q hq).1).fst.continuousWithinAt
  obtain ⟨v,hv',hm⟩:=hk.guard.compact_inner.exists_isMinOn ⟨0,subset_closure hk.guard.origin⟩ hZ
  have hz:=xpos (hk.right v hv').1
  let L:=rect ((Z C v-1)/2) ((D+d)/2) (2*R+2)
  have hL (q:Plane) (hq:q∈L):0<1+q.1 ∧ q.1<d:=by
    exact ⟨by linarith only [hz,hq.1.1],by linarith only [hd,hq.1.2]⟩
  have hR:L⊆rect (-1) d (2*R+2):=fun q hq=>⟨⟨by linarith only [(hL q hq).1],(hL q hq).2.le⟩,hq.2⟩
  let S:=undo C '' L
  have hS:IsCompact S:=by
    apply (show IsCompact L from isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    intro q hq
    exact ((show Continuous flipY by unfold flipY;fun_prop).continuousAt.comp
      (chart_c hc (hL _ hq).1)).continuousWithinAt
  have hJ:S⊆zone C d:=by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨hq,hq'⟩:=hL _ hq
    constructor
    · rw [undo,flipY_twice,ypos hc hq];exact one_div_pos.mpr hq
    rw [rad_undo hc hq];exact hq'
  have keeps:zone C d∩out p C x e l ⁻¹' inner K⊆S:=by
    rintro q ⟨hq,he⟩
    let u:=rad C q
    have hl:0<1+u.1:=xpos hq.1
    have hu:u.1∈Icc (-1) d:=⟨by linarith only [hl],hq.2.le⟩
    have hp:=place_eq (e:=e) hc (hx.toSpan.pass hq).2
    have hw:=hk.right _ (subset_closure he)
    have h₁:Z C v≤top p x u.1 l:=(hm (subset_closure he)).trans_eq (congrArg Prod.fst hp)
    have h₂:top p x u.1 l≤D:=(congrArg Prod.fst hp).symm.trans_le hw.2.1
    have h₃:|run p x e u.1 u.2 l|≤R:=(congrArg (fun v:Plane=>|v.2|) hp).symm.trans_le hw.2.2
    obtain ⟨hf,_,_,hh⟩:=hx.clamp u.1 hu
    refine ⟨u,⟨⟨?_,by linarith only [hh,h₂]⟩,abs_le.mp (bound_speed hx hu h₃)⟩,undo_rad hc hq.1⟩
    linarith only [top_scale p x u.1 l,h₁,mul_le_mul_of_nonneg_left hf hl.le]
  refine ⟨⟨out p C x e l,zone C d,S,wall_open _ _,wall0 (hD.trans_lt hd),out0 _ _ _ _ _,
    (fun q hq=>(out_c hc hq.1 (hx.toSpan.pass hq).1 (hx.toSpan.pass hq).2).continuousWithinAt),
    hS,keeps,hJ,hk.guard,hk.moving,?_,?_⟩⟩
  · intro P hP u hu hq hr
    apply hx.toSpan.turn hc hy ha hP hu (hJ hq)
    have he:=hk.away _ hr
    rw [place_eq hc (hx.toSpan.pass (hJ hq)).2] at he
    have hrect:rad C (affine (P u))∈rect (-1) d (2*R+2):=by
      obtain ⟨v,hv',hw⟩:=hq
      rw [←hw,rad_undo hc (hL v hv').1];exact hR hv'
    exact hv _ ⟨hrect,by change ρ/2≤‖rad C (affine (P u))‖;linarith only [hx.close _ hrect,he]⟩
  exact fun q hq=>gate hc ha (hJ hq).1 ((hJ hq).2.trans_le hi)
end Chambers.Skies.Median.Coast.Wave