import HingeFleet261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Wheel (Guard RegularRim inner rim)
open Wheel.Wash (peg circle recenter)
open FourCycles Confinement One.Stable
variable {K G:Set Plane}
open Ascend (hits)
open Rock (D Switch)
open Ascend.Basin.Vale (passes passage)
variable {l a b u:ℝ}
open Ascend.Basin.Peak (tail tail_le)
namespace Fleet
variable (w:Fleet f)
def bad (f:Coeff):Set Plane:={z|vel f z=0 ∧ Chambers.det f z<0 ∧ tr f z≤0}
theorem guarded (h:Land f):∃K,IsClosed K ∧ Limit.AffineLocal.Expands f K ∧
    ∀ᶠi in (tail:Filter ℕ),Lift.up '' w.g i⊆K:=by
  have hf: (bad f).Finite:=(Zeros.finite (leading_of_good_infinity h.room.inf) h.room.simple).subset (fun _ he=>he.1)
  have hn:∀z∈bad f,¬w.Hit z:=by
    intro z hz hw
    have hm:z≠0:=by rintro rfl;exact hz.2.1.not_ge h.room.det.le
    have he:z=pole:=by
      apply orbit_saddle h.room h.direct (h.hot.eligible h.room h.direct) hz.1 hm
      intro hn
      obtain ⟨U,hU,W,hW,hUW⟩:=mem_nhds_prod_iff.mp hn
      obtain ⟨i,⟨v,hv,hh⟩,ht⟩:=((hw W hW).and_eventually (w.fields.eventually hU)).exists
      exact hUW (a:=(w.v i,v)) ⟨ht,hh⟩ ⟨0,w.g i,(w.land i).room,(w.land i).direct,(w.red i).orbit,hv⟩
    rw [he] at hz;exact h.hot.2.2.1.not_ge hz.2.2
  obtain ⟨K,hK,hg,hb⟩:=w.separate hf hn
  refine ⟨K,hK,⟨by rw [h.low];norm_num,?_⟩,hg⟩
  intro z hm hz hv
  have he:=finite_zero hv.ne' hz.2.1
  have hd:=(hz.2.2.resolve_right (fun hh=>hv.ne' hh.1)).2
  have hu:radial f z=0:=by
    have hx:=congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hv.ne')
  rw [Return.divS_affine _ hv.ne',hu,mul_zero,sub_zero]
  exact mul_pos hv (lt_of_not_ge fun ht=>hb z hm hv ⟨he.2,hd,ht⟩)
theorem reaches (h:Land f):
    (Tendsto w.x tail (𝓝 0) ∧ tr f 0=0) ∨ ∃x G,Tendsto w.x tail (𝓝 x) ∧ Low f x G:=by
  obtain ⟨K,hK,he,hg⟩:=w.guarded h
  have hp:=h.room
  have hv:∀ᶠi in (tail:Filter ℕ),Limit.AffineLocal.Stays (w.v i) K (launch 0 (w.x i)):=
    hg.mono fun i hi=>(w.red i).stay (w.land i) hi
  obtain ⟨z,hz,hw⟩:=Limit.AffineLocal.held hK w.fields (Limit.Inlet.localized hp.simple hp.inf)
    (Limit.Inlet.localized (Wheel.simple_rev hp.simple) (Node.neg_infinity hp.inf)) hp.inf he hv
  have ha:Tendsto w.x tail (𝓝 z.1):=by simpa [launch] using hz.fst_nhds
  have ht:z.2=0:=tendsto_nhds_unique hz.snd_nhds (by simp [launch])
  have hu:z=launch 0 z.1:=by ext <;> simp [launch,ht]
  have hx:0≤z.1:=ge_of_tendsto ha (.of_forall fun i=>(w.red i).hit.1.pos.le)
  rcases hw with ⟨hz,hk⟩|⟨G,hG,hj⟩
  · have hl:z.1=0:=le_antisymm (le_of_not_gt fun ht=>(h.axis.line _ ht).ne'
      (by rw [←hu,field_eval,hz];rfl)) hx
    have ho:z=0:=Prod.ext hl ht
    exact .inl ⟨hl ▸ ha,ho ▸ hk⟩
  right
  have hh:=hp.surround hG
  have hs:0<z.1:=hx.lt_of_ne fun hh'=>hh.1 ((show z=0 from Prod.ext hh'.symm ht) ▸ hj)
  have hj':launch 0 z.1∈G:=hu ▸ hj
  have hr:=fixed (on_rim hG hh h.axis.1 h.axis.2.2) hG hs hj'
  refine ⟨z.1,G,ha,hr,?_,hG,hj'⟩
  change deriv (Confinement.delta (field f) 0) z.1≤0
  rw [←Rock.Surge.speed h.axis.1.1 hr.1]
  apply le_of_tendsto ((Rock.Surge.measured h.axis.1.1 hr.1).tendsto.comp
    ((w.fields.prodMk_nhds tendsto_const_nhds).prodMk_nhds ha))
  filter_upwards [] with i
  simp only [comp_apply,Rock.Surge.speed (w.land i).axis.1.1 (w.red i).hit.1]
  exact (w.red i).down
end Fleet

end Chambers.Hinge
