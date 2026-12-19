import SpringGap261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
theorem horizontal (p:Raw):(field p.make).T (1,0)=0:=by simp [field,Raw.make,Field.T,Field.quad,Poly.quad,Poly.eval]
theorem signs (hg:m∈(field f).good) (ht:0<(field f).trace m) (hh:(field f).T (1,0)=0)
    (hx:x∈hits (field f) m) (hd:0<deriv (Confinement.delta (field f) m) x):
    ∃z,Surge.Fold.Divided ((f,m),z):=by
  obtain ⟨G,hG,hr⟩:=hx.1.orbit hg.1 (sub_eq_zero.mp hx.2)
  have he:launch m x∈G:=(hG.symm.subset (mem_singleton _)).1
  have hb:=disk_return hr.periodic (periodic_inside hr.periodic hg hh he) hg.1 hh hx.1.pos he
  have ha:=eventually_nhdsWithin_sign_eq_of_deriv_pos hd hx.2
  obtain ⟨b,hh',hu⟩:=((ha.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hx.1.pos)).exists
  rw [sign_neg (sub_neg.mpr hu.2)] at hh'
  have hp:=sign_eq_neg_one_iff.mp hh'
  obtain ⟨a,hk,h⟩:=(((source_sign hg ht).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu.1)).exists
  have hl:Switch (field f) m a b:=⟨h.2,fun y hy=>hb y ⟨h.1.trans_le hy.1,hy.2.trans hu.2.le⟩,
    mul_neg_of_pos_of_neg (hk (hb _ ⟨h.1,(h.2.trans hu.2).le⟩)) hp⟩
  have hv:∀ᶠy in 𝓝 x,HasRay (field f) m y:=(continuousAt_const.prodMk continuousAt_id).eventually (passes hg.1 hx.1).2
  obtain ⟨l,r,hv,hr⟩:=mem_nhds_iff_exists_Ioo_subset.mp hv
  obtain ⟨c,hh',hc⟩:=((ha.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hv.2)).exists
  rw [sign_pos (sub_pos.mpr hc.1)] at hh'
  refine ⟨b,a,c,hl,hu.2.trans hc.1,?_,mul_neg_of_neg_of_pos hp (sign_eq_one_iff.mp hh')⟩
  intro y hy
  rcases le_total y x with ht|ht
  · exact hb y ⟨hu.1.trans_le hy.1,ht⟩
  exact hr ⟨hv.1.trans_le ht,hy.2.trans_lt hc.2⟩
theorem Family.strong (h:Family p M N) (ha:Open p m)
    (hx:x∈hits (field p.make) m) (hd:0<deriv (Confinement.delta (field p.make) m) x):Double p m:=by
  obtain ⟨u,hu⟩:=signs ha.2.2 (ha.2.1.trans_eq (field_trace ..).symm) (horizontal p) hx hd
  exact ⟨h.loads ha hu,ha.2.1⟩
end Chambers.Rock.Spring