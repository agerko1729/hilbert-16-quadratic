import HingeTime261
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
theorem return_order (hf:Axis f) (hb:0<tr f 0)
    (h:∀r∈Ioc 0 b,HasRay (field (back f)) 0 r)
    (hx:x∈hits (field f) 0) (hxb:x<b):
    x<ret (back f) b ∧ Rays f 0 x (ret (back f) b):=by
  let R:=ret (back f)
  have he:R x=x:=by
    have hh:=back_hit hx.1
    rwa [show ret f x=x from sub_eq_zero.mp hx.2] at hh
  have hv:(field (back f)).trace 0<0:=by
    rw [field_trace,←flip_zero,back,reflect_tr,smul_tr]
    exact mul_neg_of_neg_of_pos (by norm_num) hb
  have hp:=hx.1.pos
  have ht:=h b ⟨hp.trans hxb,le_rfl⟩
  have hc {a y:ℝ} (ha:0<a) (hy:y≤b):ContinuousOn R (Icc a y):=fun z hz=>
    ((h z ⟨ha.trans_le hz.1,hz.2.trans hy⟩).regular hf.mirror.1.1).1.continuousAt.continuousWithinAt
  have hk:x<R b:=by
    by_contra! hn
    obtain ⟨a,h₁,h₂⟩:=((show ∀ᶠa in 𝓝[>] (0:ℝ),a∈Ioo 0 (min x (R b)) from Ioo_mem_nhdsGT (lt_min hp ht.pos')).and
      ((sink_sign ⟨hf.mirror.1,hv⟩).filter_mono nhdsWithin_le_nhds)).exists
    have ha:=lt_of_lt_of_le h₁.2 (min_le_left ..)
    have hd:R a<a:=sub_neg.mp (h₂ (h a ⟨h₁.1,(ha.trans hxb).le⟩))
    have hne:R b∈Icc (R a) (R x):=⟨(hd.trans (h₁.2.trans_le (min_le_right ..))).le,he.symm ▸ hn⟩
    obtain ⟨c,hc',hh⟩:=intermediate_value_Icc ha.le (hc h₁.1 hxb.le) hne
    have hm:=back_hit (h c ⟨h₁.1.trans_le hc'.1,hc'.2.trans hxb.le⟩)
    change ret (back (back f)) (R c)=c at hm
    rw [hh] at hm
    exact (hc'.2.trans_lt hxb).ne (hm.symm.trans (back_hit ht))
  refine ⟨hk,?_⟩
  intro u hu
  have hne:u∈Icc (R x) (R b):=by rwa [he]
  obtain ⟨c,ha,rfl⟩:=intermediate_value_Icc hxb.le (hc hp le_rfl) hne
  have hm:=back_ray hf.mirror (h c ⟨hp.trans_le ha.1,ha.2⟩)
  rwa [twice] at hm
theorem Fall.last (hf:Fall f m a b) (he:vel f m=0):∃x∈Ioo a b,x∈hits (field f) m ∧
    ∀u∈Ioc x b,gap f m u<0:=by
  let J:=Icc a b ∩ (gap f m) ⁻¹' Ici 0
  have hc:=hf.ray.cont he
  have hj:IsCompact J:=isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨x,⟨hx,hh⟩,hk⟩:=hj.exists_isGreatest ⟨a,⟨le_rfl,hf.ab.le⟩,hf.l.le⟩
  have hxb:=hx.2.lt_of_ne (by rintro rfl;exact hf.u.not_ge hh)
  have hm (u:ℝ) (hu:u∈Ioc x b):gap f m u<0:=lt_of_not_ge fun hy=>hu.1.not_ge (hk ⟨⟨hx.1.trans hu.1.le,hu.2⟩,hy⟩)
  have h₀:gap f m x=0:=by
    refine le_antisymm ?_ hh
    by_contra! hp
    obtain ⟨y,hy,hz⟩:=(hf.ray.mono hx.1 le_rfl).root he hxb (mul_neg_of_pos_of_neg hp hf.u)
    exact (hm y ⟨hy.1,hy.2.le⟩).ne hz.2
  exact ⟨x,⟨hx.1.lt_of_ne (by rintro rfl;exact hf.l.ne' h₀),hxb⟩,⟨hf.ray x hx,h₀⟩,hm⟩

end Chambers.Hinge
