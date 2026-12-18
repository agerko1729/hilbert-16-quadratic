import SctJumpFold261

/-! Two forced changes of the displacement
    exclude neutral returns, even outside the
    interval on which changes are witnessed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
variable {a : Site→Plane} {v : Site} {x y z l r t : ℝ}
theorem uphill {f : ℝ→ℝ} (h : ContinuousOn f (Icc l r)) (hx : x∈Ioo l r)
    (hl : f l<0) (hr : 0<f r) (he : f x=0) (hd : deriv f x=0)
    (hu : ∀ y∈Ioo l r,f y=0→y=x) : iteratedDeriv 2 f x=0:=by
  have hb : ∀ y∈Ioo l x,f y<0:=by
    intro y hy
    by_contra! hn
    obtain ⟨t,ht,hz⟩:=intermediate_value_Icc hy.1.le (h.mono (Icc_subset_Icc_right (hy.2.trans hx.2).le)) ⟨hl.le,hn⟩
    have hb : l<t:=ht.1.lt_of_ne (fun he=>hl.ne (he.symm ▸ hz))
    exact (ht.2.trans_lt hy.2).ne (hu t ⟨hb,ht.2.trans_lt (hy.2.trans hx.2)⟩ hz)
  have ha : ∀ y∈Ioo x r,0<f y:=by
    intro y hy
    by_contra! hn
    obtain ⟨t,ht,hz⟩:=intermediate_value_Icc hy.2.le (h.mono (Icc_subset_Icc_left (hx.1.trans hy.1).le)) ⟨hn,hr.le⟩
    have hb : t<r:=ht.2.lt_of_ne (fun he=>hr.ne' (he ▸ hz))
    exact (hy.1.trans_le ht.1).ne' (hu t ⟨(hx.1.trans hy.1).trans_le ht.1,hb⟩ hz)
  have hc:=h.continuousAt (Icc_mem_nhds hx.1 hx.2)
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  rcases lt_trichotomy (deriv (deriv f) x) 0 with h|h|h
  · obtain ⟨t,ht,hu⟩:=((show ∀ᶠ t in 𝓝[>] x,t∈Ioo x r from Ioo_mem_nhdsGT hx.2).and
       ((isLocalMax_of_deriv_deriv_neg h hd hc).filter_mono nhdsWithin_le_nhds)).exists
    exact ((hu.trans_eq he).not_gt (ha t ht)).elim
  · exact h
  obtain ⟨t,ht,hu⟩:=((show ∀ᶠ t in 𝓝[<] x,t∈Ioo l x from Ioo_mem_nhdsLT hx.1).and
    ((isLocalMin_of_deriv_deriv_pos h hd hc).filter_mono nhdsWithin_le_nhds)).exists
  exact ((he.symm.trans_le hu).not_gt (hb t ht)).elim
theorem downhill {f : ℝ→ℝ} (h : ContinuousOn f (Icc l r)) (hx : x∈Ioo l r)
    (hl : 0<f l) (hr : f r<0) (he : f x=0) (hd : deriv f x=0)
    (hu : ∀ y∈Ioo l r,f y=0→y=x) : iteratedDeriv 2 f x=0:=by
  have hq:=uphill (f:= -f) h.neg hx (neg_neg_of_pos hl) (neg_pos.mpr hr)
    (by simp [he]) (by simp [hd]) (fun y h hf=>hu y h (neg_eq_zero.mp hf))
  simpa only [iteratedDeriv_neg,neg_eq_zero] using hq

namespace Frame
variable (h : Frame v a)
include h
theorem rival (k : Fixed v) (u : Unit a v x) (w : Hit a v y) (t : Hit a v z) (hyw : x≠y) :
    z=x ∨ z=y:=by
  rcases lt_trichotomy z y with ht|ht|ht
  · exact .inl ((h.no_more k u t w ht).resolve_right hyw).symm
  · exact .inr ht
  exact .inl ((h.no_more k u w t ht).resolve_left hyw).symm
theorem pair_free (k : Fixed v) (hh : window a v l r) (ht : t∈Ioo l r)
    (hl : D a (l,v)<0) (hp : 0<D a (t,v)) (hr : D a (r,v)<0) : F v∈U :=by
  let f:=scalar a v
  have hb (y : ℝ) (hy : y∈Icc l r) (hz : f y=0):Hit a v y:=⟨h.zero,h.pos,hh y hy,sub_eq_zero.mp hz⟩
  have hc : ContinuousOn f (Icc l r):=fun y hy=>
    (((hh y hy).regular h.zero).1.sub analyticAt_id).continuousAt.continuousWithinAt
  have hi : Icc l t⊆Icc l r:=Icc_subset_Icc_right ht.2.le
  have hj : Icc t r⊆Icc l r:=Icc_subset_Icc_left ht.1.le
  obtain ⟨x,hx,hzx⟩:=intermediate_value_Ioo ht.1.le (hc.mono hi) ⟨hl,hp⟩
  obtain ⟨y,hy,hzy⟩:=intermediate_value_Ioo' ht.2.le (hc.mono hj) ⟨hr,hp⟩
  have ax:=hb x (hi (Ioo_subset_Icc_self hx)) hzx
  have ay:=hb y (hj (Ioo_subset_Icc_self hy)) hzy
  have hxy:=hx.2.trans hy.1
  apply h.regular
  intro z u
  have hd : deriv f z=0:=(dr_eq (h.at_hit u.1).differentiableAt).symm.trans u.2
  rcases h.no_more k u ax ay hxy with he|he
  · subst z
    apply (h.guarded k u ay hxy.ne).1
    apply uphill (hc.mono hi) hx hl hp hzx hd
    intro w hw hz
    exact (h.rival k u ay (hb w (hi (Ioo_subset_Icc_self hw)) hz) hxy.ne).resolve_right (hw.2.trans hy.1).ne
  subst z
  apply (h.guarded k u ax hxy.ne').1
  apply downhill (hc.mono hj) hy hp hr hzy hd
  intro w hw hz
  exact (h.rival k u ax (hb w (hj (Ioo_subset_Icc_self hw)) hz) hxy.ne').resolve_right (hx.2.trans hw.1).ne'
end Frame
end Chambers.Sct.Jump
