import PorticoPennShrink261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Penn
open Data (a b c d H R P score two)
variable {u z:Data} {r s K J l:ℝ}
namespace Trace
variable {T:Trace}
lemma high (h:∀t∈Ico (0:ℝ) 1,∃s,T.Step t s) (ha:Ready (T.here 0))
    (hi:Tendsto (fun t=>T.U t*T.V t) (𝓝[<] 1) (𝓝 0))
    (hd:Tendsto (fun t=>T.U t*N T.K (T.U t) (T.V t)) (𝓝[<] 1) (𝓝 0)):
    ∃t∈Ico (0:ℝ) 1,0≤score (T.here t):=by
  by_contra! hn
  have hr (t:ℝ) (ht:t∈Ico (0:ℝ) 1):0<a (T.here t):=
    (sure (fun s hs=>h s ⟨hs.1,hs.2.trans_lt ht.2⟩) ha
      (fun s hs=>(hn s ⟨hs.1,hs.2.trans_lt ht.2⟩).le) t ⟨ht.1,le_rfl⟩).1
  have hh:∀ᶠt in 𝓝[<] (1:ℝ), -(1/4)<T.U t*T.V t ∧ 0<t:=
    (hi.eventually (lt_mem_nhds (by norm_num:-(1/4:ℝ)<0))).and
      ((lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  obtain ⟨l,hl,hg⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp hh
  have hinc:StrictMonoOn (a ∘ T.here) (Ioo l 1):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro t ht;obtain ⟨_,hh⟩:=h t ⟨(hg ht).2.le,ht.2⟩;exact hh.da.continuousAt.continuousWithinAt
    intro t ht
    have ht':=interior_subset ht
    have ht'':t∈Ico (0:ℝ) 1:=⟨(hg ht').2.le,ht'.2⟩
    obtain ⟨s,hs⟩:=h t ht''
    rw [hs.da.deriv]
    have h₁:0<(T.U t)^2+(T.V t)^2+4*T.U t*T.V t+1:=by linarith only [(hg ht').1,sq_nonneg (T.U t),sq_nonneg (T.V t)]
    have h₂:=hn _ ht''
    unfold score at h₂
    exact mul_pos hs.1 (sub_pos.mpr ((show c (T.here t)<0 by linarith only [hr _ ht'',h₂]).trans (mul_pos (hr _ ht'') h₁)))
  obtain ⟨x,hx,hx'⟩:=exists_between (show l<1 from hl)
  have hp:=hr x ⟨(hg ⟨hx,hx'⟩).2.le,hx'⟩
  obtain ⟨y,hy,hh⟩:=((show ∀ᶠt in 𝓝[<] (1:ℝ),t∈Ioo x 1 from Ioo_mem_nhdsLT hx').and
    (hd.eventually (lt_mem_nhds (show -a (T.here x)/2<0 by linarith only [hp])))).exists
  have hy':y∈Ioo l 1:=⟨hx.trans hy.1,hy.2⟩
  have hi:a (T.here x)<a (T.here y):=hinc ⟨hx,hx'⟩ hy' hy.1
  have hq:=hn y ⟨(hg hy').2.le,hy.2⟩
  have hj:score (T.here y)=a (T.here y)+T.U y*(a (T.here y)*T.V y+N T.K (T.U y) (T.V y)):=rfl
  rw [hj] at hq
  linarith only [hq,hh,hi,hp,mul_lt_mul_of_pos_left (hg hy').1 (hp.trans hi)]
lemma soar (h:∀t∈Icc (0:ℝ) y,∃s,T.Step t s) (ha:0<a (T.here 0)) (hy:0≤y)
    (h₀:Data.Pennant f (T.here 0,T.V 0)) (ho:Solo f) (hp:0≤score (T.here y)):
    ∃z,Data.Crest f z:=by
  let G:=score ∘ T.here
  have hc:ContinuousOn G (Icc 0 y):=by
    intro t ht;obtain ⟨_,hs⟩:=h _ ht;exact (Data.ratio.continuousAt.comp hs.ode.continuousAt).continuousWithinAt
  let S:=Icc (0:ℝ) y ∩ G ⁻¹' Ici 0
  have hs:IsCompact S:=isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨x,⟨hx,he⟩,hh⟩:=hs.exists_isLeast ⟨y,⟨hy,le_rfl⟩,hp⟩
  have hx':0<x:=hx.1.lt_of_ne (fun hi=>h₀.1.2.1.not_ge (hi.symm ▸ he))
  have hn (t:ℝ) (ht:t∈Ico (0:ℝ) x):score (T.here t)<0:=lt_of_not_ge (fun hm=>ht.2.not_ge (hh ⟨⟨ht.1,ht.2.le.trans hx.2⟩,hm⟩))
  have hz:score (T.here x)=0:=by
    obtain ⟨_,hs⟩:=h _ hx
    refine le_antisymm ?_ he
    by_contra! hb
    obtain ⟨t,ht,hh⟩:=((show ∀ᶠt in 𝓝[<] x,t∈Ioo 0 x from Ioo_mem_nhdsLT hx').and
      (((Data.ratio.continuousAt.comp hs.ode.continuousAt).eventually_const_lt hb).filter_mono nhdsWithin_le_nhds)).exists
    exact (hn t ⟨ht.1.le,ht.2⟩).not_ge hh.le
  have hi (t:ℝ) (ht:t∈Icc (0:ℝ) x):∃s,T.Step t s:=h t ⟨ht.1,ht.2.trans hx.2⟩
  have hv:=sure hi ⟨ha,h₀.1.1⟩ (by
    intro t ht;rcases ht.2.eq_or_lt with he|he
    · rw [he,hz]
    exact (hn t ⟨ht.1,he⟩).le)
  let M:=fun t=>(T.here t,T.V t)
  have hm (t:ℝ) (ht:t∈Icc (0:ℝ) x):Data.Fly M t:=by
    obtain ⟨s,hs⟩:=hi _ ht
    obtain ⟨ha,hl⟩:=hv _ ht
    exact ⟨hs.ode.continuousAt.prodMk hs.2.2.2.2.2.continuousAt,hl,ha.ne',hs.lock.zero,_,_,hs.ode,bolt ha hs.1⟩
  exact ((show Data.Pennant f (M 0) from h₀).fly ho hx' hm hn hz).1.crest ho
end Trace
end Penn
end Chambers.Portico
