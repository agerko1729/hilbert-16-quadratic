import HoldFund261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (w X D Box)
open Glide (K)
variable {f:Coeff} {P:Base} {r:ℝ}
theorem generic_start (h:state f P):∃Q s,(Q,s)∈riders f ∧ K Q≠ -1:=by
  obtain ⟨r,hr⟩:=h.1
  let B:=steer P r
  have ht:=reach hr (show P∈closure (space f) from subset_closure h) (curve0 B hr.root)
    (departure B (add_pos hr.axis hr.width))
  obtain ⟨t,hq⟩:=ht.exists
  let Q:=curve P r B t
  have hc:Q∈space f:=interior_subset hq
  by_cases he:K Q= -1
  swap
  · obtain ⟨s,hs⟩:=hc.1
    exact ⟨Q,s,⟨hc,hs⟩,he⟩
  let T:=fun t:ℝ=>Q+t • ((((1,0),(0,0)),0):Base)
  have hh:Continuous T:=by unfold T;fun_prop
  have hj:T 0=Q:=by simp [T]
  have hi:Tendsto T (𝓝[>] (0:ℝ)) (𝓝 Q):=hj ▸ (hh.tendsto _).mono_left nhdsWithin_le_nhds
  obtain ⟨x,hx,hy⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and
    (hi.eventually (mem_interior_iff_mem_nhds.mp hq))).exists
  obtain ⟨s,hs⟩:=hy.1
  refine ⟨T x,s,⟨hy,hs⟩,?_⟩
  have hv:K (T x)=K Q+x:=by simp [T,K,Base.a,Base.b];ring
  rw [hv,he];linarith only [hx]

structure Stop (f:Coeff) (P:Base) (r:ℝ) : Prop extends Shut P r where
  edge : Edge f (P,r)
  height : 0<P.a
  span : 0<w P r
  two : 0<D P
  tick : 0<meter P
  push : 0<Rich.pressure P r
  finish : ¬Box P r
theorem no_max {k l d c n a M:ℝ} (hb:Budget k d c n a)
    (ht:(P,r)∈fund f k l d c n a) (hm:IsMaxOn (saved M) (fund f k l d c n a) (P,r))
    (he:0<M+tax P r) : ¬Box P r:=by
  intro hv
  obtain ⟨t,ht,hh⟩:=((next_point hb ht hv).and (earns hv he)).exists
  exact hh.not_ge (hm ht)
theorem win {k l d c n a M:ℝ} (hb:Budget k d c n a) (hd:0<d) (hk:k≠ -1)
    (ht:(P,r)∈fund f k l d c n a) (hm:IsMaxOn (saved M) (fund f k l d c n a) (P,r))
    (he:0<M+tax P r) (hv:0<saved M (P,r)) : Stop f P r:=by
  have hh:Edge f (P,r):=ht.1.1
  have hl:Shut P r:=hh.close (hd.trans_le ht.1.2.2.2.1)
  have hu:0<stock (P,r):=pos_of_mul_pos_right hv (Real.exp_pos (M*P.d)).le
  obtain ⟨hw,hD,ht',hp⟩:=retained hl hu
  exact ⟨hl,hh,hl.positive (ht.1.2.1.trans_ne hk),hw,hD,ht',hp,no_max hb ht hm he⟩
theorem stop_of (hr:(P,r)∈riders f) (hk:K P≠ -1):∃Q s,Stop f Q s:=by
  let k:=K P
  let c:= -P.first
  let d:=P.d
  let l:=P.z
  have h:Box P r:=hr.2
  obtain ⟨n,a,hb⟩:=budget (d:=d) (c:=c) hk
  let F:=fund f k l d c n a
  have hv:-c≤reserve n a P:=by
    unfold reserve c
    have hn:P.d≤n:=hb.1
    linarith only [mul_nonpos_of_nonneg_of_nonpos hb.2.1.le (sub_nonpos.mpr hn)]
  have hs:(P,r)∈F:=⟨⟨subset_closure hr,rfl,rfl,le_rfl,(room hv hb.2.1 h.merit.le).le⟩,by simp [c],hv⟩
  obtain ⟨M,hM⟩:=rate_bound (f:=f) (l:=l) (t:=top n c a) h.time hk
  have hf:IsCompact F:=fund_compact h.time
  obtain ⟨⟨Q,s⟩,ht,hm⟩:=hf.exists_isMaxOn ⟨_,hs⟩ (csaved (M:=M)).continuousOn
  have hh:0<saved M (P,r):=mul_pos (Real.exp_pos (M*P.d)) (stock_pos h)
  have hv:0<saved M (Q,s):=hh.trans_le (hm hs)
  have hh:0<M+tax Q s:=hM (Q,s) ht.1
  exact ⟨Q,s,win hb h.time hk ht hm hh hv⟩
theorem land (h:state f P):∃Q s,Stop f Q s:=by
  obtain ⟨Q,s,hq,hk⟩:=generic_start h
  exact stop_of hq hk
end Chambers.Sct.Hold