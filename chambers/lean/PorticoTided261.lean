import PorticoHazard261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Compass (Keyed Threat)
lemma tied {S:Set Coeff} (ho:Solo f) (hn:¬Ally f) (h:ClearSky g) (hk:Keyed g) (he:Ruddy g)
    (hs:∀k∈S,Hinge.Same g k):∀ᶠk in 𝓝[S] g,JoinedIn U (-f) k ↔ JoinedIn U (-f) g:=by
  by_cases hg:g∈U
  · filter_upwards [(Duet.Hyper.near_join hg).filter_mono nhdsWithin_le_nhds] with k hi
    exact ⟨fun h=>h.trans hi.symm,fun h=>h.trans hi⟩
  have ht:Threat g:=⟨hk,h.1.1,yard_dir h.1,h.claim he hg,he.2⟩
  have hv:∀ᶠk in 𝓝 g,¬(JoinedIn U (-f) k ∧ Hinge.Same g k):=not_frequently.mp (fun hh=>hn (ht.ally ho hh))
  filter_upwards [hv.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with k hi hk
  exact iff_of_false (fun h=>hi ⟨h,hs k hk⟩) (fun h=>hg h.target_mem)
lemma sky_sheltered (h:Border f g) (he:vel g 0=0) (ht:tr g 0=0) (hm:∀ᶠk in 𝓝 g,Ruddy k→ClearSky k) (ho:Solo f) (hn:¬Ally f):Shelter f g:=by
  obtain ⟨r,hr,hsub⟩:=Metric.mem_nhds_iff.mp hm
  let B:=Metric.ball g r
  have hb:B∈𝓝 g:=Metric.ball_mem_nhds g hr
  obtain ⟨a,⟨ha,hu,heq⟩,ha'⟩:=((shade he ht (hm.mono (fun _ h hr=>⟨(h hr).1.1,(h hr).2.1⟩))).and_eventually hb).exists
  let T:=fun k:Coeff=>k+(a-g)
  have hv:Tendsto T (𝓝 g) (𝓝 a):=by
    have hc:Continuous T:=by unfold T;fun_prop
    have hz:T g=a:=by unfold T;abel
    exact hz ▸ hc.tendsto g
  have hw:∀ᶠ k in 𝓝 g,Ruddy k→Keyed k→(JoinedIn U (-f) k ↔ JoinedIn U (-f) a):=by
    filter_upwards [hb,hv.eventually (Metric.isOpen_ball.mem_nhds ha'),hv.eventually (Duet.Hyper.near_join hu),
      hv.eventually ha.near] with k hg hg' hj hd hk hp
    let S:= (B∩{k|Ruddy k})∩{u:Coeff|Hinge.Same k u}
    have hx:k∈S:=⟨⟨hg,hk⟩,fun _=>rfl⟩
    have hz:vel (T k) 0=0:=by
      have hh:vel (T k) 0=vel k 0+(vel a 0-vel g 0):=by ext <;>simp [T,vel,hom]
      rw [hh,hk.1,ha.1,he,sub_self,add_zero]
    have hy:T k∈S:=⟨⟨hg',hd hz⟩,heq.step k⟩
    have hu:IsPathConnected S:=(((convex_ball g r).inter lower_convex).inter (Hinge.Same.convex k)).isPathConnected ⟨_,hx⟩
    have hi:=leading_of_good_infinity (hsub hg hk).1.1.inf
    have hf (p q:Coeff) (h₁:p∈S) (h₂:q∈S):JoinedIn U (-f) p→JoinedIn U (-f) q:=by
      refine Hinge.walk hu.isConnected.isPreconnected (D:=fun p=>JoinedIn U (-f) p) ?_ h₁ h₂
      intro u hh
      apply tied ho hn (hsub hh.1.1 hh.1.2) (hp.same hi hh.2) hh.1.2
      exact fun v hv p=>(hh.2 p).symm.trans (hv.2 p)
    exact ⟨fun he=>(hf k _ hx hy he).trans hj.symm,fun he=>hf _ k hy hx (he.trans hj)⟩
  have hi:∀ᶠk in 𝓝 g,Ruddy k→k∈U→(JoinedIn U (-f) k ↔ JoinedIn U (-f) a):=by
    filter_upwards [hm,eventually_eventually_nhds.mpr hw] with k hm hj hk hu
    obtain ⟨_,⟨hl,hr⟩,hh,hu⟩:=(((hm hk).dust hk).and_eventually (hj.and (Duet.Hyper.near_join hu))).exists
    exact ⟨fun h=>(hh hl hr).mp (h.trans hu),fun h=>((hh hl hr).mpr h).trans hu.symm⟩
  obtain ⟨q,⟨hz,ht,hj⟩,hh⟩:=(h.and_eventually hi).exists
  have hk:=(hh ⟨hz,ht⟩ hj.target_mem).mp hj
  exact hi.mono (fun _ h hz hu=>(h hz hu).mpr hk)
lemma Border.sky (h:Border f g) (ho:Solo f) (k:Hinge.Pier.Yard g 0) (ht:tr g 0=0) (hc:¬circuit g)
    (hn:¬Ally f):Shelter f g:=by
  obtain ⟨r,hr⟩:=h.radian ho k ht hc
  exact sky_sheltered h k.1.zero ht (hot_sky k ht hc hr) ho hn
end Chambers.Portico
