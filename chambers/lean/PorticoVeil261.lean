import PorticoDust261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Compass (Keyed Threat)
def Shelter (f g:Coeff):=∀ᶠk in 𝓝 g,Ruddy k→k∈U→JoinedIn U (-f) k
def Mild (g:Coeff):=Ruddy g→ClearSky g ∧ (Keyed g→g∈U)
lemma Hearth.mild (h:Hearth g 0) (hh:Halo g 0 y) (hc:¬circuit g) (hn:¬Branded g 0):
    ∀ᶠk in 𝓝 g,Mild k:=by
  have hi:∀ᶠk in 𝓝 g,¬Threat k:=not_frequently.mp (fun he=>hn (Compass.burning h he))
  filter_upwards [warm_sky h hc hh,hi] with k hk ht he
  have h:=hk he
  refine ⟨h,fun h'=>?_⟩
  by_contra hv;exact ht ⟨h',h.1.1,yard_dir h.1,h.claim he hv,he.2⟩
lemma center_shade (h:vel f 0=0) (ht:tr f 0=0):∃ᶠg in 𝓝 f,Ruddy g ∧ Hinge.Same f g:=by
  let A:=fun t:ℝ=>Function.update f 1 (f 1-t)
  have hc:Continuous A:=by unfold A;fun_prop
  have he:A 0=f:=by simp [A]
  have hv:Tendsto A (𝓝[>] 0) (𝓝 f):=he ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hv.frequently;apply Eventually.frequently
  filter_upwards [eventually_mem_nhdsWithin] with t hv
  have h₁:vel (A t) 0=vel f 0:=by simp [A,vel,hom]
  have h₂:tr (A t) 0=tr f 0-t:=by simp [A,tr];ring
  exact ⟨⟨h₁.trans h,h₂.trans_lt (by rw [ht];exact sub_neg.mpr hv)⟩,fun p=>by simp [A,hom]⟩
lemma shade (he:vel g 0=0) (ht:tr g 0=0) (hm:∀ᶠk in 𝓝 g,Ruddy k→Corners.Room k 0 ∧ ¬circuit k):
    ∃ᶠk in 𝓝 g,Ruddy k ∧ k∈U ∧ Hinge.Same g k:=by
  intro hn
  obtain ⟨k,⟨hk,hh⟩,hg,hn⟩:=((center_shade he ht).and_eventually (hm.and (eventually_eventually_nhds.mpr hn))).exists
  obtain ⟨u,⟨hu,hv,hw⟩,hn⟩:=((hk.shade (hg hk).1 (hg hk).2).and_eventually hn).exists
  exact hn ⟨hu,hv,fun v=>(hh v).trans (hw v)⟩
lemma sheltered (h:Border f g) (he:vel g 0=0) (ht:tr g 0=0) (hm:∀ᶠk in 𝓝 g,Mild k):Shelter f g:=by
  obtain ⟨r,hr,hsub⟩:=Metric.mem_nhds_iff.mp hm
  let B:=Metric.ball g r
  have hb:B∈𝓝 g:=Metric.ball_mem_nhds g hr
  obtain ⟨a,⟨ha,hu,heq⟩,ha'⟩:=((shade he ht (hm.mono (fun _ h hr=>⟨(h hr).1.1.1,(h hr).1.2.1⟩))).and_eventually hb).exists
  let T:=fun k:Coeff=>k+(a-g)
  have hv:Tendsto T (𝓝 g) (𝓝 a):=by
    have hc:Continuous T:=by unfold T;fun_prop
    have hz:T g=a:=by unfold T;abel
    exact hz ▸ hc.tendsto g
  have hw:∀ᶠ k in 𝓝 g,Ruddy k→Keyed k→JoinedIn U k a:=by
    filter_upwards [hb,hv.eventually (Metric.isOpen_ball.mem_nhds ha'),hv.eventually (Duet.Hyper.near_join hu),
      hv.eventually ha.near] with k hg hg' hj hd hk hp
    let S:= (B∩{k|Ruddy k})∩{u:Coeff|Hinge.Same k u}
    have hx:k∈S:=⟨⟨hg,hk⟩,fun _=>rfl⟩
    have hz:vel (T k) 0=0:=by
      have hh:vel (T k) 0=vel k 0+(vel a 0-vel g 0):=by ext <;>simp [T,vel,hom]
      rw [hh,hk.1,ha.1,he,sub_self,add_zero]
    have hy:T k∈S:=⟨⟨hg',hd hz⟩,heq.step k⟩
    have hu:IsPathConnected S:=(((convex_ball g r).inter lower_convex).inter (Hinge.Same.convex k)).isPathConnected ⟨_,hx⟩
    have hi:=leading_of_good_infinity (hsub hg hk).1.1.1.inf
    exact ((hu.joinedIn _ hx _ hy).mono (fun _ h=>(hsub h.1.1 h.1.2).2 (hp.same hi h.2))).trans hj.symm
  have hi:∀ᶠk in 𝓝 g,Ruddy k→k∈U→JoinedIn U k a:=by
    filter_upwards [hm,eventually_eventually_nhds.mpr hw] with k hm hj hk hu
    obtain ⟨_,⟨hl,hr⟩,hh,hu⟩:=(((hm hk).1.dust hk).and_eventually (hj.and (Duet.Hyper.near_join hu))).exists
    exact hu.trans (hh hl hr)
  obtain ⟨q,⟨hz,ht,hj⟩,hh⟩:=(h.and_eventually hi).exists
  have hk:=hj.trans (hh ⟨hz,ht⟩ hj.target_mem)
  exact hi.mono (fun _ h hz hu=>hk.trans (h hz hu).symm)
end Chambers.Portico
