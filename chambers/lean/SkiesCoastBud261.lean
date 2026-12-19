import SkiesCoastNearHit261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine FourCycles Confinement Restoration One.Stable
variable {f:Coeff} {m:Chambers.Plane} {x y r R:ℝ} {G:Orbit}

def Budding (f:Coeff) (m:Chambers.Plane) (G:Orbit):=G∈(field f).hyperbolicNest m ∧
  ∀P x,ReturnAt (field f) G P x → tr f m*(deriv P x-1)<0

theorem budding_of_small (he:(field f).T (1,0)=0) (ht:tr f m≠0) (h:G∈(field f).hyperbolicNest m)
    (hc:G⊆Metric.ball m r) (hR:Chambers.Hopf.small f m R={G})
    (hh:∀x∈Ascend.hits (field f) m,x<r→∃K∈Chambers.Hopf.small f m R,K∩markRay m={launch m x}):
    Budding f m G:=by
  have hg:m∈(field f).good:=(disk_marks _).subset_good ⟨G,h.1⟩
  obtain ⟨y,_,hy,hr⟩:=launches h.1.1.1 h.1.2.2
  let x:=y true
  have hx:x∈Ascend.hits (field f) m:=⟨disk_return h.1.1.1 h.1.2.2 hg.1 he hy (hr true) _ ⟨hy,le_rfl⟩,
    sub_eq_zero.mpr (periodic_fixed h.1.1.1 h.1.2.2 hg.1 he hy (hr true))⟩
  have hv:x<r:=by
    have ha:=hc (hr true)
    simp only [Metric.mem_ball,launch,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,Prod.fst_add] at ha
    exact lt_of_eq_of_lt (by ring : x=m.1+x-m.1) ha.1.2
  have ha (u:ℝ) (hu:u∈Ascend.hits (field f) m) (hl:u≤x):G∩markRay m={launch m u}:=by
    obtain ⟨K,hK,hq⟩:=hh u hu (hl.trans_lt hv)
    rw [hR] at hK
    obtain rfl:=mem_singleton_iff.mp hK
    exact hq
  have ht':=lead_slope hg he hx (fun u hu hv=>launch_injective m
    (singleton_injective ((ha u hu hv).symm.trans (ha x hx le_rfl))))
  rw [delta_eq hx.1 hg.1] at ht'
  obtain ⟨K,hK,hp⟩:=hx.1.orbit hg.1 (sub_eq_zero.mp hx.2)
  have hk:launch m x∈K:=(hK.symm ▸ mem_singleton _ : launch m x∈K∩markRay m).1
  rw [hp.1.eq_of_mem h.1.1.1 hk (hr true)] at hp
  obtain ⟨_,_,hq,hn⟩:=h.2
  refine ⟨h,fun P y hP=>?_⟩
  rw [hP.deriv_eq hp]
  exact lt_of_le_of_ne ht' (mul_ne_zero ht (sub_ne_zero.mpr ((hp.deriv_eq hq).trans_ne hn)))

theorem buds (hz:vel f m=0) (ht:tr f m=0) (hd:0<Chambers.det f m) (hn:Chambers.Hopf.first f m≠0):
    ∃R>0,∀ᶠ g in 𝓝 f,vel g m=0→(field g).T (1,0)=0→tr g m*Chambers.Hopf.first f m<0→
      ∃G,Chambers.Hopf.small g m R={G} ∧ Budding g m G:=by
  obtain ⟨R,hR,he⟩:=Chambers.Hopf.cubic hz ht hd hn
  obtain ⟨r,hr,hh⟩:=near_hit (Chambers.Hopf.zeroTrace ht hd) hR
  have hc:Continuous (fun g:Coeff=>(g,m)):=by fun_prop
  refine ⟨R,hR,?_⟩
  filter_upwards [hh,(hc.tendsto f).eventually (he r hr)] with g hh h hg ha ht
  obtain ⟨G,hG,hq,hs⟩:=(h hg).2 ht
  exact ⟨G,hs,budding_of_small ha (left_ne_zero_of_mul ht.ne) hG hq hs (hh hg)⟩
end Chambers.Skies.Median.Coast