import SkiesWaveDisplace261
import SkiesWaveCubic261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel
open Jet.Patch (line line_zero)
variable {p C R s t:ℝ} {x:Box} {G:Set Plane}
theorem surrounds (hc:0<C) (hx:Base p x) (ht:Turns (F p C x s)) (hG:(field (F p C x s).f).PeriodicOrbit G):
    Orb p C x s G:=by
  have hr:=hx.ready hc s
  unfold Orb;rw [←at_mark p C x s]
  exact ⟨hG,wraps hr ht _ hG,hr.zn.2.1⟩
def quiet (p C:ℝ) (x:Box) (s R:ℝ):=∀G,Orb p C x s G→G⊆Metric.ball (mark C) R
theorem nearby (hc:0<C) (hx:Base p x) (hk:L p x<0):
    ∃R>0,∀ᶠu:Box×ℝ in 𝓝 (x,0),quiet p C u.1 u.2 R→
      (u.2=0→Void (F p C u.1 u.2)) ∧ (0<u.2→Few (F p C u.1 u.2).f (mark C)):=by
  have hr:=hx.roots hc
  have he:(data p C x).q=mark C:=Data.zenith _
  have hz:=hr.zn.2.1
  have hd:=hr.marked.2.1.2
  have ht:tr (data p C x).f (data p C x).q=0:=hx.weak hc
  rw [he] at hz hd ht
  have hn:=firstneg hc hx hk
  obtain ⟨R,hR,h₁⟩:=Hopf.weak_near hz ht hd hn.ne
  obtain ⟨S,hS,h₂⟩:=buds hz ht hd hn.ne
  have hu:Tendsto (fun u:Box×ℝ=>(F p C u.1 u.2).f) (𝓝 (x,0)) (𝓝 (data p C x).f):=by
    simpa only [zeroF hc hx] using (field_ct p C).tendsto (x,0)
  have hm:∀ᶠu:Box×ℝ in 𝓝 (x,0),Turns (F p C u.1 u.2):=by
    apply Jet.Patch.turns_near (F:=fun u:Box×ℝ=>F p C u.1 u.2) (field_ct p C).continuousAt (by simp only [at_mark];fun_prop)
    rw [zeroF hc hx];exact weak_turn hr (hx.weak hc)
  refine ⟨min R S,lt_min hR hS,?_⟩
  filter_upwards [(hu.prodMk_nhds tendsto_const_nhds).eventually h₁,hu.eventually h₂,hm,
    continuousAt_fst.tendsto.eventually (near_base hx)] with v hw hs ht hy hq
  let w:=F p C v.1 v.2
  have he:w.q=mark C:=at_mark ..
  have hh:w.Roots:=hy.ready hc _
  have hp:vel w.f (mark C)=0:=he ▸ hh.zn.2.1
  have small {G:Set Plane} (hG:(field w.f).PeriodicOrbit G):G∈Hopf.small w.f (mark C) (min R S):=
    ⟨hG,hq G (surrounds hc hy ht hG)⟩
  constructor
  · intro h G hG
    have hi:tr w.f (mark C)=0:=by rw [←he,show w=data p C v.1 by unfold w;rw [h,zeroF hc hy]];exact hy.weak hc
    have hv:G∈Hopf.small w.f (mark C) R:=Hopf.small_mono _ _ (min_le_left _ _) (small hG)
    have hw:Hopf.small w.f (mark C) R=∅:=hw hp hi
    rw [hw] at hv;exact hv
  intro ha
  have hv:0<tr w.f (mark C):=by rw [←he];exact at_pos (hy.roots hc) (mul_pos (sq_pos_of_pos hc) ha)
  obtain ⟨K,hK,hv'⟩:=hs hp (horiz hh) (mul_neg_of_pos_of_neg hv hn)
  change Few w.f (mark C)
  rw [←he]
  apply few_of hh (by rw [he];exact ⟨K,hv'.1.1⟩) (s:= -1) (by norm_num)
  intro G P u hP
  have hi:G∈Hopf.small w.f (mark C) S:=Hopf.small_mono _ _ (min_le_right _ _) (small hP.1)
  change Hopf.small w.f (mark C) S={K} at hK
  rw [hK,mem_singleton_iff] at hi
  subst G
  exact mul_pos_of_neg_of_neg (by norm_num) (neg_of_mul_neg_right (hv'.2 P u hP) hv.le)
theorem purify (hc:0<C) (hx:Range p x) (ht:L p x<0):
    ∀ᶠu:Box×ℝ in 𝓝 (x,0),u.2<0→Clear p C (line u.1 (drive p x) u.2)→L p (line u.1 (drive p x) u.2)<0→
      Range p u.1→Clear p C u.1:=by
  obtain ⟨R,hR,h₁⟩:=nearby hc hx.toBase ht
  filter_upwards [displace hc hx (Metric.ball_mem_nhds _ hR),continuousAt_fst.tendsto.eventually (nest_prod h₁)]
    with u hu hv hl ha ht hy
  have hp:∀ᶠs in 𝓝 (0:ℝ),(s=0→Void (F p C u.1 s)) ∧ (0<s→Few (F p C u.1 s).f (mark C)):=
    ((hu hl ha ht).and hv).mono fun _ h=>h.2 h.1
  have hw:=hp.self_of_nhds.1 rfl
  rw [zeroF hc hy.toBase] at hw
  obtain ⟨s,hs,hh⟩:=((show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin).and (hp.filter_mono nhdsWithin_le_nhds)).exists
  have hr:=hy.toBase.roots hc
  have he:(data p C u.1).q=mark C:=Data.zenith _
  unfold Clear
  rw [←he]
  apply void_clean hr (hy.toBase.weak hc) hw
  exact unknotted hr (hy.toBase.weak hc) (hy.south hc) (mul_pos (sq_pos_of_pos hc) hs).ne' (he.symm ▸ hh.2 hs)
end Chambers.Skies.Median.Coast.Wave