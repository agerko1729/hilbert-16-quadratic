import InletThrust261

/-! Cross the weak invariant threshold with the active trace
    negative, without setting the actual secant velocity to zero. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet} {c i b δ:ℝ}
theorem Wave.down (h:Wave (a,t)) (hv:i<a.v) (hc:0<c) (hx:x∈Icc 1 i)
    (hh:a.wk x<a.excess c t x) (hg:a.atTrace a.v t<0):Wave (a.passW c t x) ∧
    (a.turnW x).atTrace (a.turnW x).v (a.slideW c t x)<0:=by
  have hu:=h.2.1
  have hw:=h.1.sorted.2.1
  have hk:0<x:=one_pos.trans_le hx.1
  have hl:=sq_pos_of_pos hk
  have hp:=hx.2.trans_lt hv
  obtain ⟨he,hf⟩:=h.quiet hv hc hx
  have hr:(a.turnW x).Inner:=⟨div_pos hu.1 hk,(div_lt_one hk).mpr (hu.2.1.trans_le hx.1),(one_lt_div hk).mpr hp⟩
  refine ⟨⟨hr.valid h.1.1 (div_lt_div_of_pos_right (hw.trans_le (a.slopeW i hv hw hx)) hk),hr,
    div_pos (sub_pos.mpr hh) hl,?_⟩,?_⟩
  · change 0<(a.turnW x).σ (a.slideW c t x)
    rw [a.colour c t hk];exact div_pos he hl
  rw [a.bareW c t hk hp];exact div_neg_of_neg_of_pos (by linarith only [hg,hf]) hl
theorem Wave.after (h:Wave (a,t)) (hi:1≤ i) (hs:a.Sea c i) (hz:a.wk i=0):
    ∃b∈Ioo i a.v,0<a.wk b ∧ ∀x∈Icc 1 b,a.wk x<a.excess c t x:=by
  have hv:=hs.2.2.1
  have he:0<a.excess c t i:=(h.quiet hv hs.1 ⟨hi,le_rfl⟩).1
  have cf:ContinuousAt (a.excess c t) i:= (a.dexcess c t (one_pos.trans_le hi) hv).continuousAt
  have cg:ContinuousAt a.wk i:=(a.drate i).continuousAt
  obtain ⟨l,r,hr,hh⟩:=mem_nhds_iff_exists_Ioo_subset.mp (cg.eventually_lt cf (hz.trans_lt he))
  obtain ⟨b,hb,hb'⟩:=exists_between (lt_min hr.2 hv)
  obtain ⟨hl,hv⟩:=lt_min_iff.mp hb'
  have hp:0<a.wk b:=by linarith only [hz,a.af i b,mul_pos (sub_pos.mpr hb) (hs.sweep h (hi.trans hb.le))]
  refine ⟨b,⟨hb,hv⟩,hp,fun x hx=>?_⟩
  rcases le_total x i with hx'|hx'
  · exact (hs.below h hz ⟨hx.1,hx'⟩).trans_lt (h.quiet hv hs.1 hx).1
  exact hh ⟨hr.1.trans_le hx',hx.2.trans_lt hl⟩
theorem Wave.submerge (h:Wave (a,t)) (hw:Cold (a,t)) (hi:1≤ i) (hs:a.Sea c i) (hz:a.wk i=0)
    (ht:a.atTrace a.v t<0) (he:a.Depth c (a.σ t)):False:=by
  obtain ⟨b,hb,hb',hg⟩:=h.after hi hs hz
  have hi:=hi.trans_lt hb.1
  let F:=a.safeW c b t
  have hc:Continuous F:=a.csafe c b t hi hb.2
  have h₀:Cold (F 0):=by rw [show F 0=_ from a.originW c b t hi hb.2];exact hw
  have hr:0≤b-1:=sub_nonneg.mpr hi.le
  have h₁:F (b-1)=a.passW c t b:=by
    rw [show F (b-1)=_ from a.adjustedW c b t hb.2 ⟨hr,le_rfl⟩]
    congr 1;ring
  have hk (s:ℝ) (hx:s∈Icc 0 (b-1)):Wave (F s) ∧ Cool (F s):=by
    have hj:1+s∈Icc 1 b:=by constructor <;>linarith only [hx.1,hx.2]
    rw [show F s=_ from a.adjustedW c b t hb.2 hx]
    obtain ⟨hp,hr⟩:=h.down hb.2 hs.1 hj (hg _ hj) ht
    exact ⟨hp,hp.1,hp.2.1,hp.2.2.1,.inl ⟨hp.2.2.2,hr⟩⟩
  have hp:=h₀.ride hc hr (fun s hx=>(hk _ hx).2)
    (fun s hx hw=>he.go h hb.2 hs.1 hx (hk _ hx).1 hw.1)
  rw [h₁] at hp
  obtain ⟨hw,ht⟩:=h.down hb.2 hs.1 ⟨hi.le,le_rfl⟩ (hg b ⟨hi.le,le_rfl⟩) ht
  have hu:0<(a.turnW b).σ 0:=by rw [a.weakW (one_pos.trans hi)];exact div_pos hb' (sq_pos_of_pos (one_pos.trans hi))
  exact Cold.high hp hw.1 hw.2.1 hw.2.2.1 hu ht
theorem Wave.shallow (h:Wave (a,t)) (hs:a.σ 0≤0):∃c i δ,1≤ i ∧ a.Sea c i ∧ a.wk i=0 ∧ 0<δ ∧ a.Depth c δ:=by
  rcases hs.eq_or_lt with he|he
  · have he:a.wk 1=0:=by rwa [a.ak,add_zero] at he
    obtain ⟨c,hc⟩:=still h.2.1.1 h.1.1 ⟨h.2.1.2.1,h.2.1.2.2⟩ he
    obtain ⟨δ,hd,hD⟩:=hc.opened h le_rfl he
    exact ⟨c,_,δ,le_rfl,hc,he,hd,hD⟩
  obtain ⟨c,i,δ,hi,hc,he,hd,hD⟩:=h.depth he
  exact ⟨c,i,δ,hi.le,hc,he,hd,hD⟩
theorem Cold.exclude (h:Cold (a,t)) (k:Cool (a,t)):False:=by
  obtain ⟨v,hi,ht,hg⟩:=k
  change a.Falling t at hg
  rcases hg with ⟨hs,hg⟩|⟨hs,hg⟩
  swap;exact h.low v hi ht hs hg
  rcases lt_or_ge 0 (a.σ 0) with he|he
  · exact h.high v hi ht he hg
  have hk:Wave (a,t):=⟨v,hi,ht,hs⟩
  obtain ⟨c,i,δ,hj,hc,hz,hd,hD⟩:=hk.shallow he
  obtain ⟨u,hu,hu'⟩:=exists_between (lt_min hs hd)
  obtain ⟨hv,hh⟩:=lt_min_iff.mp hu'
  let s:=u-a.σ 0
  have hp:0<s:=sub_pos.mpr (he.trans_lt hu)
  have hs:s<t:=by unfold s σ at *;linarith only [hv]
  have hw:a.σ s=u:=by unfold s σ;ring
  have hf (x:ℝ) (hx:x∈Icc s t):0<a.σ x ∧ a.atTrace a.v x<0:=by
    unfold σ atTrace at *;constructor <;>linarith only [hx.1,hx.2,hg,hu,hw]
  have hb:=h.slide v hi hp hs.le (fun x hx=>.inl (hf x hx))
  have hσ:=hf _ ⟨le_rfl,hs.le⟩
  have hk:Wave (a,s):=⟨v,hi,hp,hσ.1⟩
  exact hk.submerge hb hj hc hz hσ.2 (fun x hx=>hD x ⟨hx.1,(hx.2.trans_eq hw).trans hh.le⟩)
end Sheet
end Chambers.Sct.Inlet
