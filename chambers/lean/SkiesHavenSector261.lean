import SkiesHavenShadow261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open FourCycles FourCycles.Saddle
variable {p:Params} {x l n:ℝ}
open Ascend.Basin (Area)
theorem matched (h:Definite.Small p) (ha:p.α=0) (s:Flights p):∃l n,ChamberWeakBound.Match p l n:=by
  obtain ⟨l,n,hl,hlA,hAn,he,hw⟩:=s.matched.1
  rw [height_eq p (by linarith only [h.q])] at he
  have hf:F p l=F p n:=by linarith only [he]
  refine ⟨l,n,hl,hlA,hAn,hf,?_⟩
  rw [agrees h.range h.q ha hl hlA.ne,agrees h.range h.q ha (h.A.trans hAn) hAn.ne',smoothF,smoothF,hf] at hw
  linarith only [hw]
theorem surplus (h:Definite.Small p) (ha:p.α=0) (hb:0<p.β) (s:Flights p):p.θ<p.β:=by
  obtain ⟨l,n,ht⟩:=matched h ha s
  exact (lt_mul_of_one_lt_left h.θ (lt_add_of_pos_right _ ht.pos)).trans (ht.bits h.k h.θ hb).2
theorem sector (h:Definite.Small p) (ha:p.α=0) (hb:0<p.β) (s:Flights p)
    (hr:p.f p.p≤p.θ/p.β):Area p:=by
  have hc:=surplus h ha hb s
  obtain ⟨w,_,hx,hy,_⟩:=ChamberInputs.smaller_weak_peak h.range h.q h.k ha h.θ hc hr s
  have hq:p.q<1/3:=by
    have he:=hx.trans_le w.kin
    unfold Params.pStar Params.k at he
    linarith only [he]
  have hv:=beta_bound h ha hc hr hq (hx.trans_le hy) (gap h ha s)
  have he:2<125*p.k/32:=by unfold Params.k;linarith only [hq]
  refine ⟨⟨by linarith only [h.q],hq,h.q.ne',h.C.ne,h.θ⟩,((Ascend.Basin.large_A h.A).mp (hx.trans_le hy)).le,
     ha.ge,?_,by linarith only [(le_div_iff₀ hb).mp hr],fun e=>(e.not_ge h.q.le).elim,?_⟩
  · linarith only [hv,mul_lt_mul_of_pos_left he (mul_pos (add_pos zero_lt_one h.A) h.θ)]
  exact fun _=>ha.trans_le (mul_pos h.A (sub_pos.mpr hc)).le
theorem necessary (h:Definite.Small p) (ha:p.α=0) (hb:0<p.β) {m:Chambers.Plane}
    (hz:p.field.eval m=0) (hy:0<m.2) (hp:¬Sct.Expels p.field m):Area p:=by
  by_contra hn
  apply hp
  intro G hG P x hP
  obtain ⟨L,_,d,he⟩:=flights_of_return h.range (FourCycles.Confinement.upper_orbit hP.1 hG hz hy) hP
  let s:=d.paired h.range
  have hr:p.θ/p.β<p.f p.p:=lt_of_not_ge fun e=>hn (sector h ha hb s e)
  have hh:=ChamberInputs.smaller_weak_repels h.range h.q h.k ha h.θ (surplus h ha hb s) (.inr hr) s
  rw [he,←Real.exp_zero,Real.exp_lt_exp,sub_pos]
  exact hh
end Chambers.Skies.Median.Haven