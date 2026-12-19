import LagoonRaft261
import RichPass261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
theorem free_near {P:Base} (h:Cut.FreeWall P):∀ᶠ Q in 𝓝 P,Port Q.W → Q.first<0 → Cut.FreeWall Q:=by
  obtain ⟨A,hA,B,hB,hAB⟩:=mem_nhds_prod_iff.mp (Rich.Energy.still P h.2)
  obtain ⟨u,hu,hv⟩:=Metric.mem_nhds_iff.mp hB
  have ht:=Base.contW.tendsto P
  have hs:=ht.eventually (Limit.simple_no_circuit h.1.simple h.1.infinite h.1.nocircuit)
  have hw:Tendsto (fun Q:Base=>(Q.W,(0:Plane))) (𝓝 P) (𝓝 (P.W,0)):=ht.prodMk_nhds tendsto_const_nhds
  filter_upwards [hA,hs,hw.eventually (h.1.capture hu)] with Q hq hs hh he hz
  refine ⟨⟨he.rotor.base,he.positive,(SecWeak.origin ..).2.1,he.simple,he.inf,hs,?_,he.only.only⟩,hz⟩
  intro z T hz
  have hg:=hz.projects
  apply Rich.impossible hg
  intro p hp hn
  exact hAB (show (Q,p)∈A×ˢB from ⟨hq,hv ((hh _ hg).2 hp)⟩) hn
namespace Tank
variable {X:Tank} {c:Sec} {b:Bool}
theorem Stern.extend (h:X.Stern b c f) (hd:0<X.d):∃Y:Tank,Y.Stern b c f ∧ X.z^2<Y.z^2:=by
  let e:=X.arm b
  have hp:0<e.P:=h.site.good.leading
  have hl:=h.toSail.live
  obtain ⟨H,ht,hm⟩:=h.toSail.float
  have hk:=h.site.free.mpr h.clear
  have hv:Tendsto e.arc (𝓝 0) (𝓝 e.model):=(e.arc0 hp.ne') ▸ (hl.derivative hp.ne').continuousAt.tendsto
  have hf:0<e.strength:=h.site.strong h.toSail.knot
  have ha:=less_left (hl.grows hp.ne') (mul_pos hf (by positivity))
  have h₁:∀ᶠ t in 𝓝[<] (0:ℝ),(H t).Stern b c f ∧ X.z^2<(H t).z^2:=by
    filter_upwards [self_mem_nhdsWithin,hm.filter_mono nhdsWithin_le_nhds,ha,
      (ht.eventually (cd.continuousAt.eventually_const_lt hd)).filter_mono nhdsWithin_le_nhds,
      (hv.eventually (free_near hk)).filter_mono nhdsWithin_le_nhds,
      ((csh.tendsto X |>.comp ht).eventually h.aimed.near).filter_mono nhdsWithin_le_nhds,
      less_left (hl.du hp.ne') zero_lt_one] with t hs hh ha hd' hv' hf' he'
    obtain ⟨hi,hj,hk',hz,hr⟩:=hh
    have he:(H t).Sail b c:=⟨hj,hi,hd'.le⟩
    have hu:X.z^2<(H t).z^2:=by rw [hz,←h.z];exact hl.fatter hp hs
    have hx:(H t).d<X.d:=by rw [hr,←h.d];exact he'.trans_eq e.u0
    have hn:((H t).arm b).model.first<e.model.first:=by rw [hk'];exact ha.trans_eq (congrArg Base.first (e.arc0 hp.ne'))
    have heq:(H t).ell c<X.ell c:=by
      rw [←hj.ell he.lead.ne',←h.toSail.toLock.ell he.lead.ne'];exact hn
    have hc:(H t).sheet.clear:=by
      rw [←hk'] at hv'
      exact hi.free.mp (hv' hi.harbor (hn.trans hk.2))
    exact ⟨⟨he,hc,hf',h.low.trans hu.le,hx.le.trans h.high,heq.le.trans h.merit⟩,hu⟩
  obtain ⟨t,h₁⟩:=h₁.exists;exact ⟨_,h₁⟩
theorem Stern.peak (h:X.Stern b c f) (hc:c.Live) (hn:c.model.first<0):
    ∃a:Sheet,a.clear ∧ a.aimed f ∧ (a.σ 0=0 ∨ ∃ r i,a.Site r i ∧ a.atTrace r 0=0):=by
  let S:Set Tank:={Y|Y.Stern b c f}
  obtain ⟨Y,hy,hm⟩:=(stern_compact hc (f:=f) (b:=b)).exists_isMaxOn ⟨X,subset_closure h⟩ (cz.pow 2).continuousOn
  have hp:∀Z:Tank,Z.Stern b c f → Z.z^2≤Y.z^2:=fun _ he=>hm (subset_closure he)
  have hz:c.α^2≤Y.z^2:=h.low.trans (hp _ h)
  have hu:Y.z≠0:=fun he=>by rw [he,zero_pow (by norm_num)] at hz;exact (sq_pos_of_ne_zero hc.na).not_ge hz
  have hf:∃ᶠ Z in 𝓝 Y,Z.Stern b c f:=mem_closure_iff_frequently.mp hy
  have hw:=Rope.limit (hf.mono fun _ he=>he.toSail.rope)
  have hs:Y.ell c≤c.model.first:=persist_le (ce c) continuous_const (hf.mono fun _ h=>h.merit)
  have hd:Y.d≤c.d:=persist_le cd continuous_const (hf.mono fun _ h=>h.high)
  have hq:c.q∈Ioo 0 1:=h.toSail.q ▸ h.site.good.1
  have hr:=hw.stable hq.1 hu (hs.trans_lt hn)
  have hb:=hw.lock hr h.toSail.lead.ne'
  have ha:=hb.wake (hw.live hr) hf hp
  obtain ⟨h₁,h₂⟩:=(hw.roots hb).channel (hw.live hr) (hb.fiber.1.symm ▸ hq.1)
    (hw.distinct hr).2.1 hw.ranges.2.1 (hb.d.symm ▸ hw.d) ha
  obtain ⟨hg,hi⟩:=hw.valid hq hr h₁ h₂
  have hj:∃ᶠ a:Sheet in 𝓝 Y.sheet,a.aimed f:=(csh.tendsto Y).frequently (hf.mono fun _ hz=>hz.aimed)
  by_cases hl:Y.sheet.σ 0=0
  · have he:Sheet.Straight Y.sheet:=⟨hg,hi,hl⟩
    exact ⟨_,he.clear,Sheet.aimed.limit he.clear hj,.inl hl⟩
  have he:Y.Sail b c:=⟨hb,hw.site hg hi hl,hw.d⟩
  have hh:=he.bright (hs.trans_lt hn) ha
  have ht:Y.Stern b c f:=⟨he,hh,Sheet.aimed.limit hh hj,hz,hd,hs⟩
  rcases hw.d.eq_or_lt with hd'|hd'
  · refine ⟨_,hh,ht.aimed,.inr ⟨_,_,he.site,?_⟩⟩
    have he':(Y.sheet.arm (Y.r b)).d=0:=he.d.trans hd'.symm
    rw [←he.site.active,he',zero_mul,zero_mul]
  obtain ⟨Z,hu,hv⟩:=ht.extend hd';exact (hv.not_ge (hp _ hu)).elim
end Tank
end Lagoon
end Chambers.Sct.Inlet
