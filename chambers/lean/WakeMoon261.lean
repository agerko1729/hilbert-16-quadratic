import WakeNight261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Keel (valueS)
variable {r:ℝ} {d:Site}
theorem Dark.choose (h:Dark f v) (ho:One f) (hr:0<r) (hn:¬Reached f):
    ∃d,fits d r ∧ ∀ᶠt in 𝓝[>] (0:ℝ),Night f (paddle d (v,t)):=by
  obtain ⟨w,k⟩:=h.water.peak
  have hl:=h.see.see
  have hw:=h.water
  rcases h.score.lt_or_eq with hs|hs
  · refine ⟨left v,h.narrow.fits hw hr,?_⟩
    filter_upwards [(negative_left hw k hs).advance k hw ho hl.always,
      (proceed hw _).eventually ((Keel.smooth_score k.well).continuousAt.eventually_lt_const hs)] with t ht he
    exact ⟨ht.1,ht.2,he⟩
  have hh:Fade.start v.1.1≤v.2.1:=le_of_not_gt fun hi=>hn (dim hw ho hl hi hs)
  obtain ⟨d,hd⟩:=departure hw hl ho hs hh hr
  have hc:Course negative f w v d:=⟨hd.tangent,hd.drop,hd.clear,darker hw hd.tangent hd.low⟩
  have hg:deriv (fun t=>valueS (paddle d (v,t))) 0<0:=(rate hw hd.tangent (Keel.smooth_score k.well)).trans_lt hd.low
  have he:∀ᶠ t in 𝓝[>] (0:ℝ),valueS (paddle d (v,t))<0:=by
    have ht:Tendsto (fun t:ℝ=>(v,t)) (𝓝[>] 0) (𝓝 (v,0)):=tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [eventually_mem_nhdsWithin,ht.eventually ((move hw d).lower (Keel.smooth_score k.well) hg)] with t ht he
    exact (he ht).trans_eq hs
  exact ⟨d,hd.fits,((hc.advance k hw ho h.see).and he).mono fun _ h=>⟨h.1.1,h.1.2,h.2⟩⟩
theorem moonrise (h:Night f u) (ho:One f):Reached f:=by
  by_contra hn
  let r:=u.1.2/u.2.1
  have hA:0<u.2.1:=h.1.high.mode.1
  have hr:0<r:=div_pos h.1.high.mode.2.1 hA
  let S:Set Site:={z|below r u z ∧ Night f z}
  have hs:u∈S:=⟨⟨rfl,le_rfl,(div_mul_cancel₀ _ hA.ne').le,le_rfl⟩,h⟩
  have hc:IsCompact (closure S):=compact (q:=u.1.1) (C:=u.1.2) (A:=u.2.1)
    (fun _ hw=>⟨hw.1.1,hw.1.2.1,hw.1.2.2.2,hw.2.1⟩)
  obtain ⟨v,hv,hM⟩:=hc.exists_isMinOn ⟨u,subset_closure hs⟩ (show Continuous (fun v:Site=>v.2.1) by fun_prop).continuousOn
  obtain ⟨ha,hb⟩:=gloom h hr (mem_closure_iff_frequently.mp hv)
  obtain ⟨d,hd,he⟩:=hb.choose ho hr hn
  obtain ⟨t,ht,hi⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and he).exists
  obtain ⟨hk,hh⟩:=hd.shift hr ht ha.2.2.1
  exact hh.not_ge (hM (subset_closure (show paddle d (v,t)∈S from ⟨ha.trans hk,hi⟩)))
theorem ordinary (h:Keel.Exit f) (ho:One f):Reached f:=by
  obtain ⟨v,h,he,hs⟩:=at_exit h
  rcases lt_or_gt_of_ne hs with hh|hh
  · exact moonrise ⟨h,he,hh⟩ ho
  exact sunrise ⟨h,he,hh⟩ ho
end Chambers.Sct.Jump.Shoal.Wake
