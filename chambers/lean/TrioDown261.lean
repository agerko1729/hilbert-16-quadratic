import TrioLow261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles Confinement One.Stable Ascend
open Offset (Raw)
open Chambers.Affine (sizes)
open Bautin (model)
variable {p:Params} {m:Plane}

def decrease (v:Raw) (t:ℝ):Raw:={v with g:=v.g-t,q:=v.q+t}
@[simp] theorem start (v:Raw):decrease v 0=v:=by simp [decrease]
theorem strictLow {v:Raw} (hu:v.make∈U) (hf:many v m) (hb:0<v.B) (hq:v.q< -(1/2))
    (ht:0<(Tests.chart v).score):0<v.g:=by
  have hd:det v.make m≠0:=fun hh=>(regular_iff _).mp hu (.inl ⟨m,hf.2.1,.inl hh⟩)
  obtain ⟨a,ha⟩:=Zeros.branch_exists hf.2.1 hd
  have hv:Tendsto (fun f:Coeff=>(f,a f)) (𝓝 v.make) (𝓝 (v.make,m)):=by
    rw [←ha.start]
    exact continuousAt_id.prodMk ha.continuous
  have hw:∀ᶠ f in 𝓝 v.make,0<(a f).2 ∧ vel f (a f)=0 ∧ tr f (a f)<0 ∧ 2≤(sizes f (a f)).2:=by
    filter_upwards [hv.snd_nhds.snd_nhds.eventually (lt_mem_nhds hf.1),ha.solves,
      (Zeros.tr_continuous.continuousAt.tendsto.comp hv).eventually (gt_mem_nhds hf.2.2.1),
      hv.eventually (Capture.mark_constant hu hf.2.1)] with f hy hz hs hn
    exact ⟨hy,hz,hs,(hn hz).symm ▸ hf.2.2.2⟩
  have hc:Tendsto (fun t:ℝ=>(decrease v t).make) (𝓝 0) (𝓝 v.make):=by
    have h:Continuous (fun t:ℝ=>(decrease v t).make):=by
      apply continuous_pi;intro i;fin_cases i <;> simp [decrease,Raw.make] <;> fun_prop
    simpa using h.tendsto 0
  have he:Continuous (fun t:ℝ=>(Tests.chart (decrease v t)).score):=by
    unfold Perko.Chart.score Tests.chart decrease;fun_prop
  have hi:∀ᶠ t:ℝ in 𝓝[>] 0,v.q+t ≠ -1:=by
    by_cases hz:v.q= -1
    · filter_upwards [self_mem_nhdsWithin] with t (hx:0<t);linarith
    exact ((continuousAt_const.add continuousAt_id).eventually_ne
      (show v.q+0≠ -1 by simpa)).filter_mono nhdsWithin_le_nhds
  have hh:∀ᶠ t:ℝ in 𝓝 0,many (decrease v t) (a (decrease v t).make) ∧
      (decrease v t).q< -(1/2) ∧ 0<(Tests.chart (decrease v t)).score:=by
    filter_upwards [hc.eventually hw,eventually_lt_nhds (sub_pos.mpr hq),
      (he.continuousAt (x:=0)).eventually_const_lt (by simpa using ht)] with t hw ht hs
    exact ⟨hw,by change v.q+t< -(1/2);linarith,hs⟩
  obtain ⟨t,hp,hn,hf,hq,hs⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and
    (hi.and (hh.filter_mono nhdsWithin_le_nhds))).exists
  exact hp.trans_le (sub_nonneg.mp (limitLow hf hb hq hn hs))
end Chambers.Trident