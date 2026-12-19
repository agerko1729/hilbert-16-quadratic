import HingeEnough261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open FourCycles Confinement One.Stable Ascend
open Trident (many decrease start limitLow)
open Bautin (model)
theorem firmLow {v:Raw} (hu:Enough v.make m) (hd:det v.make m≠0) (hf:many v m) (hb:0<v.B) (hq:v.q< -(1/2))
    (ht:0<(Tests.chart v).score):0<v.g:=by
  obtain ⟨a,ha⟩:=Zeros.branch_exists hf.2.1 hd
  have hv:Tendsto (fun f:Coeff=>(f,a f)) (𝓝 v.make) (𝓝 (v.make,m)):=by
    rw [←ha.start]
    exact continuousAt_id.prodMk ha.continuous
  have hw:∀ᶠ f in 𝓝 v.make,0<(a f).2 ∧ vel f (a f)=0 ∧ tr f (a f)<0 ∧ 2≤(sizes f (a f)).2:=by
    filter_upwards [hv.snd_nhds.snd_nhds.eventually (lt_mem_nhds hf.1),ha.solves,
      (Zeros.tr_continuous.continuousAt.tendsto.comp hv).eventually (gt_mem_nhds hf.2.2.1),
      hv.eventually hu] with f hy hz hs hn
    exact ⟨hy,hz,hs,hn hz⟩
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

open Ascend.Basin
theorem limits {p:Params} (hp:LeastSide p) (hm:0<m.2) (ht:p.field.trace m<0)
    (hn:2≤(p.field.nest m).encard):LeastBounds p:=by
  have hz:m∈p.field.marks:=by
    change (p.field.nest m).Nonempty
    by_contra! he
    rw [he,encard_empty] at hn
    norm_num at hn
  obtain ⟨r,s,hs⟩:=Trident.down hm ((disk_marks _).subset_good hz).1 hn
  have hα:0<p.α:=by
    rcases Params.sign_of_upper_mark hp.hp hm hz with h|⟨h,_⟩|⟨h,_⟩
    · exact h.2
    · exact (ht.ne h).elim
    exact (ht.not_ge h.le).elim

  have hn : p.q≠ -1 := by linarith [hp.left]
  have hc : 1+2*p.q≠0 := by linarith [hp.left]
  obtain ⟨_,_,hb,hl,ht,_⟩ := ChamberNegative.sink_single hp.pos hp.right hn hc hα hp.theta.le
    s.zero s.pos s.ray.pos s.hit hs
  obtain ⟨hi,hu⟩ := ChamberNegative.sink_quantitative hp.pos hp.right hn hc hα hp.theta.le
    s.zero s.pos s.ray.pos s.hit hs
  exact ⟨hp,hα,hb,hl,ht,hi,hu⟩

theorem rejects {p:Params} (hp:LeastSide p) (he:vel (Bautin.model p) m=0) (hm:0<m.2)
    (ht:tr (Bautin.model p) m<0) (hn:Enough (Bautin.model p) m)
    (hz:vel (Bautin.model p) z=0) (hj:Chambers.det (Bautin.model p) z<0)
    (hu:tr (Bautin.model p) z<0) (hal:Aligned (Bautin.model p) z):False:=by
  have hk:2≤(p.field.nest m).encard:=by simpa only [sizes,model_field] using hn.me he
  rw [←field_trace,model_field] at ht hu
  have ha:=negative (limits hp hm ht hk)
  have hw:m∈p.field.marks:=by
    change (p.field.nest m).Nonempty
    by_contra! he
    rw [he,encard_empty] at hk
    norm_num at hk
  have hv:=(disk_marks _).subset_good hw
  obtain ⟨s⟩:=Oblique.negative_frame hp.left hp.right hp.theta
  have hx:=Trident.transformed s hv hm ht hk
  have h₁:=hn.push (Trident.push s)
  have h₂:0<Chambers.det (Trident.other s).make (act (Trident.frame s) m+Oblique.shift p s.r):=by
    rw [((Trident.push s).eigenvalues m).2,←field_det,model_field]
    exact good_det hv
  rw [Trident.placed] at h₁ h₂
  have h₃:0<Oblique.G p s.r:=firmLow h₁ h₂.ne' hx s.Bpos s.Qlow s.score
  have hh:0<z.2:=(show Aligned (Rock.neg p).make z from hal).height
  have hy:0<(Trident.tilt s z).2:=by
    rw [←Trident.placed]
    exact (hal.push (Trident.push s) (Trident.frame_pos s)).height
  rw [←field_eval,model_field] at hz
  rw [←field_det,model_field] at hj
  exact h₃.ne' (Trident.active s ha hp.right h₃.le hz hh hu.le hj hy.le).1

end Chambers.Hinge
