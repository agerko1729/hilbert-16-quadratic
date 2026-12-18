import ReedInner261

/-! The limiting parameters of vertical pressure
    stops at a fixed homogeneous pair. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
def zone (f:Coeff) (u:Site):={w | u.1=w.1 ∧ Contact f w}
def ridge (f:Coeff) (u:Site):=closure (zone f u)
structure Roof (f:Coeff) (u:Site):Prop extends Blocked f where
  fixed:Fixed u
  entry:(zone f u).Nonempty
namespace Roof
variable (h:Roof f u)
include h
theorem pressure (hv:v∈zone f u):deep (decode v):=hv.2.deep h.toBlocked
theorem skeleton (hv : v∈ridge f u) : u.1=v.1 ∧ 2≤v.2.1:=by
  let P : Set Site:={z | u.1=z.1 ∧ 2≤z.2.1}
  have hp : IsClosed P:=(isClosed_eq continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd.fst)
  exact closure_minimal (show zone f u ⊆ P from fun z hz=>⟨hz.1,((decode z).A_gt (h.pressure hz).1).le⟩) hp hv
theorem upper (hv : v∈ridge f u) : (decode v).indefinite:=by
  obtain ⟨he,ha⟩:=h.skeleton hv
  obtain ⟨w,hw⟩:=h.entry
  have hp:=hw.2.well.mode.2
  change 0<w.1.2 ∧ 0<w.1.1 ∧ w.1.1<1 at hp
  rw [←hw.1,he] at hp
  exact ⟨lt_of_lt_of_le two_pos ha,hp⟩
omit h in
theorem uv_near {p : Site→ℝ} {u : Site} {f : Coeff} (hv : v∈ridge f u)
    (hc : ContinuousAt p v) (hp : ∀ w∈zone f u,0≤p w) : 0≤p v:=by
  by_contra! hn
  obtain ⟨_,hw,ht⟩:=((mem_closure_iff_frequently.mp hv).and_eventually (hc.eventually_lt_const hn)).exists
  exact ht.not_ge (hp _ hw)
theorem well (hv : v∈ridge f u):Well (decode v):=by
  obtain ⟨he,ha⟩:=h.skeleton hv
  have hw:=h.upper hv
  have hB:=at_beta hw.2.2.1 hw.1
  have hC:=at_theta hw.2.2.1 hw.2.2.2
  have hd : ContinuousAt (fun w:Site=>(decode w).β-(1+(decode w).A)*(decode w).θ) v:=
    hB.sub ((continuousAt_const.add continuousAt_snd.fst).mul hC)
  have hb:=uv_near hv hd (fun _ hw=>sub_nonneg.mpr (deep_bound (h.pressure hw)).2.2.2)
  have hA:=uv_near hv (at_alpha hw.2.2.1 hw.1) (fun _ hw=>(deep_bound (h.pressure hw)).2.2.1)
  refine ⟨hw,⟨⟨hw.2.2.1,(h.fixed.other he).1,hw.2.1.ne',Saddle.theta_pos _ hw⟩,?_,hA,sub_nonneg.mp hb⟩,?_⟩
  · change 1<v.2.1;linarith only [ha]
  intro t ht
  exact uv_near hv (at_R (g:=fun _=>t) hw.2.2.1 continuousAt_const ht.ne)
    (fun _ hz=>hz.2.well.opposite _ ht)
theorem excess (hv : v∈ridge f u) : Excess v:=by
  have hm:=h.well hv
  have hq:=hm.mode.2.2.1
  have hA:=hm.mode.1
  have hb:=at_beta hq hA
  have hC:=at_theta hq hm.mode.2.2.2
  have hc : ContinuousAt (fun w:Site=>(decode w).β-(1+(decode w).A)*125*(decode w).k*(decode w).θ/32) v:=by
    have hk : ContinuousAt (fun w:Site=>(decode w).k) v:=continuousAt_const.sub continuousAt_fst.fst
    exact hb.sub (((((continuousAt_const.add continuousAt_snd.fst).mul continuousAt_const).mul hk).mul hC).div_const _)
  have he:=uv_near hv hc (fun _ hw=>sub_nonneg.mpr (h.pressure hw).2.le)
  have ht:=hm.bound.1.2.2.2
  have hk:=(decode v).k_gt hm.bound.1.2.1
  unfold Excess
  linarith only [he,mul_pos (mul_pos (by linarith only [hA]:0<1+(decode v).A) ht)
      (show 0<125*(decode v).k-32 by linarith only [hk])]
theorem limits (hv:v∈ridge f u): (decode v).pStar≤(decode v).p ∧ 0≤Fade.score (decode v):=by
  have hw:=h.well hv
  have hq:0<v.1.1:=hw.mode.2.2.1
  have hk:0<1-v.1.1:=sub_pos.mpr hw.mode.2.2.2
  have hA:0<v.2.1:=hw.mode.1
  have hb:0<(decode v).β:= (mul_pos (show 0<1+(decode v).A by linarith [hw.mode.1]) hw.bound.1.2.2.2).trans_le hw.bound.2.2.2
  have hg:ContinuousAt (fun w=>(decode w).p-(decode w).pStar) v:=by
    unfold Params.p Params.pStar Params.k decode;fun_prop (disch:=positivity)
  have hf:ContinuousAt (fun w=>(decode w).f (decode w).p) v:=by
    unfold Params.p Params.f Params.k decode;fun_prop (disch:=positivity)
  have hs:ContinuousAt (fun w=>Fade.score (decode w)) v:=
    ((at_theta hq hw.mode.2.2.2).div (at_beta hq hA) hb.ne').sub hf
  exact ⟨sub_nonneg.mp (uv_near hv hg (fun w hw=>sub_nonneg.mpr (h.pressure hw).1.2.2.2.2.1.le)),
    uv_near hv hs (fun w hw=>sub_nonneg.mpr (h.pressure hw).1.2.2.2.2.2.le)⟩

end Roof
end Chambers.Sct.Jump.Reed
